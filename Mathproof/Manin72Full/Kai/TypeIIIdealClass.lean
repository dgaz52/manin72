module

public import Mathproof.Manin72Full.Kai.TypeIIIdealBlock
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

/-! # F2-2 (KaiCor92U2 campaign): Type II from Type I on one ideal class, all dyadic blocks

* `typeI_radius_mono`: a Type I bound, uniform over convex sets, at box radius `N'` gives the same
  bound at every radius `R' ≤ N'`.
* `inner_eq_zero_of_norm`: the inner sum over generators of `a𝔪𝔢` in `[−R,R]^ι` is empty when
  `N𝔪 · N𝔢 > C R^n`.
* `typeII_class_sq_le`: `typeII_block_tau_sq_le` summed over the dyadic blocks
  `2^j P₀ ≤ N𝔪 < 2^{j+1} P₀`, `j < J`, by Cauchy–Schwarz, with the `𝔢`-sum of block `j` cut to
  `N𝔢 ≤ C₆ R^n / (2^j P₀)` and one Type I majorant `T` at a single radius `N'`:
  `|Σ_{𝔪∈M} Σ_{𝔢∈E} A(𝔪) B(𝔢) Σ_{x ∈ a ∩ S ∩ [−R,R]^ι, (x) = a𝔪𝔢} e(⟨θ, x⟩)|²
     ≤ J · Σ_{j<J} blockBound(2^j P₀)`.
-/

set_option linter.unusedSectionVars false

namespace ManinKP.Kai.TypeII

open ManinKP.PrimeAP3 NumberField Module Finset

open scoped Classical

variable {K : Type*} [Field K] [NumberField K]
variable {κ μ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
  [Fintype ι] [DecidableEq ι]

lemma latticeIn_Sbox (S : Set (ι → ℝ)) {R' N' : ℤ} (h : R' ≤ N') :
    latticeIn (Sbox S R') N' = latticeIn S R' := by
  ext v
  rw [mem_latticeIn, mem_Sbox_cast, mem_latticeIn]
  exact ⟨fun h1 => h1.2, fun h1 => ⟨fun j => (h1.1 j).trans h, h1⟩⟩

/-- A Type I bound uniform over convex sets passes to smaller boxes. -/
lemma typeI_radius_mono {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (θ : ι → ℝ) {R' N' : ℤ}
    (h : R' ≤ N') (T : Ideal (𝓞 K) → ℝ)
    (hT : ∀ 𝔣 : Ideal (𝓞 K), 𝔣 ≠ ⊥ → ∀ S'' : Set (ι → ℝ), Convex ℝ S'' →
      ‖∑ v ∈ (latticeIn S'' N').filter (fun v => pt β v ∈ 𝔣 * a), eK (ph θ v)‖ ≤ T 𝔣) :
    ∀ 𝔣 : Ideal (𝓞 K), 𝔣 ≠ ⊥ → ∀ S'' : Set (ι → ℝ), Convex ℝ S'' →
      ‖∑ v ∈ (latticeIn S'' R').filter (fun v => pt β v ∈ 𝔣 * a), eK (ph θ v)‖ ≤ T 𝔣 := by
  intro 𝔣 h𝔣 S'' hS''
  have := hT 𝔣 h𝔣 (Sbox S'' R') (convex_Sbox hS'' R')
  rwa [latticeIn_Sbox S'' h] at this

/-- No generator of `a𝔪𝔢` in the box when `N𝔢 · P > C R^n`, `N𝔪 ≥ P`. -/
lemma inner_eq_zero_of_norm {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) {C : ℝ}
    (hnorm : ∀ R : ℤ, 0 ≤ R → ∀ v ∈ (boxZ R : Finset (ι → ℤ)),
      (Ideal.absNorm (Ideal.span {pt β v}) : ℝ) ≤ C * (R : ℝ) ^ finrank ℚ K)
    (S : Set (ι → ℝ)) {R : ℤ} (hR : 0 ≤ R) (θ : ι → ℝ) {𝔪 𝔢 : Ideal (𝓞 K)} {P : ℝ}
    (hP : 0 < P) (h𝔪 : P ≤ (Ideal.absNorm 𝔪 : ℝ))
    (h𝔢 : ¬ (Ideal.absNorm 𝔢 : ℝ) ≤ C * (R : ℝ) ^ finrank ℚ K / P) :
    ∑ v ∈ (latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢), eK (ph θ v) = 0 := by
  refine sum_eq_zero fun v hv => absurd ?_ h𝔢
  obtain ⟨hvl, hvs⟩ := mem_filter.mp hv
  rw [le_div_iff₀ hP]
  calc (Ideal.absNorm 𝔢 : ℝ) * P ≤ (Ideal.absNorm 𝔢 : ℝ) * (Ideal.absNorm 𝔪 : ℝ) :=
        mul_le_mul_of_nonneg_left h𝔪 (Nat.cast_nonneg _)
    _ ≤ (Ideal.absNorm a : ℝ) * ((Ideal.absNorm 𝔢 : ℝ) * (Ideal.absNorm 𝔪 : ℝ)) :=
        le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (one_le_absNorm ha)
    _ = (Ideal.absNorm (a * 𝔪 * 𝔢) : ℝ) := by
        rw [map_mul, map_mul]; push_cast; ring
    _ = (Ideal.absNorm (Ideal.span {pt β v}) : ℝ) := by rw [hvs]
    _ ≤ C * (R : ℝ) ^ finrank ℚ K := hnorm R hR v (mem_boxZ.mpr (mem_latticeIn.mp hvl).1)

lemma exists_dyadic {P₀ x : ℝ} (J : ℕ) (h1 : P₀ ≤ x) (h2 : x < 2 ^ J * P₀) :
    ∃ j, j < J ∧ 2 ^ j * P₀ ≤ x ∧ x < 2 ^ (j + 1) * P₀ := by
  induction J with
  | zero =>
    rw [pow_zero, one_mul] at h2
    exact absurd h1 (not_le.mpr h2)
  | succ J ih =>
    by_cases h : x < 2 ^ J * P₀
    · obtain ⟨j, hj, h3, h4⟩ := ih h
      exact ⟨j, Nat.lt_succ_of_lt hj, h3, h4⟩
    · exact ⟨J, Nat.lt_succ_self J, not_lt.mp h, h2⟩

/-- The first box radius of a dyadic block. -/
@[reducible] noncomputable def rad1 (K : Type*) [Field K] [NumberField K] (C₁ P : ℝ) : ℤ :=
  ⌈2 * C₁ * P ^ ((1 : ℝ) / finrank ℚ K)⌉

/-- The second box radius of a dyadic block. -/
@[reducible] noncomputable def rad2 (K : Type*) [Field K] [NumberField K] (C₁ : ℝ) (R : ℤ)
    (P : ℝ) : ℤ :=
  ⌈C₁ * R / P ^ ((1 : ℝ) / finrank ℚ K)⌉

/-- The bound of `typeII_block_tau_sq_le` for the block `P ≤ N𝔪 ≤ 2P`, with the `𝔢`-sum cut to
`N𝔢 ≤ C₆ R^n / P`. `cκ = #κ = n`. -/
noncomputable def blockBound (K : Type*) [Field K] [NumberField K] (cκ : ℕ)
    (C₁ C₂ C₃ C₄ C₅ C₆ : ℝ) (R : ℤ) (E : Finset (Ideal (𝓞 K))) (B : Ideal (𝓞 K) → ℂ)
    (T : Ideal (𝓞 K) → ℝ) (P : ℝ) : ℝ :=
  (C₄ * (2 * P) * (1 + Real.log (2 * P)) ^ 3) *
    ((Nat.card (NumberField.Units.torsion K) *
        (2 * C₂ * Real.log (C₃ * (rad2 K C₁ R P : ℝ)) + 1) ^ NumberField.Units.rank K) *
      ∑ 𝔢 ∈ E.filter (fun 𝔢 => (Ideal.absNorm 𝔢 : ℝ) ≤ C₆ * (R : ℝ) ^ finrank ℚ K / P),
        ‖B 𝔢‖ ^ 2) *
    ((2 * (rad1 K C₁ P : ℝ) + 1) ^ cκ +
      (Nat.card (NumberField.Units.torsion K) *
        (2 * C₂ * Real.log (C₃ * ((2 * rad2 K C₁ R P : ℤ) : ℝ)) + 1) ^
          NumberField.Units.rank K) *
      ∑ 𝔣 ∈ idealsNormLe K (C₅ * ((2 * rad2 K C₁ R P : ℤ) : ℝ) ^ finrank ℚ K), T 𝔣)

/-- **Type II from Type I: one ideal class, all dyadic blocks.** -/
theorem typeII_class_sq_le {a b c : Ideal (𝓞 K)} {g : 𝓞 K} (hg0 : g ≠ 0) (ha : a ≠ ⊥)
    (hbc : b * c = Ideal.span {g} * a) (hb : b ≠ ⊥) (hc : c ≠ ⊥)
    (γ : Basis κ ℤ b) (δ : Basis μ ℤ c) (β : Basis ι ℤ a)
    (m : (κ → ℤ) →ₗ[ℤ] (μ → ℤ) →ₗ[ℤ] (ι → ℤ))
    (hm : ∀ y z, g * pt β (m y z) = pt γ y * pt δ z) :
    ∃ (C₁ C₂ C₃ C₄ C₅ C₆ : ℝ) (Cm : ℤ), 1 ≤ C₁ ∧ 0 ≤ C₂ ∧ 1 ≤ C₃ ∧ 0 < C₄ ∧ 1 ≤ C₅ ∧ 1 ≤ C₆ ∧
      0 ≤ Cm ∧
      ∀ P₀ : ℝ, 1 ≤ P₀ → ∀ (J : ℕ) (R : ℤ), 1 ≤ R → ∀ N' : ℤ,
      (∀ j < J, Cm * rad1 K C₁ (2 ^ j * P₀) * (2 * rad2 K C₁ R (2 ^ j * P₀)) ≤ N') →
      ∀ M : Finset (Ideal (𝓞 K)),
        (∀ 𝔪 ∈ M, 𝔪 ≠ ⊥ ∧ P₀ ≤ (Ideal.absNorm 𝔪 : ℝ) ∧ (Ideal.absNorm 𝔪 : ℝ) < 2 ^ J * P₀ ∧
          Submodule.IsPrincipal (𝔪 * b)) →
      ∀ E : Finset (Ideal (𝓞 K)), (∀ 𝔢 ∈ E, 𝔢 ≠ ⊥) →
      ∀ A B : Ideal (𝓞 K) → ℂ, (∀ 𝔪 ∈ M, ‖A 𝔪‖ ≤ tauK 𝔪) →
      ∀ S : Set (ι → ℝ), Convex ℝ S → ∀ (θ : ι → ℝ) (T : Ideal (𝓞 K) → ℝ),
        (∀ 𝔣 : Ideal (𝓞 K), 𝔣 ≠ ⊥ → ∀ S'' : Set (ι → ℝ), Convex ℝ S'' →
          ‖∑ v ∈ (latticeIn S'' N').filter (fun v => pt β v ∈ 𝔣 * a), eK (ph θ v)‖ ≤ T 𝔣) →
        ‖∑ 𝔪 ∈ M, ∑ 𝔢 ∈ E, A 𝔪 * B 𝔢 *
            ∑ v ∈ (latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢),
              eK (ph θ v)‖ ^ 2 ≤
          J * ∑ j ∈ range J,
            blockBound K (Fintype.card κ) C₁ C₂ C₃ C₄ C₅ C₆ R E B T (2 ^ j * P₀) := by
  obtain ⟨C₁, C₂, C₃, C₄, C₅, Cm, hC₁, hC₂, hC₃, hC₄, hC₅, hCm, h⟩ :=
    typeII_block_tau_sq_le hg0 hbc hb hc γ δ β m hm
  obtain ⟨C₆, hC₆, hnormβ⟩ := exists_absNorm_pt_le β
  refine ⟨C₁, C₂, C₃, C₄, C₅, C₆, Cm, hC₁, hC₂, hC₃, hC₄, hC₅, hC₆, hCm, ?_⟩
  intro P₀ hP₀ J R hR N' hN' M hM E hE A B hA S hS θ T hT
  have hR0 : 0 ≤ R := by omega
  -- the block index
  have hex : ∀ 𝔪 : Ideal (𝓞 K), ∃ j : ℕ, 𝔪 ∈ M →
      (j < J ∧ 2 ^ j * P₀ ≤ (Ideal.absNorm 𝔪 : ℝ) ∧
        (Ideal.absNorm 𝔪 : ℝ) < 2 ^ (j + 1) * P₀) := by
    intro 𝔪
    by_cases h𝔪 : 𝔪 ∈ M
    · obtain ⟨j, hj⟩ := exists_dyadic J (hM 𝔪 h𝔪).2.1 (hM 𝔪 h𝔪).2.2.1
      exact ⟨j, fun _ => hj⟩
    · exact ⟨0, fun h' => absurd h' h𝔪⟩
  choose idx hidx using hex
  set term : Ideal (𝓞 K) → Ideal (𝓞 K) → ℂ := fun 𝔪 𝔢 => A 𝔪 * B 𝔢 *
    ∑ v ∈ (latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢), eK (ph θ v)
    with hterm
  set F : ℕ → ℂ := fun j => ∑ 𝔪 ∈ M.filter (fun 𝔪 => idx 𝔪 = j), ∑ 𝔢 ∈ E, term 𝔪 𝔢 with hF
  have hsplit : ∑ 𝔪 ∈ M, ∑ 𝔢 ∈ E, term 𝔪 𝔢 = ∑ j ∈ range J, F j :=
    (sum_fiberwise_of_maps_to (fun 𝔪 h𝔪 => mem_range.mpr (hidx 𝔪 h𝔪).1) _).symm
  have hblock : ∀ j, j < J → ‖F j‖ ^ 2 ≤
      blockBound K (Fintype.card κ) C₁ C₂ C₃ C₄ C₅ C₆ R E B T (2 ^ j * P₀) := by
    intro j hj
    set P : ℝ := 2 ^ j * P₀ with hPdef
    have hP : 1 ≤ P := one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) hP₀
    have hP0 : 0 < P := by linarith
    have hMj : ∀ 𝔪 ∈ M.filter (fun 𝔪 => idx 𝔪 = j),
        𝔪 ≠ ⊥ ∧ P ≤ (Ideal.absNorm 𝔪 : ℝ) ∧ (Ideal.absNorm 𝔪 : ℝ) ≤ 2 * P ∧
          Submodule.IsPrincipal (𝔪 * b) := by
      intro 𝔪 h𝔪
      obtain ⟨h𝔪M, hij⟩ := mem_filter.mp h𝔪
      have h1 := hidx 𝔪 h𝔪M
      rw [hij] at h1
      refine ⟨(hM 𝔪 h𝔪M).1, h1.2.1, ?_, (hM 𝔪 h𝔪M).2.2.2⟩
      have h2 : (2 : ℝ) ^ (j + 1) * P₀ = 2 * P := by rw [hPdef, pow_succ]; ring
      rw [h2] at h1
      exact h1.2.2.le
    have hFE : F j = ∑ 𝔪 ∈ M.filter (fun 𝔪 => idx 𝔪 = j),
        ∑ 𝔢 ∈ E.filter (fun 𝔢 => (Ideal.absNorm 𝔢 : ℝ) ≤ C₆ * (R : ℝ) ^ finrank ℚ K / P),
          term 𝔪 𝔢 := by
      refine sum_congr rfl fun 𝔪 h𝔪 => ?_
      symm
      refine sum_subset (filter_subset _ _) fun 𝔢 h𝔢 hnot => ?_
      have hn : ¬ (Ideal.absNorm 𝔢 : ℝ) ≤ C₆ * (R : ℝ) ^ finrank ℚ K / P :=
        fun h' => hnot (mem_filter.mpr ⟨h𝔢, h'⟩)
      show A 𝔪 * B 𝔢 * _ = 0
      rw [inner_eq_zero_of_norm ha β hnormβ S hR0 θ hP0 (hMj 𝔪 h𝔪).2.1 hn, mul_zero]
    have hTj := typeI_radius_mono β θ (hN' j hj) T hT
    rw [hFE]
    exact h P hP R hR (rad1 K C₁ P) (rad2 K C₁ R P) (Int.le_ceil _) (Int.le_ceil _)
      (M.filter (fun 𝔪 => idx 𝔪 = j)) hMj
      (E.filter (fun 𝔢 => (Ideal.absNorm 𝔢 : ℝ) ≤ C₆ * (R : ℝ) ^ finrank ℚ K / P))
      (fun 𝔢 h𝔢 => hE 𝔢 (mem_filter.mp h𝔢).1) A B
      (fun 𝔪 h𝔪 => hA 𝔪 (mem_filter.mp h𝔪).1) S hS θ T hTj
  show ‖∑ 𝔪 ∈ M, ∑ 𝔢 ∈ E, term 𝔪 𝔢‖ ^ 2 ≤ _
  rw [hsplit]
  calc ‖∑ j ∈ range J, F j‖ ^ 2 ≤ (∑ j ∈ range J, ‖F j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ ((range J).card : ℝ) * ∑ j ∈ range J, ‖F j‖ ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ J * ∑ j ∈ range J,
          blockBound K (Fintype.card κ) C₁ C₂ C₃ C₄ C₅ C₆ R E B T (2 ^ j * P₀) := by
        rw [card_range]
        exact mul_le_mul_of_nonneg_left
          (sum_le_sum fun j hj => hblock j (mem_range.mp hj)) (Nat.cast_nonneg _)

end ManinKP.Kai.TypeII
