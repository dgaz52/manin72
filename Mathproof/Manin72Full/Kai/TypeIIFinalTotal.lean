module

public import Mathproof.Manin72Full.Kai.TypeIIFinalSide

@[expose] public section

/-! # F13: the Type II bilinear sum, all classes, both orientations (non-asymptotic)

`typeII_total_le`: for coefficients `|A| ≤ τ_K` supported on `N𝔪 ≥ U` and `|B| ≤ Λ_K` supported on
`N𝔢 ≥ V`, a threshold `D₁`, and one Type I majorant `T` at radius `N' ≥ Ct R` with
`Σ_{N𝔣 ≤ Ct R^n / D₁} T ≤ Ttot`:
`|Σ_𝔪 Σ_𝔢 A B Σ_v e(⟨θ,v⟩)| ≤ Ct · Bd + Ct (1+log R)^{r+4} D₁²` whenever
`Ct (1+log R)^{8+2r} R^n (R^n/V + R^n/U + Ttot) ≤ Bd²`.
Pairs with `N𝔪 ≥ D₁`: `𝔪` in the `y` slot. Pairs with `N𝔪 < D₁ ≤ N𝔢`: `𝔢` in the `y` slot.
Pairs with both `< D₁`: trivial bound through the unit-fibre count.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ManinKP.Kai.TypeII

open ManinKP.PrimeAP3 NumberField Module Finset

open scoped Classical

variable {K : Type*} [Field K] [NumberField K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The conclusion of `typeII_side_sq_le` for the class datum `b`, with constant `Cs`. -/
def SideBound {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (b : Ideal (𝓞 K)) (C₆ Cs : ℝ) : Prop :=
  ∀ R : ℤ, 1 ≤ R → ∀ D₁ : ℝ, 1 ≤ D₁ → D₁ ≤ (R : ℝ) ^ finrank ℚ K →
      ∀ V : ℝ, 1 ≤ V → ∀ N' : ℤ, Cs * R ≤ (N' : ℝ) →
      ∀ M : Finset (Ideal (𝓞 K)),
        (∀ 𝔪 ∈ M, 𝔪 ≠ ⊥ ∧ D₁ ≤ (Ideal.absNorm 𝔪 : ℝ) ∧
          (Ideal.absNorm 𝔪 : ℝ) ≤ C₆ * (R : ℝ) ^ finrank ℚ K ∧
          Submodule.IsPrincipal (𝔪 * b)) →
      ∀ E : Finset (Ideal (𝓞 K)), (∀ 𝔢 ∈ E, 𝔢 ≠ ⊥ ∧ V ≤ (Ideal.absNorm 𝔢 : ℝ)) →
      ∀ (A B : Ideal (𝓞 K) → ℂ) (a₀ b₀ : ℝ), 0 ≤ a₀ → 0 ≤ b₀ →
        (∀ P : ℝ, 1 ≤ P →
          ∑ 𝔪 ∈ M.filter (fun 𝔪 => (Ideal.absNorm 𝔪 : ℝ) ≤ 2 * P), ‖A 𝔪‖ ^ 2 ≤ a₀ * P) →
        (∀ Y : ℝ, 1 ≤ Y →
          ∑ 𝔢 ∈ E.filter (fun 𝔢 => (Ideal.absNorm 𝔢 : ℝ) ≤ Y), ‖B 𝔢‖ ^ 2 ≤ b₀ * Y) →
      ∀ S : Set (ι → ℝ), Convex ℝ S → ∀ (θ : ι → ℝ) (T : Ideal (𝓞 K) → ℝ), (∀ 𝔣, 0 ≤ T 𝔣) →
        (∀ 𝔣 : Ideal (𝓞 K), 𝔣 ≠ ⊥ → ∀ S'' : Set (ι → ℝ), Convex ℝ S'' →
          ‖∑ v ∈ (latticeIn S'' N').filter (fun v => pt β v ∈ 𝔣 * a), eK (ph θ v)‖ ≤ T 𝔣) →
      ∀ Ttot : ℝ,
        ∑ 𝔣 ∈ idealsNormLe K (Cs * (R : ℝ) ^ finrank ℚ K / D₁), T 𝔣 ≤ Ttot →
        ‖∑ 𝔪 ∈ M, ∑ 𝔢 ∈ E, A 𝔪 * B 𝔢 *
            ∑ v ∈ (latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢),
              eK (ph θ v)‖ ^ 2 ≤
          Cs * (1 + Real.log R) ^ (2 + 2 * NumberField.Units.rank K) * a₀ * b₀ *
            (R : ℝ) ^ finrank ℚ K * ((R : ℝ) ^ finrank ℚ K / V + Ttot)

lemma SideBound.mono {a : Ideal (𝓞 K)} {β : Basis ι ℤ a} {b : Ideal (𝓞 K)} {C₆ Cs Cs' : ℝ}
    (h1 : 1 ≤ Cs) (hle : Cs ≤ Cs') (H : SideBound β b C₆ Cs) : SideBound β b C₆ Cs' := by
  intro R hR D₁ hD₁ hD₁R V hV N' hN' M hM E hE A B a₀ b₀ ha₀ hb₀ hA hB S hS θ T hT0 hT Ttot hTtot
  have hRr : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hCs0 : 0 ≤ Cs := by linarith
  have hRn0 : (0 : ℝ) ≤ (R : ℝ) ^ finrank ℚ K := by positivity
  have hD0 : 0 < D₁ := by linarith
  have hV0 : 0 < V := by linarith
  have hsub : idealsNormLe K (Cs * (R : ℝ) ^ finrank ℚ K / D₁) ⊆
      idealsNormLe K (Cs' * (R : ℝ) ^ finrank ℚ K / D₁) :=
    idealsNormLe_mono (div_nonneg (mul_nonneg hCs0 hRn0) hD0.le)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle hRn0) hD0.le)
  have hT1 : ∑ 𝔣 ∈ idealsNormLe K (Cs * (R : ℝ) ^ finrank ℚ K / D₁), T 𝔣 ≤ Ttot :=
    le_trans (sum_le_sum_of_subset_of_nonneg hsub fun 𝔣 _ _ => hT0 𝔣) hTtot
  have hTtot0 : 0 ≤ Ttot := le_trans (sum_nonneg fun 𝔣 _ => hT0 𝔣) hT1
  have h2 := H R hR D₁ hD₁ hD₁R V hV N'
    (le_trans (mul_le_mul_of_nonneg_right hle (by linarith)) hN') M hM E hE A B a₀ b₀ ha₀ hb₀
    hA hB S hS θ T hT0 hT Ttot hT1
  refine h2.trans ?_
  have hl0 : 0 ≤ Real.log R := Real.log_nonneg hRr
  have hW : 0 ≤ (1 + Real.log R) ^ (2 + 2 * NumberField.Units.rank K) * a₀ * b₀ *
      (R : ℝ) ^ finrank ℚ K * ((R : ℝ) ^ finrank ℚ K / V + Ttot) := by positivity
  calc Cs * (1 + Real.log R) ^ (2 + 2 * NumberField.Units.rank K) * a₀ * b₀ *
        (R : ℝ) ^ finrank ℚ K * ((R : ℝ) ^ finrank ℚ K / V + Ttot)
      = Cs * ((1 + Real.log R) ^ (2 + 2 * NumberField.Units.rank K) * a₀ * b₀ *
        (R : ℝ) ^ finrank ℚ K * ((R : ℝ) ^ finrank ℚ K / V + Ttot)) := by ring
    _ ≤ Cs' * ((1 + Real.log R) ^ (2 + 2 * NumberField.Units.rank K) * a₀ * b₀ *
        (R : ℝ) ^ finrank ℚ K * ((R : ℝ) ^ finrank ℚ K / V + Ttot)) :=
        mul_le_mul_of_nonneg_right hle hW
    _ = _ := by ring

theorem exists_sideBound {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) {C₆ : ℝ}
    (hC₆ : 1 ≤ C₆)
    (hnormβ : ∀ R : ℤ, 0 ≤ R → ∀ v ∈ (boxZ R : Finset (ι → ℤ)),
      (Ideal.absNorm (Ideal.span {pt β v}) : ℝ) ≤ C₆ * (R : ℝ) ^ finrank ℚ K)
    {b : Ideal (𝓞 K)} (hb : b ≠ ⊥)
    (hcg : ∃ (c : Ideal (𝓞 K)) (g : 𝓞 K), c ≠ ⊥ ∧ g ≠ 0 ∧ b * c = Ideal.span {g} * a) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ SideBound β b C₆ Cs := by
  obtain ⟨c, g, hc, hg0, hbc⟩ := hcg
  let γ := Ideal.selfBasis (RingOfIntegers.basis K) b hb
  let δ := Ideal.selfBasis (RingOfIntegers.basis K) c hc
  obtain ⟨m, hm⟩ := exists_mulDivCoord hg0 hbc.le γ δ β
  have hκ : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) = finrank ℚ K := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank]
  exact typeII_side_sq_le hg0 ha hbc hb hc γ δ β m hm hκ hC₆ hnormβ

lemma exists_uniform_const {α : Type*} (s : Finset α) (Pr : α → ℝ → Prop)
    (hmono : ∀ b C C', 1 ≤ C → C ≤ C' → Pr b C → Pr b C')
    (h : ∀ b ∈ s, ∃ C, 1 ≤ C ∧ Pr b C) : ∃ C, 1 ≤ C ∧ ∀ b ∈ s, Pr b C := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, le_rfl, fun b hb => by simp at hb⟩
  | insert x s hx ih =>
    obtain ⟨C₁, h1, hC₁⟩ := ih (fun b hb => h b (mem_insert_of_mem hb))
    obtain ⟨C₂, h2, hC₂⟩ := h x (mem_insert_self x s)
    refine ⟨max C₁ C₂, le_max_of_le_left h1, fun b hb => ?_⟩
    rcases mem_insert.mp hb with rfl | hb'
    · exact hmono _ _ _ h2 (le_max_right _ _) hC₂
    · exact hmono _ _ _ h1 (le_max_left _ _) (hC₁ b hb')

/-! ## Second moments -/

lemma moment_le {f : Ideal (𝓞 K) → ℝ} {C : ℝ}
    (hf : ∀ X : ℝ, 1 ≤ X → ∑ 𝔪 ∈ idealsNormLe K X, f 𝔪 ^ 2 ≤ C * X * (1 + Real.log X) ^ 3)
    {Z : ℝ} (hZ : 1 ≤ Z) (M : Finset (Ideal (𝓞 K)))
    (hM : ∀ 𝔪 ∈ M, 𝔪 ≠ ⊥ ∧ (Ideal.absNorm 𝔪 : ℝ) ≤ Z)
    (A : Ideal (𝓞 K) → ℂ) (hA : ∀ 𝔪 ∈ M, ‖A 𝔪‖ ≤ f 𝔪) :
    ∑ 𝔪 ∈ M, ‖A 𝔪‖ ^ 2 ≤ C * Z * (1 + Real.log Z) ^ 3 := by
  calc ∑ 𝔪 ∈ M, ‖A 𝔪‖ ^ 2 ≤ ∑ 𝔪 ∈ M, f 𝔪 ^ 2 :=
        sum_le_sum fun 𝔪 h𝔪 => pow_le_pow_left₀ (norm_nonneg _) (hA 𝔪 h𝔪) 2
    _ ≤ ∑ 𝔪 ∈ idealsNormLe K Z, f 𝔪 ^ 2 :=
        sum_le_sum_of_subset_of_nonneg
          (fun 𝔪 h𝔪 => (mem_idealsNormLe (by linarith)).mpr (hM 𝔪 h𝔪))
          fun _ _ _ => sq_nonneg _
    _ ≤ _ := hf Z hZ

lemma moment_filter {f : Ideal (𝓞 K) → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ X : ℝ, 1 ≤ X → ∑ 𝔪 ∈ idealsNormLe K X, f 𝔪 ^ 2 ≤ C * X * (1 + Real.log X) ^ 3)
    {Z : ℝ} (hZ : 1 ≤ Z) (M : Finset (Ideal (𝓞 K)))
    (hM : ∀ 𝔪 ∈ M, 𝔪 ≠ ⊥ ∧ (Ideal.absNorm 𝔪 : ℝ) ≤ Z)
    (A : Ideal (𝓞 K) → ℂ) (hA : ∀ 𝔪 ∈ M, ‖A 𝔪‖ ≤ f 𝔪) {Y : ℝ} (hY : 1 ≤ Y) :
    ∑ 𝔪 ∈ M.filter (fun 𝔪 => (Ideal.absNorm 𝔪 : ℝ) ≤ Y), ‖A 𝔪‖ ^ 2 ≤
      C * (1 + Real.log Z) ^ 3 * Y := by
  have hX : 1 ≤ min Y Z := le_min hY hZ
  have h1 := moment_le hf hX (M.filter (fun 𝔪 => (Ideal.absNorm 𝔪 : ℝ) ≤ Y))
    (fun 𝔪 h𝔪 => ⟨(hM 𝔪 (mem_filter.mp h𝔪).1).1,
      le_min (mem_filter.mp h𝔪).2 (hM 𝔪 (mem_filter.mp h𝔪).1).2⟩) A
    (fun 𝔪 h𝔪 => hA 𝔪 (mem_filter.mp h𝔪).1)
  refine h1.trans ?_
  have hl0 : 0 ≤ Real.log (min Y Z) := Real.log_nonneg hX
  have hl1 : Real.log (min Y Z) ≤ Real.log Z :=
    Real.log_le_log (by linarith) (min_le_right _ _)
  have h2 : (1 + Real.log (min Y Z)) ^ 3 ≤ (1 + Real.log Z) ^ 3 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 3
  have h3 : C * min Y Z ≤ C * Y := mul_le_mul_of_nonneg_left (min_le_left _ _) hC
  calc C * min Y Z * (1 + Real.log (min Y Z)) ^ 3 ≤ C * Y * (1 + Real.log Z) ^ 3 :=
        mul_le_mul h3 h2 (by positivity) (by nlinarith)
    _ = _ := by ring

lemma log_sq_le_cube {l : ℝ} (hl : 0 ≤ l) : l ^ 2 ≤ (1 + l) ^ 3 := by
  nlinarith [pow_nonneg hl 3, pow_nonneg hl 2]

/-! ## The inner sum -/

lemma absNorm_mul_le_of_inner {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) {C : ℝ}
    (hnorm : ∀ R : ℤ, 0 ≤ R → ∀ v ∈ (boxZ R : Finset (ι → ℤ)),
      (Ideal.absNorm (Ideal.span {pt β v}) : ℝ) ≤ C * (R : ℝ) ^ finrank ℚ K)
    (S : Set (ι → ℝ)) {R : ℤ} (hR : 0 ≤ R) {𝔪 𝔢 : Ideal (𝓞 K)} {v : ι → ℤ}
    (hv : v ∈ (latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢)) :
    (Ideal.absNorm 𝔪 : ℝ) * (Ideal.absNorm 𝔢 : ℝ) ≤ C * (R : ℝ) ^ finrank ℚ K := by
  obtain ⟨hvl, hvs⟩ := mem_filter.mp hv
  calc (Ideal.absNorm 𝔪 : ℝ) * (Ideal.absNorm 𝔢 : ℝ)
      ≤ (Ideal.absNorm a : ℝ) * ((Ideal.absNorm 𝔪 : ℝ) * (Ideal.absNorm 𝔢 : ℝ)) :=
        le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (one_le_absNorm ha)
    _ = (Ideal.absNorm (a * 𝔪 * 𝔢) : ℝ) := by
        rw [map_mul, map_mul]; push_cast; ring
    _ = (Ideal.absNorm (Ideal.span {pt β v}) : ℝ) := by rw [hvs]
    _ ≤ C * (R : ℝ) ^ finrank ℚ K := hnorm R hR v (mem_boxZ.mpr (mem_latticeIn.mp hvl).1)

lemma inner_eq_zero_of_big {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) {C : ℝ}
    (hnorm : ∀ R : ℤ, 0 ≤ R → ∀ v ∈ (boxZ R : Finset (ι → ℤ)),
      (Ideal.absNorm (Ideal.span {pt β v}) : ℝ) ≤ C * (R : ℝ) ^ finrank ℚ K)
    (S : Set (ι → ℝ)) {R : ℤ} (hR : 0 ≤ R) (θ : ι → ℝ) {𝔪 𝔢 : Ideal (𝓞 K)}
    (h : C * (R : ℝ) ^ finrank ℚ K < (Ideal.absNorm 𝔪 : ℝ) * (Ideal.absNorm 𝔢 : ℝ)) :
    ∑ v ∈ (latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢), eK (ph θ v) = 0 :=
  sum_eq_zero fun v hv => absurd (absNorm_mul_le_of_inner ha β hnorm S hR hv) (not_le.mpr h)

lemma sum_sum_add {α γ : Type*} (s : Finset α) (t : Finset γ) (x : α → ℝ) (y : γ → ℝ) :
    ∑ i ∈ s, ∑ j ∈ t, (x i + y j) = t.card * ∑ i ∈ s, x i + s.card * ∑ j ∈ t, y j := by
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, mul_sum]

/-! ## All classes, one orientation -/

theorem typeII_classes_le {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) {C₆ Cs : ℝ}
    (s : Finset (Ideal (𝓞 K)))
    (hcover : ∀ 𝔪 : Ideal (𝓞 K), 𝔪 ≠ ⊥ → ∃ b ∈ s, Submodule.IsPrincipal (𝔪 * b))
    (hSide : ∀ b ∈ s, SideBound β b C₆ Cs)
    {R : ℤ} (hR : 1 ≤ R) {D₁ : ℝ} (hD₁ : 1 ≤ D₁) (hD₁R : D₁ ≤ (R : ℝ) ^ finrank ℚ K)
    {V : ℝ} (hV : 1 ≤ V) {N' : ℤ} (hN' : Cs * R ≤ (N' : ℝ))
    (M : Finset (Ideal (𝓞 K)))
    (hM : ∀ 𝔪 ∈ M, 𝔪 ≠ ⊥ ∧ D₁ ≤ (Ideal.absNorm 𝔪 : ℝ) ∧
      (Ideal.absNorm 𝔪 : ℝ) ≤ C₆ * (R : ℝ) ^ finrank ℚ K)
    (E : Finset (Ideal (𝓞 K))) (hE : ∀ 𝔢 ∈ E, 𝔢 ≠ ⊥ ∧ V ≤ (Ideal.absNorm 𝔢 : ℝ))
    (A B : Ideal (𝓞 K) → ℂ) {a₀ b₀ : ℝ} (ha₀ : 0 ≤ a₀) (hb₀ : 0 ≤ b₀)
    (hA : ∀ P : ℝ, 1 ≤ P →
      ∑ 𝔪 ∈ M.filter (fun 𝔪 => (Ideal.absNorm 𝔪 : ℝ) ≤ 2 * P), ‖A 𝔪‖ ^ 2 ≤ a₀ * P)
    (hB : ∀ Y : ℝ, 1 ≤ Y →
      ∑ 𝔢 ∈ E.filter (fun 𝔢 => (Ideal.absNorm 𝔢 : ℝ) ≤ Y), ‖B 𝔢‖ ^ 2 ≤ b₀ * Y)
    {S : Set (ι → ℝ)} (hS : Convex ℝ S) (θ : ι → ℝ) (T : Ideal (𝓞 K) → ℝ)
    (hT0 : ∀ 𝔣, 0 ≤ T 𝔣)
    (hT : ∀ 𝔣 : Ideal (𝓞 K), 𝔣 ≠ ⊥ → ∀ S'' : Set (ι → ℝ), Convex ℝ S'' →
      ‖∑ v ∈ (latticeIn S'' N').filter (fun v => pt β v ∈ 𝔣 * a), eK (ph θ v)‖ ≤ T 𝔣)
    {Ttot : ℝ} (hTtot : ∑ 𝔣 ∈ idealsNormLe K (Cs * (R : ℝ) ^ finrank ℚ K / D₁), T 𝔣 ≤ Ttot)
    {Bd : ℝ} (hBd : 0 ≤ Bd)
    (hBd2 : Cs * (1 + Real.log R) ^ (2 + 2 * NumberField.Units.rank K) * a₀ * b₀ *
      (R : ℝ) ^ finrank ℚ K * ((R : ℝ) ^ finrank ℚ K / V + Ttot) ≤ Bd ^ 2) :
    ‖∑ 𝔪 ∈ M, ∑ 𝔢 ∈ E, A 𝔪 * B 𝔢 *
        ∑ v ∈ (latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢),
          eK (ph θ v)‖ ≤ s.card * Bd := by
  have hex : ∀ 𝔪 : Ideal (𝓞 K), ∃ b, 𝔪 ∈ M → (b ∈ s ∧ Submodule.IsPrincipal (𝔪 * b)) := by
    intro 𝔪
    by_cases h𝔪 : 𝔪 ∈ M
    · obtain ⟨b, hb, hp⟩ := hcover 𝔪 (hM 𝔪 h𝔪).1
      exact ⟨b, fun _ => ⟨hb, hp⟩⟩
    · exact ⟨⊥, fun h' => absurd h' h𝔪⟩
  choose cls hcls using hex
  rw [← sum_fiberwise_of_maps_to (g := cls) (t := s) (fun 𝔪 h => (hcls 𝔪 h).1)]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ b ∈ s, ‖∑ 𝔪 ∈ M.filter (fun 𝔪 => cls 𝔪 = b), ∑ 𝔢 ∈ E, A 𝔪 * B 𝔢 *
          ∑ v ∈ (latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢),
            eK (ph θ v)‖ ≤ ∑ b ∈ s, Bd := by
        refine sum_le_sum fun b hb => ?_
        have h2 := hSide b hb R hR D₁ hD₁ hD₁R V hV N' hN' (M.filter (fun 𝔪 => cls 𝔪 = b))
          (fun 𝔪 h𝔪 => by
            obtain ⟨h1, h2⟩ := mem_filter.mp h𝔪
            refine ⟨(hM 𝔪 h1).1, (hM 𝔪 h1).2.1, (hM 𝔪 h1).2.2, ?_⟩
            rw [← h2]; exact (hcls 𝔪 h1).2)
          E hE A B a₀ b₀ ha₀ hb₀
          (fun P hP => le_trans (sum_le_sum_of_subset_of_nonneg
            (filter_subset_filter _ (filter_subset _ _)) fun _ _ _ => by positivity) (hA P hP))
          hB S hS θ T hT0 hT Ttot hTtot
        exact (pow_le_pow_iff_left₀ (norm_nonneg _) hBd two_ne_zero).mp (h2.trans hBd2)
    _ = s.card * Bd := by rw [sum_const, nsmul_eq_mul]

lemma bd_bridge {Cs Ct c Lr mm W1 W2 Bd2 : ℝ} {k : ℕ} (hCs : 0 ≤ Cs) (hLr : 0 ≤ Lr)
    (hmm0 : 0 ≤ mm) (hmm : mm ≤ c * Lr ^ 6) (hW1 : 0 ≤ W1) (hW : W1 ≤ W2)
    (hCt : Cs * (2 * c) ≤ Ct) (h : Ct * Lr ^ (8 + k) * W2 ≤ Bd2) :
    Cs * Lr ^ (2 + k) * 2 * mm * W1 ≤ Bd2 := by
  have h0 : 0 ≤ Cs * Lr ^ (2 + k) * 2 := by positivity
  have h1 : Cs * Lr ^ (2 + k) * 2 * mm * W1 ≤ Cs * Lr ^ (2 + k) * 2 * (c * Lr ^ 6) * W2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hmm h0) hW hW1
      (mul_nonneg h0 (hmm0.trans hmm))
  have h2 : Cs * Lr ^ (2 + k) * 2 * (c * Lr ^ 6) * W2 = Cs * (2 * c) * (Lr ^ (8 + k) * W2) := by
    ring
  have h3 : Cs * (2 * c) * (Lr ^ (8 + k) * W2) ≤ Ct * (Lr ^ (8 + k) * W2) :=
    mul_le_mul_of_nonneg_right hCt (mul_nonneg (pow_nonneg hLr _) (hW1.trans hW))
  calc _ ≤ _ := h1
    _ = _ := h2
    _ ≤ _ := h3
    _ = Ct * Lr ^ (8 + k) * W2 := by ring
    _ ≤ _ := h

lemma lin_aux {x c n l : ℝ} (hc : 0 ≤ c) (hn : 0 ≤ n) (hl : 0 ≤ l) (hx : x ≤ c + n * l) :
    1 + x ≤ (1 + c + n) * (1 + l) := by
  nlinarith [mul_nonneg hc hl]

lemma ab_le (x y : ℝ) : x * y ≤ (x ^ 2 + y ^ 2) / 2 := by nlinarith [sq_nonneg (x - y)]

/-! ## The total -/

set_option maxHeartbeats 1600000 in
/-- **The Type II bilinear sum, non-asymptotic form.** -/
theorem typeII_total_le {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) :
    ∃ Ct : ℝ, 1 ≤ Ct ∧ ∀ R : ℤ, 1 ≤ R → ∀ D₁ : ℝ, 1 ≤ D₁ → D₁ ≤ (R : ℝ) ^ finrank ℚ K →
      ∀ U V : ℝ, 1 ≤ U → 1 ≤ V → ∀ N' : ℤ, Ct * R ≤ (N' : ℝ) →
      ∀ M : Finset (Ideal (𝓞 K)), (∀ 𝔪 ∈ M, 𝔪 ≠ ⊥ ∧ U ≤ (Ideal.absNorm 𝔪 : ℝ)) →
      ∀ E : Finset (Ideal (𝓞 K)), (∀ 𝔢 ∈ E, 𝔢 ≠ ⊥ ∧ V ≤ (Ideal.absNorm 𝔢 : ℝ)) →
      ∀ A B : Ideal (𝓞 K) → ℂ, (∀ 𝔪 ∈ M, ‖A 𝔪‖ ≤ tauK 𝔪) →
        (∀ 𝔢 ∈ E, ‖B 𝔢‖ ≤ vonMangoldtK 𝔢) →
      ∀ S : Set (ι → ℝ), Convex ℝ S → ∀ (θ : ι → ℝ) (T : Ideal (𝓞 K) → ℝ), (∀ 𝔣, 0 ≤ T 𝔣) →
        (∀ 𝔣 : Ideal (𝓞 K), 𝔣 ≠ ⊥ → ∀ S'' : Set (ι → ℝ), Convex ℝ S'' →
          ‖∑ v ∈ (latticeIn S'' N').filter (fun v => pt β v ∈ 𝔣 * a), eK (ph θ v)‖ ≤ T 𝔣) →
      ∀ Ttot : ℝ,
        ∑ 𝔣 ∈ idealsNormLe K (Ct * (R : ℝ) ^ finrank ℚ K / D₁), T 𝔣 ≤ Ttot →
      ∀ Bd : ℝ, 0 ≤ Bd →
        Ct * (1 + Real.log R) ^ (8 + 2 * NumberField.Units.rank K) * (R : ℝ) ^ finrank ℚ K *
          ((R : ℝ) ^ finrank ℚ K / V + (R : ℝ) ^ finrank ℚ K / U + Ttot) ≤ Bd ^ 2 →
        ‖∑ 𝔪 ∈ M, ∑ 𝔢 ∈ E, A 𝔪 * B 𝔢 *
            ∑ v ∈ (latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢),
              eK (ph θ v)‖ ≤
          Ct * Bd + Ct * (1 + Real.log R) ^ (NumberField.Units.rank K + 4) * D₁ ^ 2 := by
  obtain ⟨C₆, hC₆, hnormβ⟩ := exists_absNorm_pt_le β
  obtain ⟨s, hs, hcover⟩ := exists_class_data ha
  obtain ⟨Cs, hCs1, hSide⟩ := exists_uniform_const s (fun b C => SideBound β b C₆ C)
    (fun b C C' h1 hle H => SideBound.mono h1 hle H)
    (fun b hb => exists_sideBound ha β hC₆ hnormβ (hs b hb).1 (hs b hb).2)
  obtain ⟨Cτ, hCτ, hτ⟩ := exists_sum_tauK_sq_le K
  obtain ⟨CΛ, hCΛ, hΛ0⟩ := exists_sum_vonMangoldtK_sq_le K
  have hΛ : ∀ X : ℝ, 1 ≤ X →
      ∑ 𝔢 ∈ idealsNormLe K X, vonMangoldtK 𝔢 ^ 2 ≤ CΛ * X * (1 + Real.log X) ^ 3 := by
    intro X hX
    refine (hΛ0 X hX).trans ?_
    exact mul_le_mul_of_nonneg_left (log_sq_le_cube (Real.log_nonneg hX)) (by positivity)
  obtain ⟨Cc, hCc, hcard⟩ := exists_card_idealsNormLe_le K
  obtain ⟨Cf, Cf', hCf, hCf', hfib⟩ := exists_typeII_fibre β
  have hlC₆ : 0 ≤ Real.log C₆ := Real.log_nonneg hC₆
  set w : ℝ := (Nat.card (NumberField.Units.torsion K) : ℝ) with hw
  have hw0 : 0 ≤ w := by rw [hw]; positivity
  set cZ : ℝ := 1 + Real.log C₆ + (finrank ℚ K : ℝ) with hcZ
  have hnn : (0 : ℝ) ≤ (finrank ℚ K : ℝ) := Nat.cast_nonneg _
  have hcZ1 : 1 ≤ cZ := by rw [hcZ]; linarith
  have hlf : 0 ≤ Real.log (2 * Cf') := Real.log_nonneg (by linarith)
  set cW : ℝ := w * (2 * Cf * Real.log (2 * Cf') + 2 * Cf + 1) ^ NumberField.Units.rank K
    with hcW
  have hcW0 : 0 ≤ cW := by rw [hcW]; positivity
  set c₁ : ℝ := Cs * (2 * (Cτ * CΛ * cZ ^ 6)) with hc₁
  have hc₁0 : 0 ≤ c₁ := by rw [hc₁]; positivity
  set c₃ : ℝ := cW * Cc * (Cτ + CΛ) * cZ ^ 3 with hc₃
  have hc₃0 : 0 ≤ c₃ := by rw [hc₃]; positivity
  set Ct : ℝ := 1 + Cs + c₁ + c₃ + 2 * (s.card : ℝ) with hCt
  have hsc : (0 : ℝ) ≤ (s.card : ℝ) := Nat.cast_nonneg _
  have hCt1 : 1 ≤ Ct := by rw [hCt]; linarith
  have hCtCs : Cs ≤ Ct := by rw [hCt]; linarith
  have hCtc₁ : c₁ ≤ Ct := by rw [hCt]; linarith
  have hCtc₃ : c₃ ≤ Ct := by rw [hCt]; linarith
  have hCts : 2 * (s.card : ℝ) ≤ Ct := by rw [hCt]; linarith
  refine ⟨Ct, hCt1, ?_⟩
  intro R hR D₁ hD₁ hD₁R U V hU hV N' hN' M hM E hE A B hA hB S hS θ T hT0 hT Ttot hTtot Bd hBd
    hBd2
  have hR0 : 0 ≤ R := by omega
  have hRr : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hl0 : 0 ≤ Real.log R := Real.log_nonneg hRr
  set Rn : ℝ := (R : ℝ) ^ finrank ℚ K with hRn
  have hRn1 : 1 ≤ Rn := one_le_pow₀ hRr
  set Lr : ℝ := 1 + Real.log R with hLr
  have hLr1 : 1 ≤ Lr := by rw [hLr]; linarith
  set Z : ℝ := C₆ * Rn with hZ
  have hZ1 : 1 ≤ Z := one_le_mul_of_one_le_of_one_le hC₆ hRn1
  have hD0 : 0 < D₁ := by linarith
  have hU0 : 0 < U := by linarith
  have hV0 : 0 < V := by linarith
  have hlogZ : 1 + Real.log Z ≤ cZ * Lr := by
    rw [hZ, Real.log_mul (by linarith) (by linarith), hRn, Real.log_pow, hcZ, hLr]
    exact lin_aux hlC₆ hnn hl0 le_rfl
  have hlogZ0 : 0 ≤ 1 + Real.log Z := by have := Real.log_nonneg hZ1; linarith
  set mτ : ℝ := Cτ * (1 + Real.log Z) ^ 3 with hmτ
  set mΛ : ℝ := CΛ * (1 + Real.log Z) ^ 3 with hmΛ
  have hmτ0 : 0 ≤ mτ := by rw [hmτ]; positivity
  have hmΛ0 : 0 ≤ mΛ := by rw [hmΛ]; positivity
  have hmm : mτ * mΛ ≤ Cτ * CΛ * cZ ^ 6 * Lr ^ 6 := by
    have h1 : (1 + Real.log Z) ^ 6 ≤ (cZ * Lr) ^ 6 := pow_le_pow_left₀ hlogZ0 hlogZ 6
    have h2 : mτ * mΛ = Cτ * CΛ * (1 + Real.log Z) ^ 6 := by rw [hmτ, hmΛ]; ring
    rw [h2]
    calc Cτ * CΛ * (1 + Real.log Z) ^ 6 ≤ Cτ * CΛ * (cZ * Lr) ^ 6 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  have hTsub : ∑ 𝔣 ∈ idealsNormLe K (Cs * Rn / D₁), T 𝔣 ≤ Ttot := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (idealsNormLe_mono (by positivity) ?_)
      fun 𝔣 _ _ => hT0 𝔣) hTtot
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCtCs (by positivity)) hD0.le
  have hTtot0 : 0 ≤ Ttot := le_trans (sum_nonneg fun 𝔣 _ => hT0 𝔣) hTtot
  have hN's : Cs * R ≤ (N' : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right hCtCs (by linarith)) hN'
  have hBd2' : Ct * Lr ^ (8 + 2 * NumberField.Units.rank K) * (Rn * (Rn / V + Rn / U + Ttot)) ≤
      Bd ^ 2 := by
    calc _ = Ct * Lr ^ (8 + 2 * NumberField.Units.rank K) * Rn * (Rn / V + Rn / U + Ttot) := by
          ring
      _ ≤ _ := hBd2
  set I : Ideal (𝓞 K) → Ideal (𝓞 K) → ℂ := fun 𝔪 𝔢 =>
    ∑ v ∈ (latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢), eK (ph θ v) with hI
  set term : Ideal (𝓞 K) → Ideal (𝓞 K) → ℂ := fun 𝔪 𝔢 => A 𝔪 * B 𝔢 * I 𝔪 𝔢 with hterm
  show ‖∑ 𝔪 ∈ M, ∑ 𝔢 ∈ E, term 𝔪 𝔢‖ ≤ _
  -- cut both variables to norm ≤ Z
  have hzero : ∀ 𝔪 𝔢 : Ideal (𝓞 K), 𝔪 ≠ ⊥ → 𝔢 ≠ ⊥ →
      ¬ ((Ideal.absNorm 𝔪 : ℝ) ≤ Z ∧ (Ideal.absNorm 𝔢 : ℝ) ≤ Z) → term 𝔪 𝔢 = 0 := by
    intro 𝔪 𝔢 h𝔪 h𝔢 hnot
    have h1 := one_le_absNorm h𝔪
    have h2 := one_le_absNorm h𝔢
    have hbig : C₆ * (R : ℝ) ^ finrank ℚ K <
        (Ideal.absNorm 𝔪 : ℝ) * (Ideal.absNorm 𝔢 : ℝ) := by
      by_contra hcon
      replace hcon := not_lt.mp hcon
      apply hnot
      constructor
      · calc (Ideal.absNorm 𝔪 : ℝ) ≤ (Ideal.absNorm 𝔪 : ℝ) * (Ideal.absNorm 𝔢 : ℝ) :=
              le_mul_of_one_le_right (by linarith) h2
          _ ≤ Z := hcon
      · calc (Ideal.absNorm 𝔢 : ℝ) ≤ (Ideal.absNorm 𝔪 : ℝ) * (Ideal.absNorm 𝔢 : ℝ) :=
              le_mul_of_one_le_left (by linarith) h1
          _ ≤ Z := hcon
    show A 𝔪 * B 𝔢 * I 𝔪 𝔢 = 0
    have : I 𝔪 𝔢 = 0 := inner_eq_zero_of_big ha β hnormβ S hR0 θ hbig
    rw [this, mul_zero]
  set M0 : Finset (Ideal (𝓞 K)) := M.filter (fun 𝔪 => (Ideal.absNorm 𝔪 : ℝ) ≤ Z) with hM0
  set E0 : Finset (Ideal (𝓞 K)) := E.filter (fun 𝔢 => (Ideal.absNorm 𝔢 : ℝ) ≤ Z) with hE0
  have hcut : ∑ 𝔪 ∈ M, ∑ 𝔢 ∈ E, term 𝔪 𝔢 = ∑ 𝔪 ∈ M0, ∑ 𝔢 ∈ E0, term 𝔪 𝔢 := by
    have h1 : ∀ 𝔪 ∈ M, ∑ 𝔢 ∈ E, term 𝔪 𝔢 = ∑ 𝔢 ∈ E0, term 𝔪 𝔢 := by
      intro 𝔪 h𝔪
      symm
      refine sum_subset (filter_subset _ _) fun 𝔢 h𝔢 hnot => ?_
      exact hzero 𝔪 𝔢 (hM 𝔪 h𝔪).1 (hE 𝔢 h𝔢).1 fun hh => hnot (mem_filter.mpr ⟨h𝔢, hh.2⟩)
    rw [sum_congr rfl h1]
    symm
    refine sum_subset (filter_subset _ _) fun 𝔪 h𝔪 hnot => ?_
    refine sum_eq_zero fun 𝔢 h𝔢 => ?_
    exact hzero 𝔪 𝔢 (hM 𝔪 h𝔪).1 (hE 𝔢 (mem_filter.mp h𝔢).1).1
      fun hh => hnot (mem_filter.mpr ⟨h𝔪, hh.1⟩)
  set Mb : Finset (Ideal (𝓞 K)) := M0.filter (fun 𝔪 => D₁ ≤ (Ideal.absNorm 𝔪 : ℝ)) with hMb
  set Ms : Finset (Ideal (𝓞 K)) := M0.filter (fun 𝔪 => ¬ D₁ ≤ (Ideal.absNorm 𝔪 : ℝ)) with hMs
  set Eb : Finset (Ideal (𝓞 K)) := E0.filter (fun 𝔢 => D₁ ≤ (Ideal.absNorm 𝔢 : ℝ)) with hEb
  set Es : Finset (Ideal (𝓞 K)) := E0.filter (fun 𝔢 => ¬ D₁ ≤ (Ideal.absNorm 𝔢 : ℝ)) with hEs
  have hsplit : ∑ 𝔪 ∈ M0, ∑ 𝔢 ∈ E0, term 𝔪 𝔢 =
      ∑ 𝔪 ∈ Mb, ∑ 𝔢 ∈ E0, term 𝔪 𝔢 + (∑ 𝔪 ∈ Ms, ∑ 𝔢 ∈ Eb, term 𝔪 𝔢 +
        ∑ 𝔪 ∈ Ms, ∑ 𝔢 ∈ Es, term 𝔪 𝔢) := by
    rw [← sum_add_distrib,
      ← sum_filter_add_sum_filter_not M0 (fun 𝔪 => D₁ ≤ (Ideal.absNorm 𝔪 : ℝ))]
    congr 1
    refine sum_congr rfl fun 𝔪 _ => ?_
    exact (sum_filter_add_sum_filter_not E0 (fun 𝔢 => D₁ ≤ (Ideal.absNorm 𝔢 : ℝ)) _).symm
  -- membership facts
  have hM0mem : ∀ 𝔪 ∈ M0, 𝔪 ≠ ⊥ ∧ U ≤ (Ideal.absNorm 𝔪 : ℝ) ∧ (Ideal.absNorm 𝔪 : ℝ) ≤ Z ∧
      ‖A 𝔪‖ ≤ tauK 𝔪 := fun 𝔪 h =>
    ⟨(hM 𝔪 (mem_filter.mp h).1).1, (hM 𝔪 (mem_filter.mp h).1).2, (mem_filter.mp h).2,
      hA 𝔪 (mem_filter.mp h).1⟩
  have hE0mem : ∀ 𝔢 ∈ E0, 𝔢 ≠ ⊥ ∧ V ≤ (Ideal.absNorm 𝔢 : ℝ) ∧ (Ideal.absNorm 𝔢 : ℝ) ≤ Z ∧
      ‖B 𝔢‖ ≤ vonMangoldtK 𝔢 := fun 𝔢 h =>
    ⟨(hE 𝔢 (mem_filter.mp h).1).1, (hE 𝔢 (mem_filter.mp h).1).2, (mem_filter.mp h).2,
      hB 𝔢 (mem_filter.mp h).1⟩
  have hW1 : 0 ≤ Rn * (Rn / V + Ttot) := by positivity
  have hW2 : 0 ≤ Rn * (Rn / U + Ttot) := by positivity
  have hRU : 0 ≤ Rn / U := by positivity
  have hRV : 0 ≤ Rn / V := by positivity
  -- part 1
  have hP1 : ‖∑ 𝔪 ∈ Mb, ∑ 𝔢 ∈ E0, term 𝔪 𝔢‖ ≤ s.card * Bd := by
    refine typeII_classes_le β s hcover hSide hR hD₁ hD₁R hV hN's Mb
      (fun 𝔪 h => ⟨(hM0mem 𝔪 (mem_filter.mp h).1).1, (mem_filter.mp h).2,
        (hM0mem 𝔪 (mem_filter.mp h).1).2.2.1⟩)
      E0 (fun 𝔢 h => ⟨(hE0mem 𝔢 h).1, (hE0mem 𝔢 h).2.1⟩) A B
      (a₀ := 2 * mτ) (b₀ := mΛ) (by positivity) hmΛ0 ?_ ?_ hS θ T hT0 hT hTsub hBd ?_
    · intro P hP
      have := moment_filter hCτ.le hτ hZ1 Mb
        (fun 𝔪 h => ⟨(hM0mem 𝔪 (mem_filter.mp h).1).1, (hM0mem 𝔪 (mem_filter.mp h).1).2.2.1⟩)
        A (fun 𝔪 h => (hM0mem 𝔪 (mem_filter.mp h).1).2.2.2) (Y := 2 * P) (by linarith)
      calc _ ≤ _ := this
        _ = 2 * mτ * P := by rw [hmτ]; ring
    · intro Y hY
      exact moment_filter hCΛ.le hΛ hZ1 E0
        (fun 𝔢 h => ⟨(hE0mem 𝔢 h).1, (hE0mem 𝔢 h).2.2.1⟩)
        B (fun 𝔢 h => (hE0mem 𝔢 h).2.2.2) hY
    · have := bd_bridge (k := 2 * NumberField.Units.rank K) (by linarith : (0 : ℝ) ≤ Cs)
        (by linarith : (0 : ℝ) ≤ Lr) (mul_nonneg hmτ0 hmΛ0) hmm hW1
        (mul_le_mul_of_nonneg_left (by linarith) (by linarith) :
          Rn * (Rn / V + Ttot) ≤ Rn * (Rn / V + Rn / U + Ttot))
        hCtc₁ hBd2'
      calc _ = Cs * Lr ^ (2 + 2 * NumberField.Units.rank K) * 2 * (mτ * mΛ) *
            (Rn * (Rn / V + Ttot)) := by ring
        _ ≤ _ := this
  -- part 2
  have hP2 : ‖∑ 𝔪 ∈ Ms, ∑ 𝔢 ∈ Eb, term 𝔪 𝔢‖ ≤ s.card * Bd := by
    have hswap : ∑ 𝔪 ∈ Ms, ∑ 𝔢 ∈ Eb, term 𝔪 𝔢 = ∑ 𝔢 ∈ Eb, ∑ 𝔪 ∈ Ms, B 𝔢 * A 𝔪 *
        ∑ v ∈ (latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * 𝔢 * 𝔪),
          eK (ph θ v) := by
      rw [sum_comm]
      refine sum_congr rfl fun 𝔢 _ => sum_congr rfl fun 𝔪 _ => ?_
      show A 𝔪 * B 𝔢 * ∑ v ∈ (latticeIn S R).filter
        (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢), eK (ph θ v) = _
      rw [mul_right_comm a 𝔪 𝔢, mul_comm (A 𝔪) (B 𝔢)]
    rw [hswap]
    refine typeII_classes_le β s hcover hSide hR hD₁ hD₁R hU hN's Eb
      (fun 𝔢 h => ⟨(hE0mem 𝔢 (mem_filter.mp h).1).1, (mem_filter.mp h).2,
        (hE0mem 𝔢 (mem_filter.mp h).1).2.2.1⟩)
      Ms (fun 𝔪 h => ⟨(hM0mem 𝔪 (mem_filter.mp h).1).1, (hM0mem 𝔪 (mem_filter.mp h).1).2.1⟩)
      B A (a₀ := 2 * mΛ) (b₀ := mτ) (by positivity) hmτ0 ?_ ?_ hS θ T hT0 hT hTsub hBd ?_
    · intro P hP
      have := moment_filter hCΛ.le hΛ hZ1 Eb
        (fun 𝔢 h => ⟨(hE0mem 𝔢 (mem_filter.mp h).1).1, (hE0mem 𝔢 (mem_filter.mp h).1).2.2.1⟩)
        B (fun 𝔢 h => (hE0mem 𝔢 (mem_filter.mp h).1).2.2.2) (Y := 2 * P) (by linarith)
      calc _ ≤ _ := this
        _ = 2 * mΛ * P := by rw [hmΛ]; ring
    · intro Y hY
      exact moment_filter hCτ.le hτ hZ1 Ms
        (fun 𝔪 h => ⟨(hM0mem 𝔪 (mem_filter.mp h).1).1, (hM0mem 𝔪 (mem_filter.mp h).1).2.2.1⟩)
        A (fun 𝔪 h => (hM0mem 𝔪 (mem_filter.mp h).1).2.2.2) hY
    · have := bd_bridge (k := 2 * NumberField.Units.rank K) (by linarith : (0 : ℝ) ≤ Cs)
        (by linarith : (0 : ℝ) ≤ Lr) (mul_nonneg hmτ0 hmΛ0) hmm hW2
        (mul_le_mul_of_nonneg_left (by linarith) (by linarith) :
          Rn * (Rn / U + Ttot) ≤ Rn * (Rn / V + Rn / U + Ttot))
        hCtc₁ hBd2'
      calc _ = Cs * Lr ^ (2 + 2 * NumberField.Units.rank K) * 2 * (mτ * mΛ) *
            (Rn * (Rn / U + Ttot)) := by ring
        _ ≤ _ := this
  -- part 3: the trivial bound
  set Wf : ℝ := w * (2 * Cf * Real.log (Cf' * (R : ℝ)) + 1) ^ NumberField.Units.rank K with hWf
  have hWf0 : 0 ≤ Wf := by
    have : 0 ≤ Real.log (Cf' * (R : ℝ)) :=
      Real.log_nonneg (one_le_mul_of_one_le_of_one_le hCf' hRr)
    rw [hWf]; positivity
  have hWfle : Wf ≤ cW * Lr ^ NumberField.Units.rank K := by
    have := fibre_factor_le hCf hCf' (le_refl (1 : ℝ)) (NumberField.Units.rank K) hRr hRr
      (by linarith : (R : ℝ) ≤ 2 * 1 * R)
    have h9 : (2 * Cf * Real.log (Cf' * (R : ℝ)) + 1) ^ NumberField.Units.rank K ≤
        (2 * Cf * Real.log (2 * Cf') + 2 * Cf + 1) ^ NumberField.Units.rank K *
          Lr ^ NumberField.Units.rank K := by simpa using this
    calc Wf ≤ w * ((2 * Cf * Real.log (2 * Cf') + 2 * Cf + 1) ^ NumberField.Units.rank K *
          Lr ^ NumberField.Units.rank K) := mul_le_mul_of_nonneg_left h9 hw0
      _ = _ := by rw [hcW]; ring
  have hIle : ∀ 𝔪 𝔢 : Ideal (𝓞 K), 𝔪 ≠ ⊥ → 𝔢 ≠ ⊥ → ‖I 𝔪 𝔢‖ ≤ Wf := by
    intro 𝔪 𝔢 h𝔪 h𝔢
    have h1 : ‖I 𝔪 𝔢‖ ≤ (((latticeIn S R).filter
        (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢)).card : ℝ) := by
      refine (norm_sum_le _ _).trans ?_
      simp [norm_eK]
    have h2 : (((latticeIn S R).filter
        (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢)).card : ℝ) ≤
        (((boxZ R : Finset (ι → ℤ)).filter
          (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢)).card : ℝ) := by
      exact_mod_cast card_le_card (filter_subset_filter _
        (fun v hv => mem_boxZ.mpr (mem_latticeIn.mp hv).1))
    exact h1.trans (h2.trans (hfib R hR (a * 𝔪 * 𝔢) (mul_ne_zero (mul_ne_zero ha h𝔪) h𝔢)))
  have hMsmem : ∀ 𝔪 ∈ Ms, 𝔪 ≠ ⊥ ∧ (Ideal.absNorm 𝔪 : ℝ) ≤ D₁ ∧ ‖A 𝔪‖ ≤ tauK 𝔪 := fun 𝔪 h =>
    ⟨(hM0mem 𝔪 (mem_filter.mp h).1).1, (not_le.mp (mem_filter.mp h).2).le,
      (hM0mem 𝔪 (mem_filter.mp h).1).2.2.2⟩
  have hEsmem : ∀ 𝔢 ∈ Es, 𝔢 ≠ ⊥ ∧ (Ideal.absNorm 𝔢 : ℝ) ≤ D₁ ∧ ‖B 𝔢‖ ≤ vonMangoldtK 𝔢 :=
    fun 𝔢 h => ⟨(hE0mem 𝔢 (mem_filter.mp h).1).1, (not_le.mp (mem_filter.mp h).2).le,
      (hE0mem 𝔢 (mem_filter.mp h).1).2.2.2⟩
  have hlD0 : 0 ≤ Real.log D₁ := Real.log_nonneg hD₁
  set L3 : ℝ := (1 + Real.log D₁) ^ 3 with hL3
  have hL3le : L3 ≤ cZ ^ 3 * Lr ^ 3 := by
    have h1 : Real.log D₁ ≤ (finrank ℚ K : ℝ) * Real.log R := by
      have := Real.log_le_log hD0 hD₁R
      rwa [Real.log_pow] at this
    have h2 : 1 + Real.log D₁ ≤ cZ * Lr := by
      rw [hcZ, hLr]; exact lin_aux hlC₆ hnn hl0 (by linarith)
    rw [hL3, ← mul_pow]
    exact pow_le_pow_left₀ (by linarith) h2 3
  have hL30 : 0 ≤ L3 := by rw [hL3]; positivity
  have hAs : ∑ 𝔪 ∈ Ms, ‖A 𝔪‖ ^ 2 ≤ Cτ * D₁ * L3 :=
    moment_le hτ hD₁ Ms (fun 𝔪 h => ⟨(hMsmem 𝔪 h).1, (hMsmem 𝔪 h).2.1⟩) A
      (fun 𝔪 h => (hMsmem 𝔪 h).2.2)
  have hBs : ∑ 𝔢 ∈ Es, ‖B 𝔢‖ ^ 2 ≤ CΛ * D₁ * L3 :=
    moment_le hΛ hD₁ Es (fun 𝔢 h => ⟨(hEsmem 𝔢 h).1, (hEsmem 𝔢 h).2.1⟩) B
      (fun 𝔢 h => (hEsmem 𝔢 h).2.2)
  have hcardM : (Ms.card : ℝ) ≤ Cc * D₁ := by
    refine le_trans ?_ (hcard D₁ hD0.le)
    exact_mod_cast card_le_card (fun 𝔪 h =>
      (mem_idealsNormLe hD0.le).mpr ⟨(hMsmem 𝔪 h).1, (hMsmem 𝔪 h).2.1⟩)
  have hcardE : (Es.card : ℝ) ≤ Cc * D₁ := by
    refine le_trans ?_ (hcard D₁ hD0.le)
    exact_mod_cast card_le_card (fun 𝔢 h =>
      (mem_idealsNormLe hD0.le).mpr ⟨(hEsmem 𝔢 h).1, (hEsmem 𝔢 h).2.1⟩)
  have hAs0 : 0 ≤ ∑ 𝔪 ∈ Ms, ‖A 𝔪‖ ^ 2 := sum_nonneg fun _ _ => by positivity
  have hBs0 : 0 ≤ ∑ 𝔢 ∈ Es, ‖B 𝔢‖ ^ 2 := sum_nonneg fun _ _ => by positivity
  have hP3 : ‖∑ 𝔪 ∈ Ms, ∑ 𝔢 ∈ Es, term 𝔪 𝔢‖ ≤
      c₃ * Lr ^ (NumberField.Units.rank K + 4) * D₁ ^ 2 := by
    have h1 : ‖∑ 𝔪 ∈ Ms, ∑ 𝔢 ∈ Es, term 𝔪 𝔢‖ ≤
        ∑ 𝔪 ∈ Ms, ∑ 𝔢 ∈ Es, Wf / 2 * (‖A 𝔪‖ ^ 2 + ‖B 𝔢‖ ^ 2) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun 𝔪 h𝔪 => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun 𝔢 h𝔢 => ?_)
      show ‖A 𝔪 * B 𝔢 * I 𝔪 𝔢‖ ≤ _
      rw [norm_mul, norm_mul]
      have hi := hIle 𝔪 𝔢 (hMsmem 𝔪 h𝔪).1 (hEsmem 𝔢 h𝔢).1
      have h3 : ‖A 𝔪‖ * ‖B 𝔢‖ ≤ (‖A 𝔪‖ ^ 2 + ‖B 𝔢‖ ^ 2) / 2 := by
        exact ab_le _ _
      calc ‖A 𝔪‖ * ‖B 𝔢‖ * ‖I 𝔪 𝔢‖ ≤ (‖A 𝔪‖ ^ 2 + ‖B 𝔢‖ ^ 2) / 2 * Wf :=
            mul_le_mul h3 hi (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have h2 : ∑ 𝔪 ∈ Ms, ∑ 𝔢 ∈ Es, Wf / 2 * (‖A 𝔪‖ ^ 2 + ‖B 𝔢‖ ^ 2) =
        Wf / 2 * ((Es.card : ℝ) * ∑ 𝔪 ∈ Ms, ‖A 𝔪‖ ^ 2 +
          (Ms.card : ℝ) * ∑ 𝔢 ∈ Es, ‖B 𝔢‖ ^ 2) := by
      rw [← sum_sum_add, mul_sum]
      refine sum_congr rfl fun 𝔪 _ => ?_
      rw [mul_sum]
    have h4 : (Es.card : ℝ) * ∑ 𝔪 ∈ Ms, ‖A 𝔪‖ ^ 2 + (Ms.card : ℝ) * ∑ 𝔢 ∈ Es, ‖B 𝔢‖ ^ 2 ≤
        Cc * D₁ * (Cτ * D₁ * L3) + Cc * D₁ * (CΛ * D₁ * L3) :=
      add_le_add (mul_le_mul hcardE hAs hAs0 (by positivity))
        (mul_le_mul hcardM hBs hBs0 (by positivity))
    have hr3 : Lr ^ NumberField.Units.rank K * Lr ^ 3 ≤ Lr ^ (NumberField.Units.rank K + 4) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ hLr1 (by omega)
    calc ‖∑ 𝔪 ∈ Ms, ∑ 𝔢 ∈ Es, term 𝔪 𝔢‖
        ≤ Wf / 2 * ((Es.card : ℝ) * ∑ 𝔪 ∈ Ms, ‖A 𝔪‖ ^ 2 +
          (Ms.card : ℝ) * ∑ 𝔢 ∈ Es, ‖B 𝔢‖ ^ 2) := h1.trans h2.le
      _ ≤ Wf / 2 * (Cc * D₁ * (Cτ * D₁ * L3) + Cc * D₁ * (CΛ * D₁ * L3)) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = Wf * (Cc * (Cτ + CΛ) / 2 * D₁ ^ 2 * L3) := by ring
      _ ≤ cW * Lr ^ NumberField.Units.rank K * (Cc * (Cτ + CΛ) / 2 * D₁ ^ 2 * L3) :=
          mul_le_mul_of_nonneg_right hWfle (by positivity)
      _ ≤ cW * Lr ^ NumberField.Units.rank K *
            (Cc * (Cτ + CΛ) * D₁ ^ 2 * (cZ ^ 3 * Lr ^ 3)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h5 : Cc * (Cτ + CΛ) / 2 * D₁ ^ 2 ≤ Cc * (Cτ + CΛ) * D₁ ^ 2 := by
            have : 0 ≤ Cc * (Cτ + CΛ) * D₁ ^ 2 := by positivity
            linarith
          exact mul_le_mul h5 hL3le hL30 (by positivity)
      _ = c₃ * (Lr ^ NumberField.Units.rank K * Lr ^ 3) * D₁ ^ 2 := by rw [hc₃]; ring
      _ ≤ c₃ * Lr ^ (NumberField.Units.rank K + 4) * D₁ ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr3 hc₃0) (by positivity)
  rw [hcut, hsplit]
  have hfin1 : (s.card : ℝ) * Bd + (s.card : ℝ) * Bd ≤ Ct * Bd := by
    have := mul_le_mul_of_nonneg_right hCts hBd
    linarith
  have hfin2 : c₃ * Lr ^ (NumberField.Units.rank K + 4) * D₁ ^ 2 ≤
      Ct * Lr ^ (NumberField.Units.rank K + 4) * D₁ ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCtc₃ (by positivity))
      (by positivity)
  calc _ ≤ ‖∑ 𝔪 ∈ Mb, ∑ 𝔢 ∈ E0, term 𝔪 𝔢‖ + (‖∑ 𝔪 ∈ Ms, ∑ 𝔢 ∈ Eb, term 𝔪 𝔢‖ +
        ‖∑ 𝔪 ∈ Ms, ∑ 𝔢 ∈ Es, term 𝔪 𝔢‖) :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ _ := by linarith

end ManinKP.Kai.TypeII
