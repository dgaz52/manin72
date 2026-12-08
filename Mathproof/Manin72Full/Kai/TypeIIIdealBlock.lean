module

public import Mathproof.Manin72Full.Kai.TypeIIIdealTypeI
public import Mathproof.Manin72Full.Kai.TypeIIIdealBox
public import Mathproof.Manin72Full.Kai.TypeIIIdealVaughan
public import Mathproof.Manin72Full.Kai.MinorSpacing

@[expose] public section

/-! # F2-2 (KaiCor92U2 campaign): Type II from Type I on one ideal class and one dyadic block

`typeII_block_sq_le` is `typeII_ideal_sq_le_typeI` with the generator, fibre and norm bounds
plugged in. Data: `b c = (g) a`, bases `γ, δ, β` of `b, c, a`, `m(y, z) = y z / g` in coordinates.
There are constants `C₁, C₂, C₃, C₅` and an integer `Cm` depending only on this data such that for
every `P ≥ 1`, `R ≥ 1`, radii `R₁ ≥ 2 C₁ P^{1/n}`, `R₂ ≥ C₁ R / P^{1/n}`, every set `M` of ideals
`𝔪` with `P ≤ N𝔪 ≤ 2P` and `𝔪 b` principal, every finite set `E` of nonzero ideals, arbitrary
`A, B`, convex `S`, `θ`, and every `T` with

`|Σ_{v ∈ ℤ^ι ∩ [−R', R']^ι ∩ S'', pt β v ∈ 𝔣 a} e(⟨θ, v⟩)| ≤ T(𝔣)` for all convex `S''`, `𝔣 ≠ 0`,
`R' = Cm R₁ (2R₂)`:

`|Σ_{𝔪∈M} Σ_{𝔢∈E} A(𝔪) B(𝔢) Σ_{x ∈ a ∩ S ∩ [−R,R]^ι, (x) = a𝔪𝔢} e(⟨θ, x⟩)|²
   ≤ (Σ_M |A|²) · |μ_K| (2 C₂ log(C₃ R₂) + 1)^r (Σ_E |B|²)
       · ((2R₁+1)^{#κ} + |μ_K| (2 C₂ log(C₃ 2R₂) + 1)^r Σ_{N𝔣 ≤ C₅ (2R₂)^n} T(𝔣))`.

`typeII_block_tau_sq_le` is the same with `|A(𝔪)| ≤ τ_K(𝔪)` and `Σ_M |A|²` replaced by
`C₄ · 2P (1 + log 2P)³`.
-/

set_option linter.unusedSectionVars false

namespace ManinKP.Kai.TypeII

open ManinKP.PrimeAP3 NumberField Module Finset

open scoped Classical

variable {K : Type*} [Field K] [NumberField K]
variable {κ μ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
  [Fintype ι] [DecidableEq ι]

lemma lin_expand (f : (μ → ℤ) →ₗ[ℤ] (ι → ℤ)) (w : μ → ℤ) :
    f w = ∑ j, w j • f (Pi.single j 1) := by
  conv_lhs => rw [pi_eq_sum_single w]
  simp only [map_sum, map_smul]

/-- A bilinear map sends a product of boxes into a box. -/
theorem exists_bilin_box (m : (κ → ℤ) →ₗ[ℤ] (μ → ℤ) →ₗ[ℤ] (ι → ℤ)) :
    ∃ Cm : ℤ, 0 ≤ Cm ∧ ∀ R₁ R₂ : ℤ, ∀ y ∈ (boxZ R₁ : Finset (κ → ℤ)),
      ∀ w ∈ (boxZ R₂ : Finset (μ → ℤ)), m y w ∈ (boxZ (Cm * R₁ * R₂) : Finset (ι → ℤ)) := by
  refine ⟨∑ k, ∑ j, ∑ i, |m (Pi.single k 1) (Pi.single j 1) i|,
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
  intro R₁ R₂ y hy w hw
  have hy' := mem_boxZ.mp hy
  have hw' := mem_boxZ.mp hw
  rw [mem_boxZ]
  intro i
  have e : m y w i = ∑ k, ∑ j, y k * (w j * m (Pi.single k 1) (Pi.single j 1) i) := by
    rw [bilin_expand m y w]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine sum_congr rfl fun k _ => ?_
    rw [lin_expand (m (Pi.single k 1)) w]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
  rw [e]
  calc |∑ k, ∑ j, y k * (w j * m (Pi.single k 1) (Pi.single j 1) i)|
      ≤ ∑ k, ∑ j, |y k * (w j * m (Pi.single k 1) (Pi.single j 1) i)| :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => abs_sum_le_sum_abs _ _)
    _ ≤ ∑ k, ∑ j, R₁ * R₂ * ∑ i', |m (Pi.single k 1) (Pi.single j 1) i'| :=
        sum_le_sum fun k _ => sum_le_sum fun j _ => by
          rw [abs_mul, abs_mul, ← mul_assoc]
          have h1 := hy' k
          have h2 := hw' j
          have h3 : |m (Pi.single k 1) (Pi.single j 1) i| ≤
              ∑ i', |m (Pi.single k 1) (Pi.single j 1) i'| :=
            single_le_sum (f := fun i' => |m (Pi.single k 1) (Pi.single j 1) i'|)
              (fun _ _ => abs_nonneg _) (mem_univ i)
          exact mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)) h3
            (abs_nonneg _) (mul_nonneg ((abs_nonneg _).trans h1) ((abs_nonneg _).trans h2))
    _ = (∑ k, ∑ j, ∑ i, |m (Pi.single k 1) (Pi.single j 1) i|) * R₁ * R₂ := by
        simp only [← mul_sum]
        ring

/-- `N((x)) ≤ C R^n` for `x` with coordinates in `[−R, R]`. -/
theorem exists_absNorm_pt_le {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ R : ℤ, 0 ≤ R → ∀ v ∈ (boxZ R : Finset (ι → ℤ)),
      (Ideal.absNorm (Ideal.span {pt β v}) : ℝ) ≤ C * (R : ℝ) ^ finrank ℚ K := by
  refine ⟨max 1 ((∑ i, ‖cvec β i‖) ^ finrank ℚ K), le_max_left _ _, fun R hR v hv => ?_⟩
  have hRr : (0 : ℝ) ≤ R := by exact_mod_cast hR
  have h1 := canNorm_pt_le β v hRr (fun i => abs_cast_le_of_mem_boxZ hv i)
  rw [absNorm_span_singleton_real]
  calc |((Algebra.norm ℚ ((pt β v : 𝓞 K) : K) : ℚ) : ℝ)|
      ≤ canNorm ((pt β v : 𝓞 K) : K) ^ finrank ℚ K := abs_norm_le_canNorm_pow _
    _ ≤ ((∑ i, ‖cvec β i‖) * R) ^ finrank ℚ K := pow_le_pow_left₀ (canNorm_nonneg _) h1 _
    _ = (∑ i, ‖cvec β i‖) ^ finrank ℚ K * (R : ℝ) ^ finrank ℚ K := mul_pow _ _ _
    _ ≤ max 1 ((∑ i, ‖cvec β i‖) ^ finrank ℚ K) * (R : ℝ) ^ finrank ℚ K :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hRr _)

/-- **Type II from Type I: one ideal class, one dyadic block.** -/
theorem typeII_block_sq_le {a b c : Ideal (𝓞 K)} {g : 𝓞 K} (hg0 : g ≠ 0)
    (hbc : b * c = Ideal.span {g} * a) (hb : b ≠ ⊥) (hc : c ≠ ⊥)
    (γ : Basis κ ℤ b) (δ : Basis μ ℤ c) (β : Basis ι ℤ a)
    (m : (κ → ℤ) →ₗ[ℤ] (μ → ℤ) →ₗ[ℤ] (ι → ℤ))
    (hm : ∀ y z, g * pt β (m y z) = pt γ y * pt δ z) :
    ∃ (C₁ C₂ C₃ C₅ : ℝ) (Cm : ℤ), 1 ≤ C₁ ∧ 0 ≤ C₂ ∧ 1 ≤ C₃ ∧ 1 ≤ C₅ ∧ 0 ≤ Cm ∧
      ∀ P : ℝ, 1 ≤ P → ∀ R : ℤ, 1 ≤ R → ∀ R₁ R₂ : ℤ,
      2 * C₁ * P ^ ((1 : ℝ) / finrank ℚ K) ≤ (R₁ : ℝ) →
      C₁ * R / P ^ ((1 : ℝ) / finrank ℚ K) ≤ (R₂ : ℝ) →
      ∀ M : Finset (Ideal (𝓞 K)),
        (∀ 𝔪 ∈ M, 𝔪 ≠ ⊥ ∧ P ≤ (Ideal.absNorm 𝔪 : ℝ) ∧ (Ideal.absNorm 𝔪 : ℝ) ≤ 2 * P ∧
          Submodule.IsPrincipal (𝔪 * b)) →
      ∀ E : Finset (Ideal (𝓞 K)), (∀ 𝔢 ∈ E, 𝔢 ≠ ⊥) →
      ∀ A B : Ideal (𝓞 K) → ℂ,
      ∀ S : Set (ι → ℝ), Convex ℝ S → ∀ (θ : ι → ℝ) (T : Ideal (𝓞 K) → ℝ),
        (∀ 𝔣 : Ideal (𝓞 K), 𝔣 ≠ ⊥ → ∀ S'' : Set (ι → ℝ), Convex ℝ S'' →
          ‖∑ v ∈ (latticeIn S'' (Cm * R₁ * (2 * R₂))).filter (fun v => pt β v ∈ 𝔣 * a),
            eK (ph θ v)‖ ≤ T 𝔣) →
        ‖∑ 𝔪 ∈ M, ∑ 𝔢 ∈ E, A 𝔪 * B 𝔢 *
            ∑ v ∈ (latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢),
              eK (ph θ v)‖ ^ 2 ≤
          (∑ 𝔪 ∈ M, ‖A 𝔪‖ ^ 2) *
            ((Nat.card (NumberField.Units.torsion K) *
                (2 * C₂ * Real.log (C₃ * (R₂ : ℝ)) + 1) ^ NumberField.Units.rank K) *
              ∑ 𝔢 ∈ E, ‖B 𝔢‖ ^ 2) *
            ((2 * (R₁ : ℝ) + 1) ^ Fintype.card κ +
              (Nat.card (NumberField.Units.torsion K) *
                (2 * C₂ * Real.log (C₃ * ((2 * R₂ : ℤ) : ℝ)) + 1) ^ NumberField.Units.rank K) *
              ∑ 𝔣 ∈ idealsNormLe K (C₅ * ((2 * R₂ : ℤ) : ℝ) ^ finrank ℚ K), T 𝔣) := by
  obtain ⟨C₁, hC₁, hgen⟩ := exists_typeII_generator (a := a) hb hc γ δ β m hm
  obtain ⟨C₂, C₃, hC₂, hC₃, hfib⟩ := exists_typeII_fibre (K := K) δ
  obtain ⟨C₅, hC₅, hnorm⟩ := exists_absNorm_pt_le δ
  obtain ⟨Cm, hCm, hbox⟩ := exists_bilin_box m
  refine ⟨C₁, C₂, C₃, C₅, Cm, hC₁, hC₂, hC₃, hC₅, hCm, ?_⟩
  intro P hP R hR R₁ R₂ hR₁le hR₂le M hM E hE A B S hS θ T hT
  set e : ℝ := (1 : ℝ) / finrank ℚ K with he
  have hn : (1 : ℝ) ≤ finrank ℚ K := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K))
  have he0 : 0 < e := by rw [he]; positivity
  have he1 : e ≤ 1 := by rw [he, div_le_one (by linarith)]; exact hn
  have hP0 : 0 < P := by linarith
  set pe : ℝ := P ^ e with hpe
  have hpe1 : 1 ≤ pe := Real.one_le_rpow hP he0.le
  have hpe0 : 0 < pe := by linarith
  have hC₁0 : 0 < C₁ := by linarith
  have hRr : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hR₁0 : 0 ≤ R₁ := by
    have : (0 : ℝ) ≤ R₁ := le_trans (mul_nonneg (mul_nonneg zero_le_two hC₁0.le) hpe0.le) hR₁le
    exact_mod_cast this
  have hR₂1 : 1 ≤ R₂ := by
    have hpos : (0 : ℝ) < R₂ := lt_of_lt_of_le (div_pos (mul_pos hC₁0 (by linarith)) hpe0) hR₂le
    have : (0 : ℤ) < R₂ := by exact_mod_cast hpos
    omega
  -- the generators
  have hex : ∀ 𝔪 : Ideal (𝓞 K), ∃ y : κ → ℤ, 𝔪 ∈ M →
      (Ideal.span {pt γ y} = 𝔪 * b ∧
        (∀ k, |(y k : ℝ)| ≤ C₁ * (Ideal.absNorm 𝔪 : ℝ) ^ e) ∧
        ∀ R : ℤ, 0 ≤ R → ∀ z : μ → ℤ, m y z ∈ (boxZ R : Finset (ι → ℤ)) →
          ∀ j, |(z j : ℝ)| ≤ C₁ * R / (Ideal.absNorm 𝔪 : ℝ) ^ e) := by
    intro 𝔪
    by_cases h𝔪 : 𝔪 ∈ M
    · obtain ⟨y, hy⟩ := hgen 𝔪 (hM 𝔪 h𝔪).1 (hM 𝔪 h𝔪).2.2.2
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => absurd h h𝔪⟩
  choose G hG using hex
  have hNe : ∀ 𝔪 ∈ M, pe ≤ (Ideal.absNorm 𝔪 : ℝ) ^ e ∧ (Ideal.absNorm 𝔪 : ℝ) ^ e ≤ 2 * pe := by
    intro 𝔪 h𝔪
    obtain ⟨_, h1, h2, _⟩ := hM 𝔪 h𝔪
    refine ⟨Real.rpow_le_rpow hP0.le h1 he0.le, ?_⟩
    calc (Ideal.absNorm 𝔪 : ℝ) ^ e ≤ (2 * P) ^ e :=
          Real.rpow_le_rpow (by positivity) h2 he0.le
      _ = (2 : ℝ) ^ e * pe := Real.mul_rpow (by norm_num) hP0.le
      _ ≤ (2 : ℝ) ^ (1 : ℝ) * pe :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le one_le_two he1) hpe0.le
      _ = 2 * pe := by rw [Real.rpow_one]
  have hGbox : ∀ 𝔪 ∈ M, G 𝔪 ∈ (boxZ R₁ : Finset (κ → ℤ)) := by
    intro 𝔪 h𝔪
    rw [mem_boxZ]
    intro k
    have h1 := (hG 𝔪 h𝔪).2.1 k
    have h2 := (hNe 𝔪 h𝔪).2
    have h3 : |((G 𝔪 k : ℤ) : ℝ)| ≤ (R₁ : ℝ) := by
      calc |((G 𝔪 k : ℤ) : ℝ)| ≤ C₁ * (Ideal.absNorm 𝔪 : ℝ) ^ e := h1
        _ ≤ C₁ * (2 * pe) := mul_le_mul_of_nonneg_left h2 hC₁0.le
        _ = 2 * C₁ * pe := by ring
        _ ≤ R₁ := hR₁le
    exact_mod_cast h3
  have hzbox : ∀ 𝔪 ∈ M, ∀ z : μ → ℤ, m (G 𝔪) z ∈ (boxZ R : Finset (ι → ℤ)) →
      z ∈ (boxZ R₂ : Finset (μ → ℤ)) := by
    intro 𝔪 h𝔪 z hz
    rw [mem_boxZ]
    intro j
    have h1 := (hG 𝔪 h𝔪).2.2 R (by omega) z hz j
    have h2 := (hNe 𝔪 h𝔪).1
    have h3 : |((z j : ℤ) : ℝ)| ≤ (R₂ : ℝ) := by
      calc |((z j : ℤ) : ℝ)| ≤ C₁ * R / (Ideal.absNorm 𝔪 : ℝ) ^ e := h1
        _ ≤ C₁ * R / pe := div_le_div_of_nonneg_left (mul_nonneg hC₁0.le (by linarith)) hpe0 h2
        _ ≤ R₂ := hR₂le
    exact_mod_cast h3
  have hW : ∀ 𝔢 ∈ E,
      (((boxZ R₂).filter fun z : μ → ℤ => Ideal.span {pt δ z} = c * 𝔢).card : ℝ) ≤
        Nat.card (NumberField.Units.torsion K) *
          (2 * C₂ * Real.log (C₃ * R₂) + 1) ^ NumberField.Units.rank K :=
    fun 𝔢 h𝔢 => hfib R₂ hR₂1 (c * 𝔢) (mul_ne_zero hc (hE 𝔢 h𝔢))
  have h2R₂ : 1 ≤ 2 * R₂ := by omega
  have h2R₂0 : 0 ≤ 2 * R₂ := by omega
  have h2R₂r : (0 : ℝ) ≤ ((2 * R₂ : ℤ) : ℝ) := by exact_mod_cast h2R₂0
  set Y : ℝ := C₅ * ((2 * R₂ : ℤ) : ℝ) ^ finrank ℚ K with hY
  have hY0 : 0 ≤ Y := mul_nonneg (by linarith) (pow_nonneg h2R₂r _)
  have hF0 : ∀ 𝔣 ∈ idealsNormLe K Y, 𝔣 ≠ ⊥ := fun 𝔣 h => ((mem_idealsNormLe hY0).mp h).1
  have hF : ∀ w ∈ (boxZ (2 * R₂) : Finset (μ → ℤ)), pt δ w ≠ 0 →
      ∀ 𝔣 : Ideal (𝓞 K), Ideal.span {pt δ w} = c * 𝔣 → 𝔣 ∈ idealsNormLe K Y := by
    intro w hw hw0 𝔣 h𝔣
    have hcf : c * 𝔣 ≠ ⊥ := by
      rw [← h𝔣, Ne, Ideal.span_singleton_eq_bot]; exact hw0
    have h𝔣0 : 𝔣 ≠ ⊥ := right_ne_zero_of_mul (show c * 𝔣 ≠ 0 from hcf)
    rw [mem_idealsNormLe hY0]
    refine ⟨h𝔣0, ?_⟩
    calc (Ideal.absNorm 𝔣 : ℝ) ≤ Ideal.absNorm (c * 𝔣) :=
          absNorm_le_of_dvd hcf (Dvd.intro_left c rfl)
      _ = Ideal.absNorm (Ideal.span {pt δ w}) := by rw [h𝔣]
      _ ≤ Y := hnorm (2 * R₂) h2R₂0 w hw
  have hW₂ : ∀ 𝔣 ∈ idealsNormLe K Y,
      (((boxZ (2 * R₂)).filter fun z : μ → ℤ => Ideal.span {pt δ z} = c * 𝔣).card : ℝ) ≤
        Nat.card (NumberField.Units.torsion K) *
          (2 * C₂ * Real.log (C₃ * ((2 * R₂ : ℤ) : ℝ)) + 1) ^ NumberField.Units.rank K :=
    fun 𝔣 h => hfib (2 * R₂) h2R₂ (c * 𝔣) (mul_ne_zero hc (hF0 𝔣 h))
  exact typeII_ideal_sq_le_typeI hg0 hbc hb hc γ δ β m hm M E (fun 𝔪 h𝔪 => (hM 𝔪 h𝔪).1) G
    (fun 𝔪 h𝔪 => (hG 𝔪 h𝔪).1) A B hS R R₁ R₂ hR₁0 hGbox hzbox _ hW θ (Cm * R₁ * (2 * R₂))
    (fun y hy w hw => hbox R₁ (2 * R₂) y hy w hw) T hT (idealsNormLe K Y) hF0 hF _ hW₂

/-- **Type II from Type I, divisor-bounded coefficients**: `typeII_block_sq_le` with
`|A(𝔪)| ≤ τ_K(𝔪)` and the second moment of `τ_K` plugged in. -/
theorem typeII_block_tau_sq_le {a b c : Ideal (𝓞 K)} {g : 𝓞 K} (hg0 : g ≠ 0)
    (hbc : b * c = Ideal.span {g} * a) (hb : b ≠ ⊥) (hc : c ≠ ⊥)
    (γ : Basis κ ℤ b) (δ : Basis μ ℤ c) (β : Basis ι ℤ a)
    (m : (κ → ℤ) →ₗ[ℤ] (μ → ℤ) →ₗ[ℤ] (ι → ℤ))
    (hm : ∀ y z, g * pt β (m y z) = pt γ y * pt δ z) :
    ∃ (C₁ C₂ C₃ C₄ C₅ : ℝ) (Cm : ℤ), 1 ≤ C₁ ∧ 0 ≤ C₂ ∧ 1 ≤ C₃ ∧ 0 < C₄ ∧ 1 ≤ C₅ ∧ 0 ≤ Cm ∧
      ∀ P : ℝ, 1 ≤ P → ∀ R : ℤ, 1 ≤ R → ∀ R₁ R₂ : ℤ,
      2 * C₁ * P ^ ((1 : ℝ) / finrank ℚ K) ≤ (R₁ : ℝ) →
      C₁ * R / P ^ ((1 : ℝ) / finrank ℚ K) ≤ (R₂ : ℝ) →
      ∀ M : Finset (Ideal (𝓞 K)),
        (∀ 𝔪 ∈ M, 𝔪 ≠ ⊥ ∧ P ≤ (Ideal.absNorm 𝔪 : ℝ) ∧ (Ideal.absNorm 𝔪 : ℝ) ≤ 2 * P ∧
          Submodule.IsPrincipal (𝔪 * b)) →
      ∀ E : Finset (Ideal (𝓞 K)), (∀ 𝔢 ∈ E, 𝔢 ≠ ⊥) →
      ∀ A B : Ideal (𝓞 K) → ℂ, (∀ 𝔪 ∈ M, ‖A 𝔪‖ ≤ tauK 𝔪) →
      ∀ S : Set (ι → ℝ), Convex ℝ S → ∀ (θ : ι → ℝ) (T : Ideal (𝓞 K) → ℝ),
        (∀ 𝔣 : Ideal (𝓞 K), 𝔣 ≠ ⊥ → ∀ S'' : Set (ι → ℝ), Convex ℝ S'' →
          ‖∑ v ∈ (latticeIn S'' (Cm * R₁ * (2 * R₂))).filter (fun v => pt β v ∈ 𝔣 * a),
            eK (ph θ v)‖ ≤ T 𝔣) →
        ‖∑ 𝔪 ∈ M, ∑ 𝔢 ∈ E, A 𝔪 * B 𝔢 *
            ∑ v ∈ (latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢),
              eK (ph θ v)‖ ^ 2 ≤
          (C₄ * (2 * P) * (1 + Real.log (2 * P)) ^ 3) *
            ((Nat.card (NumberField.Units.torsion K) *
                (2 * C₂ * Real.log (C₃ * (R₂ : ℝ)) + 1) ^ NumberField.Units.rank K) *
              ∑ 𝔢 ∈ E, ‖B 𝔢‖ ^ 2) *
            ((2 * (R₁ : ℝ) + 1) ^ Fintype.card κ +
              (Nat.card (NumberField.Units.torsion K) *
                (2 * C₂ * Real.log (C₃ * ((2 * R₂ : ℤ) : ℝ)) + 1) ^ NumberField.Units.rank K) *
              ∑ 𝔣 ∈ idealsNormLe K (C₅ * ((2 * R₂ : ℤ) : ℝ) ^ finrank ℚ K), T 𝔣) := by
  obtain ⟨C₁, C₂, C₃, C₅, Cm, hC₁, hC₂, hC₃, hC₅, hCm, h⟩ :=
    typeII_block_sq_le hg0 hbc hb hc γ δ β m hm
  obtain ⟨C₄, hC₄, hmom⟩ := exists_sum_tauK_sq_le K
  refine ⟨C₁, C₂, C₃, C₄, C₅, Cm, hC₁, hC₂, hC₃, hC₄, hC₅, hCm, ?_⟩
  intro P hP R hR R₁ R₂ hR₁le hR₂le M hM E hE A B hA S hS θ T hT
  refine (h P hP R hR R₁ R₂ hR₁le hR₂le M hM E hE A B S hS θ T hT).trans ?_
  have hP0 : 0 < P := by linarith
  have hC₁0 : 0 < C₁ := by linarith
  have hpe0 : 0 < P ^ ((1 : ℝ) / finrank ℚ K) := Real.rpow_pos_of_pos hP0 _
  have hRr : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hR₁r : (0 : ℝ) ≤ R₁ :=
    le_trans (mul_nonneg (mul_nonneg zero_le_two hC₁0.le) hpe0.le) hR₁le
  have hR₂pos : (0 : ℝ) < R₂ :=
    lt_of_lt_of_le (div_pos (mul_pos hC₁0 (by linarith)) hpe0) hR₂le
  have hR₂1 : (1 : ℝ) ≤ R₂ := by
    have : (0 : ℤ) < R₂ := by exact_mod_cast hR₂pos
    have h1 : (1 : ℤ) ≤ R₂ := by omega
    exact_mod_cast h1
  have h2R₂1 : (1 : ℝ) ≤ ((2 * R₂ : ℤ) : ℝ) := by push_cast; linarith
  have h2P : (1 : ℝ) ≤ 2 * P := by linarith
  have hMsub : M ⊆ idealsNormLe K (2 * P) := by
    intro 𝔪 h𝔪
    rw [mem_idealsNormLe (by linarith)]
    exact ⟨(hM 𝔪 h𝔪).1, (hM 𝔪 h𝔪).2.2.1⟩
  have hAnn : 0 ≤ ∑ 𝔪 ∈ M, ‖A 𝔪‖ ^ 2 := sum_nonneg fun _ _ => by positivity
  have hAm : ∑ 𝔪 ∈ M, ‖A 𝔪‖ ^ 2 ≤ C₄ * (2 * P) * (1 + Real.log (2 * P)) ^ 3 := by
    calc ∑ 𝔪 ∈ M, ‖A 𝔪‖ ^ 2 ≤ ∑ 𝔪 ∈ M, tauK 𝔪 ^ 2 :=
          sum_le_sum fun 𝔪 h𝔪 => pow_le_pow_left₀ (norm_nonneg _) (hA 𝔪 h𝔪) 2
      _ ≤ ∑ 𝔪 ∈ idealsNormLe K (2 * P), tauK 𝔪 ^ 2 :=
          sum_le_sum_of_subset_of_nonneg hMsub (fun _ _ _ => by positivity)
      _ ≤ C₄ * (2 * P) * (1 + Real.log (2 * P)) ^ 3 := hmom (2 * P) h2P
  have hlog : ∀ x : ℝ, 1 ≤ x → 0 ≤ (Nat.card (NumberField.Units.torsion K) : ℝ) *
      (2 * C₂ * Real.log (C₃ * x) + 1) ^ NumberField.Units.rank K := by
    intro x hx
    have hl : 0 ≤ Real.log (C₃ * x) := Real.log_nonneg (by nlinarith)
    exact mul_nonneg (Nat.cast_nonneg _)
      (pow_nonneg (by have := mul_nonneg hC₂ hl; linarith) _)
  have hBnn : 0 ≤ ∑ 𝔢 ∈ E, ‖B 𝔢‖ ^ 2 := sum_nonneg fun _ _ => by positivity
  have hTnn : 0 ≤ ∑ 𝔣 ∈ idealsNormLe K (C₅ * ((2 * R₂ : ℤ) : ℝ) ^ finrank ℚ K), T 𝔣 := by
    have hY0 : 0 ≤ C₅ * ((2 * R₂ : ℤ) : ℝ) ^ finrank ℚ K :=
      mul_nonneg (by linarith) (pow_nonneg (by linarith) _)
    exact sum_nonneg fun 𝔣 h𝔣 =>
      (norm_nonneg _).trans (hT 𝔣 ((mem_idealsNormLe hY0).mp h𝔣).1 ∅ convex_empty)
  have hFnn : 0 ≤ (2 * (R₁ : ℝ) + 1) ^ Fintype.card κ +
      (Nat.card (NumberField.Units.torsion K) *
        (2 * C₂ * Real.log (C₃ * ((2 * R₂ : ℤ) : ℝ)) + 1) ^ NumberField.Units.rank K) *
      ∑ 𝔣 ∈ idealsNormLe K (C₅ * ((2 * R₂ : ℤ) : ℝ) ^ finrank ℚ K), T 𝔣 :=
    add_nonneg (pow_nonneg (by linarith) _) (mul_nonneg (hlog _ h2R₂1) hTnn)
  have hWB := mul_nonneg (hlog _ hR₂1) hBnn
  exact mul_le_mul (mul_le_mul hAm le_rfl hWB (hAnn.trans hAm)) le_rfl hFnn
    (mul_nonneg (hAnn.trans hAm) hWB)

end ManinKP.Kai.TypeII
