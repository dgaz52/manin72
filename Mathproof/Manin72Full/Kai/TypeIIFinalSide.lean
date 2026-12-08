module

public import Mathproof.Manin72Full.Kai.TypeIIIdealFinal
public import Mathproof.Manin72Full.Kai.TypeIIIdealCover
public import Mathproof.Manin72Full.Kai.MinorArcBridge
public import Mathproof.Manin72Full.Kai.MinorTvec

@[expose] public section

/-! # F13: Type II from Type I, one ideal class, one orientation, in closed form

`typeII_side_sq_le`: `typeII_block_sq_le` summed over the dyadic blocks `2^j D₁ ≤ N𝔪 < 2^{j+1} D₁`
with abstract second-moment hypotheses on the two coefficient sequences, a single Type I majorant
`T` at one radius `N' ≥ Cs R` and one constant `Cs`:
`|Σ_{𝔪∈M} Σ_{𝔢∈E} A(𝔪) B(𝔢) Σ_{v} e(⟨θ, v⟩)|² ≤ Cs (1+log R)^{2+2r} a₀ b₀ R^n (R^n / V + Σ T)`.
Either variable can be put in the `M` slot.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ManinKP.Kai.TypeII

open ManinKP.PrimeAP3 NumberField Module Finset

open scoped Classical

variable {K : Type*} [Field K] [NumberField K]
variable {κ μ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
  [Fintype ι] [DecidableEq ι]

lemma root_facts {n : ℕ} (hn : 0 < n) {P : ℝ} (hP : 1 ≤ P) :
    1 ≤ P ^ ((1 : ℝ) / n) ∧ (P ^ ((1 : ℝ) / n)) ^ n = P := by
  refine ⟨Real.one_le_rpow hP (by positivity), ?_⟩
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  have : (1 : ℝ) / n * n = 1 := by
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  rw [this, Real.rpow_one]

/-- The unit-fibre factor is `≪ (1 + log R)^r`. -/
lemma fibre_factor_le {C₂ C₃ G : ℝ} (hC₂ : 0 ≤ C₂) (hC₃ : 1 ≤ C₃) (hG : 1 ≤ G) (r : ℕ)
    {R x : ℝ} (hR : 1 ≤ R) (hx1 : 1 ≤ x) (hx : x ≤ 2 * G * R) :
    (2 * C₂ * Real.log (C₃ * x) + 1) ^ r ≤
      (2 * C₂ * Real.log (2 * C₃ * G) + 2 * C₂ + 1) ^ r * (1 + Real.log R) ^ r := by
  have hl0 : 0 ≤ Real.log R := Real.log_nonneg hR
  have hα0 : 0 ≤ Real.log (2 * C₃ * G) := Real.log_nonneg (by nlinarith)
  have h1 : 0 ≤ Real.log (C₃ * x) := Real.log_nonneg (by nlinarith)
  have h2 : Real.log (C₃ * x) ≤ Real.log (2 * C₃ * G) + Real.log R := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    apply Real.log_le_log (by positivity)
    nlinarith
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have h3 : 0 ≤ C₂ * Real.log (2 * C₃ * G) * Real.log R := by positivity
  have h4 : C₂ * Real.log (C₃ * x) ≤ C₂ * (Real.log (2 * C₃ * G) + Real.log R) :=
    mul_le_mul_of_nonneg_left h2 hC₂
  nlinarith

lemma side_alg (a₀ P cL Q b₀ C₆ Rn c W : ℝ) (hP : P ≠ 0) :
    (a₀ * P) * (cL * Q * (b₀ * (C₆ * Rn / P))) * (c * Q * W) =
      cL * C₆ * c * Q ^ 2 * (a₀ * b₀ * Rn * W) := by
  field_simp

set_option maxHeartbeats 1600000 in
/-- **Type II from Type I: one ideal class, one orientation, closed form.** -/
theorem typeII_side_sq_le {a b c : Ideal (𝓞 K)} {g : 𝓞 K} (hg0 : g ≠ 0) (ha : a ≠ ⊥)
    (hbc : b * c = Ideal.span {g} * a) (hb : b ≠ ⊥) (hc : c ≠ ⊥)
    (γ : Basis κ ℤ b) (δ : Basis μ ℤ c) (β : Basis ι ℤ a)
    (m : (κ → ℤ) →ₗ[ℤ] (μ → ℤ) →ₗ[ℤ] (ι → ℤ))
    (hm : ∀ y z, g * pt β (m y z) = pt γ y * pt δ z)
    (hκ : Fintype.card κ = finrank ℚ K) {C₆ : ℝ} (hC₆ : 1 ≤ C₆)
    (hnormβ : ∀ R : ℤ, 0 ≤ R → ∀ v ∈ (boxZ R : Finset (ι → ℤ)),
      (Ideal.absNorm (Ideal.span {pt β v}) : ℝ) ≤ C₆ * (R : ℝ) ^ finrank ℚ K) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∀ R : ℤ, 1 ≤ R → ∀ D₁ : ℝ, 1 ≤ D₁ → D₁ ≤ (R : ℝ) ^ finrank ℚ K →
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
            (R : ℝ) ^ finrank ℚ K * ((R : ℝ) ^ finrank ℚ K / V + Ttot) := by
  obtain ⟨C₁, C₂, C₃, C₅, Cm, hC₁, hC₂, hC₃, hC₅, hCm, h⟩ :=
    typeII_block_sq_le hg0 hbc hb hc γ δ β m hm
  have hn : 0 < finrank ℚ K := finrank_pos
  have hCmR : (0 : ℝ) ≤ Cm := by exact_mod_cast hCm
  set w : ℝ := (Nat.card (NumberField.Units.torsion K) : ℝ) with hw
  have hw0 : 0 ≤ w := by rw [hw]; positivity
  set G : ℝ := C₁ + C₆ with hGdef
  have hG : 2 ≤ G := by linarith
  have hαpos : 0 ≤ Real.log (2 * C₃ * G) := Real.log_nonneg (by nlinarith)
  set cL : ℝ := w * (2 * C₂ * Real.log (2 * C₃ * G) + 2 * C₂ + 1) ^ NumberField.Units.rank K
    with hcL
  have hcL0 : 0 ≤ cL := by rw [hcL]; positivity
  have hlC₆ : 0 ≤ Real.log C₆ := Real.log_nonneg hC₆
  set cJ : ℝ := 1 + 2 * Real.log C₆ + 2 * (finrank ℚ K : ℝ) with hcJ
  have hcJ0 : 0 ≤ cJ := by rw [hcJ]; positivity
  set c₇ : ℝ := (7 * C₁) ^ finrank ℚ K with hc₇
  have hc₇0 : 0 ≤ c₇ := by rw [hc₇]; positivity
  set K₁ : ℝ := cL * C₆ * (c₇ * C₆ + cL) with hK₁
  have hK₁0 : 0 ≤ K₁ := by rw [hK₁]; positivity
  set Cs : ℝ := 1 + 6 * Cm * C₁ * G + C₅ * (2 * G) ^ finrank ℚ K + cJ ^ 2 * K₁ with hCs
  have hCs1 : 6 * Cm * C₁ * G ≤ Cs := by
    rw [hCs]; have : 0 ≤ C₅ * (2 * G) ^ finrank ℚ K := by positivity
    nlinarith [sq_nonneg cJ]
  have hCs2 : C₅ * (2 * G) ^ finrank ℚ K ≤ Cs := by
    rw [hCs]; have : 0 ≤ 6 * Cm * C₁ * G := by positivity
    nlinarith [sq_nonneg cJ]
  have hCs3 : cJ ^ 2 * K₁ ≤ Cs := by
    rw [hCs]; have : 0 ≤ 6 * Cm * C₁ * G := by positivity
    have : 0 ≤ C₅ * (2 * G) ^ finrank ℚ K := by positivity
    linarith
  have hCs0 : 1 ≤ Cs := by
    rw [hCs]; have : 0 ≤ 6 * Cm * C₁ * G := by positivity
    have : 0 ≤ C₅ * (2 * G) ^ finrank ℚ K := by positivity
    nlinarith [sq_nonneg cJ]
  refine ⟨Cs, hCs0, ?_⟩
  intro R hR D₁ hD₁ hD₁R V hV N' hN' M hM E hE A B a₀ b₀ ha₀ hb₀ hA hB S hS θ T hT0 hT Ttot hTtot
  have hR0 : 0 ≤ R := by omega
  have hRr : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hl0 : 0 ≤ Real.log R := Real.log_nonneg hRr
  set Rn : ℝ := (R : ℝ) ^ finrank ℚ K with hRn
  have hRn1 : 1 ≤ Rn := one_le_pow₀ hRr
  set Q : ℝ := (1 + Real.log R) ^ NumberField.Units.rank K with hQ
  have hQ1 : 1 ≤ Q := one_le_pow₀ (by linarith)
  have hTtot0 : 0 ≤ Ttot := le_trans (sum_nonneg fun 𝔣 _ => hT0 𝔣) hTtot
  set term : Ideal (𝓞 K) → Ideal (𝓞 K) → ℂ := fun 𝔪 𝔢 => A 𝔪 * B 𝔢 *
    ∑ v ∈ (latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢), eK (ph θ v)
    with hterm
  set X : ℝ := a₀ * b₀ * Rn * (Rn / V + Ttot) with hX
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  -- one block
  have hblock : ∀ P : ℝ, 1 ≤ P → D₁ ≤ P → P ≤ C₆ * Rn → ∀ M' : Finset (Ideal (𝓞 K)),
      M' ⊆ M → (∀ 𝔪 ∈ M', P ≤ (Ideal.absNorm 𝔪 : ℝ) ∧ (Ideal.absNorm 𝔪 : ℝ) ≤ 2 * P) →
      ‖∑ 𝔪 ∈ M', ∑ 𝔢 ∈ E, term 𝔪 𝔢‖ ^ 2 ≤ K₁ * Q ^ 2 * X := by
    intro P hP hD₁P hPZ M' hM'M hM'
    have hP0 : 0 < P := by linarith
    obtain ⟨hp1, hpn⟩ := root_facts hn hP
    set p : ℝ := P ^ ((1 : ℝ) / finrank ℚ K) with hp
    have hp0 : 0 < p := by linarith
    have hpR : p ≤ C₆ * R := by
      have h1 : p ^ finrank ℚ K ≤ (C₆ * R) ^ finrank ℚ K := by
        rw [hpn, mul_pow]
        calc P ≤ C₆ * Rn := hPZ
          _ ≤ C₆ ^ finrank ℚ K * Rn :=
            mul_le_mul_of_nonneg_right (le_self_pow₀ hC₆ hn.ne') (by positivity)
      exact (pow_le_pow_iff_left₀ hp0.le (by positivity) hn.ne').mp h1
    set R₁ : ℤ := ⌈2 * C₁ * p⌉ with hR₁
    set R₂ : ℤ := ⌈C₁ * R / p⌉ with hR₂
    have hR₁ge : 2 * C₁ * p ≤ (R₁ : ℝ) := Int.le_ceil _
    have hR₂ge : C₁ * R / p ≤ (R₂ : ℝ) := Int.le_ceil _
    have hC₁p : 1 ≤ C₁ * p := one_le_mul_of_one_le_of_one_le hC₁ hp1
    have hR₁le : (R₁ : ℝ) ≤ 3 * C₁ * p := by
      have := Int.ceil_lt_add_one (2 * C₁ * p)
      linarith
    have hR₁0 : (0 : ℝ) ≤ R₁ := le_trans (by positivity) hR₁ge
    have hR₂le : (R₂ : ℝ) ≤ G * R / p := by
      have h1 := Int.ceil_lt_add_one (C₁ * R / p)
      have h2 : 1 ≤ C₆ * R / p := (one_le_div hp0).mpr hpR
      have h3 : G * R / p = C₁ * R / p + C₆ * R / p := by rw [hGdef]; ring
      rw [h3]; linarith
    have hR₂pos : (1 : ℝ) ≤ R₂ := by
      have : (1 : ℤ) ≤ R₂ := Int.one_le_ceil_iff.mpr (by positivity)
      exact_mod_cast this
    have hGR0 : 0 ≤ G * R := by positivity
    have hR₂leGR : (R₂ : ℝ) ≤ G * R := hR₂le.trans (div_le_self hGR0 hp1)
    -- radius
    have hrad : Cm * R₁ * (2 * R₂) ≤ N' := by
      have h1 : (Cm : ℝ) * R₁ * (2 * R₂) ≤ Cm * (3 * C₁ * p) * (2 * (G * R / p)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hR₁le hCmR)
          (mul_le_mul_of_nonneg_left hR₂le zero_le_two) (by linarith) (by positivity)
      have h2 : (Cm : ℝ) * (3 * C₁ * p) * (2 * (G * R / p)) = 6 * Cm * C₁ * G * R := by
        field_simp; ring
      have h3 : 6 * Cm * C₁ * G * R ≤ Cs * R := mul_le_mul_of_nonneg_right hCs1 (by linarith)
      have h4 : ((Cm * R₁ * (2 * R₂) : ℤ) : ℝ) ≤ (N' : ℝ) := by
        push_cast; linarith
      exact_mod_cast h4
    have hTj := typeI_radius_mono β θ hrad T hT
    have hM'full : ∀ 𝔪 ∈ M', 𝔪 ≠ ⊥ ∧ P ≤ (Ideal.absNorm 𝔪 : ℝ) ∧
        (Ideal.absNorm 𝔪 : ℝ) ≤ 2 * P ∧ Submodule.IsPrincipal (𝔪 * b) := fun 𝔪 h𝔪 =>
      ⟨(hM 𝔪 (hM'M h𝔪)).1, (hM' 𝔪 h𝔪).1, (hM' 𝔪 h𝔪).2, (hM 𝔪 (hM'M h𝔪)).2.2.2⟩
    set E' : Finset (Ideal (𝓞 K)) :=
      E.filter (fun 𝔢 => (Ideal.absNorm 𝔢 : ℝ) ≤ C₆ * (R : ℝ) ^ finrank ℚ K / P) with hE'
    have hFE : ∑ 𝔪 ∈ M', ∑ 𝔢 ∈ E, term 𝔪 𝔢 = ∑ 𝔪 ∈ M', ∑ 𝔢 ∈ E', term 𝔪 𝔢 := by
      refine sum_congr rfl fun 𝔪 h𝔪 => ?_
      symm
      refine sum_subset (filter_subset _ _) fun 𝔢 h𝔢 hnot => ?_
      have hne : ¬ (Ideal.absNorm 𝔢 : ℝ) ≤ C₆ * (R : ℝ) ^ finrank ℚ K / P :=
        fun h' => hnot (mem_filter.mpr ⟨h𝔢, h'⟩)
      show A 𝔪 * B 𝔢 * _ = 0
      rw [inner_eq_zero_of_norm ha β hnormβ S hR0 θ hP0 (hM' 𝔪 h𝔪).1 hne, mul_zero]
    rw [hFE]
    by_cases hVP : C₆ * Rn / P < V
    · have hempty : E' = ∅ := by
        rw [hE', filter_eq_empty_iff]
        intro 𝔢 h𝔢 hle
        have := (hE 𝔢 h𝔢).2
        rw [← hRn] at hle
        linarith
      rw [hempty]
      simp only [sum_empty, sum_const_zero, norm_zero]
      have : 0 ≤ K₁ * Q ^ 2 * X := by positivity
      simpa using this
    · have hY : V ≤ C₆ * Rn / P := not_lt.mp hVP
      have hV0 : 0 < V := by linarith
      have hPV : P ≤ C₆ * Rn / V := by
        rw [le_div_iff₀ hV0]
        have := (le_div_iff₀ hP0).mp hY
        linarith
      have hmain := h P hP R hR R₁ R₂ hR₁ge hR₂ge M' hM'full E'
        (fun 𝔢 h𝔢 => (hE 𝔢 (mem_filter.mp h𝔢).1).1) A B S hS θ T hTj
      -- the factors
      have f1 : ∑ 𝔪 ∈ M', ‖A 𝔪‖ ^ 2 ≤ a₀ * P := by
        refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity) (hA P hP)
        intro 𝔪 h𝔪
        exact mem_filter.mpr ⟨hM'M h𝔪, (hM' 𝔪 h𝔪).2⟩
      have f2 : ∑ 𝔢 ∈ E', ‖B 𝔢‖ ^ 2 ≤ b₀ * (C₆ * Rn / P) := hB _ (hV.trans hY)
      have f2' : 0 ≤ ∑ 𝔢 ∈ E', ‖B 𝔢‖ ^ 2 := sum_nonneg fun _ _ => by positivity
      have g1 : (2 * C₂ * Real.log (C₃ * (R₂ : ℝ)) + 1) ^ NumberField.Units.rank K ≤
          (2 * C₂ * Real.log (2 * C₃ * G) + 2 * C₂ + 1) ^ NumberField.Units.rank K * Q :=
        fibre_factor_le hC₂ hC₃ (by linarith) _ hRr hR₂pos (by linarith)
      have g2 : (2 * C₂ * Real.log (C₃ * ((2 * R₂ : ℤ) : ℝ)) + 1) ^ NumberField.Units.rank K ≤
          (2 * C₂ * Real.log (2 * C₃ * G) + 2 * C₂ + 1) ^ NumberField.Units.rank K * Q := by
        refine fibre_factor_le hC₂ hC₃ (by linarith) _ hRr ?_ ?_
        · push_cast; linarith
        · push_cast; linarith
      have L1 : w * (2 * C₂ * Real.log (C₃ * (R₂ : ℝ)) + 1) ^ NumberField.Units.rank K ≤
          cL * Q := by
        calc _ ≤ w * ((2 * C₂ * Real.log (2 * C₃ * G) + 2 * C₂ + 1) ^ NumberField.Units.rank K * Q) :=
              mul_le_mul_of_nonneg_left g1 hw0
          _ = cL * Q := by rw [hcL]; ring
      have L2 : w * (2 * C₂ * Real.log (C₃ * ((2 * R₂ : ℤ) : ℝ)) + 1) ^
          NumberField.Units.rank K ≤ cL * Q := by
        calc _ ≤ w * ((2 * C₂ * Real.log (2 * C₃ * G) + 2 * C₂ + 1) ^ NumberField.Units.rank K * Q) :=
              mul_le_mul_of_nonneg_left g2 hw0
          _ = cL * Q := by rw [hcL]; ring
      have hlog1 : 0 ≤ Real.log (C₃ * (R₂ : ℝ)) :=
        Real.log_nonneg (one_le_mul_of_one_le_of_one_le hC₃ hR₂pos)
      have hlog2 : 0 ≤ Real.log (C₃ * ((2 * R₂ : ℤ) : ℝ)) := by
        apply Real.log_nonneg; push_cast
        exact one_le_mul_of_one_le_of_one_le hC₃ (by linarith)
      have L1' : 0 ≤ w * (2 * C₂ * Real.log (C₃ * (R₂ : ℝ)) + 1) ^ NumberField.Units.rank K := by
        positivity
      have L2' : 0 ≤ w * (2 * C₂ * Real.log (C₃ * ((2 * R₂ : ℤ) : ℝ)) + 1) ^
          NumberField.Units.rank K := by positivity
      have f3 : (2 * (R₁ : ℝ) + 1) ^ Fintype.card κ ≤ c₇ * (C₆ * Rn / V) := by
        rw [hκ]
        calc (2 * (R₁ : ℝ) + 1) ^ finrank ℚ K ≤ (7 * C₁ * p) ^ finrank ℚ K :=
              pow_le_pow_left₀ (by linarith) (by linarith) _
          _ = c₇ * P := by rw [mul_pow, hpn]
          _ ≤ c₇ * (C₆ * Rn / V) := mul_le_mul_of_nonneg_left hPV hc₇0
      have f4 : ∑ 𝔣 ∈ idealsNormLe K (C₅ * ((2 * R₂ : ℤ) : ℝ) ^ finrank ℚ K), T 𝔣 ≤ Ttot := by
        refine le_trans (sum_le_sum_of_subset_of_nonneg
          (idealsNormLe_mono (by positivity) ?_) fun 𝔣 _ _ => hT0 𝔣) hTtot
        have h1 : ((2 * R₂ : ℤ) : ℝ) ≤ 2 * G * R / p := by
          push_cast; rw [mul_assoc, mul_div_assoc]; linarith
        have h2 : ((2 * R₂ : ℤ) : ℝ) ^ finrank ℚ K ≤ (2 * G) ^ finrank ℚ K * Rn / P := by
          calc ((2 * R₂ : ℤ) : ℝ) ^ finrank ℚ K ≤ (2 * G * R / p) ^ finrank ℚ K :=
                pow_le_pow_left₀ (by push_cast; linarith) h1 _
            _ = (2 * G) ^ finrank ℚ K * Rn / P := by rw [div_pow, mul_pow, hpn]
        calc C₅ * ((2 * R₂ : ℤ) : ℝ) ^ finrank ℚ K
            ≤ C₅ * ((2 * G) ^ finrank ℚ K * Rn / P) :=
              mul_le_mul_of_nonneg_left h2 (by linarith)
          _ = C₅ * (2 * G) ^ finrank ℚ K * Rn / P := by ring
          _ ≤ Cs * Rn / D₁ :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hCs2 (by positivity))
                (by linarith) hD₁P
      have hRV0 : 0 ≤ Rn / V := by positivity
      have f5 : (2 * (R₁ : ℝ) + 1) ^ Fintype.card κ +
          w * (2 * C₂ * Real.log (C₃ * ((2 * R₂ : ℤ) : ℝ)) + 1) ^ NumberField.Units.rank K *
            ∑ 𝔣 ∈ idealsNormLe K (C₅ * ((2 * R₂ : ℤ) : ℝ) ^ finrank ℚ K), T 𝔣 ≤
          (c₇ * C₆ + cL) * Q * (Rn / V + Ttot) := by
        have h1 : w * (2 * C₂ * Real.log (C₃ * ((2 * R₂ : ℤ) : ℝ)) + 1) ^
            NumberField.Units.rank K *
            ∑ 𝔣 ∈ idealsNormLe K (C₅ * ((2 * R₂ : ℤ) : ℝ) ^ finrank ℚ K), T 𝔣 ≤
            cL * Q * Ttot :=
          mul_le_mul L2 f4 (sum_nonneg fun 𝔣 _ => hT0 𝔣) (by positivity)
        have h2 : c₇ * (C₆ * Rn / V) ≤ c₇ * C₆ * Q * (Rn / V) := by
          have : c₇ * (C₆ * Rn / V) = c₇ * C₆ * 1 * (Rn / V) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hQ1 (by positivity)) hRV0
        have h3 : 0 ≤ c₇ * C₆ * Q * Ttot := by positivity
        have h4 : 0 ≤ cL * Q * (Rn / V) := by positivity
        have h5 : (c₇ * C₆ + cL) * Q * (Rn / V + Ttot) =
            c₇ * C₆ * Q * (Rn / V) + c₇ * C₆ * Q * Ttot + cL * Q * (Rn / V) + cL * Q * Ttot := by
          ring
        rw [h5]; linarith
      have f6 : w * (2 * C₂ * Real.log (C₃ * (R₂ : ℝ)) + 1) ^ NumberField.Units.rank K *
          ∑ 𝔢 ∈ E', ‖B 𝔢‖ ^ 2 ≤ cL * Q * (b₀ * (C₆ * Rn / P)) :=
        mul_le_mul L1 f2 f2' (by positivity)
      have hfin : (a₀ * P) * (cL * Q * (b₀ * (C₆ * Rn / P))) *
          ((c₇ * C₆ + cL) * Q * (Rn / V + Ttot)) = K₁ * Q ^ 2 * X :=
        side_alg a₀ P cL Q b₀ C₆ Rn (c₇ * C₆ + cL) (Rn / V + Ttot) hP0.ne'
      rw [← hfin]
      refine le_trans hmain ?_
      refine mul_le_mul (mul_le_mul f1 f6 (by positivity) (by positivity)) f5 ?_ (by positivity)
      have : 0 ≤ ∑ 𝔣 ∈ idealsNormLe K (C₅ * ((2 * R₂ : ℤ) : ℝ) ^ finrank ℚ K), T 𝔣 :=
        sum_nonneg fun 𝔣 _ => hT0 𝔣
      positivity
  -- the dyadic decomposition
  set mm : ℕ := ⌊C₆ * Rn / D₁⌋₊ with hmm
  have hD₁0 : 0 < D₁ := by linarith
  have hratio : 1 ≤ C₆ * Rn / D₁ := by
    rw [one_le_div hD₁0]; nlinarith
  have hmm0 : mm ≠ 0 := (Nat.floor_pos.mpr hratio).ne'
  have hmmle : (mm : ℝ) ≤ C₆ * Rn / D₁ := Nat.floor_le (by linarith)
  set J : ℕ := Nat.log 2 mm + 1 with hJ
  have hJgt : C₆ * Rn < 2 ^ J * D₁ := by
    have h1 : mm < 2 ^ J := Nat.lt_pow_succ_log_self (by norm_num) mm
    have h2 : C₆ * Rn / D₁ < (mm : ℝ) + 1 := Nat.lt_floor_add_one _
    have h3 : (mm : ℝ) + 1 ≤ (2 : ℝ) ^ J := by exact_mod_cast h1
    have h4 : C₆ * Rn / D₁ < (2 : ℝ) ^ J := by linarith
    exact (div_lt_iff₀ hD₁0).mp h4
  have hpowle : ∀ j, j < J → (2 : ℝ) ^ j * D₁ ≤ C₆ * Rn := by
    intro j hj
    have h1 : 2 ^ j ≤ mm :=
      (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (Nat.pow_log_le_self 2 hmm0)
    have h2 : (2 : ℝ) ^ j ≤ (mm : ℝ) := by exact_mod_cast h1
    exact (le_div_iff₀ hD₁0).mp (h2.trans hmmle)
  have hJle : (J : ℝ) ≤ cJ * (1 + Real.log R) := by
    have h1 : (2 : ℝ) ^ Nat.log 2 mm ≤ C₆ * Rn := by
      have := hpowle (Nat.log 2 mm) (by omega)
      nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) (Nat.log 2 mm)]
    have h2 : Real.log ((2 : ℝ) ^ Nat.log 2 mm) ≤ Real.log (C₆ * Rn) :=
      Real.log_le_log (by positivity) h1
    rw [Real.log_pow, Real.log_mul (by linarith) (by linarith), hRn, Real.log_pow] at h2
    have h3 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have h4 : (0 : ℝ) ≤ (Nat.log 2 mm : ℝ) := Nat.cast_nonneg _
    have h5 : (Nat.log 2 mm : ℝ) ≤ 2 * (Real.log C₆ + (finrank ℚ K : ℝ) * Real.log R) := by
      nlinarith
    have h6 : (J : ℝ) = (Nat.log 2 mm : ℝ) + 1 := by rw [hJ]; push_cast; ring
    have h7 : (0 : ℝ) ≤ (finrank ℚ K : ℝ) := Nat.cast_nonneg _
    rw [h6, hcJ]
    nlinarith [mul_nonneg hlC₆ hl0]
  have hex : ∀ 𝔪 : Ideal (𝓞 K), ∃ j : ℕ, 𝔪 ∈ M →
      (j < J ∧ 2 ^ j * D₁ ≤ (Ideal.absNorm 𝔪 : ℝ) ∧
        (Ideal.absNorm 𝔪 : ℝ) < 2 ^ (j + 1) * D₁) := by
    intro 𝔪
    by_cases h𝔪 : 𝔪 ∈ M
    · obtain ⟨j, hj⟩ := exists_dyadic J (hM 𝔪 h𝔪).2.1 (lt_of_le_of_lt (hM 𝔪 h𝔪).2.2.1 hJgt)
      exact ⟨j, fun _ => hj⟩
    · exact ⟨0, fun h' => absurd h' h𝔪⟩
  choose idx hidx using hex
  set F : ℕ → ℂ := fun j => ∑ 𝔪 ∈ M.filter (fun 𝔪 => idx 𝔪 = j), ∑ 𝔢 ∈ E, term 𝔪 𝔢 with hF
  have hsplit : ∑ 𝔪 ∈ M, ∑ 𝔢 ∈ E, term 𝔪 𝔢 = ∑ j ∈ range J, F j :=
    (sum_fiberwise_of_maps_to (fun 𝔪 h𝔪 => mem_range.mpr (hidx 𝔪 h𝔪).1) _).symm
  have hFj : ∀ j, j < J → ‖F j‖ ^ 2 ≤ K₁ * Q ^ 2 * X := by
    intro j hj
    have hP : (1 : ℝ) ≤ 2 ^ j * D₁ :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) hD₁
    have hDP : D₁ ≤ 2 ^ j * D₁ := le_mul_of_one_le_left (by linarith) (one_le_pow₀ one_le_two)
    refine hblock (2 ^ j * D₁) hP hDP (hpowle j hj) _ (filter_subset _ _) ?_
    intro 𝔪 h𝔪
    obtain ⟨h𝔪M, hij⟩ := mem_filter.mp h𝔪
    have h1 := hidx 𝔪 h𝔪M
    rw [hij] at h1
    refine ⟨h1.2.1, ?_⟩
    have h2 : (2 : ℝ) ^ (j + 1) * D₁ = 2 * (2 ^ j * D₁) := by rw [pow_succ]; ring
    rw [h2] at h1
    exact h1.2.2.le
  show ‖∑ 𝔪 ∈ M, ∑ 𝔢 ∈ E, term 𝔪 𝔢‖ ^ 2 ≤ _
  rw [hsplit]
  have hKQX : 0 ≤ K₁ * Q ^ 2 * X := by positivity
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  calc ‖∑ j ∈ range J, F j‖ ^ 2 ≤ (∑ j ∈ range J, ‖F j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ ((range J).card : ℝ) * ∑ j ∈ range J, ‖F j‖ ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ (J : ℝ) * ∑ j ∈ range J, K₁ * Q ^ 2 * X := by
        rw [card_range]
        exact mul_le_mul_of_nonneg_left
          (sum_le_sum fun j hj => hFj j (mem_range.mp hj)) hJ0
    _ = (J : ℝ) ^ 2 * (K₁ * Q ^ 2 * X) := by
        rw [sum_const, card_range, nsmul_eq_mul]; ring
    _ ≤ (cJ * (1 + Real.log R)) ^ 2 * (K₁ * Q ^ 2 * X) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hJ0 hJle 2) hKQX
    _ = cJ ^ 2 * K₁ * ((1 + Real.log R) ^ (2 + 2 * NumberField.Units.rank K) * X) := by
        rw [hQ, pow_add, pow_mul']; ring
    _ ≤ Cs * ((1 + Real.log R) ^ (2 + 2 * NumberField.Units.rank K) * X) :=
        mul_le_mul_of_nonneg_right hCs3 (by positivity)
    _ = _ := by rw [hX]; ring

end ManinKP.Kai.TypeII
