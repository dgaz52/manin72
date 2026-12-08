module

public import Mathlib.Analysis.MellinInversion
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-!
# F1 (Kai campaign): smooth weights and the Mellin kernel identity

The weight side of the smoothed explicit formula. A `SmoothWeight w b B` is a continuous
`w : ℝ → ℂ` supported in `[1/2, b]` whose Mellin transform `W` satisfies
`‖W(s)‖ ≤ B (1 + |Im s|)⁻⁴` on `0 ≤ Re s ≤ 2`. For such a weight:

* `SmoothWeight.inversion`: `∫ y^{-(2+it)} W(2+it) dt = 2π w(y)` for `y > 0` (Mathlib's Mellin
  inversion);
* `SmoothWeight.kernel_identity`: for `Re z < 2` and `x > 2`,
  `∫ x^{2+it} W(2+it) / (2+it-z) dt = 2π x^z W(z)`.

The second identity is what turns each partial fraction `1/(s - ρ)` of `L'/L` into the term
`x^ρ W(ρ)` of the explicit formula. It is proved by Fubini from `1/(s-z) = ∫_1^∞ v^{z-s-1} dv`, so
no residue calculus is needed.
-/

open Complex MeasureTheory Set Filter Topology Asymptotics
open scoped Real

namespace ManinKP.Kai

/-- Smooth weight: continuous, supported in `[1/2, b]`, with Mellin transform bounded by
`B (1 + |Im s|)⁻⁴` on the strip `0 ≤ Re s ≤ 2`. -/
structure SmoothWeight (w : ℝ → ℂ) (b B : ℝ) : Prop where
  cont : Continuous w
  supp : ∀ y : ℝ, y ∉ Set.Icc (1 / 2) b → w y = 0
  decay : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 2 → ‖mellin w s‖ ≤ B / (1 + |s.im|) ^ 4

/-! ### Elementary helpers -/

theorem cpow_eq_exp {y : ℝ} (hy : 0 < y) (s : ℂ) :
    (y : ℂ) ^ s = Complex.exp ((Real.log y : ℂ) * s) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hy.ne'), Complex.ofReal_log hy.le]

theorem one_add_sq_le_pow_four (t : ℝ) : 1 + t ^ 2 ≤ (1 + |t|) ^ 4 := by
  have ha := abs_nonneg t
  have h2 : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
  rw [h2]
  nlinarith [pow_nonneg ha 2, pow_nonneg ha 3, pow_nonneg ha 4]

theorem sq_mul_one_add_sq_le_pow_four (t : ℝ) :
    (1 + |t|) ^ 2 * (1 + t ^ 2) ≤ (1 + |t|) ^ 4 := by
  have ha := abs_nonneg t
  have h2 : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
  rw [h2]
  nlinarith [pow_nonneg ha 2, pow_nonneg ha 3, pow_nonneg ha 4]

/-- `B / (1+|t|)^4 ≤ B / (1+t²)`. -/
theorem div_pow_four_le {B : ℝ} (hB : 0 ≤ B) (t : ℝ) :
    B / (1 + |t|) ^ 4 ≤ B * (1 + t ^ 2)⁻¹ := by
  rw [← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left hB (by positivity) (one_add_sq_le_pow_four t)

/-- `(1+|t|)^2 · B / (1+|t|)^4 ≤ B / (1+t²)`. -/
theorem sq_mul_div_pow_four_le {B : ℝ} (hB : 0 ≤ B) (t : ℝ) :
    (1 + |t|) ^ 2 * (B / (1 + |t|) ^ 4) ≤ B * (1 + t ^ 2)⁻¹ := by
  have ha := abs_nonneg t
  have h1 : (0 : ℝ) < (1 + |t|) ^ 4 := by positivity
  have h2 : (0 : ℝ) < 1 + t ^ 2 := by positivity
  rw [← div_eq_mul_inv, ← mul_div_assoc, div_le_div_iff₀ h1 h2]
  have := sq_mul_one_add_sq_le_pow_four t
  nlinarith [mul_le_mul_of_nonneg_left this hB]

/-- A continuous function dominated by `A / (1 + t²)` is integrable. -/
theorem integrable_of_le_inv_one_add_sq {f : ℝ → ℂ} (hf : Continuous f) {A : ℝ}
    (h : ∀ t, ‖f t‖ ≤ A * (1 + t ^ 2)⁻¹) : Integrable f :=
  Integrable.mono' (integrable_inv_one_add_sq.const_mul A) hf.aestronglyMeasurable
    (Eventually.of_forall h)

/-- The integral of a function dominated by `A / (1 + t²)` is at most `A π`. -/
theorem norm_integral_le_of_le_inv_one_add_sq {f : ℝ → ℂ} {A : ℝ}
    (h : ∀ t, ‖f t‖ ≤ A * (1 + t ^ 2)⁻¹) : ‖∫ t : ℝ, f t‖ ≤ A * π := by
  have := norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul A)
    (Eventually.of_forall h)
  rwa [integral_const_mul, integral_univ_inv_one_add_sq] at this

theorem continuous_vline (σ : ℂ) : Continuous fun t : ℝ ↦ σ + (t : ℂ) * I := by
  fun_prop

theorem inv_lt_half {x : ℝ} (hx : 2 < x) : x⁻¹ < 1 / 2 := by
  rw [inv_lt_comm₀ (by linarith) (by norm_num)]
  norm_num
  exact hx

theorem inv_cpow_neg {x : ℝ} (hx0 : 0 < x) (z : ℂ) : ((x⁻¹ : ℝ) : ℂ) ^ (-z) = (x : ℂ) ^ z := by
  rw [cpow_eq_exp (inv_pos.mpr hx0), cpow_eq_exp hx0, Real.log_inv, Complex.ofReal_neg]
  congr 1
  ring

theorem norm_cpow_two_line {x : ℝ} (hx0 : 0 < x) (t : ℝ) :
    ‖(x : ℂ) ^ ((2 : ℂ) + t * I)‖ = x ^ (2 : ℝ) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
  simp

namespace SmoothWeight

variable {w : ℝ → ℂ} {b B : ℝ}

theorem B_nonneg (hw : SmoothWeight w b B) : 0 ≤ B := by
  have h := hw.decay 0 (by simp) (by simp)
  simp only [zero_im, abs_zero, add_zero, one_pow, div_one] at h
  exact (norm_nonneg _).trans h

theorem mellinConvergent (hw : SmoothWeight w b B) (s : ℂ) : MellinConvergent w s := by
  have hsupp : Function.support (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • w t) ⊆ Icc (1 / 2) b := by
    intro t ht
    by_contra hmem
    exact ht (by show (t : ℂ) ^ (s - 1) • w t = 0; rw [hw.supp t hmem, smul_zero])
  have hcont : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • w t) (Icc (1 / 2) b) := by
    have h1 : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1)) (Icc (1 / 2) b) := fun t ht ↦ by
      have ht0 : t ≠ 0 := (lt_of_lt_of_le (by norm_num) ht.1).ne'
      exact (Complex.continuousAt_ofReal_cpow_const t (s - 1) (Or.inr ht0)).continuousWithinAt
    exact h1.smul hw.cont.continuousOn
  have hint : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • w t) (Icc (1 / 2) b) :=
    hcont.integrableOn_compact isCompact_Icc
  exact ((integrableOn_iff_integrable_of_support_subset hsupp).mp hint).integrableOn

theorem differentiable_mellin (hw : SmoothWeight w b B) : Differentiable ℂ (mellin w) := by
  intro s
  have htop : w =O[atTop] (fun t : ℝ ↦ t ^ (-(s.re + 1))) := by
    have h0 : w =ᶠ[atTop] fun _ ↦ (0 : ℂ) := by
      filter_upwards [eventually_gt_atTop b] with t ht
      exact hw.supp t (fun h ↦ absurd h.2 (not_le.mpr ht))
    exact h0.trans_isBigO (isBigO_zero _ _)
  have hbot : w =O[𝓝[>] 0] (fun t : ℝ ↦ t ^ (-(s.re - 1))) := by
    have h0 : w =ᶠ[𝓝[>] 0] fun _ ↦ (0 : ℂ) := by
      have h1 : ∀ᶠ t : ℝ in 𝓝 0, t < 1 / 2 := eventually_lt_nhds (by norm_num)
      filter_upwards [h1.filter_mono nhdsWithin_le_nhds] with t ht
      exact hw.supp t (fun h ↦ absurd h.1 (not_le.mpr ht))
    exact h0.trans_isBigO (isBigO_zero _ _)
  exact mellin_differentiableAt_of_isBigO_rpow (hw.cont.locallyIntegrable.locallyIntegrableOn _)
    htop (by linarith) hbot (by linarith)

theorem continuous_mellin_vline (hw : SmoothWeight w b B) (σ : ℂ) :
    Continuous fun t : ℝ ↦ mellin w (σ + t * I) :=
  hw.differentiable_mellin.continuous.comp (continuous_vline σ)

/-- Decay on a vertical line in the strip. -/
theorem norm_mellin_le (hw : SmoothWeight w b B) {s : ℂ} (h0 : 0 ≤ s.re) (h2 : s.re ≤ 2) :
    ‖mellin w s‖ ≤ B * (1 + s.im ^ 2)⁻¹ :=
  (hw.decay s h0 h2).trans (div_pow_four_le hw.B_nonneg _)

theorem norm_mellin_line_le (hw : SmoothWeight w b B) (t : ℝ) :
    ‖mellin w (2 + t * I)‖ ≤ B * (1 + t ^ 2)⁻¹ := by
  have h := hw.norm_mellin_le (s := 2 + t * I) (by simp) (by simp)
  simpa using h

theorem integrable_vertical (hw : SmoothWeight w b B) :
    Integrable (fun t : ℝ ↦ mellin w (2 + t * I)) :=
  integrable_of_le_inv_one_add_sq (hw.continuous_mellin_vline 2) hw.norm_mellin_line_le

/-- **Mellin inversion** on the line `Re s = 2`. -/
theorem inversion (hw : SmoothWeight w b B) {y : ℝ} (hy : 0 < y) :
    ∫ t : ℝ, (y : ℂ) ^ (-((2 : ℂ) + t * I)) * mellin w (2 + t * I) = 2 * π * w y := by
  have hvi : Complex.VerticalIntegrable (mellin w) 2 := by
    unfold Complex.VerticalIntegrable
    simpa using hw.integrable_vertical
  have h := mellinInv_mellin_eq 2 w hy (hw.mellinConvergent _) hvi hw.cont.continuousAt
  simp only [mellinInv, Complex.ofReal_ofNat, smul_eq_mul, Complex.real_smul] at h
  generalize (∫ t : ℝ, (y : ℂ) ^ (-((2 : ℂ) + t * I)) * mellin w (2 + t * I)) = J at h ⊢
  rw [← h]
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

/-! ### The kernel `x^{2+it} W(2+it)` on the line `Re s = 2` -/

theorem continuous_kernel (hw : SmoothWeight w b B) {x : ℝ} (hx0 : 0 < x) :
    Continuous fun t : ℝ ↦ (x : ℂ) ^ ((2 : ℂ) + t * I) * mellin w (2 + t * I) := by
  have h1 : Continuous fun t : ℝ ↦ (x : ℂ) ^ ((2 : ℂ) + t * I) :=
    (continuous_vline 2).const_cpow (Or.inl (by exact_mod_cast hx0.ne'))
  exact h1.mul (hw.continuous_mellin_vline 2)

theorem norm_kernel_le (hw : SmoothWeight w b B) {x : ℝ} (hx0 : 0 < x) (t : ℝ) :
    ‖(x : ℂ) ^ ((2 : ℂ) + t * I) * mellin w (2 + t * I)‖ ≤ x ^ (2 : ℝ) * (B / (1 + |t|) ^ 4) := by
  rw [norm_mul, norm_cpow_two_line hx0]
  have h := hw.decay (2 + t * I) (by simp) (by simp)
  have him : ((2 : ℂ) + (t : ℂ) * I).im = t := by simp
  rw [him] at h
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem norm_kernel_le' (hw : SmoothWeight w b B) {x : ℝ} (hx0 : 0 < x) (t : ℝ) :
    ‖(x : ℂ) ^ ((2 : ℂ) + t * I) * mellin w (2 + t * I)‖ ≤ x ^ (2 : ℝ) * B * (1 + t ^ 2)⁻¹ := by
  refine (hw.norm_kernel_le hx0 t).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (div_pow_four_le hw.B_nonneg t) (by positivity)

theorem integrable_kernel (hw : SmoothWeight w b B) {x : ℝ} (hx0 : 0 < x) :
    Integrable fun t : ℝ ↦ (x : ℂ) ^ ((2 : ℂ) + t * I) * mellin w (2 + t * I) :=
  integrable_of_le_inv_one_add_sq (hw.continuous_kernel hx0) (hw.norm_kernel_le' hx0)

/-- The constant term of the explicit formula vanishes: `∫ x^{2+it} W(2+it) dt = 2π w(1/x) = 0`. -/
theorem integral_kernel_eq_zero (hw : SmoothWeight w b B) {x : ℝ} (hx : 2 < x) :
    ∫ t : ℝ, (x : ℂ) ^ ((2 : ℂ) + t * I) * mellin w (2 + t * I) = 0 := by
  have hx0 : 0 < x := by linarith
  have h := hw.inversion (inv_pos.mpr hx0)
  rw [hw.supp _ (fun h ↦ absurd h.1 (not_le.mpr (inv_lt_half hx))), mul_zero] at h
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  show (x : ℂ) ^ ((2 : ℂ) + t * I) * mellin w (2 + t * I) =
    ((x⁻¹ : ℝ) : ℂ) ^ (-((2 : ℂ) + t * I)) * mellin w (2 + t * I)
  rw [inv_cpow_neg hx0]

theorem integrable_kernel_inv (hw : SmoothWeight w b B) {x : ℝ} (hx0 : 0 < x) {z : ℂ}
    (hz : z.re < 2) :
    Integrable fun t : ℝ ↦
      (x : ℂ) ^ ((2 : ℂ) + t * I) * mellin w (2 + t * I) * ((2 : ℂ) + t * I - z)⁻¹ := by
  have hne : ∀ t : ℝ, (2 : ℂ) + t * I - z ≠ 0 := fun t h ↦ by
    have h' := congrArg Complex.re h
    simp at h'
    linarith
  have hc : Continuous fun t : ℝ ↦ ((2 : ℂ) + t * I - z)⁻¹ :=
    ((continuous_vline 2).sub continuous_const).inv₀ hne
  refine integrable_of_le_inv_one_add_sq ((hw.continuous_kernel hx0).mul hc)
    (A := x ^ (2 : ℝ) * B * (2 - z.re)⁻¹) fun t ↦ ?_
  rw [norm_mul, norm_inv]
  have h1 := hw.norm_kernel_le' hx0 t
  have h2 : 2 - z.re ≤ ‖(2 : ℂ) + t * I - z‖ := by
    have h' := Complex.re_le_norm ((2 : ℂ) + t * I - z)
    have e : ((2 : ℂ) + t * I - z).re = 2 - z.re := by simp
    rwa [e] at h'
  have h3 : ‖(2 : ℂ) + t * I - z‖⁻¹ ≤ (2 - z.re)⁻¹ := inv_anti₀ (by linarith) h2
  calc ‖(x : ℂ) ^ ((2 : ℂ) + t * I) * mellin w (2 + t * I)‖ * ‖(2 : ℂ) + t * I - z‖⁻¹
      ≤ (x ^ (2 : ℝ) * B * (1 + t ^ 2)⁻¹) * (2 - z.re)⁻¹ :=
        mul_le_mul h1 h3 (by positivity) ((norm_nonneg _).trans h1)
    _ = x ^ (2 : ℝ) * B * (2 - z.re)⁻¹ * (1 + t ^ 2)⁻¹ := by ring

/-- The partial fraction as a Mellin integral: `1/(s - z) = ∫_1^∞ v^{z-s-1} dv` for `Re z < Re s`. -/
theorem inv_sub_eq_integral {s z : ℂ} (h : z.re < s.re) :
    (s - z)⁻¹ = ∫ v : ℝ in Ioi 1, Complex.exp ((Real.log v : ℂ) * (z - s - 1)) := by
  have hcongr : ∫ v : ℝ in Ioi 1, Complex.exp ((Real.log v : ℂ) * (z - s - 1)) =
      ∫ v : ℝ in Ioi 1, (v : ℂ) ^ (z - s - 1) :=
    setIntegral_congr_fun measurableSet_Ioi fun v hv ↦
      (cpow_eq_exp (lt_trans one_pos hv) _).symm
  have ha : (z - s - 1).re < -1 := by simp; linarith
  rw [hcongr, integral_Ioi_cpow_of_lt ha one_pos, Complex.ofReal_one, Complex.one_cpow]
  have e : z - s - 1 + 1 = -(s - z) := by ring
  rw [e, neg_div_neg_eq, one_div]

/-- **Kernel identity.** For `Re z < 2` and `x > 2`:
`∫ x^{2+it} W(2+it) / (2+it-z) dt = 2π x^z W(z)`. -/
theorem kernel_identity (hw : SmoothWeight w b B) {x : ℝ} (hx : 2 < x) {z : ℂ} (hz : z.re < 2) :
    ∫ t : ℝ, (x : ℂ) ^ ((2 : ℂ) + t * I) * mellin w (2 + t * I) * ((2 : ℂ) + t * I - z)⁻¹ =
      2 * π * ((x : ℂ) ^ z * mellin w z) := by
  have hx0 : 0 < x := by linarith
  set ℓ : ℂ := (Real.log x : ℂ) with hℓ
  -- the two-variable integrand
  set f : ℝ → ℝ → ℂ := fun t v ↦
    Complex.exp (ℓ * (2 + t * I)) * mellin w (2 + t * I) *
      Complex.exp ((Real.log v : ℂ) * (z - (2 + t * I) - 1)) with hf
  -- Step 1: the left side is the iterated integral
  have hstep1 : ∀ t : ℝ,
      (x : ℂ) ^ ((2 : ℂ) + t * I) * mellin w (2 + t * I) * ((2 : ℂ) + t * I - z)⁻¹ =
        ∫ v : ℝ in Ioi 1, f t v := by
    intro t
    rw [inv_sub_eq_integral (s := 2 + t * I) (z := z) (by simpa using hz), cpow_eq_exp hx0,
      ← integral_const_mul]
  -- Step 2: integrability on the product
  have hWm : Measurable fun p : ℝ × ℝ ↦ mellin w (2 + (p.1 : ℂ) * I) :=
    (hw.continuous_mellin_vline 2).measurable.comp measurable_fst
  have hfm : Measurable (Function.uncurry f) := by
    have h1 : Measurable fun p : ℝ × ℝ ↦ Complex.exp (ℓ * (2 + (p.1 : ℂ) * I)) := by fun_prop
    have h3 : Measurable fun p : ℝ × ℝ ↦
        Complex.exp ((Real.log p.2 : ℂ) * (z - (2 + (p.1 : ℂ) * I) - 1)) := by fun_prop
    exact (h1.mul hWm).mul h3
  have hmeas : (volume : Measure ℝ).prod (volume.restrict (Ioi (1 : ℝ))) =
      ((volume : Measure ℝ).prod volume).restrict (univ ×ˢ Ioi (1 : ℝ)) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hint : Integrable (Function.uncurry f)
      ((volume : Measure ℝ).prod (volume.restrict (Ioi (1 : ℝ)))) := by
    have hg1 : Integrable (fun t : ℝ ↦ x ^ (2 : ℝ) * (B * (1 + t ^ 2)⁻¹)) :=
      (integrable_inv_one_add_sq.const_mul B).const_mul _
    have hg2 : Integrable (fun v : ℝ ↦ v ^ (z.re - 3)) (volume.restrict (Ioi (1 : ℝ))) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
    refine Integrable.mono' (hg1.mul_prod hg2) hfm.aestronglyMeasurable ?_
    rw [hmeas, ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ioi)]
    refine Eventually.of_forall fun p hp ↦ ?_
    have hv : 0 < p.2 := lt_trans one_pos hp.2
    simp only [Function.uncurry, hf, norm_mul, Complex.norm_exp]
    have e1 : (ℓ * (2 + (p.1 : ℂ) * I)).re = Real.log x * 2 := by simp [hℓ]
    have e3 : ((Real.log p.2 : ℂ) * (z - (2 + (p.1 : ℂ) * I) - 1)).re =
        Real.log p.2 * (z.re - 3) := by
      have e : (z - (2 + (p.1 : ℂ) * I) - 1).re = z.re - 3 := by
        simp only [Complex.sub_re, Complex.add_re, Complex.re_ofNat, Complex.mul_re,
          Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.one_re]
        ring
      rw [Complex.re_ofReal_mul, e]
    rw [e1, e3]
    have h1 : Real.exp (Real.log x * 2) = x ^ (2 : ℝ) := by
      rw [Real.rpow_def_of_pos hx0]
    have h3 : Real.exp (Real.log p.2 * (z.re - 3)) = p.2 ^ (z.re - 3) := by
      rw [Real.rpow_def_of_pos hv]
    rw [h1, h3]
    have hW := hw.norm_mellin_line_le p.1
    have hx2 : (0 : ℝ) ≤ x ^ (2 : ℝ) := by positivity
    have hv3 : (0 : ℝ) ≤ p.2 ^ (z.re - 3) := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW hx2) hv3
  -- Step 3: the inner integral in `t`
  have hstep3 : ∀ v : ℝ, v ∈ Ioi (1 : ℝ) →
      ∫ t : ℝ, f t v =
        Complex.exp ((Real.log v : ℂ) * (z - 1)) * (2 * π * w (x⁻¹ * v)) := by
    intro v hv
    have hv0 : 0 < v := lt_trans one_pos hv
    have hy : 0 < x⁻¹ * v := by positivity
    rw [← hw.inversion hy, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    simp only [hf]
    rw [cpow_eq_exp hy, Real.log_mul (inv_ne_zero hx0.ne') hv0.ne', Real.log_inv,
      Complex.ofReal_add, Complex.ofReal_neg, ← hℓ]
    have e : Complex.exp (ℓ * (2 + (t : ℂ) * I)) *
        Complex.exp ((Real.log v : ℂ) * (z - (2 + (t : ℂ) * I) - 1)) =
        Complex.exp ((Real.log v : ℂ) * (z - 1)) *
          Complex.exp ((-ℓ + (Real.log v : ℂ)) * -(2 + (t : ℂ) * I)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      ring
    rw [mul_right_comm, e]
    ring
  -- Step 4: the outer integral in `v` is a Mellin transform
  have hstep4 : ∫ v : ℝ in Ioi 1, Complex.exp ((Real.log v : ℂ) * (z - 1)) *
      (2 * π * w (x⁻¹ * v)) = 2 * π * ((x : ℂ) ^ z * mellin w z) := by
    have hmel := mellin_comp_mul_left w z (inv_pos.mpr hx0)
    have hxz : ((x⁻¹ : ℝ) : ℂ) ^ (-z) = (x : ℂ) ^ z := by
      rw [cpow_eq_exp (inv_pos.mpr hx0), cpow_eq_exp hx0, Real.log_inv, Complex.ofReal_neg]
      congr 1
      ring
    rw [hxz, smul_eq_mul] at hmel
    rw [← hmel]
    unfold mellin
    have hsub : ∫ v : ℝ in Ioi 0, (v : ℂ) ^ (z - 1) • w (x⁻¹ * v) =
        ∫ v : ℝ in Ioi 1, (v : ℂ) ^ (z - 1) • w (x⁻¹ * v) := by
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
        (Ioi_subset_Ioi zero_le_one) fun v hv ↦ ?_
      have hv0 : 0 < v := hv.1
      have hv1 : v ≤ 1 := not_lt.mp hv.2
      have hlt : x⁻¹ * v < 1 / 2 := by
        have hxi : x⁻¹ < 1 / 2 := inv_lt_half hx
        have hxi0 : 0 < x⁻¹ := inv_pos.mpr hx0
        nlinarith
      rw [hw.supp _ (fun h ↦ absurd h.1 (not_le.mpr hlt)), smul_zero]
    rw [hsub, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
    have hv0 : 0 < v := lt_trans one_pos hv
    simp only [smul_eq_mul]
    rw [cpow_eq_exp hv0]
    ring
  -- assemble
  calc ∫ t : ℝ, (x : ℂ) ^ ((2 : ℂ) + t * I) * mellin w (2 + t * I) * ((2 : ℂ) + t * I - z)⁻¹
      = ∫ t : ℝ, ∫ v : ℝ in Ioi 1, f t v := integral_congr_ae (Eventually.of_forall hstep1)
    _ = ∫ v : ℝ in Ioi 1, ∫ t : ℝ, f t v := integral_integral_swap hint
    _ = ∫ v : ℝ in Ioi 1, Complex.exp ((Real.log v : ℂ) * (z - 1)) * (2 * π * w (x⁻¹ * v)) :=
        setIntegral_congr_fun measurableSet_Ioi hstep3
    _ = 2 * π * ((x : ℂ) ^ z * mellin w z) := hstep4

end SmoothWeight

end ManinKP.Kai
