module

public import Mathlib
public import TauCeti.Analysis.Fourier.Fejer
import all TauCeti.Analysis.Fourier.Fejer

@[expose] public section

/-! # F5 (step 3, analytic half): exact trigonometric detectors on the circle

For a measurable `S ⊆ ℝ/ℤ` and `N ≥ 1`, the Fejér smoothing

  `fejerSmooth N S θ = ∫_S F_N(θ − u) du`

is a trigonometric polynomial of degree `< N` (`fejerSmooth_eq_sum`, coefficients `fejerCoeff`
of modulus `≤ 1/N` per pair `(i, j)`), takes values in `[0, 1]`, is `≥ 1 − 4/(N δ²)` at every `θ`
whose chord-`δ`-neighbourhood lies in `S` (`one_sub_le_fejerSmooth`) and `≤ 4/(N δ²)` at every
`θ` at chord distance `≥ δ` from `S` (`fejerSmooth_le_of_far`). The chord distance is
`‖e(θ) − e(u)‖ = ‖fourier 1 (θ − u) − 1‖` (`norm_fourier_sub_one`). So
`fejerSmooth N S / (1 − 4/(N δ²))` is an exact finite-character majorant of the indicator of any
set whose chord-`δ`-neighbourhood lies in `S`: no truncation tail.

`exists_fourier_eq_zpow` transfers to unit complex numbers `z` (`fourier m θ = z^m`), which is how
the detectors are evaluated at `z = λ_T(x)`.
-/

namespace ManinKP.Kai

open MeasureTheory AddCircle TauCeti

/-- Fejér smoothing of the indicator of `S ⊆ ℝ/ℤ`. -/
noncomputable def fejerSmooth (N : ℕ) (S : Set UnitAddCircle) (θ : UnitAddCircle) : ℝ :=
  ∫ u in S, fejerKernel N (θ - u) ∂haarAddCircle

/-- The coefficient `N⁻¹ ∫_S e(−m u) du`. -/
noncomputable def fejerCoeff (N : ℕ) (S : Set UnitAddCircle) (m : ℤ) : ℂ :=
  (N : ℂ)⁻¹ * ∫ u in S, fourier (-m) u ∂haarAddCircle

namespace BoxFourier

lemma continuous_fejer_sub (N : ℕ) (θ : UnitAddCircle) :
    Continuous fun u : UnitAddCircle => fejerKernel N (θ - u) :=
  (continuous_fejerKernel N).comp (continuous_const.sub continuous_id)

lemma integrable_fejer_sub (N : ℕ) (θ : UnitAddCircle) :
    Integrable (fun u : UnitAddCircle => fejerKernel N (θ - u)) haarAddCircle :=
  (continuous_fejer_sub N θ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma integral_fejer_sub (N : ℕ) (hN : 0 < N) (θ : UnitAddCircle) :
    ∫ u : UnitAddCircle, fejerKernel N (θ - u) ∂haarAddCircle = 1 := by
  have : (haarAddCircle : Measure UnitAddCircle).IsNegInvariant := inferInstance
  rw [integral_sub_left_eq_self (fun v : UnitAddCircle => fejerKernel N v) haarAddCircle θ]
  exact integral_fejerKernel N hN

lemma setIntegral_fejer_le (N : ℕ) (hN : 0 < N) {S : Set UnitAddCircle} (hS : MeasurableSet S)
    (θ : UnitAddCircle) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ u ∈ S, δ ≤ ‖fourier 1 (θ - u) - 1‖) :
    ∫ u in S, fejerKernel N (θ - u) ∂haarAddCircle ≤ 4 / (N * δ ^ 2) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hpt : ∀ u ∈ S, fejerKernel N (θ - u) ≤ 4 / (N * δ ^ 2) := by
    intro u hu
    have hd := h u hu
    have hne : fourier 1 (θ - u) ≠ 1 := by
      intro he
      rw [he, sub_self, norm_zero] at hd
      linarith
    refine (fejerKernel_le N _ hne).trans ?_
    rw [div_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le hd 2) hNpos.le)
  calc ∫ u in S, fejerKernel N (θ - u) ∂haarAddCircle
      ≤ ∫ _u in S, (4 / (N * δ ^ 2) : ℝ) ∂haarAddCircle :=
        setIntegral_mono_on (integrable_fejer_sub N θ).integrableOn
          (integrable_const _).integrableOn hS hpt
    _ ≤ ∫ _u : UnitAddCircle, (4 / (N * δ ^ 2) : ℝ) ∂haarAddCircle :=
        setIntegral_le_integral (integrable_const _)
          (Filter.Eventually.of_forall fun _ => by positivity)
    _ = 4 / (N * δ ^ 2) := by simp

lemma fourier_sub_arg (n : ℤ) (θ u : UnitAddCircle) :
    fourier n (θ - u) = fourier n θ * fourier (-n) u := by
  rw [sub_eq_add_neg, fourier_apply, fourier_apply, fourier_apply, smul_add, toCircle_add,
    Circle.coe_mul, neg_smul, smul_neg]

end BoxFourier

theorem fejerSmooth_nonneg (N : ℕ) (S : Set UnitAddCircle) (θ : UnitAddCircle) :
    0 ≤ fejerSmooth N S θ :=
  integral_nonneg fun _ => fejerKernel_nonneg N _

theorem fejerSmooth_le_one (N : ℕ) (hN : 0 < N) (S : Set UnitAddCircle) (θ : UnitAddCircle) :
    fejerSmooth N S θ ≤ 1 := by
  unfold fejerSmooth
  exact (setIntegral_le_integral (BoxFourier.integrable_fejer_sub N θ)
    (Filter.Eventually.of_forall fun _ => fejerKernel_nonneg N _)).trans
    (le_of_eq (BoxFourier.integral_fejer_sub N hN θ))

/-- Near-`1` inside: if the chord-`δ`-neighbourhood of `θ` lies in `S`. -/
theorem one_sub_le_fejerSmooth (N : ℕ) (hN : 0 < N) {S : Set UnitAddCircle}
    (hS : MeasurableSet S) (θ : UnitAddCircle) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ u, ‖fourier 1 (θ - u) - 1‖ < δ → u ∈ S) :
    1 - 4 / (N * δ ^ 2) ≤ fejerSmooth N S θ := by
  have hsplit := integral_add_compl hS (BoxFourier.integrable_fejer_sub N θ)
  rw [BoxFourier.integral_fejer_sub N hN θ] at hsplit
  have hc : ∫ u in Sᶜ, fejerKernel N (θ - u) ∂haarAddCircle ≤ 4 / (N * δ ^ 2) :=
    BoxFourier.setIntegral_fejer_le N hN hS.compl θ hδ (fun u hu => by
      by_contra hlt
      exact hu (h u (not_le.1 hlt)))
  unfold fejerSmooth
  linarith

/-- Small outside: if `S` stays at chord distance `≥ δ` from `θ`. -/
theorem fejerSmooth_le_of_far (N : ℕ) (hN : 0 < N) {S : Set UnitAddCircle}
    (hS : MeasurableSet S) (θ : UnitAddCircle) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ u ∈ S, δ ≤ ‖fourier 1 (θ - u) - 1‖) :
    fejerSmooth N S θ ≤ 4 / (N * δ ^ 2) :=
  BoxFourier.setIntegral_fejer_le N hN hS θ hδ h

/-- **`fejerSmooth` is an explicit trigonometric polynomial of degree `< N`.** -/
theorem fejerSmooth_eq_sum (N : ℕ) (S : Set UnitAddCircle) (θ : UnitAddCircle) :
    (fejerSmooth N S θ : ℂ) = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
      fejerCoeff N S ((i : ℤ) - j) * fourier ((i : ℤ) - j) θ := by
  unfold fejerSmooth fejerCoeff
  rw [← integral_complex_ofReal]
  have hint : ∀ m : ℤ, Integrable (fun u : UnitAddCircle => (fourier m u : ℂ))
      ((haarAddCircle : Measure UnitAddCircle).restrict S) := fun m =>
    ((fourier m).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).restrict
  have h1 : ∀ u : UnitAddCircle, ((fejerKernel N (θ - u) : ℝ) : ℂ) =
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        ((N : ℂ)⁻¹ * fourier ((i : ℤ) - j) θ) * fourier (-((i : ℤ) - j)) u := by
    intro u
    rw [ofReal_fejerKernel, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [BoxFourier.fourier_sub_arg]; ring
  simp_rw [h1]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => (hint _).const_mul _))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => (hint _).const_mul _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]; ring

/-- Each coefficient has modulus `≤ 1/N`. -/
theorem norm_fejerCoeff_le (N : ℕ) (S : Set UnitAddCircle) (m : ℤ) :
    ‖fejerCoeff N S m‖ ≤ (N : ℝ)⁻¹ := by
  unfold fejerCoeff
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have h1 : ‖∫ u in S, fourier (-m) u ∂(haarAddCircle : Measure UnitAddCircle)‖ ≤ 1 := by
    calc ‖∫ u in S, fourier (-m) u ∂(haarAddCircle : Measure UnitAddCircle)‖
        ≤ ∫ u in S, ‖fourier (-m) u‖ ∂(haarAddCircle : Measure UnitAddCircle) :=
          norm_integral_le_integral_norm _
      _ = ∫ _u in S, (1 : ℝ) ∂(haarAddCircle : Measure UnitAddCircle) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
          show ‖fourier (-m) u‖ = 1
          rw [fourier_apply, Circle.norm_coe]
      _ ≤ ∫ _u : UnitAddCircle, (1 : ℝ) ∂haarAddCircle :=
          setIntegral_le_integral (integrable_const _)
            (Filter.Eventually.of_forall fun _ => zero_le_one)
      _ = 1 := by simp
  calc (N : ℝ)⁻¹ * ‖∫ u in S, fourier (-m) u ∂(haarAddCircle : Measure UnitAddCircle)‖
      ≤ (N : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (N : ℝ)⁻¹ := mul_one _

/-- The zero-frequency coefficient is `μ(S)/N` (so the `N` diagonal terms sum to `μ(S)`). -/
theorem fejerCoeff_zero (N : ℕ) (S : Set UnitAddCircle) :
    fejerCoeff N S 0 = (N : ℂ)⁻¹ * (((haarAddCircle : Measure UnitAddCircle).real S : ℝ) : ℂ) := by
  unfold fejerCoeff
  congr 1
  have h : ∀ u : UnitAddCircle, (fourier (-0) u : ℂ) = ((1 : ℝ) : ℂ) := fun u => by simp
  simp_rw [h]
  rw [integral_complex_ofReal, setIntegral_const]
  simp

/-- The chord distance: `‖e(θ − u) − 1‖ = ‖e(θ) − e(u)‖`. -/
theorem norm_fourier_sub_one (θ u : UnitAddCircle) :
    ‖fourier 1 (θ - u) - 1‖ = ‖(fourier 1 θ : ℂ) - fourier 1 u‖ := by
  have h1 : (fourier (-1) u : ℂ) * fourier 1 u = 1 := by
    rw [← fourier_add]; simp
  have hn : ‖(fourier (-1) u : ℂ)‖ = 1 := by rw [fourier_apply, Circle.norm_coe]
  have h2 : (fourier 1 (θ - u) : ℂ) - 1 = fourier (-1) u * (fourier 1 θ - fourier 1 u) := by
    rw [BoxFourier.fourier_sub_arg, mul_sub, h1]; ring
  rw [h2, norm_mul, hn, one_mul]

/-- For a unit complex number `z`, `e(m · arg z / 2π) = z^m`. -/
theorem fourier_arg_eq_zpow (z : ℂ) (hz : ‖z‖ = 1) (m : ℤ) :
    (fourier m ((Complex.arg z / (2 * Real.pi) : ℝ) : UnitAddCircle) : ℂ) = z ^ m := by
  rw [fourier_coe_apply]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have e1 : 2 * (Real.pi : ℂ) * Complex.I * m * ((Complex.arg z / (2 * Real.pi) : ℝ) : ℂ) /
      ((1 : ℝ) : ℂ) = (m : ℂ) * ((Complex.arg z : ℂ) * Complex.I) := by
    push_cast
    field_simp
  rw [e1, Complex.exp_int_mul]
  congr 1
  have h := Complex.norm_mul_exp_arg_mul_I z
  rw [hz, Complex.ofReal_one, one_mul] at h
  exact h

/-- Every unit complex number is `e(θ)`, and then `e(mθ) = z^m`. -/
theorem exists_fourier_eq_zpow (z : ℂ) (hz : ‖z‖ = 1) :
    ∃ θ : UnitAddCircle, ∀ m : ℤ, (fourier m θ : ℂ) = z ^ m :=
  ⟨_, fourier_arg_eq_zpow z hz⟩

end ManinKP.Kai
