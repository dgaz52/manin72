module

public import Mathproof.Manin72Full.Kai.ExplicitFormulaShift
public import Mathproof.Manin72Full.Kai.ZeroFreeLocal

@[expose] public section

/-!
# F1 (Kai campaign): the smoothed explicit formula, abstract form

For every `AnalyticLFunctionData` record `d` with K1's `StandardL d` and `ShiftBound d H`
(arbitrary gamma shifts of nonnegative real part and height `≤ H`), every coefficient sequence
`lam` of `-L'/L` on the line `Re s = 2`, and every `SmoothWeight w b B`:

* `explicit_formula_exact`: for `x > 2`,
  `Σ_n lam(n) w(n/x) = Σ_p m_p x^p W(p) - Σ_ρ m(ρ) x^ρ W(ρ) + R`, `|R| ≤ C deg log(H+5) B √x`,
  where `p` runs over the recorded poles, `ρ` over the zeros of the entire completion, and the
  zero sum converges absolutely (`HasSum`).
* `explicit_formula_error`: with a finite exceptional set `E` and a zero-free width `η` up to
  height `T`, the sum is `poles - Σ_{ρ ∈ E} + O(B · lcond · x · (x^{-η} + 1/(1+T)))`.
* `explicit_formula_sqrtLog`: with a de la Vallée Poussin region `1 - β ≥ c₀/(Q + D log(2|γ|+H+5))`
  off `E`, the error is `O(B · lcond · x · exp(-c √log x))`, `c = min(1/2, c₀/(1+2D))`, as soon as
  `Q + D log(H+5) ≤ √log x`.

## Proof

Everything happens on the line `Re s = 2`. There
`-L'/L = polarPart + ½ log N + γ'/γ - Λ'/Λ` (K1), and PaperLib's Hadamard difference formula gives
`Λ'/Λ(s) - Λ'/Λ(2) = Σ_ρ m(ρ) (1/(s-ρ) - 1/(2-ρ))` with absolute convergence. Integrating against
`x^s W(s)`, each partial fraction `1/(s-z)` becomes `x^z W(z)` (`SmoothWeight.kernel_identity`)
and each constant becomes `w(1/x) = 0`. The sum over zeros and the integral are exchanged by
dominated convergence, using only `Σ_ρ m(ρ) Re 1/(2-ρ) = Re Λ'/Λ(2) < ∞`. The gamma term is moved to
`Re s = 1/2`, where `γ'/γ` is still holomorphic and bounded by K1's uniform Stirling bound because
all shifts have `Re ≥ 0`; it contributes `O(√x)`. No contour crosses a zero and nothing is done to
the left of `Re s = 1/2`, so trivial zeros and gamma poles never enter.
-/

open Complex MeasureTheory Set Filter Topology
open TauCeti.LFunctions PaperLib.LSeries
open scoped Real

namespace ManinKP.Kai

/-- `log N + deg · log(H + 5) + Σ_p m_p + M`: the size of the record in the error term. -/
noncomputable def lcond (d : AnalyticLFunctionData) (H M : ℝ) : ℝ :=
  Real.log ((d.conductor : ℕ) : ℝ) + (d.degree : ℝ) * Real.log (H + 5) + polarDeg d + M

/-- The pole main term `Σ_p m_p x^p W(p)`. -/
noncomputable def poleTerm (d : AnalyticLFunctionData) (w : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑ p ∈ d.polarOrder.support, (d.polarOrder p : ℂ) * (x : ℂ) ^ p * mellin w p

theorem lcond_nonneg (d : AnalyticLFunctionData) {H M : ℝ} (hH0 : 0 ≤ H) (hM : 0 ≤ M) :
    0 ≤ lcond d H M := by
  have h1 := log_conductor_nonneg d
  have h2 := polarDeg_nonneg d
  have h3 : 0 ≤ (d.degree : ℝ) * Real.log (H + 5) :=
    mul_nonneg (Nat.cast_nonneg _) (by have := one_le_log_add_five hH0; linarith)
  unfold lcond
  linarith

/-! ### Elementary inequalities -/

theorem vline_re (σ t : ℝ) : ((σ : ℂ) + (t : ℂ) * I).re = σ := by simp

theorem vline_im (σ t : ℝ) : ((σ : ℂ) + (t : ℂ) * I).im = t := by simp

theorem two_line_re (t : ℝ) : ((2 : ℂ) + (t : ℂ) * I).re = 2 := by simp

theorem two_line_im (t : ℝ) : ((2 : ℂ) + (t : ℂ) * I).im = t := by simp

theorem differentiableAt_logDeriv {f : ℂ → ℂ} {s : ℂ} (hA : AnalyticAt ℂ f s) (hne : f s ≠ 0) :
    DifferentiableAt ℂ (logDeriv f) s := by
  show DifferentiableAt ℂ (fun z ↦ deriv f z / f z) s
  exact hA.deriv.differentiableAt.div hA.differentiableAt hne

theorem log_shift_le {H : ℝ} (hH0 : 0 ≤ H) (t : ℝ) :
    Real.log (|t| + H + 5) ≤ Real.log (H + 5) * (1 + |t|) := by
  have ha := abs_nonneg t
  have h5 : 1 ≤ Real.log (H + 5) := one_le_log_add_five hH0
  have hpos : (0 : ℝ) < |t| + H + 5 := by linarith
  have hpos1 : (0 : ℝ) < H + 5 := by linarith
  have hpos2 : (0 : ℝ) < 1 + |t| := by linarith
  have h1 : |t| + H + 5 ≤ (H + 5) * (1 + |t|) := by nlinarith
  have h2 : Real.log (|t| + H + 5) ≤ Real.log ((H + 5) * (1 + |t|)) := Real.log_le_log hpos h1
  rw [Real.log_mul hpos1.ne' hpos2.ne'] at h2
  have h3 : Real.log (1 + |t|) ≤ |t| := by
    have := Real.log_le_sub_one_of_pos hpos2
    linarith
  have h4 : |t| ≤ Real.log (H + 5) * |t| := by nlinarith
  linarith

theorem one_add_mul_div_pow_four_le {B : ℝ} (hB : 0 ≤ B) (t : ℝ) :
    (1 + |t|) * (B / (1 + |t|) ^ 4) ≤ B * (1 + t ^ 2)⁻¹ := by
  have ha := abs_nonneg t
  have h1 : (1 + |t|) ≤ (1 + |t|) ^ 2 := by nlinarith
  have h2 : 0 ≤ B / (1 + |t|) ^ 4 := by positivity
  exact (mul_le_mul_of_nonneg_right h1 h2).trans (sq_mul_div_pow_four_le hB t)

/-- `|1/(2+it-ρ) - 1/(2-ρ)| ≤ (1+|t|)² Re 1/(2-ρ)` for `Re ρ ≤ 1`. -/
theorem norm_inv_sub_inv_le_sq {ρ : ℂ} (hβ : ρ.re ≤ 1) (t : ℝ) :
    ‖((2 : ℂ) + t * I - ρ)⁻¹ - (2 - ρ)⁻¹‖ ≤ (1 + |t|) ^ 2 * ((2 - ρ)⁻¹).re := by
  have ha := abs_nonneg t
  have hv : (2 : ℂ) + t * I - ρ = (2 - ρ) + t * I := by ring
  rw [hv]
  generalize hu : (2 : ℂ) - ρ = u
  have hure : 1 ≤ u.re := by
    rw [← hu]
    simp only [Complex.sub_re, Complex.re_ofNat]
    linarith
  have hvre : 1 ≤ (u + (t : ℂ) * I).re := by
    have e : (u + (t : ℂ) * I).re = u.re := by simp
    rw [e]; exact hure
  have hun : 1 ≤ ‖u‖ := hure.trans (Complex.re_le_norm u)
  have hvn : 1 ≤ ‖u + (t : ℂ) * I‖ := hvre.trans (Complex.re_le_norm _)
  have hp : 0 < ‖u‖ := by linarith
  have hq : 0 < ‖u + (t : ℂ) * I‖ := by linarith
  have hu0 : u ≠ 0 := norm_pos_iff.mp hp
  have hv0 : u + (t : ℂ) * I ≠ 0 := norm_pos_iff.mp hq
  have hnt : ‖(t : ℂ) * I‖ = |t| := by
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
  have hsub : u - (u + (t : ℂ) * I) = -((t : ℂ) * I) := by ring
  have hnorm : ‖(u + (t : ℂ) * I)⁻¹ - u⁻¹‖ = |t| / (‖u + (t : ℂ) * I‖ * ‖u‖) := by
    rw [inv_sub_inv hv0 hu0, hsub, norm_div, norm_neg, hnt, norm_mul]
  have hre : 1 / ‖u‖ ^ 2 ≤ (u⁻¹).re := by
    rw [Complex.inv_re, Complex.normSq_eq_norm_sq]
    exact div_le_div_of_nonneg_right hure (by positivity)
  have htri : ‖u‖ ≤ ‖u + (t : ℂ) * I‖ + |t| := by
    have h := norm_sub_le (u + (t : ℂ) * I) ((t : ℂ) * I)
    have e : u + (t : ℂ) * I - (t : ℂ) * I = u := by ring
    rw [e, hnt] at h
    exact h
  rw [hnorm]
  generalize ‖u + (t : ℂ) * I‖ = q at hvn hq htri ⊢
  generalize ‖u‖ = p at hun hp htri hre ⊢
  have key : |t| * p ≤ (1 + |t|) ^ 2 * q := by
    have h1 : |t| * p ≤ |t| * (q + |t|) := mul_le_mul_of_nonneg_left htri ha
    have h2 : 0 ≤ |t| * |t| * (q - 1) := mul_nonneg (mul_nonneg ha ha) (by linarith)
    have h3 : 0 ≤ |t| * q := mul_nonneg ha hq.le
    nlinarith
  have hfin : |t| / (q * p) ≤ (1 + |t|) ^ 2 * (1 / p ^ 2) := by
    rw [div_le_iff₀ (mul_pos hq hp)]
    have e : (1 + |t|) ^ 2 * (1 / p ^ 2) * (q * p) = (1 + |t|) ^ 2 * q / p := by
      rw [eq_div_iff hp.ne', pow_two p, one_div, mul_inv]
      have hpp : p⁻¹ * p = 1 := inv_mul_cancel₀ hp.ne'
      calc (1 + |t|) ^ 2 * (p⁻¹ * p⁻¹) * (q * p) * p
          = (1 + |t|) ^ 2 * q * (p⁻¹ * p) * (p⁻¹ * p) := by ring
        _ = (1 + |t|) ^ 2 * q := by rw [hpp, mul_one, mul_one]
    rw [e, le_div_iff₀ hp]
    exact key
  exact hfin.trans (mul_le_mul_of_nonneg_left hre (by positivity))

/-- `1/(1+|γ|)² ≤ 4 Re 1/(2-ρ)` for `0 ≤ Re ρ ≤ 1`. -/
theorem inv_one_add_sq_le_four_re {ρ : ℂ} (h0 : 0 ≤ ρ.re) (h1 : ρ.re ≤ 1) :
    1 / (1 + |ρ.im|) ^ 2 ≤ 4 * ((2 - ρ)⁻¹).re := by
  have ha := abs_nonneg ρ.im
  have hre : ((2 : ℂ) - ρ).re = 2 - ρ.re := by simp
  have him : ((2 : ℂ) - ρ).im = -ρ.im := by simp
  rw [Complex.inv_re, Complex.normSq_apply, hre, him]
  have hden : 0 < (2 - ρ.re) * (2 - ρ.re) + -ρ.im * -ρ.im := by nlinarith
  have hq : (0 : ℝ) < (1 + |ρ.im|) ^ 2 := by positivity
  rw [← mul_div_assoc, div_le_div_iff₀ hq hden]
  nlinarith [sq_abs ρ.im, sq_nonneg |ρ.im|, mul_nonneg (show 0 ≤ 1 - ρ.re by linarith)
    (sq_nonneg (1 + |ρ.im|)), mul_nonneg h0 (show 0 ≤ 4 - ρ.re by linarith)]

/-! ### The gamma term -/

/-- The gamma term of the explicit formula: continuity and growth of `γ'/γ` on `Re s = 2`, and the
`√x` bound for its contribution, obtained by moving the line to `Re s = 1/2`. -/
theorem gamma_term_bound :
    ∃ C > (0 : ℝ), ∀ (d : AnalyticLFunctionData) (H : ℝ), ShiftBound d H → 0 ≤ H →
      ∀ (w : ℝ → ℂ) (b B : ℝ), SmoothWeight w b B → ∀ x : ℝ, 1 ≤ x →
        (Continuous fun t : ℝ ↦ logDeriv d.gammaFactor (2 + t * I)) ∧
        (∀ t : ℝ, ‖logDeriv d.gammaFactor (2 + t * I)‖ ≤
          C * (d.degree : ℝ) * Real.log (H + 5) * (1 + |t|)) ∧
        ‖∫ t : ℝ, logDeriv d.gammaFactor (2 + t * I) *
            ((x : ℂ) ^ ((2 : ℂ) + t * I) * mellin w (2 + t * I))‖ ≤
          C * (d.degree : ℝ) * Real.log (H + 5) * B * Real.sqrt x * π := by
  obtain ⟨C₀, hC₀, hγb⟩ := norm_logDeriv_gammaFactor_le_shift
  refine ⟨C₀, hC₀, fun d H hH hH0 w b B hw x hx1 ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have hxne : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
  have hB := hw.B_nonneg
  have hL0 : 0 ≤ Real.log (H + 5) := by have := one_le_log_add_five hH0; linarith
  have hdeg : (0 : ℝ) ≤ (d.degree : ℝ) := Nat.cast_nonneg _
  set c : ℝ := C₀ * (d.degree : ℝ) * Real.log (H + 5) with hc
  have hc0 : 0 ≤ c := mul_nonneg (mul_nonneg hC₀.le hdeg) hL0
  have hdiffγ : ∀ s : ℂ, 0 < s.re → DifferentiableAt ℂ (logDeriv d.gammaFactor) s := fun s hs ↦
    differentiableAt_logDeriv (d.analyticAt_gammaFactor (gammaFactor_ne_zero_of_shiftBound hH hs))
      (gammaFactor_ne_zero_of_shiftBound hH hs)
  have hγ1 : ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 2 →
      ‖logDeriv d.gammaFactor s‖ ≤ c * (1 + |s.im|) := by
    intro s h1 h2
    refine (hγb d H hH hH0 s h1 h2).trans ?_
    rw [hc, mul_assoc (C₀ * (d.degree : ℝ))]
    exact mul_le_mul_of_nonneg_left (log_shift_le hH0 s.im) (mul_nonneg hC₀.le hdeg)
  set f : ℂ → ℂ := fun s ↦ logDeriv d.gammaFactor s * ((x : ℂ) ^ s * mellin w s) with hf
  have hfb : ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 2 →
      ‖f s‖ ≤ c * B * x ^ s.re * (1 + s.im ^ 2)⁻¹ := by
    intro s h1 h2
    have hnorm : ‖f s‖ = ‖logDeriv d.gammaFactor s‖ * (x ^ s.re * ‖mellin w s‖) := by
      simp only [hf, norm_mul]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    rw [hnorm]
    have hW := hw.decay s (by linarith) h2
    have hG := hγ1 s h1 h2
    have hxr : 0 ≤ x ^ s.re := Real.rpow_nonneg hx0.le _
    have hK := one_add_mul_div_pow_four_le hB s.im
    have ha := abs_nonneg s.im
    calc ‖logDeriv d.gammaFactor s‖ * (x ^ s.re * ‖mellin w s‖)
        ≤ (c * (1 + |s.im|)) * (x ^ s.re * (B / (1 + |s.im|) ^ 4)) :=
          mul_le_mul hG (mul_le_mul_of_nonneg_left hW hxr)
            (mul_nonneg hxr (norm_nonneg _)) (mul_nonneg hc0 (by linarith))
      _ = c * x ^ s.re * ((1 + |s.im|) * (B / (1 + |s.im|) ^ 4)) := by ring
      _ ≤ c * x ^ s.re * (B * (1 + s.im ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hK (mul_nonneg hc0 hxr)
      _ = c * B * x ^ s.re * (1 + s.im ^ 2)⁻¹ := by ring
  have hfd : DifferentiableOn ℂ f {s : ℂ | (1 / 2 : ℝ) ≤ s.re ∧ s.re ≤ (2 : ℝ)} := fun s hs ↦
    ((hdiffγ s (by linarith [hs.1])).mul
      ((differentiableAt_id.const_cpow (Or.inl hxne)).mul
        (hw.differentiable_mellin s))).differentiableWithinAt
  have hshift := integral_vline_eq_of_bound (f := f) (a := 1 / 2) (b := 2)
    (A := c * B * x ^ (2 : ℝ)) (by norm_num) hfd
    (fun s h1 h2 ↦ (hfb s h1 h2).trans (by
      have h := Real.rpow_le_rpow_of_exponent_le hx1 h2
      have hinv : 0 ≤ (1 + s.im ^ 2)⁻¹ := by positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (mul_nonneg hc0 hB)) hinv))
  have e2 : ((2 : ℝ) : ℂ) = 2 := by norm_num
  rw [e2] at hshift
  refine ⟨?_, ?_, ?_⟩
  · have hco : ContinuousOn (logDeriv d.gammaFactor) {s : ℂ | 0 < s.re} := fun s hs ↦
      (hdiffγ s hs).continuousAt.continuousWithinAt
    exact hco.comp_continuous (continuous_vline 2) fun t ↦ by
      show 0 < ((2 : ℂ) + (t : ℂ) * I).re
      rw [two_line_re]; norm_num
  · intro t
    have h := hγ1 (2 + t * I) (by rw [two_line_re]; norm_num) (by rw [two_line_re])
    rwa [two_line_im] at h
  · have hgoal : ∫ t : ℝ, logDeriv d.gammaFactor (2 + t * I) *
        ((x : ℂ) ^ ((2 : ℂ) + t * I) * mellin w (2 + t * I)) =
        ∫ t : ℝ, f (((1 / 2 : ℝ) : ℂ) + t * I) := hshift.symm
    rw [hgoal]
    have hbd : ∀ t : ℝ, ‖f (((1 / 2 : ℝ) : ℂ) + t * I)‖ ≤ (c * B * Real.sqrt x) * (1 + t ^ 2)⁻¹ := by
      intro t
      have h := hfb (((1 / 2 : ℝ) : ℂ) + t * I) (by rw [vline_re]) (by rw [vline_re]; norm_num)
      rw [vline_re, vline_im, ← Real.sqrt_eq_rpow] at h
      exact h
    exact norm_integral_le_of_le_inv_one_add_sq hbd

/-! ### The Dirichlet series side -/

/-- `∫ (Σ_n lam(n) n^{-s}) x^s W(s) dt = 2π Σ_n lam(n) w(n/x)` on `Re s = 2`. -/
theorem dirichlet_side {lam : ℕ → ℂ} (hsum : LSeriesSummable lam 2) {w : ℝ → ℂ} {b B : ℝ}
    (hw : SmoothWeight w b B) {x : ℝ} (hx0 : 0 < x) :
    Integrable (fun t : ℝ ↦ LSeries lam (2 + t * I) *
      ((x : ℂ) ^ ((2 : ℂ) + t * I) * mellin w (2 + t * I))) ∧
    ∫ t : ℝ, LSeries lam (2 + t * I) * ((x : ℂ) ^ ((2 : ℂ) + t * I) * mellin w (2 + t * I)) =
      2 * π * ∑' n : ℕ, lam n * w (n / x) := by
  set K : ℝ → ℂ := fun t ↦ (x : ℂ) ^ ((2 : ℂ) + t * I) * mellin w (2 + t * I) with hK
  have hKc : Continuous K := hw.continuous_kernel hx0
  have hKb : ∀ t, ‖K t‖ ≤ x ^ (2 : ℝ) * B * (1 + t ^ 2)⁻¹ := hw.norm_kernel_le' hx0
  have hsn : Summable fun n ↦ ‖LSeries.term lam 2 n‖ := Summable.norm hsum
  have hnorm : ∀ (n : ℕ) (t : ℝ),
      ‖LSeries.term lam (2 + t * I) n‖ = ‖LSeries.term lam 2 n‖ := by
    intro n t
    rw [LSeries.norm_term_eq, LSeries.norm_term_eq, two_line_re]
    simp
  have htc : ∀ n : ℕ, Continuous fun t : ℝ ↦ LSeries.term lam (2 + t * I) n := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · have h0 : (fun t : ℝ ↦ LSeries.term lam (2 + t * I) 0) = fun _ ↦ 0 := by
        funext t; simp
      rw [h0]; exact continuous_const
    · have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      have h1 : (fun t : ℝ ↦ LSeries.term lam (2 + t * I) n) =
          fun t : ℝ ↦ lam n * (n : ℂ) ^ (-((2 : ℂ) + t * I)) := by
        funext t
        rw [LSeries.term_def, if_neg hn, Complex.cpow_neg, div_eq_mul_inv]
      rw [h1]
      exact continuous_const.mul ((continuous_vline 2).neg.const_cpow (Or.inl hn'))
  have hLc : Continuous fun t : ℝ ↦ LSeries lam (2 + t * I) :=
    continuous_tsum htc hsn fun n t ↦ (hnorm n t).le
  have hLb : ∀ t : ℝ, ‖LSeries lam (2 + t * I)‖ ≤ ∑' n, ‖LSeries.term lam 2 n‖ := by
    intro t
    have h : Summable fun n ↦ ‖LSeries.term lam (2 + t * I) n‖ := by
      simp only [hnorm]; exact hsn
    refine (norm_tsum_le_tsum_norm h).trans (le_of_eq ?_)
    simp only [hnorm]
  refine ⟨integrable_of_le_inv_one_add_sq (hLc.mul hKc)
    (A := (∑' n, ‖LSeries.term lam 2 n‖) * (x ^ (2 : ℝ) * B)) fun t ↦ ?_, ?_⟩
  · show ‖LSeries lam (2 + t * I) * K t‖ ≤ _
    rw [norm_mul]
    calc ‖LSeries lam (2 + t * I)‖ * ‖K t‖
        ≤ (∑' n, ‖LSeries.term lam 2 n‖) * (x ^ (2 : ℝ) * B * (1 + t ^ 2)⁻¹) :=
          mul_le_mul (hLb t) (hKb t) (norm_nonneg _) (tsum_nonneg fun n ↦ norm_nonneg _)
      _ = (∑' n, ‖LSeries.term lam 2 n‖) * (x ^ (2 : ℝ) * B) * (1 + t ^ 2)⁻¹ := by ring
  set F : ℕ → ℝ → ℂ := fun n t ↦ LSeries.term lam (2 + t * I) n * K t with hF
  have hFi : ∀ n, Integrable (F n) := fun n ↦
    integrable_of_le_inv_one_add_sq ((htc n).mul hKc)
      (A := ‖LSeries.term lam 2 n‖ * (x ^ (2 : ℝ) * B)) fun t ↦ by
      show ‖LSeries.term lam (2 + t * I) n * K t‖ ≤ _
      rw [norm_mul, hnorm]
      calc ‖LSeries.term lam 2 n‖ * ‖K t‖
          ≤ ‖LSeries.term lam 2 n‖ * (x ^ (2 : ℝ) * B * (1 + t ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_left (hKb t) (norm_nonneg _)
        _ = ‖LSeries.term lam 2 n‖ * (x ^ (2 : ℝ) * B) * (1 + t ^ 2)⁻¹ := by ring
  have hFsum : Summable fun n ↦ ∫ t, ‖F n t‖ := by
    have h : (fun n ↦ ∫ t, ‖F n t‖) = fun n ↦ ‖LSeries.term lam 2 n‖ * ∫ t, ‖K t‖ := by
      funext n
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      show ‖LSeries.term lam (2 + t * I) n * K t‖ = _
      rw [norm_mul, hnorm]
    rw [h]
    exact hsn.mul_right _
  have hswap := integral_tsum_of_summable_integral_norm hFi hFsum
  have hR : ∀ t : ℝ, LSeries lam (2 + t * I) * K t = ∑' n, F n t := fun t ↦ by
    show (∑' n, LSeries.term lam (2 + t * I) n) * K t = ∑' n, LSeries.term lam (2 + t * I) n * K t
    rw [tsum_mul_right]
  have hw0 : w 0 = 0 := hw.supp 0 fun h ↦ by have := h.1; norm_num at this
  have hL : ∀ n : ℕ, ∫ t, F n t = 2 * π * (lam n * w (n / x)) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · have h0 : F 0 = fun _ ↦ 0 := by
        funext t
        show LSeries.term lam (2 + t * I) 0 * K t = 0
        simp
      rw [h0]
      simp [hw0]
    · have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hy : 0 < (n : ℝ) / x := div_pos hn0 hx0
      have h1 : ∫ t, F n t = lam n *
          ∫ t : ℝ, (((n : ℝ) / x : ℝ) : ℂ) ^ (-((2 : ℂ) + t * I)) * mellin w (2 + t * I) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
        show LSeries.term lam (2 + t * I) n *
            ((x : ℂ) ^ ((2 : ℂ) + t * I) * mellin w (2 + t * I)) =
          lam n * ((((n : ℝ) / x : ℝ) : ℂ) ^ (-((2 : ℂ) + t * I)) * mellin w (2 + t * I))
        rw [LSeries.term_def, if_neg hn, ← Complex.ofReal_natCast n, cpow_eq_exp hn0,
          cpow_eq_exp hx0, cpow_eq_exp hy, Real.log_div hn0.ne' hx0.ne', Complex.ofReal_sub]
        have e : Complex.exp (((Real.log (n : ℝ) : ℂ) - (Real.log x : ℂ)) *
            -((2 : ℂ) + t * I)) =
            Complex.exp ((Real.log x : ℂ) * ((2 : ℂ) + t * I)) /
              Complex.exp ((Real.log (n : ℝ) : ℂ) * ((2 : ℂ) + t * I)) := by
          rw [← Complex.exp_sub]
          congr 1
          ring
        rw [e]
        ring
      rw [h1, hw.inversion hy]
      ring
  calc ∫ t : ℝ, LSeries lam (2 + t * I) * K t
      = ∫ t : ℝ, ∑' n, F n t := integral_congr_ae (Eventually.of_forall hR)
    _ = ∑' n, ∫ t, F n t := hswap.symm
    _ = ∑' n : ℕ, 2 * π * (lam n * w (n / x)) := tsum_congr hL
    _ = 2 * π * ∑' n : ℕ, lam n * w (n / x) := tsum_mul_left

/-! ### The decomposition of `-L'/L` on `Re s = 2` -/

/-- On `Re s = 2`: `-L'/L = polarPart + (½ log N - Λ'/Λ(2)) + γ'/γ - Σ_ρ m(ρ)(1/(s-ρ) - 1/(2-ρ))`. -/
theorem neg_logDeriv_decomp {d : AnalyticLFunctionData} {H : ℝ} (hd : StandardL d)
    (hH : ShiftBound d H) (t : ℝ) :
    Summable (fun ρ : ℂ ↦ (zmult d ρ : ℂ) * (((2 : ℂ) + t * I - ρ)⁻¹ - (2 - ρ)⁻¹)) ∧
    -logDeriv (LSeries d.coeff) (2 + t * I) =
      polarPart d (2 + t * I) +
        ((Real.log ((d.conductor : ℕ) : ℝ) : ℂ) / 2 - logDeriv d.entireCompletion 2) +
        logDeriv d.gammaFactor (2 + t * I) -
        ∑' ρ : ℂ, (zmult d ρ : ℂ) * (((2 : ℂ) + t * I - ρ)⁻¹ - (2 - ρ)⁻¹) := by
  have hsre := two_line_re t
  generalize (2 : ℂ) + (t : ℂ) * I = s at hsre ⊢
  have hp : d.polarOrder s = 0 := by
    by_contra hne
    have := hd.pole_re s hne
    linarith
  have hΛ : d.entireCompletion s ≠ 0 := hd.ne_zero s (by rw [hsre]; norm_num)
  have hΛ2 : d.entireCompletion 2 ≠ 0 := hd.ne_zero 2 (by norm_num)
  have hdec := logDeriv_entire_decomp hd hH (by rw [hsre]; norm_num) hp hΛ
  rw [logDeriv_lFunction_eq_LSeries hd hH (by rw [hsre]; norm_num)] at hdec
  have hEne : d.entireCompletion ≠ 0 := fun h ↦ hΛ (by simp [h])
  obtain ⟨hgsum, hgeq⟩ := logDeriv_sub_logDeriv_hadamard_orderOne
    hd.mero.differentiable_entireCompletion hEne hd.order hΛ hΛ2
  rw [← logDeriv_apply, ← logDeriv_apply] at hgeq
  refine ⟨hgsum, ?_⟩
  have hgeq' : logDeriv d.entireCompletion s - logDeriv d.entireCompletion 2 =
      ∑' ρ : ℂ, (zmult d ρ : ℂ) * ((s - ρ)⁻¹ - (2 - ρ)⁻¹) := hgeq
  rw [← hgeq']
  linear_combination hdec

/-! ### Termwise integrals -/

theorem zero_term_integral {w : ℝ → ℂ} {b B : ℝ} (hw : SmoothWeight w b B) {x : ℝ} (hx : 2 < x)
    {ρ : ℂ} (hρ : ρ.re < 2) (m : ℂ) :
    Integrable (fun t : ℝ ↦ m * (((2 : ℂ) + t * I - ρ)⁻¹ - (2 - ρ)⁻¹) *
      ((x : ℂ) ^ ((2 : ℂ) + t * I) * mellin w (2 + t * I))) ∧
    ∫ t : ℝ, m * (((2 : ℂ) + t * I - ρ)⁻¹ - (2 - ρ)⁻¹) *
      ((x : ℂ) ^ ((2 : ℂ) + t * I) * mellin w (2 + t * I)) =
      2 * π * (m * (x : ℂ) ^ ρ * mellin w ρ) := by
  have hx0 : 0 < x := by linarith
  have h1 := (hw.integrable_kernel_inv hx0 hρ).const_mul m
  have h2 := (hw.integrable_kernel hx0).const_mul (m * (2 - ρ)⁻¹)
  have hfun : (fun t : ℝ ↦ m * (((2 : ℂ) + t * I - ρ)⁻¹ - (2 - ρ)⁻¹) *
      ((x : ℂ) ^ ((2 : ℂ) + t * I) * mellin w (2 + t * I))) =
      fun t : ℝ ↦ m * ((x : ℂ) ^ ((2 : ℂ) + t * I) * mellin w (2 + t * I) *
        ((2 : ℂ) + t * I - ρ)⁻¹) -
        m * (2 - ρ)⁻¹ * ((x : ℂ) ^ ((2 : ℂ) + t * I) * mellin w (2 + t * I)) := by
    funext t; ring
  rw [hfun]
  refine ⟨h1.sub h2, ?_⟩
  rw [integral_sub h1 h2, integral_const_mul, integral_const_mul, hw.kernel_identity hx hρ,
    hw.integral_kernel_eq_zero hx]
  ring

/-- The pole part: `∫ polarPart(s) x^s W(s) dt = 2π Σ_p m_p x^p W(p)`. -/
theorem pole_side {d : AnalyticLFunctionData} (hd : StandardL d) {w : ℝ → ℂ} {b B : ℝ}
    (hw : SmoothWeight w b B) {x : ℝ} (hx : 2 < x) :
    Integrable (fun t : ℝ ↦ polarPart d (2 + t * I) *
      ((x : ℂ) ^ ((2 : ℂ) + t * I) * mellin w (2 + t * I))) ∧
    ∫ t : ℝ, polarPart d (2 + t * I) * ((x : ℂ) ^ ((2 : ℂ) + t * I) * mellin w (2 + t * I)) =
      2 * π * poleTerm d w x := by
  have hx0 : 0 < x := by linarith
  have hz : ∀ p ∈ d.polarOrder.support, p.re < 2 := fun p hp ↦ by
    have := hd.pole_re p (Finsupp.mem_support_iff.mp hp)
    linarith
  have hfun : (fun t : ℝ ↦ polarPart d (2 + t * I) *
      ((x : ℂ) ^ ((2 : ℂ) + t * I) * mellin w (2 + t * I))) =
      fun t : ℝ ↦ ∑ p ∈ d.polarOrder.support, (d.polarOrder p : ℂ) *
        ((x : ℂ) ^ ((2 : ℂ) + t * I) * mellin w (2 + t * I) * ((2 : ℂ) + t * I - p)⁻¹) := by
    funext t
    unfold polarPart
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  have hint : ∀ p ∈ d.polarOrder.support, Integrable fun t : ℝ ↦ (d.polarOrder p : ℂ) *
      ((x : ℂ) ^ ((2 : ℂ) + t * I) * mellin w (2 + t * I) * ((2 : ℂ) + t * I - p)⁻¹) :=
    fun p hp ↦ (hw.integrable_kernel_inv hx0 (hz p hp)).const_mul _
  rw [hfun]
  refine ⟨MeasureTheory.integrable_finsetSum _ hint, ?_⟩
  rw [MeasureTheory.integral_finsetSum _ hint]
  unfold poleTerm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [integral_const_mul, hw.kernel_identity hx (hz p hp)]
  ring

/-- The zero part: the sum over zeros and the integral over the line may be exchanged. -/
theorem zero_side {d : AnalyticLFunctionData} (hd : StandardL d) {w : ℝ → ℂ} {b B : ℝ}
    (hw : SmoothWeight w b B) {x : ℝ} (hx : 2 < x) :
    HasSum (fun ρ : ℂ ↦ 2 * π * ((zmult d ρ : ℂ) * (x : ℂ) ^ ρ * mellin w ρ))
      (∫ t : ℝ, (∑' ρ : ℂ, (zmult d ρ : ℂ) * (((2 : ℂ) + t * I - ρ)⁻¹ - (2 - ρ)⁻¹)) *
        ((x : ℂ) ^ ((2 : ℂ) + t * I) * mellin w (2 + t * I))) := by
  have hx0 : 0 < x := by linarith
  have hB := hw.B_nonneg
  have hx2 : 0 ≤ x ^ (2 : ℝ) := Real.rpow_nonneg hx0.le _
  set K : ℝ → ℂ := fun t ↦ (x : ℂ) ^ ((2 : ℂ) + t * I) * mellin w (2 + t * I) with hK
  set Z : Set ℂ := {ρ : ℂ | d.entireCompletion ρ = 0} with hZdef
  set r : ℂ → ℝ := fun ρ ↦ (zmult d ρ : ℝ) * ((2 - ρ)⁻¹).re with hr
  have hΛ2 : d.entireCompletion 2 ≠ 0 := hd.ne_zero 2 (by norm_num)
  obtain ⟨hrsum0, -⟩ := re_logDeriv_entireCompletion_eq_tsum hd.mero hd.fe hd.order
    hd.entireCompletion_zero_ne hd.strip hΛ2
  have hrsum : Summable r := hrsum0
  have hre0 : ∀ ρ : Z, 0 < ((2 - (ρ : ℂ))⁻¹).re := fun ρ ↦ by
    have hβ := hd.re_mem_Ioo ρ.2
    have h := inv_one_add_sq_le_four_re hβ.1.le hβ.2.le
    have hpos : (0 : ℝ) < 1 / (1 + |(ρ : ℂ).im|) ^ 2 := by positivity
    linarith
  have hZsub : Z ⊆ Function.support r := by
    intro ρ hρ
    have hm : (1 : ℝ) ≤ (zmult d ρ : ℝ) := by exact_mod_cast hd.one_le_zmult hρ
    have h := hre0 ⟨ρ, hρ⟩
    have hpos : 0 < r ρ := mul_pos (by linarith) h
    exact hpos.ne'
  haveI : Countable Z := (hrsum.countable_support.mono hZsub).to_subtype
  have hzm : ∀ ρ : ℂ, ρ ∉ Z → (zmult d ρ : ℂ) = 0 := fun ρ hρ ↦ by
    rw [hd.zmult_eq_zero hρ]; simp
  set g : ℂ → ℝ → ℂ := fun ρ t ↦
    (zmult d ρ : ℂ) * (((2 : ℂ) + t * I - ρ)⁻¹ - (2 - ρ)⁻¹) * K t with hg
  have hzt : ∀ ρ : Z, Integrable (g ρ) ∧
      ∫ t, g ρ t = 2 * π * ((zmult d ρ : ℂ) * (x : ℂ) ^ (ρ : ℂ) * mellin w ρ) := fun ρ ↦
    zero_term_integral hw hx (by have := (hd.re_mem_Ioo ρ.2).2; linarith) _
  have hbd : ∀ (ρ : Z) (t : ℝ), ‖g ρ t‖ ≤ r ρ * (x ^ (2 : ℝ) * B) * (1 + t ^ 2)⁻¹ := by
    intro ρ t
    have hβ := hd.re_mem_Ioo ρ.2
    have hnorm : ‖g ρ t‖ = (zmult d ρ : ℝ) *
        ‖((2 : ℂ) + t * I - (ρ : ℂ))⁻¹ - (2 - (ρ : ℂ))⁻¹‖ * ‖K t‖ := by
      simp only [hg, norm_mul, Complex.norm_natCast]
    rw [hnorm]
    have h1 := norm_inv_sub_inv_le_sq hβ.2.le t
    have h2 := hw.norm_kernel_le hx0 t
    have h3 := sq_mul_div_pow_four_le hB t
    have hm0 : (0 : ℝ) ≤ (zmult d ρ : ℝ) := Nat.cast_nonneg _
    have hre := (hre0 ρ).le
    calc (zmult d ρ : ℝ) * ‖((2 : ℂ) + t * I - (ρ : ℂ))⁻¹ - (2 - (ρ : ℂ))⁻¹‖ * ‖K t‖
        ≤ (zmult d ρ : ℝ) * ((1 + |t|) ^ 2 * ((2 - (ρ : ℂ))⁻¹).re) *
            (x ^ (2 : ℝ) * (B / (1 + |t|) ^ 4)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 hm0) h2 (norm_nonneg _)
            (mul_nonneg hm0 (mul_nonneg (sq_nonneg _) hre))
      _ = (zmult d ρ : ℝ) * ((2 - (ρ : ℂ))⁻¹).re * x ^ (2 : ℝ) *
            ((1 + |t|) ^ 2 * (B / (1 + |t|) ^ 4)) := by ring
      _ ≤ (zmult d ρ : ℝ) * ((2 - (ρ : ℂ))⁻¹).re * x ^ (2 : ℝ) * (B * (1 + t ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left h3 (mul_nonneg (mul_nonneg hm0 hre) hx2)
      _ = r ρ * (x ^ (2 : ℝ) * B) * (1 + t ^ 2)⁻¹ := by simp only [hr]; ring
  have hint : ∀ ρ : Z, Integrable (g ρ) := fun ρ ↦ (hzt ρ).1
  have hsumZ : Summable fun ρ : Z ↦ ∫ t, ‖g ρ t‖ := by
    refine Summable.of_nonneg_of_le (fun ρ ↦ integral_nonneg fun t ↦ norm_nonneg _) (fun ρ ↦ ?_)
      ((hrsum.comp_injective
        (Subtype.coe_injective : Function.Injective ((↑) : Z → ℂ))).mul_right
          (x ^ (2 : ℝ) * B * π))
    have h := integral_mono (hint ρ).norm
      (integrable_inv_one_add_sq.const_mul (r ρ * (x ^ (2 : ℝ) * B))) (fun t ↦ hbd ρ t)
    rw [integral_const_mul, integral_univ_inv_one_add_sq] at h
    refine h.trans (le_of_eq ?_)
    show r (ρ : ℂ) * (x ^ (2 : ℝ) * B) * π = r (ρ : ℂ) * (x ^ (2 : ℝ) * B * π)
    ring
  have hmain := hasSum_integral_of_summable_integral_norm
    (F := fun (ρ : Z) (t : ℝ) ↦ g ρ t) hint hsumZ
  have hval : ((fun ρ : ℂ ↦ 2 * π * ((zmult d ρ : ℂ) * (x : ℂ) ^ ρ * mellin w ρ)) ∘
      ((↑) : Z → ℂ)) = fun ρ : Z ↦ ∫ t, g ρ t := funext fun ρ ↦ ((hzt ρ).2).symm
  have hint_eq : ∫ t : ℝ, (∑' ρ : ℂ, (zmult d ρ : ℂ) *
      (((2 : ℂ) + t * I - ρ)⁻¹ - (2 - ρ)⁻¹)) * K t = ∫ t : ℝ, ∑' ρ : Z, g ρ t := by
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    show (∑' ρ : ℂ, (zmult d ρ : ℂ) * (((2 : ℂ) + t * I - ρ)⁻¹ - (2 - ρ)⁻¹)) * K t =
      ∑' ρ : Z, g ρ t
    rw [← tsum_mul_right]
    exact (tsum_subtype_eq_of_support_subset (f := fun ρ : ℂ ↦ g ρ t) (s := Z) (fun ρ hρ ↦ by
      by_contra hZ'
      refine hρ ?_
      show (zmult d ρ : ℂ) * (((2 : ℂ) + t * I - ρ)⁻¹ - (2 - ρ)⁻¹) * K t = 0
      rw [hzm ρ hZ']; ring)).symm
  have hmain' : HasSum ((fun ρ : ℂ ↦ 2 * π * ((zmult d ρ : ℂ) * (x : ℂ) ^ ρ * mellin w ρ)) ∘
      ((↑) : Z → ℂ)) (∫ t : ℝ, ∑' ρ : Z, g ρ t) := by
    rw [hval]
    exact hmain
  rw [hint_eq]
  exact (hasSum_subtype_iff_of_support_subset
    (f := fun ρ : ℂ ↦ 2 * π * ((zmult d ρ : ℂ) * (x : ℂ) ^ ρ * mellin w ρ)) (s := Z)
    (fun ρ hρ ↦ by
      by_contra hZ'
      refine hρ ?_
      show 2 * (π : ℂ) * ((zmult d ρ : ℂ) * (x : ℂ) ^ ρ * mellin w ρ) = 0
      rw [hzm ρ hZ']; ring)).mp hmain'

/-! ### The exact formula -/

/-- **Smoothed explicit formula, exact form**, for any `StandardL` record with shifted gamma
factors and any smooth weight. -/
theorem explicit_formula_exact :
    ∃ C > (0 : ℝ), ∀ (d : AnalyticLFunctionData) (H : ℝ), StandardL d → ShiftBound d H → 0 ≤ H →
      ∀ lam : ℕ → ℂ, LSeriesSummable lam 2 →
      (∀ t : ℝ, LSeries lam (2 + t * I) = -logDeriv (LSeries d.coeff) (2 + t * I)) →
      ∀ (w : ℝ → ℂ) (b B : ℝ), SmoothWeight w b B → ∀ x : ℝ, 2 < x →
      ∃ R : ℂ, ‖R‖ ≤ C * (d.degree : ℝ) * Real.log (H + 5) * B * Real.sqrt x ∧
        HasSum (fun ρ : ℂ ↦ (zmult d ρ : ℂ) * (x : ℂ) ^ ρ * mellin w ρ)
          (poleTerm d w x + R - ∑' n : ℕ, lam n * w (n / x)) := by
  obtain ⟨C, hC, hG⟩ := gamma_term_bound
  refine ⟨C, hC, fun d H hd hH hH0 lam hsum hlam w b B hw x hx ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have hB := hw.B_nonneg
  have hx2 : 0 ≤ x ^ (2 : ℝ) := Real.rpow_nonneg hx0.le _
  have hL0 : 0 ≤ Real.log (H + 5) := by have := one_le_log_add_five hH0; linarith
  have hdeg : (0 : ℝ) ≤ (d.degree : ℝ) := Nat.cast_nonneg _
  obtain ⟨hGc, hGb, hGint⟩ := hG d H hH hH0 w b B hw x (by linarith)
  generalize hSdef : (∑' n : ℕ, lam n * w (n / x)) = S
  generalize hc₀def :
    (Real.log ((d.conductor : ℕ) : ℝ) : ℂ) / 2 - logDeriv d.entireCompletion 2 = c₀
  set K : ℝ → ℂ := fun t ↦ (x : ℂ) ^ ((2 : ℂ) + t * I) * mellin w (2 + t * I) with hK
  have hPi : Integrable fun t : ℝ ↦ polarPart d (2 + t * I) * K t := (pole_side hd hw hx).1
  have hPv : ∫ t : ℝ, polarPart d (2 + t * I) * K t = 2 * π * poleTerm d w x :=
    (pole_side hd hw hx).2
  have hLi : Integrable fun t : ℝ ↦ LSeries lam (2 + t * I) * K t :=
    (dirichlet_side hsum hw hx0).1
  have hLv : ∫ t : ℝ, LSeries lam (2 + t * I) * K t = 2 * π * S := by
    rw [← hSdef]; exact (dirichlet_side hsum hw hx0).2
  have hZ : HasSum (fun ρ : ℂ ↦ 2 * π * ((zmult d ρ : ℂ) * (x : ℂ) ^ ρ * mellin w ρ))
      (∫ t : ℝ, (∑' ρ : ℂ, (zmult d ρ : ℂ) * (((2 : ℂ) + t * I - ρ)⁻¹ - (2 - ρ)⁻¹)) * K t) :=
    zero_side hd hw hx
  have hKc : Continuous K := hw.continuous_kernel hx0
  have hKi : Integrable K := hw.integrable_kernel hx0
  have hK0 : ∫ t : ℝ, K t = 0 := hw.integral_kernel_eq_zero hx
  have hdec0 : ∀ t : ℝ, -logDeriv (LSeries d.coeff) (2 + t * I) =
      polarPart d (2 + t * I) + c₀ + logDeriv d.gammaFactor (2 + t * I) -
        ∑' ρ : ℂ, (zmult d ρ : ℂ) * (((2 : ℂ) + t * I - ρ)⁻¹ - (2 - ρ)⁻¹) := fun t ↦ by
    rw [← hc₀def]; exact (neg_logDeriv_decomp hd hH t).2
  generalize hR'def : (∫ t : ℝ, logDeriv d.gammaFactor (2 + t * I) * K t) = R'
  have hGint' : ‖R'‖ ≤ C * (d.degree : ℝ) * Real.log (H + 5) * B * Real.sqrt x * π := by
    rw [← hR'def]; exact hGint
  -- integrability of the gamma term
  have hGi : Integrable fun t : ℝ ↦ logDeriv d.gammaFactor (2 + t * I) * K t := by
    refine integrable_of_le_inv_one_add_sq (hGc.mul hKc)
      (A := C * (d.degree : ℝ) * Real.log (H + 5) * x ^ (2 : ℝ) * B) fun t ↦ ?_
    rw [norm_mul]
    have h1 := hGb t
    have h2 := hw.norm_kernel_le hx0 t
    have h3 := one_add_mul_div_pow_four_le hB t
    have ha := abs_nonneg t
    have hc : 0 ≤ C * (d.degree : ℝ) * Real.log (H + 5) :=
      mul_nonneg (mul_nonneg hC.le hdeg) hL0
    calc ‖logDeriv d.gammaFactor (2 + t * I)‖ * ‖K t‖
        ≤ (C * (d.degree : ℝ) * Real.log (H + 5) * (1 + |t|)) *
            (x ^ (2 : ℝ) * (B / (1 + |t|) ^ 4)) :=
          mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg hc (by linarith))
      _ = C * (d.degree : ℝ) * Real.log (H + 5) * x ^ (2 : ℝ) *
            ((1 + |t|) * (B / (1 + |t|) ^ 4)) := by ring
      _ ≤ C * (d.degree : ℝ) * Real.log (H + 5) * x ^ (2 : ℝ) * (B * (1 + t ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left h3 (mul_nonneg hc hx2)
      _ = C * (d.degree : ℝ) * Real.log (H + 5) * x ^ (2 : ℝ) * B * (1 + t ^ 2)⁻¹ := by ring
  -- the pointwise decomposition
  have hdecomp : ∀ t : ℝ,
      (∑' ρ : ℂ, (zmult d ρ : ℂ) * (((2 : ℂ) + t * I - ρ)⁻¹ - (2 - ρ)⁻¹)) * K t =
        polarPart d (2 + t * I) * K t + c₀ * K t + logDeriv d.gammaFactor (2 + t * I) * K t -
          LSeries lam (2 + t * I) * K t := by
    intro t
    have h := hdec0 t
    rw [hlam t]
    linear_combination (K t) * h
  have h123 : Integrable fun t : ℝ ↦ polarPart d (2 + t * I) * K t + c₀ * K t +
      logDeriv d.gammaFactor (2 + t * I) * K t := (hPi.add (hKi.const_mul c₀)).add hGi
  have hZint : ∫ t : ℝ, (∑' ρ : ℂ, (zmult d ρ : ℂ) *
      (((2 : ℂ) + t * I - ρ)⁻¹ - (2 - ρ)⁻¹)) * K t =
      2 * π * poleTerm d w x + R' - 2 * π * S := by
    have e1 : ∫ t : ℝ, (polarPart d (2 + t * I) * K t + c₀ * K t +
        logDeriv d.gammaFactor (2 + t * I) * K t) - LSeries lam (2 + t * I) * K t =
        (∫ t : ℝ, polarPart d (2 + t * I) * K t + c₀ * K t +
          logDeriv d.gammaFactor (2 + t * I) * K t) -
        ∫ t : ℝ, LSeries lam (2 + t * I) * K t := integral_sub h123 hLi
    have e2 : ∫ t : ℝ, (polarPart d (2 + t * I) * K t + c₀ * K t) +
        logDeriv d.gammaFactor (2 + t * I) * K t =
        (∫ t : ℝ, polarPart d (2 + t * I) * K t + c₀ * K t) +
        ∫ t : ℝ, logDeriv d.gammaFactor (2 + t * I) * K t :=
      integral_add (hPi.add (hKi.const_mul c₀)) hGi
    have e3 : ∫ t : ℝ, polarPart d (2 + t * I) * K t + c₀ * K t =
        (∫ t : ℝ, polarPart d (2 + t * I) * K t) + ∫ t : ℝ, c₀ * K t :=
      integral_add hPi (hKi.const_mul c₀)
    have e4 : ∫ t : ℝ, c₀ * K t = 0 := by rw [integral_const_mul, hK0, mul_zero]
    rw [integral_congr_ae (Eventually.of_forall hdecomp), e1, e2, e3, e4, hPv, hLv, hR'def]
    ring
  -- normalise by `2π`
  have h2pi : (2 * (π : ℂ)) ≠ 0 := by
    have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact mul_ne_zero two_ne_zero this
  have hnorm2pi : ‖(2 * (π : ℂ))⁻¹‖ = (2 * π)⁻¹ := by
    have e : (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat]
    have hpos : (0 : ℝ) < 2 * π := by have := Real.pi_pos; linarith
    rw [e, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
  refine ⟨(2 * (π : ℂ))⁻¹ * R', ?_, ?_⟩
  · rw [norm_mul, hnorm2pi]
    have hA : 0 ≤ C * (d.degree : ℝ) * Real.log (H + 5) * B * Real.sqrt x :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC.le hdeg) hL0) hB) (Real.sqrt_nonneg x)
    have hpi := Real.pi_pos
    generalize C * (d.degree : ℝ) * Real.log (H + 5) * B * Real.sqrt x = A at hGint' hA ⊢
    have hinv : (0 : ℝ) ≤ (2 * π)⁻¹ := inv_nonneg.mpr (by linarith)
    have e5 : (2 * π)⁻¹ * (A * π) = A / 2 := by
      rw [mul_inv, mul_assoc, mul_comm A π, ← mul_assoc π⁻¹, inv_mul_cancel₀ hpi.ne', one_mul]
      ring
    calc (2 * π)⁻¹ * ‖R'‖ ≤ (2 * π)⁻¹ * (A * π) := mul_le_mul_of_nonneg_left hGint' hinv
      _ = A / 2 := e5
      _ ≤ A := by linarith
  · have hHS0 : HasSum (fun ρ : ℂ ↦ (2 * (π : ℂ))⁻¹ *
          (2 * π * ((zmult d ρ : ℂ) * (x : ℂ) ^ ρ * mellin w ρ)))
        ((2 * (π : ℂ))⁻¹ * ∫ t : ℝ, (∑' ρ : ℂ, (zmult d ρ : ℂ) *
          (((2 : ℂ) + t * I - ρ)⁻¹ - (2 - ρ)⁻¹)) * K t) := hZ.mul_left _
    have hfun : (fun ρ : ℂ ↦ (2 * (π : ℂ))⁻¹ *
        (2 * π * ((zmult d ρ : ℂ) * (x : ℂ) ^ ρ * mellin w ρ))) =
        fun ρ : ℂ ↦ (zmult d ρ : ℂ) * (x : ℂ) ^ ρ * mellin w ρ :=
      funext fun ρ ↦ by rw [← mul_assoc, inv_mul_cancel₀ h2pi, one_mul]
    have e : (2 * (π : ℂ))⁻¹ * (2 * π * poleTerm d w x + R' - 2 * π * S) =
        poleTerm d w x + (2 * (π : ℂ))⁻¹ * R' - S := by
      rw [mul_sub, mul_add, inv_mul_cancel_left₀ h2pi, inv_mul_cancel_left₀ h2pi]
    rw [hfun, hZint, e] at hHS0
    exact hHS0

/-! ### The error form -/

/-- `Σ_ρ m(ρ) Re 1/(2-ρ) = Re Λ'/Λ(2) ≪ lcond`. -/
theorem tsum_re_inv_two_le :
    ∃ C > (0 : ℝ), ∀ (d : AnalyticLFunctionData) (H M : ℝ), StandardL d → ShiftBound d H →
      0 ≤ H → ‖logDeriv (LSeries d.coeff) 2‖ ≤ M →
      Summable (fun ρ : ℂ ↦ (zmult d ρ : ℝ) * ((2 - ρ)⁻¹).re) ∧
        ∑' ρ : ℂ, (zmult d ρ : ℝ) * ((2 - ρ)⁻¹).re ≤ C * lcond d H M := by
  obtain ⟨C₀, hC₀, hγb⟩ := norm_logDeriv_gammaFactor_le_shift
  refine ⟨C₀ + 1, by linarith, fun d H M hd hH hH0 hM ↦ ?_⟩
  have h2re : ((2 : ℂ)).re = 2 := by norm_num
  have hp₂ : d.polarOrder 2 = 0 := by
    by_contra hne
    have := hd.pole_re 2 hne
    rw [h2re] at this
    linarith
  have hΛ₂ : d.entireCompletion 2 ≠ 0 := hd.ne_zero 2 (by norm_num)
  have hdec := logDeriv_entire_decomp hd hH (by norm_num) hp₂ hΛ₂
  rw [logDeriv_lFunction_eq_LSeries hd hH (by norm_num)] at hdec
  obtain ⟨hrsum, hreq⟩ := re_logDeriv_entireCompletion_eq_tsum hd.mero hd.fe hd.order
    hd.entireCompletion_zero_ne hd.strip hΛ₂
  rw [← logDeriv_apply] at hreq
  refine ⟨hrsum, ?_⟩
  have hreq' : (logDeriv d.entireCompletion 2).re =
      ∑' ρ : ℂ, (zmult d ρ : ℝ) * ((2 - ρ)⁻¹).re := hreq
  rw [← hreq', hdec]
  have hγ := hγb d H hH hH0 2 (by norm_num) (by norm_num)
  have him : ((2 : ℂ)).im = 0 := by norm_num
  rw [him, abs_zero, zero_add] at hγ
  have hP := norm_polarPart_le hd (s := 2) (by norm_num)
  have h1 : (polarPart d 2).re ≤ polarDeg d := (Complex.re_le_norm _).trans hP
  have h2 : ((Real.log ((d.conductor : ℕ) : ℝ) : ℂ) / 2).re =
      Real.log ((d.conductor : ℕ) : ℝ) / 2 := by
    first
      | rw [Complex.div_ofNat_re, Complex.ofReal_re]
      | simp
  have h3 : (logDeriv d.gammaFactor 2).re ≤ C₀ * (d.degree : ℝ) * Real.log (H + 5) :=
    (Complex.re_le_norm _).trans hγ
  have h4 : (logDeriv (LSeries d.coeff) 2).re ≤ M := (Complex.re_le_norm _).trans hM
  have hlogN := log_conductor_nonneg d
  have hP0 := polarDeg_nonneg d
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
  have hL0 : 0 ≤ Real.log (H + 5) := by have := one_le_log_add_five hH0; linarith
  have hdeg : (0 : ℝ) ≤ (d.degree : ℝ) := Nat.cast_nonneg _
  simp only [Complex.add_re]
  rw [h2]
  unfold lcond
  nlinarith [mul_nonneg hC₀.le hlogN, mul_nonneg hC₀.le hP0, mul_nonneg hC₀.le hM0,
    mul_nonneg hdeg hL0]

/-- **Smoothed explicit formula, error form.** `E` is any finite set of exceptional zeros; `η` is a
zero-free width for the other zeros up to height `T`. -/
theorem explicit_formula_error :
    ∃ C > (0 : ℝ), ∀ (d : AnalyticLFunctionData) (H M : ℝ), StandardL d → ShiftBound d H → 0 ≤ H →
      ‖logDeriv (LSeries d.coeff) 2‖ ≤ M →
      ∀ lam : ℕ → ℂ, LSeriesSummable lam 2 →
      (∀ t : ℝ, LSeries lam (2 + t * I) = -logDeriv (LSeries d.coeff) (2 + t * I)) →
      ∀ (w : ℝ → ℂ) (b B : ℝ), SmoothWeight w b B → ∀ x : ℝ, 2 < x →
      ∀ (E : Finset ℂ) (T η : ℝ), 0 ≤ T → 0 ≤ η → η ≤ 1 / 2 →
      (∀ ρ : ℂ, d.entireCompletion ρ = 0 → ρ ∉ E → |ρ.im| ≤ T → η ≤ 1 - ρ.re) →
        ‖(∑' n : ℕ, lam n * w (n / x)) - poleTerm d w x +
            ∑ ρ ∈ E, (zmult d ρ : ℂ) * (x : ℂ) ^ ρ * mellin w ρ‖ ≤
          C * B * lcond d H M * x * (x ^ (-η) + 1 / (1 + T)) := by
  obtain ⟨C₁, hC₁, hE⟩ := explicit_formula_exact
  obtain ⟨C₂, hC₂, hT⟩ := tsum_re_inv_two_le
  refine ⟨C₁ + 4 * C₂, by positivity, ?_⟩
  intro d H M hd hH hH0 hM lam hsum hlam w b B hw x hx E T η hT0 hη0 hη1 hzf
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hB := hw.B_nonneg
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
  have hlc := lcond_nonneg d hH0 hM0
  obtain ⟨R, hR, hHS⟩ := hE d H hd hH hH0 lam hsum hlam w b B hw x hx
  obtain ⟨hrsum, hrle⟩ := hT d H M hd hH hH0 hM
  set a : ℂ → ℂ := fun ρ ↦ (zmult d ρ : ℂ) * (x : ℂ) ^ ρ * mellin w ρ with ha
  set S : ℂ := ∑' n : ℕ, lam n * w (n / x) with hS
  set r : ℂ → ℝ := fun ρ ↦ (zmult d ρ : ℝ) * ((2 - ρ)⁻¹).re with hr
  set δ : ℝ := x ^ (-η) + 1 / (1 + T) with hδ
  have hxη0 : 0 ≤ x ^ (-η) := Real.rpow_nonneg hx0.le _
  have hT1 : 0 ≤ 1 / (1 + T) := by positivity
  have hδ0 : 0 ≤ δ := by rw [hδ]; linarith
  have hBxδ : 0 ≤ B * x * δ := mul_nonneg (mul_nonneg hB hx0.le) hδ0
  -- split off the exceptional zeros
  have hfin : HasSum (fun ρ ↦ if ρ ∈ E then a ρ else 0) (∑ ρ ∈ E, a ρ) := by
    have h : HasSum (fun ρ ↦ if ρ ∈ E then a ρ else 0) (∑ ρ ∈ E, if ρ ∈ E then a ρ else 0) :=
      hasSum_sum_of_ne_finset_zero (fun ρ hρ ↦ by simp [hρ])
    convert h using 1
    exact Finset.sum_congr rfl fun ρ hρ ↦ by simp [hρ]
  have hrest : HasSum (fun ρ ↦ if ρ ∈ E then 0 else a ρ)
      (poleTerm d w x + R - S - ∑ ρ ∈ E, a ρ) := by
    have h := hHS.sub hfin
    convert h using 1
    funext ρ
    by_cases hρ : ρ ∈ E <;> simp [hρ]
  -- termwise bound
  have hterm : ∀ ρ : ℂ, ‖(if ρ ∈ E then 0 else a ρ)‖ ≤ 4 * (B * x * δ) * r ρ := by
    intro ρ
    have hr0 : 0 ≤ r ρ := zmult_mul_re_inv_nonneg hd (s := 2) (by norm_num) ρ
    have hrhs : 0 ≤ 4 * (B * x * δ) * r ρ := mul_nonneg (mul_nonneg (by norm_num) hBxδ) hr0
    by_cases hρE : ρ ∈ E
    · simp only [hρE, if_true, norm_zero]; exact hrhs
    simp only [hρE, if_false]
    by_cases hz : d.entireCompletion ρ = 0
    swap
    · have h0 : a ρ = 0 := by
        simp only [ha]
        rw [hd.zmult_eq_zero hz]
        simp
      rw [h0, norm_zero]; exact hrhs
    have hβ := hd.re_mem_Ioo hz
    have hna : ‖a ρ‖ = (zmult d ρ : ℝ) * x ^ ρ.re * ‖mellin w ρ‖ := by
      simp only [ha, norm_mul, Complex.norm_natCast]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    rw [hna]
    have hW := hw.decay ρ hβ.1.le (by linarith [hβ.2])
    have hm0 : (0 : ℝ) ≤ (zmult d ρ : ℝ) := Nat.cast_nonneg _
    have hq1 : 1 ≤ 1 + |ρ.im| := by have := abs_nonneg ρ.im; linarith
    have hq0 : 0 < 1 + |ρ.im| := by linarith
    have hxβ0 : 0 ≤ x ^ ρ.re := Real.rpow_nonneg hx0.le _
    -- `x^β / q² ≤ x δ`
    have hclaim : x ^ ρ.re * (1 / (1 + |ρ.im|) ^ 2) ≤ x * δ := by
      have hinv1 : 1 / (1 + |ρ.im|) ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact one_le_pow₀ hq1
      have hinv0 : 0 ≤ 1 / (1 + |ρ.im|) ^ 2 := by positivity
      by_cases hγ : |ρ.im| ≤ T
      · have hη' := hzf ρ hz hρE hγ
        have h1 : x ^ ρ.re ≤ x ^ (1 + -η) :=
          Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
        rw [Real.rpow_add hx0, Real.rpow_one] at h1
        have h2 : x ^ ρ.re * (1 / (1 + |ρ.im|) ^ 2) ≤ x * x ^ (-η) * 1 :=
          mul_le_mul h1 hinv1 hinv0 (mul_nonneg hx0.le hxη0)
        have h3 : x * x ^ (-η) * 1 ≤ x * δ := by
          rw [mul_one, hδ]
          exact mul_le_mul_of_nonneg_left (by linarith) hx0.le
        exact h2.trans h3
      · push_neg at hγ
        have h1 : x ^ ρ.re ≤ x := by
          have h := Real.rpow_le_rpow_of_exponent_le hx1 hβ.2.le
          rwa [Real.rpow_one] at h
        have h2 : 1 / (1 + |ρ.im|) ^ 2 ≤ 1 / (1 + T) := by
          apply one_div_le_one_div_of_le (by linarith)
          nlinarith
        have h3 : x ^ ρ.re * (1 / (1 + |ρ.im|) ^ 2) ≤ x * (1 / (1 + T)) :=
          mul_le_mul h1 h2 hinv0 hx0.le
        have h4 : x * (1 / (1 + T)) ≤ x * δ := by
          rw [hδ]
          exact mul_le_mul_of_nonneg_left (by linarith) hx0.le
        exact h3.trans h4
    have hfour := inv_one_add_sq_le_four_re hβ.1.le hβ.2.le
    have hinv0 : 0 ≤ 1 / (1 + |ρ.im|) ^ 2 := by positivity
    have hsplit : B / (1 + |ρ.im|) ^ 4 = B * (1 / (1 + |ρ.im|) ^ 2) * (1 / (1 + |ρ.im|) ^ 2) := by
      rw [div_eq_mul_inv, one_div, mul_assoc, ← mul_inv, ← pow_add]
    calc (zmult d ρ : ℝ) * x ^ ρ.re * ‖mellin w ρ‖
        ≤ (zmult d ρ : ℝ) * x ^ ρ.re * (B / (1 + |ρ.im|) ^ 4) :=
          mul_le_mul_of_nonneg_left hW (mul_nonneg hm0 hxβ0)
      _ = ((zmult d ρ : ℝ) * (1 / (1 + |ρ.im|) ^ 2)) * B *
            (x ^ ρ.re * (1 / (1 + |ρ.im|) ^ 2)) := by rw [hsplit]; ring
      _ ≤ ((zmult d ρ : ℝ) * (1 / (1 + |ρ.im|) ^ 2)) * B * (x * δ) :=
          mul_le_mul_of_nonneg_left hclaim (mul_nonneg (mul_nonneg hm0 hinv0) hB)
      _ ≤ ((zmult d ρ : ℝ) * (4 * ((2 - ρ)⁻¹).re)) * B * (x * δ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hfour hm0) hB) (mul_nonneg hx0.le hδ0)
      _ = 4 * (B * x * δ) * r ρ := by simp only [hr]; ring
  have hsum4 : HasSum (fun ρ ↦ 4 * (B * x * δ) * r ρ) (4 * (B * x * δ) * ∑' ρ, r ρ) :=
    hrsum.hasSum.mul_left _
  have hbound := tsum_of_norm_bounded hsum4 hterm
  rw [hrest.tsum_eq] at hbound
  -- the gamma remainder
  have hL0 : 0 ≤ Real.log (H + 5) := by have := one_le_log_add_five hH0; linarith
  have hdeg : (0 : ℝ) ≤ (d.degree : ℝ) := Nat.cast_nonneg _
  have hdl : (d.degree : ℝ) * Real.log (H + 5) ≤ lcond d H M := by
    have h1 := log_conductor_nonneg d
    have h2 := polarDeg_nonneg d
    unfold lcond
    linarith
  have hsqrt : Real.sqrt x ≤ x * δ := by
    have h1 : x ^ (1 / 2 : ℝ) ≤ x ^ (1 + -η) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    rw [Real.rpow_add hx0, Real.rpow_one, ← Real.sqrt_eq_rpow] at h1
    refine h1.trans ?_
    rw [hδ]
    exact mul_le_mul_of_nonneg_left (by linarith) hx0.le
  have hRb : ‖R‖ ≤ C₁ * B * lcond d H M * (x * δ) := by
    calc ‖R‖ ≤ C₁ * (d.degree : ℝ) * Real.log (H + 5) * B * Real.sqrt x := hR
      _ = C₁ * B * ((d.degree : ℝ) * Real.log (H + 5)) * Real.sqrt x := by ring
      _ ≤ C₁ * B * lcond d H M * (x * δ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hdl (mul_nonneg hC₁.le hB)) hsqrt
            (Real.sqrt_nonneg x) (mul_nonneg (mul_nonneg hC₁.le hB) hlc)
  have e : S - poleTerm d w x + ∑ ρ ∈ E, a ρ =
      R - (poleTerm d w x + R - S - ∑ ρ ∈ E, a ρ) := by ring
  rw [e]
  calc ‖R - (poleTerm d w x + R - S - ∑ ρ ∈ E, a ρ)‖
      ≤ ‖R‖ + ‖poleTerm d w x + R - S - ∑ ρ ∈ E, a ρ‖ := norm_sub_le _ _
    _ ≤ C₁ * B * lcond d H M * (x * δ) + 4 * (B * x * δ) * (C₂ * lcond d H M) :=
        add_le_add hRb (hbound.trans (mul_le_mul_of_nonneg_left hrle
          (mul_nonneg (by norm_num) hBxδ)))
    _ = (C₁ + 4 * C₂) * B * lcond d H M * x * δ := by ring

/-- **Smoothed explicit formula with the de la Vallée Poussin error term**
`x · exp(-c √log x)`, uniformly in the analytic conductor. -/
theorem explicit_formula_sqrtLog :
    ∃ C > (0 : ℝ), ∀ (d : AnalyticLFunctionData) (H M : ℝ), StandardL d → ShiftBound d H → 0 ≤ H →
      ‖logDeriv (LSeries d.coeff) 2‖ ≤ M →
      ∀ lam : ℕ → ℂ, LSeriesSummable lam 2 →
      (∀ t : ℝ, LSeries lam (2 + t * I) = -logDeriv (LSeries d.coeff) (2 + t * I)) →
      ∀ (w : ℝ → ℂ) (b B : ℝ), SmoothWeight w b B →
      ∀ (E : Finset ℂ) (c₀ Q D : ℝ), 0 < c₀ → 0 ≤ Q → 0 < D →
      (∀ ρ : ℂ, d.entireCompletion ρ = 0 → ρ ∉ E →
        c₀ / (Q + D * Real.log (2 * |ρ.im| + H + 5)) ≤ 1 - ρ.re) →
      ∀ x : ℝ, 3 ≤ x → Q + D * Real.log (H + 5) ≤ Real.sqrt (Real.log x) →
        ‖(∑' n : ℕ, lam n * w (n / x)) - poleTerm d w x +
            ∑ ρ ∈ E, (zmult d ρ : ℂ) * (x : ℂ) ^ ρ * mellin w ρ‖ ≤
          C * B * lcond d H M * x *
            Real.exp (-(min (1 / 2) (c₀ / (1 + 2 * D))) * Real.sqrt (Real.log x)) := by
  obtain ⟨C, hC, hE⟩ := explicit_formula_error
  refine ⟨2 * C, by positivity, ?_⟩
  intro d H M hd hH hH0 hM lam hsum hlam w b B hw E c₀ Q D hc₀ hQ hD hzf x hx hcond
  have hx0 : 0 < x := by linarith
  have hB := hw.B_nonneg
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
  have hlc := lcond_nonneg d hH0 hM0
  have hlogx : 1 ≤ Real.log x := by
    have h3 : Real.exp 1 ≤ x := by
      have := Real.exp_one_lt_d9
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 1) h3
  have hu2 : Real.sqrt (Real.log x) ^ 2 = Real.log x := Real.sq_sqrt (by linarith)
  have hu1 : 1 ≤ Real.sqrt (Real.log x) := Real.one_le_sqrt.mpr hlogx
  generalize Real.sqrt (Real.log x) = u at hu2 hu1 hcond ⊢
  have hu0 : 0 < u := by linarith
  have hD1 : 0 < 1 + 2 * D := by linarith
  have hc₁a : min (1 / 2) (c₀ / (1 + 2 * D)) ≤ 1 / 2 := min_le_left _ _
  have hc₁b : min (1 / 2) (c₀ / (1 + 2 * D)) ≤ c₀ / (1 + 2 * D) := min_le_right _ _
  have hc₁0 : 0 < min (1 / 2) (c₀ / (1 + 2 * D)) := lt_min (by norm_num) (div_pos hc₀ hD1)
  generalize min (1 / 2) (c₀ / (1 + 2 * D)) = c₁ at hc₁a hc₁b hc₁0 ⊢
  have hT1 : 1 ≤ Real.exp u := Real.one_le_exp hu0.le
  have hη0 : 0 ≤ min (1 / 2) (c₀ / ((1 + 2 * D) * u)) :=
    le_min (by norm_num) (div_pos hc₀ (mul_pos hD1 hu0)).le
  have hη1 : min (1 / 2) (c₀ / ((1 + 2 * D) * u)) ≤ 1 / 2 := min_le_left _ _
  have hL5 : 1 ≤ Real.log (H + 5) := one_le_log_add_five hH0
  have hzf' : ∀ ρ : ℂ, d.entireCompletion ρ = 0 → ρ ∉ E → |ρ.im| ≤ Real.exp u →
      min (1 / 2) (c₀ / ((1 + 2 * D) * u)) ≤ 1 - ρ.re := by
    intro ρ hz hρE hγ
    refine le_trans ?_ (hzf ρ hz hρE)
    have ha := abs_nonneg ρ.im
    have hpos : (0 : ℝ) < 2 * |ρ.im| + H + 5 := by linarith
    have h6 : 1 ≤ Real.log (2 * |ρ.im| + H + 5) :=
      one_le_log_add_five (x := 2 * |ρ.im| + H) (by linarith)
    have hΔ0 : 0 < Q + D * Real.log (2 * |ρ.im| + H + 5) := by
      have h := mul_le_mul_of_nonneg_left h6 hD.le
      linarith
    have hΔ : Q + D * Real.log (2 * |ρ.im| + H + 5) ≤ (1 + 2 * D) * u := by
      have h1 : 2 * |ρ.im| + H + 5 ≤ 2 * Real.exp u * (H + 5) := by
        nlinarith [mul_nonneg hH0 (sub_nonneg.mpr hT1)]
      have h2 : Real.log (2 * |ρ.im| + H + 5) ≤ Real.log (2 * Real.exp u * (H + 5)) :=
        Real.log_le_log hpos h1
      have hexp : (0 : ℝ) < Real.exp u := Real.exp_pos u
      have h3 : Real.log (2 * Real.exp u * (H + 5)) = Real.log 2 + u + Real.log (H + 5) := by
        have hH5 : H + 5 ≠ 0 := ne_of_gt (by linarith)
        have h2e : 2 * Real.exp u ≠ 0 := ne_of_gt (by linarith)
        rw [Real.log_mul h2e hH5, Real.log_mul (by norm_num) hexp.ne', Real.log_exp]
      have h4 : Real.log 2 ≤ 1 := by
        have := Real.log_two_lt_d9
        linarith
      have h5 : D * Real.log (2 * |ρ.im| + H + 5) ≤ D * (Real.log 2 + u + Real.log (H + 5)) :=
        mul_le_mul_of_nonneg_left (h2.trans h3.le) hD.le
      have h7 : D * Real.log 2 ≤ D * u := mul_le_mul_of_nonneg_left (h4.trans hu1) hD.le
      linarith
    calc min (1 / 2) (c₀ / ((1 + 2 * D) * u)) ≤ c₀ / ((1 + 2 * D) * u) := min_le_right _ _
      _ ≤ c₀ / (Q + D * Real.log (2 * |ρ.im| + H + 5)) :=
          div_le_div_of_nonneg_left hc₀.le hΔ0 hΔ
  have hmain := hE d H M hd hH hH0 hM lam hsum hlam w b B hw x (by linarith) E (Real.exp u)
    (min (1 / 2) (c₀ / ((1 + 2 * D) * u))) (by linarith) hη0 hη1 hzf'
  refine hmain.trans ?_
  have hxη : x ^ (-(min (1 / 2) (c₀ / ((1 + 2 * D) * u)))) ≤ Real.exp (-c₁ * u) := by
    rw [Real.rpow_def_of_pos hx0, ← hu2]
    apply Real.exp_le_exp.mpr
    have key : c₁ * u ≤ min (1 / 2) (c₀ / ((1 + 2 * D) * u)) * u ^ 2 := by
      rcases min_choice (1 / 2) (c₀ / ((1 + 2 * D) * u)) with h | h
      · rw [h]
        have h1 : c₁ * u ≤ 1 / 2 * u := mul_le_mul_of_nonneg_right hc₁a hu0.le
        have h2 : u * 1 ≤ u * u := mul_le_mul_of_nonneg_left hu1 hu0.le
        nlinarith
      · rw [h]
        have e : c₀ / ((1 + 2 * D) * u) * u ^ 2 = c₀ / (1 + 2 * D) * u := by
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div,
            div_eq_div_iff (mul_ne_zero hD1.ne' hu0.ne') hD1.ne']
          ring
        rw [e]
        exact mul_le_mul_of_nonneg_right hc₁b hu0.le
    linarith
  have hTb : 1 / (1 + Real.exp u) ≤ Real.exp (-c₁ * u) := by
    have h1 : 1 / (1 + Real.exp u) ≤ 1 / Real.exp u :=
      one_div_le_one_div_of_le (Real.exp_pos u) (by linarith)
    have h2 : 1 / Real.exp u = Real.exp (-u) := by rw [Real.exp_neg, one_div]
    have h3 : Real.exp (-u) ≤ Real.exp (-c₁ * u) := by
      apply Real.exp_le_exp.mpr
      have : c₁ * u ≤ 1 * u := mul_le_mul_of_nonneg_right (by linarith) hu0.le
      linarith
    linarith
  have hpre : 0 ≤ C * B * lcond d H M * x :=
    mul_nonneg (mul_nonneg (mul_nonneg hC.le hB) hlc) hx0.le
  calc C * B * lcond d H M * x *
        (x ^ (-(min (1 / 2) (c₀ / ((1 + 2 * D) * u)))) + 1 / (1 + Real.exp u))
      ≤ C * B * lcond d H M * x * (Real.exp (-c₁ * u) + Real.exp (-c₁ * u)) :=
        mul_le_mul_of_nonneg_left (add_le_add hxη hTb) hpre
    _ = 2 * C * B * lcond d H M * x * Real.exp (-c₁ * u) := by ring

end ManinKP.Kai
