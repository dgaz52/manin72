module

public import Mathproof.Manin72Full.Kai.ExplicitFormulaKernel
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

/-!
# F1 (Kai campaign): moving a vertical line of integration

`integral_vline_eq_of_bound`: if `f` is holomorphic on the closed strip `a ≤ Re s ≤ b` and
`‖f(s)‖ ≤ A / (1 + (Im s)²)` there, then `∫ f(a + it) dt = ∫ f(b + it) dt`.
This is Cauchy's theorem on the rectangles `[a, b] × [-T, T]` with `T → ∞`.
-/

open Complex MeasureTheory Set Filter Topology
open scoped Real

namespace ManinKP.Kai

/-- **Shifting a vertical line** across a strip of holomorphy, with `1/(1+t²)` decay. -/
theorem integral_vline_eq_of_bound {f : ℂ → ℂ} {a b A : ℝ} (hab : a ≤ b)
    (hf : DifferentiableOn ℂ f {s : ℂ | a ≤ s.re ∧ s.re ≤ b})
    (hbd : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖f s‖ ≤ A * (1 + s.im ^ 2)⁻¹) :
    ∫ t : ℝ, f ((a : ℂ) + t * I) = ∫ t : ℝ, f ((b : ℂ) + t * I) := by
  have hmem : ∀ σ : ℝ, a ≤ σ → σ ≤ b → ∀ t : ℝ,
      ((σ : ℂ) + t * I) ∈ {s : ℂ | a ≤ s.re ∧ s.re ≤ b} := fun σ h1 h2 t ↦ by
    simp [h1, h2]
  have hcont : ∀ σ : ℝ, a ≤ σ → σ ≤ b → Continuous fun t : ℝ ↦ f ((σ : ℂ) + t * I) :=
    fun σ h1 h2 ↦ hf.continuousOn.comp_continuous (continuous_vline σ) (hmem σ h1 h2)
  have hbdl : ∀ σ : ℝ, a ≤ σ → σ ≤ b → ∀ t : ℝ,
      ‖f ((σ : ℂ) + t * I)‖ ≤ A * (1 + t ^ 2)⁻¹ := fun σ h1 h2 t ↦ by
    have h := hbd ((σ : ℂ) + t * I) (by simp [h1]) (by simp [h2])
    simpa using h
  have hia := integrable_of_le_inv_one_add_sq (hcont a le_rfl hab) (hbdl a le_rfl hab)
  have hib := integrable_of_le_inv_one_add_sq (hcont b hab le_rfl) (hbdl b hab le_rfl)
  -- the truncated difference is bounded by the two horizontal sides
  have hkey : ∀ T : ℝ, 0 ≤ T →
      ‖(∫ y : ℝ in -T..T, f ((b : ℂ) + y * I)) - ∫ y : ℝ in -T..T, f ((a : ℂ) + y * I)‖ ≤
        2 * (b - a) * A * (1 + T ^ 2)⁻¹ := by
    intro T hT
    have hrect : (∫ x : ℝ in a..b, f ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
        (∫ x : ℝ in a..b, f ((x : ℂ) + (T : ℂ) * I)) +
        I • (∫ y : ℝ in -T..T, f ((b : ℂ) + y * I)) -
        I • (∫ y : ℝ in -T..T, f ((a : ℂ) + y * I)) = 0 :=
      integral_boundary_rect_eq_zero_of_differentiableOn f (⟨a, -T⟩ : ℂ) ⟨b, T⟩
        (hf.mono fun s hs ↦ by
          rw [Complex.mem_reProdIm] at hs
          have h1 : s.re ∈ Icc a b := by simpa [uIcc_of_le hab] using hs.1
          exact ⟨h1.1, h1.2⟩)
    have hh : ∀ τ : ℝ, τ ^ 2 = T ^ 2 →
        ‖∫ x : ℝ in a..b, f ((x : ℂ) + (τ : ℂ) * I)‖ ≤ A * (1 + T ^ 2)⁻¹ * |b - a| := by
      intro τ hτ
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
      rw [uIoc_of_le hab] at hx
      have h := hbdl x hx.1.le hx.2 τ
      rwa [hτ] at h
    have h1 := hh (-T) (by ring)
    have h2 := hh T rfl
    rw [abs_of_nonneg (sub_nonneg.mpr hab)] at h1 h2
    generalize (∫ x : ℝ in a..b, f ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) = Hm at hrect h1
    generalize (∫ x : ℝ in a..b, f ((x : ℂ) + (T : ℂ) * I)) = Hp at hrect h2
    generalize (∫ y : ℝ in -T..T, f ((b : ℂ) + y * I)) = Vb at hrect ⊢
    generalize (∫ y : ℝ in -T..T, f ((a : ℂ) + y * I)) = Va at hrect ⊢
    simp only [smul_eq_mul] at hrect
    have hD : Vb - Va = I * (Hm - Hp) := by
      linear_combination (-I) * hrect + (Vb - Va) * Complex.I_mul_I
    rw [hD, norm_mul, Complex.norm_I, one_mul]
    have e : 2 * (b - a) * A * (1 + T ^ 2)⁻¹ =
        A * (1 + T ^ 2)⁻¹ * (b - a) + A * (1 + T ^ 2)⁻¹ * (b - a) := by ring
    rw [e]
    exact (norm_sub_le _ _).trans (add_le_add h1 h2)
  have hlim : Tendsto (fun T : ℝ ↦ (∫ y : ℝ in -T..T, f ((b : ℂ) + y * I)) -
      ∫ y : ℝ in -T..T, f ((a : ℂ) + y * I)) atTop
      (𝓝 ((∫ t : ℝ, f ((b : ℂ) + t * I)) - ∫ t : ℝ, f ((a : ℂ) + t * I))) :=
    (intervalIntegral_tendsto_integral hib tendsto_neg_atTop_atBot tendsto_id).sub
      (intervalIntegral_tendsto_integral hia tendsto_neg_atTop_atBot tendsto_id)
  have hzero : Tendsto (fun T : ℝ ↦ (∫ y : ℝ in -T..T, f ((b : ℂ) + y * I)) -
      ∫ y : ℝ in -T..T, f ((a : ℂ) + y * I)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun T : ℝ ↦ 2 * (b - a) * A * (1 + T ^ 2)⁻¹) ?_ ?_
    · filter_upwards [eventually_ge_atTop 0] with T hT using hkey T hT
    · have h0 : Tendsto (fun T : ℝ ↦ (1 + T ^ 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop two_ne_zero))
      simpa using h0.const_mul (2 * (b - a) * A)
  have h := tendsto_nhds_unique hlim hzero
  exact (sub_eq_zero.mp h).symm

end ManinKP.Kai
