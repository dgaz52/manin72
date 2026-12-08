module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.HeckeCharacterL
import all PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.HeckeCharacterL
public import Mathproof.Manin72Full.Kai.GrossenLClass

@[expose] public section

/-! # Non-vanishing on `Re s ≥ 1` of the entire completed Hecke L-function (lane F7) -/
open Complex Filter IsDedekindDomain MeasureTheory NumberField NumberField.InfinitePlace
  NumberField.InfinitePlace.Completion NumberField.mixedEmbedding
  NumberField.mixedEmbedding.fundamentalCone NumberField.Units Set Submodule
  TauCeti TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
  TauCeti.NumberField.mixedEmbedding TauCeti.LFunctions Topology
open scoped BigOperators ComplexOrder NumberField Pointwise nonZeroDivisors

namespace ManinKP.Kai

noncomputable section

attribute [local instance] Classical.propDecidable

variable {K : Type*} [Field K] [NumberField K]

/-- The entire function of `exists_entire_orderLE_one_completedHecke` **does not vanish on
`Re s ≥ 1`, `s ≠ 1`**, when `χ` is not a pure imaginary norm power.  (Non-vanishing of the
L-function itself is PaperLib's `unitaryHeckeLFunction_ne_zero_of_one_le_re`; here it is transported
to the entire completed function by the identity theorem on `Re s > 0`.) -/
theorem exists_entire_completedHecke_ne_zero
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) (havg : heckeAvgImShift χ = 0)
    (hnt : ∀ t : ℝ, χ ≠ HeckeCharacter.normPow K (Complex.I * t)) :
    ∃ Ξ : ℂ → ℂ, Differentiable ℂ Ξ ∧ TauCeti.OrderLE Ξ 1 ∧
      (∀ s : ℂ, 1 < s.re →
        Ξ s = s * (s - 1) *
          (heckeGammaFactor (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ) s *
            LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction) s)) ∧
      ∀ s : ℂ, 1 ≤ s.re → s ≠ 1 → Ξ s ≠ 0 := by
  obtain ⟨Ξ, hd, ho, heq⟩ := exists_entire_orderLE_one_completedHecke hχ havg
  obtain ⟨f, hf_an, hf_eq⟩ := exists_analyticOnNhd_eqOn_LSeries_unitaryHeckeCharacter hχ hnt
  refine ⟨Ξ, hd, ho, heq, fun s hs hs1 ↦ ?_⟩
  have hU_open : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hU_conn : IsPreconnected {z : ℂ | 0 < z.re} := (convex_halfSpace_re_gt 0).isPreconnected
  have hγ_an : AnalyticOnNhd ℂ
      (heckeGammaFactor (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ))
      {z : ℂ | 0 < z.re} :=
    DifferentiableOn.analyticOnNhd
      (fun z hz ↦ (differentiableAt_heckeGammaFactor_of_re_pos _ _ _ hz).differentiableWithinAt)
      hU_open
  have hG : AnalyticOnNhd ℂ (fun z : ℂ ↦ z * (z - 1) *
      (heckeGammaFactor (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ) z * f z))
      {z : ℂ | 0 < z.re} := fun z hz ↦
    (analyticAt_id.mul (analyticAt_id.sub analyticAt_const)).mul ((hγ_an z hz).mul (hf_an z hz))
  have hΞ : AnalyticOnNhd ℂ Ξ {z : ℂ | 0 < z.re} := fun z _ ↦ hd.analyticAt z
  have h2 : (2 : ℂ) ∈ {z : ℂ | 0 < z.re} := by simp
  have hev : Ξ =ᶠ[𝓝 (2 : ℂ)] fun z : ℂ ↦ z * (z - 1) *
      (heckeGammaFactor (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ) z * f z) := by
    have hmem : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    filter_upwards [hmem] with z hz
    rw [heq z hz, hf_eq hz]
  have hEq := hΞ.eqOn_of_preconnected_of_eventuallyEq hG hU_conn h2 hev
  have hsU : 0 < s.re := lt_of_lt_of_le zero_lt_one hs
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hsU
  have hval : Ξ s = s * (s - 1) *
      (heckeGammaFactor (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ) s * f s) :=
    hEq hsU
  rw [hval]
  exact mul_ne_zero (mul_ne_zero hs0 (sub_ne_zero.mpr hs1))
    (mul_ne_zero (heckeGammaFactor_ne_zero_of_re_pos _ _ _ hsU)
      (unitaryHeckeLFunction_ne_zero_of_one_le_re hχ hnt hf_an hf_eq hs))

end

end ManinKP.Kai
