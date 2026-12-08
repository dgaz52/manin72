module

public import Mathproof.Manin72Full.Kai.GrossenLCard

@[expose] public section

/-!
# Degree and shift bound of the Grössencharacter card  (lane F16)

The fields F14's `CardFor` asks for besides `StandardL`: `degree = [K : ℚ]` and
`ShiftBound (heckeCard χ hχ) (heckeHeight χ)` with the explicit height
`heckeHeight χ = Σ_w ([p_w] or |m_w|) + Σ_w |v_w| + |τ|`.
(The conductor is `heckeCard_conductor`, the coefficients `heckeCard_coeff`, both `rfl`.)
-/

open Complex NumberField NumberField.InfinitePlace
  TauCeti TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter TauCeti.LFunctions
open scoped BigOperators NumberField

namespace ManinKP.Kai

noncomputable section

attribute [local instance] Classical.propDecidable

variable {K : Type*} [Field K] [NumberField K]

/-- The infinity-type height of `χ`. -/
def heckeHeight (χ : HeckeCharacter K) : ℝ :=
  (∑ w : InfinitePlace K,
      ((harmonicPlaceDeg (heckeRealParity χ) (heckeComplexFreq χ) w : ℝ) +
        |heckeImagExp χ w|)) + |heckeAvgImShift χ|

theorem heckeCard_degree (χ : HeckeCharacter K) (hχ : χ.shift = 0) :
    (heckeCard χ hχ).degree = Module.finrank ℚ K := by
  have hcR : (heckeGammaR χ).card = Fintype.card {w : InfinitePlace K // w.IsReal} := by
    rw [heckeGammaR, Multiset.card_map]; rfl
  have hcC : (heckeGammaC χ).card = Fintype.card {w : InfinitePlace K // w.IsComplex} := by
    rw [heckeGammaC, Multiset.card_map]; rfl
  rw [AnalyticLFunctionData.degree_def, heckeCard_gammaR, heckeCard_gammaC, hcR, hcC]
  convert card_add_two_mul_card_eq_rank K

theorem term_le_height (χ : HeckeCharacter K) (w : InfinitePlace K) :
    (harmonicPlaceDeg (heckeRealParity χ) (heckeComplexFreq χ) w : ℝ) + |heckeImagExp χ w| +
      |heckeAvgImShift χ| ≤ heckeHeight χ := by
  have h := Finset.single_le_sum
    (f := fun w : InfinitePlace K ↦
      ((harmonicPlaceDeg (heckeRealParity χ) (heckeComplexFreq χ) w : ℝ) + |heckeImagExp χ w|))
    (fun w _ ↦ add_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) (Finset.mem_univ w)
  unfold heckeHeight
  linarith

theorem norm_I_mul_ofReal (x : ℝ) : ‖Complex.I * (x : ℂ)‖ = |x| := by
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

theorem shiftBound_heckeCard (χ : HeckeCharacter K) (hχ : χ.shift = 0) :
    ShiftBound (heckeCard χ hχ) (heckeHeight χ) := by
  refine ⟨fun μ hμ ↦ ?_, fun ν hν ↦ ?_⟩
  · rw [heckeCard_gammaR, heckeGammaR, Multiset.mem_map] at hμ
    obtain ⟨w, -, rfl⟩ := hμ
    refine ⟨by
      have h0 : (0 : ℝ) ≤ (harmonicPlaceDeg (heckeRealParity χ) (heckeComplexFreq χ) w.1 : ℝ) :=
        Nat.cast_nonneg _
      simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re]
      linarith, ?_⟩
    have h1 := norm_add_le
      ((harmonicPlaceDeg (heckeRealParity χ) (heckeComplexFreq χ) w.1 : ℂ) -
        Complex.I * (heckeImagExp χ w.1 : ℂ)) (Complex.I * (heckeAvgImShift χ : ℂ))
    have h2 := norm_sub_le
      (harmonicPlaceDeg (heckeRealParity χ) (heckeComplexFreq χ) w.1 : ℂ)
      (Complex.I * (heckeImagExp χ w.1 : ℂ))
    rw [norm_I_mul_ofReal] at h1 h2
    rw [Complex.norm_natCast] at h2
    have h3 := term_le_height χ w.1
    linarith
  · rw [heckeCard_gammaC, heckeGammaC, Multiset.mem_map] at hν
    obtain ⟨w, -, rfl⟩ := hν
    refine ⟨by
      have h0 : (0 : ℝ) ≤ (harmonicPlaceDeg (heckeRealParity χ) (heckeComplexFreq χ) w.1 : ℝ) :=
        Nat.cast_nonneg _
      simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofNat_re, Complex.natCast_re]
      linarith, ?_⟩
    have h1 := norm_add_le
      ((harmonicPlaceDeg (heckeRealParity χ) (heckeComplexFreq χ) w.1 : ℂ) / 2 -
        Complex.I * (heckeImagExp χ w.1 : ℂ)) (Complex.I * (heckeAvgImShift χ : ℂ))
    have h2 := norm_sub_le
      ((harmonicPlaceDeg (heckeRealParity χ) (heckeComplexFreq χ) w.1 : ℂ) / 2)
      (Complex.I * (heckeImagExp χ w.1 : ℂ))
    rw [norm_I_mul_ofReal] at h1 h2
    have h4 : ‖(harmonicPlaceDeg (heckeRealParity χ) (heckeComplexFreq χ) w.1 : ℂ) / 2‖ ≤
        (harmonicPlaceDeg (heckeRealParity χ) (heckeComplexFreq χ) w.1 : ℝ) := by
      rw [norm_div, Complex.norm_natCast, Complex.norm_ofNat]
      have h0 : (0 : ℝ) ≤ (harmonicPlaceDeg (heckeRealParity χ) (heckeComplexFreq χ) w.1 : ℝ) :=
        Nat.cast_nonneg _
      linarith
    have h3 := term_le_height χ w.1
    linarith

end

end ManinKP.Kai
