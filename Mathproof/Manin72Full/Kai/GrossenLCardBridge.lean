module

public import Mathproof.Manin72Full.Kai.GrossenLClassFE
public import Mathproof.Manin72Full.Kai.GrossenLCardBounds
public import Mathproof.Manin72Full.Kai.HeckeBridgeLType

import all TauCeti.NumberTheory.ArithmeticDirichletSeries.Weight
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.NormCoeff
@[expose] public section

/-!
# The card of F3's `GrossenChar.heckeChar`  (lane F16)

The card statements specialised to `χ = ψ.heckeChar hinf` (F3-4, `HeckeBridgeLType`).  No
normalisation of `T` is needed: `heckeCard` twists by `heckeAvgImShift` internally.
-/

open Complex NumberField NumberField.InfinitePlace
  TauCeti TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter TauCeti.LFunctions
open scoped BigOperators NumberField

namespace ManinKP.Kai

noncomputable section

variable {K : Type*} [Field K] [NumberField K] {𝔪 : Modulus K} {T : InfType K}

/-- The primitive card attached to an ideal-theoretic Grössencharacter. -/
def GrossenChar.card (ψ : GrossenChar 𝔪 T) (hinf : 𝔪.infinitePart = ∅) : AnalyticLFunctionData :=
  heckeCard (ψ.heckeChar hinf) (ψ.shift_heckeChar hinf)

theorem GrossenChar.card_coeff (ψ : GrossenChar 𝔪 T) (hinf : 𝔪.infinitePart = ∅) :
    (ψ.card hinf).coeff = normCoeff K
      (unitaryHeckeWeight (ψ.heckeChar hinf) (ψ.shift_heckeChar hinf)).1.toIdealArithmeticFunction := by
  rfl

theorem GrossenChar.card_polarOrder (ψ : GrossenChar 𝔪 T) (hinf : 𝔪.infinitePart = ∅) :
    (ψ.card hinf).polarOrder = 0 := rfl

theorem GrossenChar.card_degree (ψ : GrossenChar 𝔪 T) (hinf : 𝔪.infinitePart = ∅) :
    (ψ.card hinf).degree = Module.finrank ℚ K :=
  heckeCard_degree _ _

theorem GrossenChar.card_conductor (ψ : GrossenChar 𝔪 T) (hinf : 𝔪.infinitePart = ∅) :
    ((ψ.card hinf).conductor : ℕ) =
      (discr K).natAbs * Ideal.absNorm (ψ.heckeChar hinf).finiteConductor := rfl

theorem GrossenChar.shiftBound_card (ψ : GrossenChar 𝔪 T) (hinf : 𝔪.infinitePart = ∅) :
    ShiftBound (ψ.card hinf) (heckeHeight (ψ.heckeChar hinf)) :=
  shiftBound_heckeCard _ _

/-- **`StandardL` for the card of `ψ`**, for `ψ` not a norm power on the ideals prime to `𝔪`,
given the per-class dual identity of the normalised twist of `ψ.heckeChar`. -/
theorem GrossenChar.standardL_card (ψ : GrossenChar 𝔪 T) (hinf : 𝔪.infinitePart = ∅)
    (hnt : ∀ t : ℝ, ∃ J ∈ integralIdealsPrimeTo 𝔪,
      ψ.val J ≠ ((Ideal.absNorm J : ℕ) : ℂ) ^ (-(Complex.I * (t : ℂ))))
    (h : HeckeDualClassFE (heckeNormalize (ψ.heckeChar hinf))
      (shift_heckeNormalize (ψ.shift_heckeChar hinf))) :
    StandardL (ψ.card hinf) :=
  standardL_heckeCard_of_dualClassFE (ψ.shift_heckeChar hinf)
    (ψ.heckeChar_ne_normPow hinf hnt) h

end

end ManinKP.Kai
