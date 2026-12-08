module

public import Mathproof.Manin72Full.Kai.GrossenLGaussFE
public import Mathproof.Manin72Full.Kai.GrossenLCardBridge

@[expose] public section

/-!
# `StandardL` for the card of an ideal-theoretic Grössencharacter, unconditionally  (lane F15)

F16's `GrossenChar.standardL_card` with its hypothesis `HeckeDualClassFE` discharged by
`heckeDualClassFE` (`GrossenLGaussFE.lean`).
-/

open Complex NumberField NumberField.InfinitePlace
  TauCeti TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter TauCeti.LFunctions
open scoped BigOperators NumberField

namespace ManinKP.Kai

noncomputable section

variable {K : Type*} [Field K] [NumberField K] {𝔪 : Modulus K} {T : InfType K}

/-- **`StandardL` for the card of `ψ`**, for `ψ` not a norm power on the ideals prime to `𝔪`. -/
theorem GrossenChar.standardL_card_of_ne_normPow (ψ : GrossenChar 𝔪 T)
    (hinf : 𝔪.infinitePart = ∅)
    (hnt : ∀ t : ℝ, ∃ J ∈ integralIdealsPrimeTo 𝔪,
      ψ.val J ≠ ((Ideal.absNorm J : ℕ) : ℂ) ^ (-(Complex.I * (t : ℂ)))) :
    StandardL (ψ.card hinf) :=
  ψ.standardL_card hinf hnt
    (heckeDualClassFE (shift_heckeNormalize (ψ.shift_heckeChar hinf))
      (heckeAvgImShift_heckeNormalize (ψ.heckeChar hinf)))

end

end ManinKP.Kai
