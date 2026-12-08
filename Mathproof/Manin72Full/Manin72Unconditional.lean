module

public import Mathproof.Manin72Full.Manin72FromCards
public import Mathproof.Manin72Full.Kai.GrossenCardsFinal

@[expose] public section

/-! # Manin 7.2, unconditional

`Manin72FromCards.manin72_of_grossenCards` applied to the proved cards `Kai.grossenCards`. -/

namespace ManinKP.Manin72Unconditional

/-- **Manin's Conjecture 7.2.** -/
theorem manin72_proved : ∀ {m n p : ℕ} (B : (Fin m → ℤ) →ₗ[ℤ] (Fin n → ℤ) →ₗ[ℤ] (Fin p → ℤ)), B ≠ 0 →
    ¬ ComputablePred (ManinBilinear.rawSat B) :=
  ManinKP.Manin72FromCards.manin72_of_grossenCards ManinKP.Kai.grossenCards

end ManinKP.Manin72Unconditional
