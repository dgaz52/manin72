module

public import Mathproof.Manin72Full.Manin72FromBox
public import Mathproof.Manin72Full.Kai.BoxPNTFinal
public import Mathproof.Manin72Full.Kai.HeckeBridgeCoeff
public import Mathproof.Manin72Full.Kai.GrossenPNTFinal

@[expose] public section

/-! # Manin 7.2 from the L-function cards of Grössencharacters

Chain: `GrossenCards → GrossenPNT → HeckePrimeSumError → BoxPNTError → KaiCor92U2 →
PrimeAP3NumberField → 7.2`. -/

namespace ManinKP.Manin72FromCards

/-- **Manin's Conjecture 7.2** from the analytic cards (ζ_K and every unitary Grössencharacter). -/
theorem manin72_of_grossenCards (hC : ManinKP.Kai.GrossenCards) :
    ∀ {m n p : ℕ} (B : (Fin m → ℤ) →ₗ[ℤ] (Fin n → ℤ) →ₗ[ℤ] (Fin p → ℤ)), B ≠ 0 →
      ¬ ComputablePred (ManinBilinear.rawSat B) :=
  ManinKP.Manin72FromBox.manin72_of_boxPNTError
    (ManinKP.Kai.boxPNTError_of_hecke
      (ManinKP.Kai.heckePrimeSumError_of_grossenPNT' (ManinKP.Kai.grossenPNT_of_cards' hC)))

end ManinKP.Manin72FromCards
