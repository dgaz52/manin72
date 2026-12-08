module

public import Mathproof.Manin72Full.GlueFinal
public import Mathproof.Manin72Full.GlueKPLiteralFinal
public import Mathproof.Manin72Full.TotallyRealAssemble
public import Mathproof.Manin72Full.DischargeSiegelTau

@[expose] public section

/-! # Manin's Conjecture 7.2 (final form)

Depends on the standard axioms, `siegelFourSquares_proved` (Siegel 1921, proved via Hasse–Minkowski in DischargeSiegelTau),
and the explicit hypothesis `KoymansPaganoRankStability`. Mordell–Weil is proved in-tree. The old
axiom `koymans_pagano_integer_definitions` is not imported. -/

namespace ManinKP

open ManinKP.DischargeSiegel

/-- **Manin's Conjecture 7.2**: every fixed nonzero integral bilinear map has undecidable
solvability, given rank stability in quadratic extensions. -/
theorem manin72 (hKP : KoymansPaganoRankStability) :
    ∀ {m n p : ℕ} (B : (Fin m → ℤ) →ₗ[ℤ] (Fin n → ℤ) →ₗ[ℤ] (Fin p → ℤ)), B ≠ 0 →
      ¬ ComputablePred (ManinBilinear.rawSat B) :=
  manin72_of_real (totallyRealIntegerSystems_of_siegel siegelFourSquares_proved) hKP

/-- **Manin's Conjecture 7.2** from the literal Koymans–Pagano Corollary 2.5. -/
theorem manin72_kp25 (hKP : KoymansPaganoCorollary25) :
    ∀ {m n p : ℕ} (B : (Fin m → ℤ) →ₗ[ℤ] (Fin n → ℤ) →ₗ[ℤ] (Fin p → ℤ)), B ≠ 0 →
      ¬ ComputablePred (ManinBilinear.rawSat B) :=
  fun B hB => manin72_of_poonen_kp25 (totallyRealIntegerSystems_of_siegel siegelFourSquares_proved)
    mordellWeilNumberField poonenSetProperties hKP B hB

end ManinKP

