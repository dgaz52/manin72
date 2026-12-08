module

public import Mathproof.Manin72Full.ZywinaRegionPhi
public import Mathproof.Manin72Full.DischargeCasselsTauFinal
public import Mathproof.Manin72Full.DischargeRayClassTau
public import Mathproof.Manin72Full.DischargeReciprocityTau
public import Mathproof.Manin72Full.DischargeDyadic
public import Mathproof.Manin72Full.DischargeWeakApprox
public import Mathproof.Manin72Full.DischargeFrobenius
public import Mathproof.Manin72Full.DischargeSiegelTau

@[expose] public section

/-!
# Manin's Conjecture 7.2 with six of the seven classical hypotheses discharged (v4.36)

`manin72_zywina_classical` proved 7.2 from seven named classical hypotheses. Six of them are proved
here, and the theorem below depends on the remaining one, `PrimeAP3NumberField`, only:

* `CasselsSelmerRatio`       — `DischargeCasselsTau.casselsSelmerRatio_proved`
* `RayClassPrimes`           — `DischargeRayClassTau.rayClassPrimes_proved`
* `QuadraticReciprocityK`    — `DischargeReciprocity.quadraticReciprocityK_proved`
* `DyadicSquareClassCount`   — `DischargeDyadic.dyadicSquareClassCount_proved`
* `WeakApproxSquareClasses`  — `DischargeWeakApprox.weakApproxSquareClasses_proved`
* `MultiquadraticFrobenius`  — `multiquadraticFrobenius_proved`

Siegel's four-squares theorem is also proved (`DischargeSiegel.siegelFourSquares_proved`).
`PrimeAP3NumberField` is reduced to Kai's Cor. 9.2 (`KaiCor92U2`) in the v4.33 files
(`DischargePrimeAP3Final.primeAP3NumberField_of_kai`), and that is in progress in `Kai/`.
-/

namespace ManinKP.Manin72Discharged

open ManinKP.ZywinaRegion

theorem manin72_of_primeAP3 (hAP : PrimeAP3NumberField) :
    ∀ {m n p : ℕ} (B : (Fin m → ℤ) →ₗ[ℤ] (Fin n → ℤ) →ₗ[ℤ] (Fin p → ℤ)), B ≠ 0 →
      ¬ ComputablePred (ManinBilinear.rawSat B) :=
  manin72_zywina_classical hAP DischargeCasselsTau.casselsSelmerRatio_proved
    DischargeRayClassTau.rayClassPrimes_proved DischargeReciprocity.quadraticReciprocityK_proved
    DischargeDyadic.dyadicSquareClassCount_proved DischargeWeakApprox.weakApproxSquareClasses_proved
    multiquadraticFrobenius_proved

end ManinKP.Manin72Discharged
