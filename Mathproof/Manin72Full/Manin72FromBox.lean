module

public import Mathproof.Manin72Full.Manin72Discharged
public import Mathproof.Manin72Full.DischargePrimeAP3Final
public import Mathproof.Manin72Full.Kai.ArcsDischarged

@[expose] public section

/-!
# Manin 7.2 from the box prime number theorem with error term

Composition, on v4.36, of
* `ManinKP.Kai.kaiCor92U2_of_boxPNTError : BoxPNTError → KaiCor92U2`,
* `ManinKP.PrimeAP3.primeAP3NumberField_of_kai : KaiCor92U2 → PrimeAP3NumberField`,
* `ManinKP.Manin72Discharged.manin72_of_primeAP3`.

The single remaining hypothesis is `ManinKP.Kai.BoxPNTError`.
-/

namespace ManinKP.Manin72FromBox

theorem manin72_of_boxPNTError (hP : ManinKP.Kai.BoxPNTError) :
    ∀ {m n p : ℕ} (B : (Fin m → ℤ) →ₗ[ℤ] (Fin n → ℤ) →ₗ[ℤ] (Fin p → ℤ)), B ≠ 0 →
      ¬ ComputablePred (ManinBilinear.rawSat B) :=
  ManinKP.Manin72Discharged.manin72_of_primeAP3
    (ManinKP.PrimeAP3.primeAP3NumberField_of_kai (ManinKP.Kai.kaiCor92U2_of_boxPNTError hP))

end ManinKP.Manin72FromBox
