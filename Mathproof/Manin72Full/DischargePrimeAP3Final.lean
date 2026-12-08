module

public import Mathproof.Manin72Full.DischargePrimeAP3Package
public import Mathproof.Manin72Full.DischargePrimeAP3SieveCheck

@[expose] public section

/-!
# PrimeAP3NumberField from Kai's Cor. 9.2 alone

Composition of the PrimeAP3 discharge.
* `cramerTripleLower_proved` (P6): the Cramér 3-pattern lower bound (T4), via the Brun pure sieve.
* `circleMethodCoreStrong_of_kai` (P4f): the strong circle-method core from Kai's Cor. 9.2 and T4.
* `primeAP3NumberField_of_strongCore` (P7): the packaging into `PrimeAP3NumberField`.

The single remaining hypothesis is `KaiCor92U2`.
-/

namespace ManinKP.PrimeAP3

theorem primeAP3NumberField_of_kai (hK : KaiCor92U2) : PrimeAP3NumberField :=
  primeAP3NumberField_of_strongCore (circleMethodCoreStrong_of_kai hK cramerTripleLower_proved)

end ManinKP.PrimeAP3
