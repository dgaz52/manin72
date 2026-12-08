module

public import Mathproof.Manin72Full.DischargePrimeAP3SieveMain
public import Mathproof.Manin72Full.DischargePrimeAP3T4Glue

@[expose] public section

/-! # Lane P6: composition check — `SieveTripleLower` feeds P4f's `cramerTripleLower_of_count`.

The only gap between the two statements is that the glue inlines `SieveAdm` (and elaborates the
filter's `Decidable` instance separately); `congr` closes it (instances by subsingletons, predicates by `rfl`). -/

namespace ManinKP.PrimeAP3

/-- `CramerTripleLower` (T4), from P6's sieve count and P4f-2's glue. -/
theorem cramerTripleLower_proved : CramerTripleLower :=
  cramerTripleLower_of_count fun K _ _ _ _ _ b D 𝔪 k I 𝔪c c hD h𝔪 hI h𝔪c hc hcls u v δ hδ => by
    obtain ⟨c₀, C, N₀, h0, h⟩ :=
      sieveTripleLower K b D 𝔪 k I 𝔪c c hD h𝔪 hI h𝔪c hc hcls u v δ hδ
    refine ⟨c₀, C, N₀, h0, fun N hN Q hQ2 hQ => (h N hN Q hQ2 hQ).trans_eq ?_⟩
    congr 3

end ManinKP.PrimeAP3
