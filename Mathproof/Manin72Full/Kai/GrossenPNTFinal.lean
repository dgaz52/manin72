module

public import Mathproof.Manin72Full.Kai.GrossenPNTAnalytic
public import Mathproof.Manin72Full.Kai.GrossenPNTMain
public import Mathproof.Manin72Full.Kai.GrossenPNTZeta

@[expose] public section

/-!
# F14 / F19: `GrossenCards → GrossenPNT`

Composition of `weightPNT` (analytic half) with `grossenPNT_of_cards` (bridge half).

* `grossenPNT_of_grossenCards` (F14) still takes `DedekindPsi`.
* `dedekindPsi_of_grossenCards` (F19): `DedekindPsi` follows from the `ZetaCard` that
  `GrossenCards` already contains (`GrossenPNTZeta.dedekindPsi_of_zetaCards`).
* `grossenPNT_of_cards'` (F19): `GrossenCards → GrossenPNT`, no other hypothesis.
-/

namespace ManinKP.Kai

/-- **`GrossenPNT` from the Grössencharacter cards and the prime ideal theorem.** -/
theorem grossenPNT_of_grossenCards (hC : GrossenCards) (hZ : DedekindPsi) : GrossenPNT :=
  grossenPNT_of_cards weightPNT hC hZ

/-- The prime ideal theorem `DedekindPsi` follows from the zeta card inside `GrossenCards`. -/
theorem dedekindPsi_of_grossenCards (hC : GrossenCards) : DedekindPsi :=
  dedekindPsi_of_zetaCards fun K _ _ ↦ by
    obtain ⟨D, w₀, d₀, _, _, _, hZ, _⟩ := hC K
    exact ⟨D, w₀, d₀, hZ⟩

/-- **`GrossenPNT` from the Grössencharacter cards alone.** -/
theorem grossenPNT_of_cards' (hC : GrossenCards) : GrossenPNT :=
  grossenPNT_of_cards weightPNT hC (dedekindPsi_of_grossenCards hC)

end ManinKP.Kai
