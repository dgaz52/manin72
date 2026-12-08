module

public import Mathproof.Manin72Full.DischargeCasselsSizeTau
public import Mathproof.Manin72Full.DischargeReciprocityTau
public import Mathproof.Manin72Full.DischargeFrobenius

@[expose] public section

/-! # Lane P3c (v4.36 only): `CasselsSelmerRatio` unconditionally

`QuadraticReciprocityK` from P2-UP (`DischargeReciprocityTau`, native TauCeti Hilbert reciprocity),
`MultiquadraticFrobenius` from P1 (`DischargeFrobenius`, native TauCeti Dirichlet density), the local
package from P3c (`DischargeCasselsDyadicTau`, `DischargeCasselsSizeTau`). -/

namespace ManinKP.DischargeCasselsTau

/-- **Cassels' Selmer-ratio formula (Cassels 1965, Thm 1.1), PROVED.** -/
theorem casselsSelmerRatio_proved : ZywinaPhiHat.CasselsSelmerRatio :=
  casselsSelmerRatio_of_QR_MF DischargeReciprocity.quadraticReciprocityK_proved
    multiquadraticFrobenius_proved

end ManinKP.DischargeCasselsTau

