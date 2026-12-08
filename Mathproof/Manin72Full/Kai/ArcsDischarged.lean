module

public import Mathproof.Manin72Full.Kai.Assembly
public import Mathproof.Manin72Full.Kai.MinorAssembly
public import Mathproof.Manin72Full.Kai.TypeIIFinalMain
public import Mathproof.Manin72Full.Kai.CramerBoxCount
public import Mathproof.Manin72Full.Kai.CramerMinorArcHalf

@[expose] public section

/-! # Kai's Corollary 9.2 (U²) from the box PNT error alone

Three of the four arcs of `kaiCor92U2_of_arcs` are proved: `cramerBoxCount`, `cramerMinorArc`
and `MinorArcPrimeBound` (from `TypeII.typeIIFinal`). The only remaining input is
`BoxPNTError`. -/

namespace ManinKP.Kai

/-- The minor-arc prime bound, unconditionally. -/
theorem minorArcPrimeBound_proved : MinorArcPrimeBound :=
  minorArcPrimeBound_of_typeII TypeII.typeIIFinal

/-- **Kai's Corollary 9.2 (U² form)** from the prime number theorem in boxes. -/
theorem kaiCor92U2_of_boxPNTError (hP : BoxPNTError) : PrimeAP3.KaiCor92U2 :=
  kaiCor92U2_of_arcs hP cramerBoxCount minorArcPrimeBound_proved cramerMinorArc

end ManinKP.Kai
