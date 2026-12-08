module

public import Mathproof.Manin72Full.RayClassTauCore
public import Mathproof.Manin72Full.ZywinaCountRay

@[expose] public section

/-! # Lane P5 (v4.36 only): `RayClassPrimes` discharged

`ManinKP.ZywinaCount.RayClassPrimes` (Zywina §3.2; Hecke 1917) is proved in
`Mathproof.Manin72Full.RayClassTauCore` (imports TauCeti + PaperLib only) as
`ManinKP.RayClassTauCore.rayClassPrimes_core : RayClassPrimesStmt`, whose statement is verbatim the
body of `RayClassPrimes`. Inputs: PaperLib `TauCeti.ClassFieldTheory.infinite_rayClassPrimeSet`
(google-deepmind/formal-papers @ 73c76b4; Chebotarev in the ray class field), TauCeti weak
approximation in local square classes, and TauCeti's `unitFiltration_le_range_powMonoidHom`.
-/

namespace ManinKP.DischargeRayClassTau

/-- **`RayClassPrimes` PROVED** (v4.36, native TauCeti + PaperLib). -/
theorem rayClassPrimes_proved : ManinKP.ZywinaCount.RayClassPrimes :=
  ManinKP.RayClassTauCore.rayClassPrimes_core

end ManinKP.DischargeRayClassTau

