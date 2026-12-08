module

public import Mathlib
public import Mathproof.Manin72Full.Kai.BoxAssemblyMain
public import Mathproof.Manin72Full.Kai.BoxCellBridge

@[expose] public section

/-! # `BoxPNTError` from `HeckePrimeSumError`

Step A (F17, `cellSumError_of_hecke`) composed with Step B (F18, `boxPNTError_of_cellSum`).
-/

namespace ManinKP.Kai

open ManinKP.PrimeAP3

/-- **The box prime number theorem from the Hecke prime sum estimate.** -/
theorem boxPNTError_of_hecke (hH : HeckePrimeSumError) : BoxPNTError :=
  boxPNTError_of_cellSum (cellSumError_of_hecke hH)

end ManinKP.Kai
