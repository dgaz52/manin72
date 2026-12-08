module

public import Mathproof.Manin72Full.GlueStollMordellWeil
import all Mathproof.Manin72Full.GlueStollMordellWeil
public import Mathproof.Manin72Full.GlueKPStatement

@[expose] public section

/-! # Mordell–Weil, PROVED (no axiom)

`MordellWeilNumberField` follows from Michael Stoll's formalization of the Mordell–Weil theorem
(`EllipticCurves`, Apache-2.0, tag v4.33.1 commit 4c43c40; ported unchanged up to module names
into `Mathproof/Manin72Full/GlueStoll*.lean`). -/

namespace ManinKP

theorem mordellWeilNumberField : MordellWeilNumberField := by
  intro K _ _ _ W _
  exact Module.Finite.iff_addGroup_fg.mpr
    (WeierstrassCurve.Affine.fg_point_of_numberField (W := W.toAffine))

end ManinKP

