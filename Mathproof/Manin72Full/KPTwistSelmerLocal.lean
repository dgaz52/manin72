module

public import Mathproof.Manin72Full.KPTwistSelmerGroup

@[expose] public section

/-! # Local conditions for the 2-Selmer group of twists (lane 8)

Everything here is valuation-theoretic over an arbitrary field `L` with a valuation
`ν : Valuation L Γ₀` (so it applies to every completion `K_v`).

* `EvenVal ν c` : `ν c = ν s ^ 2` for some `s` ("even valuation": `c ∈ units · squares`).
* **Good places** (`range_δ_le_even`): if `ν eᵢ ≤ 1` and `ν (eᵢ - eⱼ) = 1` (i ≠ j), every class in the
  local image has even valuation in both coordinates: only units and squares occur.
  Consequence over a number field (`selmer_le_selmerGroup`): `Sel₂(E/K) ⊆ K(S,2) × K(S,2)` for any
  finite set `S` of primes outside which the roots are integral with unit differences
  (e.g. `S ⊇ {𝔭 | 2 a b (a - b) d}` for the twist), hence `Sel₂` is finite (`finite_selmer`).
* **Primes dividing the twist** (`range_δ_eq_torsImage`): if all root differences have the same
  valuation `r` with `r³` not a square value (e.g. `𝔭 ∥ d`, `𝔭 ∤ a b (a - b)` for the twist) and
  `1 + 𝔪` consists of squares (Hensel, residue characteristic `≠ 2`), the local image is exactly
  the image of `E[2]`: `{1, δ(T₁), δ(T₂), δ(T₃)}`. For the twist `y² = x(x - da)(x - db)`:
  `δ(T₁) = (ab, -da)`, `δ(T₂) = (da, a(a - b))`, `δ(T₃) = (db, d(b - a))` (`twist_torsImage`).
  Which of these is trivial is decided by Legendre symbols: for a `ν`-unit `c`,
  `IsSquare c ↔ ∃ s, ν (c - s²) < 1` (`isSquare_iff_residue`).
-/

namespace ManinKP.TwistSelmer

open WeierstrassCurve WeierstrassCurve.Affine Polynomial

section SqClass

variable {L : Type*} [Field L]

/-- The square class of `c` (the class of `1` for `c = 0`). -/
noncomputable def sqc (c : L) : Units.modPow L 2 := by
  classical
  exact if hc : c = 0 then 1 else QuotientGroup.mk (Units.mk0 c hc)

lemma sqc_of_ne {c : L} (hc : c ≠ 0) : sqc c = QuotientGroup.mk (Units.mk0 c hc) := by
  unfold sqc; exact dif_neg hc

lemma sqc_zero : sqc (0 : L) = 1 := by
  unfold sqc; exact dif_pos rfl

lemma sqc_mul {c c' : L} (hc : c ≠ 0) (hc' : c' ≠ 0) : sqc (c * c') = sqc c * sqc c' := by
  rw [sqc_of_ne hc, sqc_of_ne hc', sqc_of_ne (mul_ne_zero hc hc'), ← QuotientGroup.mk_mul]
  congr 1
  ext
  simp

lemma sqc_eq_one_iff {c : L} (hc : c ≠ 0) : sqc c = 1 ↔ IsSquare c := by
  rw [sqc_of_ne hc, Units.modPow.mk_eq_one_iff_isSquare]
  rfl

lemma sqc_sq {w : L} (hw : w ≠ 0) : sqc (w ^ 2) = 1 :=
  (sqc_eq_one_iff (pow_ne_zero 2 hw)).mpr ⟨w, by ring⟩

lemma sqc_mul_sq {c w : L} (hc : c ≠ 0) (hw : w ≠ 0) : sqc (c * w ^ 2) = sqc c := by
  rw [sqc_mul hc (pow_ne_zero 2 hw), sqc_sq hw, mul_one]

lemma modPow_mul_self (m : Units.modPow L 2) : m * m = 1 := by
  rw [← pow_two]; exact Units.modPow.pow_eq_one m

lemma sqc_eq_of_mul_eq {a b c : L} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (habc : IsSquare (a * b * c)) : sqc a = sqc b * sqc c := by
  have h1 : sqc a * sqc b * sqc c = 1 := by
    rw [← sqc_mul ha hb, ← sqc_mul (mul_ne_zero ha hb) hc]
    exact (sqc_eq_one_iff (mul_ne_zero (mul_ne_zero ha hb) hc)).mpr habc
  calc sqc a = sqc a * ((sqc b * sqc c) * (sqc b * sqc c)) := by
        rw [modPow_mul_self, mul_one]
    _ = (sqc a * sqc b * sqc c) * (sqc b * sqc c) := by
        simp only [mul_assoc]
    _ = sqc b * sqc c := by rw [h1, one_mul]

end SqClass

variable {L : Type*} [Field L] {W : Affine L} [W.IsElliptic] [W.IsCharNeTwoNF]
  {e₁ e₂ e₃ : L}

lemma δ_some_sqc [DecidableEq L] (h : Split W e₁ e₂ e₃) {x y : L} (hP : W.Nonsingular x y) :
    δ h (.ofAdd (.some x y hP)) = (sqc (coord x e₁ e₂ e₃), sqc (coord x e₂ e₁ e₃)) := by
  rw [δ_some, sqc_of_ne (coord_ne_zero x h.ne12 h.ne13),
    sqc_of_ne (coord_ne_zero x h.ne12.symm h.ne23)]

lemma coord_comm [DecidableEq L] (x e e' e'' : L) : coord x e e' e'' = coord x e e'' e' := by
  unfold coord; split_ifs <;> ring

section Valuation

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (ν : Valuation L Γ₀)

/-- `c` has even valuation: `ν c = ν s ^ 2` for some `s`. -/
def EvenVal (c : L) : Prop := ∃ s : L, ν c = ν s ^ 2

/-- The square classes of even valuation (the "unramified" classes). -/
def evenClasses : Subgroup (Units.modPow L 2) where
  carrier := {m | ∃ u : Lˣ, QuotientGroup.mk u = m ∧ EvenVal ν u}
  one_mem' := ⟨1, rfl, 1, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨u, rfl, s, hs⟩ ⟨u', rfl, s', hs'⟩
    exact ⟨u * u', rfl, s * s', by simp [map_mul, hs, hs', mul_pow]⟩
  inv_mem' := by
    rintro _ ⟨u, rfl, s, hs⟩
    exact ⟨u⁻¹, rfl, s⁻¹, by simp [map_inv₀, hs, inv_pow]⟩

lemma sqc_mem_evenClasses {c : L} (hc : c ≠ 0) (h : EvenVal ν c) : sqc c ∈ evenClasses ν := by
  rw [sqc_of_ne hc]; exact ⟨_, rfl, h⟩

lemma evenVal_of_mk_mem {u : Lˣ} (h : (QuotientGroup.mk u : Units.modPow L 2) ∈ evenClasses ν) :
    EvenVal ν u := by
  obtain ⟨u', hu', s, hs⟩ := h
  obtain ⟨w, hw⟩ := (Units.modPow.mk_eq_mk_iff_stoll 2).mp hu'
  refine ⟨s * w, ?_⟩
  rw [hw]
  simp [map_mul, hs, mul_pow]

/-! ### Good places: only units and squares occur -/

theorem evenVal_coord_good [DecidableEq L] (h : Split W e₁ e₂ e₃) (he₁ : ν e₁ ≤ 1) (he₂ : ν e₂ ≤ 1)
    (he₃ : ν e₃ ≤ 1) (h12 : ν (e₁ - e₂) = 1) (h13 : ν (e₁ - e₃) = 1) {x y : L}
    (hxy : W.f.eval x = y ^ 2) : EvenVal ν (coord x e₁ e₂ e₃) := by
  rw [h.eval_f] at hxy
  by_cases hx : x = e₁
  · exact ⟨1, by rw [coord_of_eq _ _ hx, map_mul, h12, h13]; simp⟩
  rw [coord_of_ne _ _ hx]
  by_cases hbig : 1 < ν x
  · have t1 : ν (x - e₁) = ν x := Valuation.map_sub_eq_of_lt_left _ (he₁.trans_lt hbig)
    have t2 : ν (x - e₂) = ν x := Valuation.map_sub_eq_of_lt_left _ (he₂.trans_lt hbig)
    have t3 : ν (x - e₃) = ν x := Valuation.map_sub_eq_of_lt_left _ (he₃.trans_lt hbig)
    have hx0 : ν x ≠ 0 := (zero_lt_one.trans hbig).ne'
    refine ⟨y / x, ?_⟩
    have hy : ν y ^ 2 = ν x ^ 3 := by
      rw [← map_pow, ← hxy, map_mul, map_mul, t1, t2, t3, pow_succ, sq]
    rw [map_div₀, div_pow, hy, t1]
    field_simp
  · push_neg at hbig
    have hle : ν (x - e₁) ≤ 1 := Valuation.map_sub_le _ hbig he₁
    rcases hle.lt_or_eq with hlt | heq
    · have t2 : ν (x - e₂) = 1 := by
        have : x - e₂ = (x - e₁) + (e₁ - e₂) := by ring
        rw [this, Valuation.map_add_eq_of_lt_right _ (h12 ▸ hlt), h12]
      have t3 : ν (x - e₃) = 1 := by
        have : x - e₃ = (x - e₁) + (e₁ - e₃) := by ring
        rw [this, Valuation.map_add_eq_of_lt_right _ (h13 ▸ hlt), h13]
      refine ⟨y, ?_⟩
      rw [← map_pow, ← hxy, map_mul, map_mul, t2, t3, mul_one, mul_one]
    · exact ⟨1, by rw [heq]; simp⟩

/-- **Unramified local conditions.** At a place where the roots are integral with unit
differences, the local image consists of classes of even valuation in both coordinates. -/
theorem range_δ_le_even [DecidableEq L] (h : Split W e₁ e₂ e₃) (he₁ : ν e₁ ≤ 1) (he₂ : ν e₂ ≤ 1)
    (he₃ : ν e₃ ≤ 1) (h12 : ν (e₁ - e₂) = 1) (h13 : ν (e₁ - e₃) = 1) (h23 : ν (e₂ - e₃) = 1) :
    (δ h).range ≤ (evenClasses ν).prod (evenClasses ν) := by
  rintro _ ⟨P, rfl⟩
  obtain ⟨P, rfl⟩ := Multiplicative.ofAdd.surjective P
  rcases P with _ | ⟨x, y, hP⟩
  · rw [show (Point.zero : W.Point) = 0 from rfl, δ_zero]; exact one_mem _
  have hxy := (W.equation_iff_eval_f_eq_sq x y).mp hP.1
  rw [δ_some_sqc]
  refine ⟨sqc_mem_evenClasses ν (coord_ne_zero x h.ne12 h.ne13)
    (evenVal_coord_good ν h he₁ he₂ he₃ h12 h13 hxy),
    sqc_mem_evenClasses ν (coord_ne_zero x h.ne12.symm h.ne23)
    (evenVal_coord_good ν h.swap12 he₂ he₁ he₃ (by rw [Valuation.map_sub_swap, h12]) h23 hxy)⟩

/-! ### Primes dividing the twist: the local image is the image of `E[2]` -/

/-- Hensel input: elements close to a nonzero `c'` lie in its square class. -/
lemma sqc_eq_of_close (hsq : ∀ t : L, ν (t - 1) < 1 → IsSquare t) {c c' : L} (hc' : c' ≠ 0)
    (h : ν (c - c') < ν c') : sqc c = sqc c' := by
  have hc : c ≠ 0 := by
    rintro rfl
    rw [zero_sub, Valuation.map_neg] at h
    exact lt_irrefl _ h
  obtain ⟨s, hs⟩ := hsq (c / c') (by
    have : c / c' - 1 = (c - c') / c' := by field_simp
    rw [this, map_div₀]
    exact (div_lt_one₀ ((Valuation.pos_iff ν).mpr hc')).mpr h)
  have hs0 : s ≠ 0 := by rintro rfl; simp [hc, hc'] at hs
  have : c = c' * s ^ 2 := by
    rw [sq, ← hs]; field_simp
  rw [this, sqc_mul_sq hc' hs0]

/-- **Legendre-symbol form of the square test.** For a `ν`-unit `c` (when `1 + 𝔪 ⊆ □`), `c` is a
square iff it is a square modulo the maximal ideal. -/
theorem isSquare_iff_residue (hsq : ∀ t : L, ν (t - 1) < 1 → IsSquare t) {c : L} (hc : ν c = 1) :
    IsSquare c ↔ ∃ s : L, ν (c - s ^ 2) < 1 := by
  constructor
  · rintro ⟨s, rfl⟩; exact ⟨s, by simp [← sq]⟩
  · rintro ⟨s, hs⟩
    have hc0 : c ≠ 0 := by rintro rfl; simp at hc
    have hs2 : ν (s ^ 2) = 1 := by
      have : s ^ 2 = c - (c - s ^ 2) := by ring
      rw [this, Valuation.map_sub_eq_of_lt_left _ (by rw [hc]; exact hs), hc]
    have hs0 : s ^ 2 ≠ 0 := by rintro h0; rw [h0] at hs2; simp at hs2
    have := sqc_eq_of_close ν hsq hs0 (by rw [hs2]; exact hs)
    rw [← sqc_eq_one_iff hc0, this]
    exact sqc_sq (fun h0 ↦ hs0 (by rw [h0]; ring))

variable (hsq : ∀ t : L, ν (t - 1) < 1 → IsSquare t)
include hsq

/-- Near the root `e`: all three coordinates are those of the 2-torsion point `(e, 0)`. -/
lemma coords_near_root [DecidableEq L] {e e' e'' : L} (r : Γ₀) (h' : ν (e - e') = r) (h'' : ν (e - e'') = r)
    (hr : r ≠ 0) {x y : L} (hxy : (x - e) * (x - e') * (x - e'') = y ^ 2) (hx : ν (x - e) < r) :
    sqc (coord x e e' e'') = sqc ((e - e') * (e - e'')) ∧ sqc (coord x e' e e'') = sqc (e - e') ∧
      sqc (coord x e'' e e') = sqc (e - e'') := by
  have d' : e - e' ≠ 0 := fun h0 ↦ hr (by rw [← h', h0, map_zero])
  have d'' : e - e'' ≠ 0 := fun h0 ↦ hr (by rw [← h'', h0, map_zero])
  have t' : x - e' = (x - e) + (e - e') := by ring
  have t'' : x - e'' = (x - e) + (e - e'') := by ring
  have hx' : x ≠ e' := by
    intro h0
    have : ν (x - e') = r := by rw [t', Valuation.map_add_eq_of_lt_right _ (h' ▸ hx), h']
    rw [h0, sub_self, map_zero] at this; exact hr this.symm
  have hx'' : x ≠ e'' := by
    intro h0
    have : ν (x - e'') = r := by rw [t'', Valuation.map_add_eq_of_lt_right _ (h'' ▸ hx), h'']
    rw [h0, sub_self, map_zero] at this; exact hr this.symm
  have c' : sqc (x - e') = sqc (e - e') :=
    sqc_eq_of_close ν hsq d' (by rw [t', add_sub_cancel_right, h']; exact hx)
  have c'' : sqc (x - e'') = sqc (e - e'') :=
    sqc_eq_of_close ν hsq d'' (by rw [t'', add_sub_cancel_right, h'']; exact hx)
  have e2 : sqc (coord x e' e e'') = sqc (e - e') := by rw [coord_of_ne _ _ hx', c']
  have e3 : sqc (coord x e'' e e') = sqc (e - e'') := by rw [coord_of_ne _ _ hx'', c'']
  refine ⟨?_, e2, e3⟩
  by_cases hx0 : x = e
  · rw [coord_of_eq _ _ hx0]
  rw [coord_of_ne _ _ hx0, sqc_mul d' d'', ← c', ← c'']
  exact sqc_eq_of_mul_eq (sub_ne_zero.mpr hx0) (sub_ne_zero.mpr hx') (sub_ne_zero.mpr hx'')
    ⟨y, by rw [← sq, ← hxy]⟩

omit [W.IsElliptic] [W.IsCharNeTwoNF] in
/-- Far from all roots (but `ν (x - eᵢ) > r`): every coordinate is a square. -/
lemma coords_far {r : Γ₀} (h12 : ν (e₁ - e₂) = r) (h13 : ν (e₁ - e₃) = r) {x y : L}
    (hxy : (x - e₁) * (x - e₂) * (x - e₃) = y ^ 2) (hx : r < ν (x - e₁)) :
    sqc (x - e₁) = 1 ∧ sqc (x - e₂) = 1 ∧ sqc (x - e₃) = 1 := by
  have n1 : x - e₁ ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hx; exact not_lt_zero' hx
  have t2 : x - e₂ = (x - e₁) + (e₁ - e₂) := by ring
  have t3 : x - e₃ = (x - e₁) + (e₁ - e₃) := by ring
  have c2 : sqc (x - e₂) = sqc (x - e₁) :=
    sqc_eq_of_close ν hsq n1 (by rw [t2, add_sub_cancel_left, h12]; exact hx)
  have c3 : sqc (x - e₃) = sqc (x - e₁) :=
    sqc_eq_of_close ν hsq n1 (by rw [t3, add_sub_cancel_left, h13]; exact hx)
  have v2 : ν (x - e₂) = ν (x - e₁) := by
    rw [t2, Valuation.map_add_eq_of_lt_left _ (h12 ▸ hx)]
  have v3 : ν (x - e₃) = ν (x - e₁) := by
    rw [t3, Valuation.map_add_eq_of_lt_left _ (h13 ▸ hx)]
  have n2 : x - e₂ ≠ 0 := fun h0 ↦ n1 ((Valuation.zero_iff ν).mp (by rw [← v2, h0, map_zero]))
  have n3 : x - e₃ ≠ 0 := fun h0 ↦ n1 ((Valuation.zero_iff ν).mp (by rw [← v3, h0, map_zero]))
  have key := sqc_eq_of_mul_eq n1 n2 n3 ⟨y, by rw [← sq, ← hxy]⟩
  rw [c2, c3, modPow_mul_self] at key
  exact ⟨key, c2.trans key, c3.trans key⟩

/-- The image of the 2-torsion `{O, T₁, T₂, T₃}` under the descent map. -/
noncomputable def torsImage (e₁ e₂ e₃ : L) : Set (Units.modPow L 2 × Units.modPow L 2) :=
  {1, (sqc ((e₁ - e₂) * (e₁ - e₃)), sqc (e₁ - e₂)), (sqc (e₂ - e₁), sqc ((e₂ - e₁) * (e₂ - e₃))),
    (sqc (e₃ - e₁), sqc (e₃ - e₂))}

omit hsq in
/-- Every element of `torsImage` is the descent class of a 2-torsion point. -/
theorem exists_torsion_of_mem_torsImage [DecidableEq L] (h : Split W e₁ e₂ e₃) {m}
    (hm : m ∈ torsImage e₁ e₂ e₃) : ∃ T : W.Point, 2 • T = 0 ∧ δ h (.ofAdd T) = m := by
  rcases hm with rfl | rfl | rfl | rfl
  · exact ⟨0, by simp, δ_zero h⟩
  · refine ⟨_, W.two_nsmul_some_eq_zero h.eval_f_e₁, ?_⟩
    rw [δ_some_sqc, coord_of_eq _ _ rfl, coord_of_ne _ _ h.ne12]
  · refine ⟨_, W.two_nsmul_some_eq_zero h.swap12.eval_f_e₁, ?_⟩
    rw [δ_some_sqc, coord_of_eq _ _ rfl, coord_of_ne _ _ h.ne12.symm]
  · refine ⟨_, W.two_nsmul_some_eq_zero h.rot.eval_f_e₁, ?_⟩
    rw [δ_some_sqc, coord_of_ne _ _ h.ne13.symm, coord_of_ne _ _ h.ne23.symm]

omit hsq in
theorem torsImage_subset_range [DecidableEq L] (h : Split W e₁ e₂ e₃) :
    torsImage e₁ e₂ e₃ ⊆ (δ h).range := fun _ hm ↦
  let ⟨T, _, hT⟩ := exists_torsion_of_mem_torsImage h hm
  ⟨_, hT⟩

/-- **Local image at a prime dividing the twist.** If all root differences have the same
valuation `r`, `r³` is not the square of a value, and `1 + 𝔪 ⊆ □`, then the local image is exactly
the image of the 2-torsion. -/
theorem range_δ_eq_torsImage [DecidableEq L] (h : Split W e₁ e₂ e₃) (r : Γ₀) (h12 : ν (e₁ - e₂) = r)
    (h13 : ν (e₁ - e₃) = r) (h23 : ν (e₂ - e₃) = r) (hodd : ∀ s : L, ν s ^ 2 ≠ r ^ 3) :
    ((δ h).range : Set _) = torsImage e₁ e₂ e₃ := by
  refine subset_antisymm ?_ (torsImage_subset_range h)
  have hr : r ≠ 0 := by
    intro h0; apply hodd 0; rw [h0]; simp
  have h21 : ν (e₂ - e₁) = r := by rw [Valuation.map_sub_swap, h12]
  have h31 : ν (e₃ - e₁) = r := by rw [Valuation.map_sub_swap, h13]
  have h32 : ν (e₃ - e₂) = r := by rw [Valuation.map_sub_swap, h23]
  rintro _ ⟨P, rfl⟩
  obtain ⟨P, rfl⟩ := Multiplicative.ofAdd.surjective P
  rcases P with _ | ⟨x, y, hP⟩
  · left; rw [show (Point.zero : W.Point) = 0 from rfl, δ_zero]
  have hxy := (W.equation_iff_eval_f_eq_sq x y).mp hP.1
  rw [h.eval_f] at hxy
  rw [δ_some_sqc]
  by_cases a1 : ν (x - e₁) < r
  · obtain ⟨c1, c2, -⟩ := coords_near_root ν hsq r h12 h13 hr (x := x) (y := y) hxy a1
    right; left
    rw [c1, c2]
  by_cases a2 : ν (x - e₂) < r
  · obtain ⟨c2, c1, -⟩ := coords_near_root ν hsq r h21 h23 hr (x := x) (y := y)
      (by linear_combination hxy) a2
    right; right; left
    rw [c1, c2]
  by_cases a3 : ν (x - e₃) < r
  · obtain ⟨c3, c1, c2⟩ := coords_near_root ν hsq r h31 h32 hr (x := x) (y := y)
      (by linear_combination hxy) a3
    right; right; right
    rw [coord_comm x e₁ e₂ e₃, coord_comm x e₂ e₁ e₃, c1, c2]
    exact Set.mem_singleton _
  push_neg at a1 a2 a3
  -- all `ν (x - eᵢ) ≥ r`
  have hx1 : x ≠ e₁ := fun h0 ↦ by rw [h0, sub_self, map_zero] at a1; exact hr (le_antisymm a1 zero_le')
  have hx2 : x ≠ e₂ := fun h0 ↦ by rw [h0, sub_self, map_zero] at a2; exact hr (le_antisymm a2 zero_le')
  have hx3 : x ≠ e₃ := fun h0 ↦ by rw [h0, sub_self, map_zero] at a3; exact hr (le_antisymm a3 zero_le')
  rw [coord_of_ne _ _ hx1, coord_of_ne _ _ hx2]
  rcases a1.lt_or_eq with b1 | b1
  · obtain ⟨c1, c2, -⟩ := coords_far ν hsq h12 h13 (x := x) (y := y) hxy b1
    left; rw [c1, c2]; rfl
  rcases a2.lt_or_eq with b2 | b2
  · obtain ⟨c2, c1, -⟩ := coords_far ν hsq h21 h23 (x := x) (y := y) (by linear_combination hxy) b2
    left; rw [c1, c2]; rfl
  rcases a3.lt_or_eq with b3 | b3
  · obtain ⟨c3, c1, c2⟩ := coords_far ν hsq h31 h32 (x := x) (y := y) (by linear_combination hxy) b3
    left; rw [c1, c2]; rfl
  exfalso
  apply hodd y
  rw [← map_pow, ← hxy, map_mul, map_mul, ← b1, ← b2, ← b3, pow_succ, sq]

end Valuation

/-! ### The twist -/

section TwistLocal

variable {K : Type*} [Field K] [DecidableEq K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
  (ν : Valuation K Γ₀)

/-- The 2-torsion image for the twist `y² = x(x - da)(x - db)`, in reduced form:
`{1, (ab, -da), (da, a(a - b)), (db, d(b - a))}`. -/
theorem twist_torsImage {a b d : K} (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0) :
    torsImage 0 (d * a) (d * b) =
      {1, (sqc (a * b), sqc (-(d * a))), (sqc (d * a), sqc (a * (a - b))),
        (sqc (d * b), sqc (d * (b - a)))} := by
  have e1 : sqc (-(d * a) * -(d * b)) = sqc (a * b) := by
    rw [show -(d * a) * -(d * b) = a * b * d ^ 2 by ring,
      sqc_mul_sq (mul_ne_zero ha hb) hd]
  have e2 : sqc (d * a * (d * a - d * b)) = sqc (a * (a - b)) := by
    by_cases hab : a = b
    · subst hab; simp [sqc_zero]
    rw [show d * a * (d * a - d * b) = a * (a - b) * d ^ 2 by ring,
      sqc_mul_sq (mul_ne_zero ha (sub_ne_zero.mpr hab)) hd]
  simp only [torsImage, zero_sub, sub_zero]
  rw [e1, e2, show d * b - d * a = d * (b - a) by ring]

/-- **Local image at `𝔭 ∥ d`** for the twist `E^d : y² = x(x - da)(x - db)`, when `a`, `b`, `a - b`
are `𝔭`-units, `ν d` is an odd value (`ν s ^ 2 ≠ ν d ^ 3`) and `1 + 𝔪 ⊆ □` (residue char `≠ 2`):
it is `{1, (ab, -da), (da, a(a - b)), (db, d(b - a))}`. -/
theorem twist_range_δ_eq {a b d : K} [(twist a b d).IsElliptic]
    (hsq : ∀ t : K, ν (t - 1) < 1 → IsSquare t) (ha : ν a = 1) (hb : ν b = 1)
    (hab : ν (a - b) = 1) (hodd : ∀ s : K, ν s ^ 2 ≠ ν d ^ 3) :
    ((δ (twist_split a b d)).range : Set _) =
      {1, (sqc (a * b), sqc (-(d * a))), (sqc (d * a), sqc (a * (a - b))),
        (sqc (d * b), sqc (d * (b - a)))} := by
  have ha0 : a ≠ 0 := fun h0 ↦ by simp [h0] at ha
  have hb0 : b ≠ 0 := fun h0 ↦ by simp [h0] at hb
  have hd0 : d ≠ 0 := fun h0 ↦ hodd 0 (by simp [h0])
  rw [range_δ_eq_torsImage ν hsq (twist_split a b d) (ν d)
    (by rw [zero_sub, Valuation.map_neg, map_mul, ha, mul_one])
    (by rw [zero_sub, Valuation.map_neg, map_mul, hb, mul_one])
    (by rw [← mul_sub, map_mul, hab, mul_one]) hodd, twist_torsImage ha0 hb0 hd0]

end TwistLocal

end ManinKP.TwistSelmer

