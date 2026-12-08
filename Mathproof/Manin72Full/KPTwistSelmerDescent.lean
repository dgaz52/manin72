module

public import Mathproof.Manin72Full.GlueStollWeakMordellWeil
import all Mathproof.Manin72Full.GlueStollWeakMordellWeil

@[expose] public section

/-! # Explicit 2-descent for curves with full 2-torsion (lane 8, Manin 7.2 full)

For a Weierstrass curve `y² = (x - e₁)(x - e₂)(x - e₃)` over a field `F` (char `≠ 2`, roots
distinct) we make Stoll's `x - T` map `μ : E(F) → (F[T]/f)ˣ/□` explicit:

* `TwistSelmer.Split W e₁ e₂ e₃` : the coefficients of `W` are those of `(x-e₁)(x-e₂)(x-e₃)`.
* `TwistSelmer.coord x e e' e''` : `x - e`, with the standard fix `(e - e')(e - e'')` at `x = e`.
* `TwistSelmer.δ h : Multiplicative W.Point →* (Fˣ/□) × (Fˣ/□)`, the descent map
  `P ↦ (x - e₁, x - e₂)` (with the fix at 2-torsion points), DEFINED as Stoll's `μ` followed by
  evaluation `F[T]/f → F` at `e₁` and `e₂`, so it is a homomorphism for free;
  `δ_some` computes it on points.
* `ker_δ` : `ker δ = 2 E(F)` (via the interpolation lemma `isSquare_of_ev_isSquare`).
* `mem_range_δ_iff` : `(u, v)` lies in the image iff it is trivial or the quartic system
  `u z₁² - v z₂² = e₂ - e₁`, `u z₁² - u v z₃² = e₃ - e₁` is solvable in `F`.
* `δ_baseChange` : naturality under field extensions (used for the local conditions).
-/

namespace ManinKP.TwistSelmer

open WeierstrassCurve WeierstrassCurve.Affine Polynomial

section Field

variable {F : Type*} [Field F]

/-- `W` is `y² = (x - e₁)(x - e₂)(x - e₃)` (with `a₁ = a₃ = 0` supplied by `IsCharNeTwoNF`). -/
structure Split (W : Affine F) (e₁ e₂ e₃ : F) : Prop where
  a₂ : W.a₂ = -(e₁ + e₂ + e₃)
  a₄ : W.a₄ = e₁ * e₂ + e₁ * e₃ + e₂ * e₃
  a₆ : W.a₆ = -(e₁ * e₂ * e₃)

variable {W : Affine F} {e₁ e₂ e₃ : F}

namespace Split

lemma swap12 (h : Split W e₁ e₂ e₃) : Split W e₂ e₁ e₃ :=
  ⟨by rw [h.a₂]; ring, by rw [h.a₄]; ring, by rw [h.a₆]; ring⟩

lemma rot (h : Split W e₁ e₂ e₃) : Split W e₃ e₁ e₂ :=
  ⟨by rw [h.a₂]; ring, by rw [h.a₄]; ring, by rw [h.a₆]; ring⟩

lemma eval_f (h : Split W e₁ e₂ e₃) (x : F) :
    W.f.eval x = (x - e₁) * (x - e₂) * (x - e₃) := by
  rw [W.eval_f, h.a₂, h.a₄, h.a₆]; ring

lemma eval_f_e₁ (h : Split W e₁ e₂ e₃) : W.f.eval e₁ = 0 := by
  rw [h.eval_f]; ring

lemma discr_f (h : Split W e₁ e₂ e₃) :
    W.f.discr = ((e₁ - e₂) * (e₁ - e₃) * (e₂ - e₃)) ^ 2 := by
  rw [W.discr_f, h.a₂, h.a₄, h.a₆]; ring

variable [W.IsElliptic] [W.IsCharNeTwoNF]

lemma prod_ne_zero (h : Split W e₁ e₂ e₃) : (e₁ - e₂) * (e₁ - e₃) * (e₂ - e₃) ≠ 0 := by
  have := W.discr_f_ne_zero
  rw [h.discr_f] at this
  exact fun h0 ↦ this (by rw [h0]; ring)

lemma ne12 (h : Split W e₁ e₂ e₃) : e₁ ≠ e₂ := fun h0 ↦ h.prod_ne_zero (by rw [h0]; ring)
lemma ne13 (h : Split W e₁ e₂ e₃) : e₁ ≠ e₃ := fun h0 ↦ h.prod_ne_zero (by rw [h0]; ring)
lemma ne23 (h : Split W e₁ e₂ e₃) : e₂ ≠ e₃ := fun h0 ↦ h.prod_ne_zero (by rw [h0]; ring)

end Split

/-- The `e`-coordinate of the descent map at a point with abscissa `x`: `x - e`, corrected to
`(e - e')(e - e'')` at the 2-torsion point `x = e`. -/
noncomputable def coord [DecidableEq F] (x e e' e'' : F) : F :=
  if x = e then (e - e') * (e - e'') else x - e

lemma coord_of_eq [DecidableEq F] {x e : F} (e' e'' : F) (hx : x = e) : coord x e e' e'' = (e - e') * (e - e'') :=
  if_pos hx

lemma coord_of_ne [DecidableEq F] {x e : F} (e' e'' : F) (hx : x ≠ e) : coord x e e' e'' = x - e :=
  if_neg hx

lemma coord_ne_zero [DecidableEq F] (x : F) {e e' e'' : F} (h' : e ≠ e') (h'' : e ≠ e'') :
    coord x e e' e'' ≠ 0 := by
  unfold coord
  split_ifs with hx
  · exact mul_ne_zero (sub_ne_zero.mpr h') (sub_ne_zero.mpr h'')
  · exact sub_ne_zero.mpr hx

/-- On a point, the product of the three coordinates is a square. -/
lemma isSquare_coord_mul [DecidableEq F] (h : Split W e₁ e₂ e₃) {x y : F} (hxy : W.f.eval x = y ^ 2) :
    IsSquare (coord x e₁ e₂ e₃ * coord x e₂ e₁ e₃ * coord x e₃ e₁ e₂) := by
  rw [h.eval_f] at hxy
  unfold coord
  by_cases h1 : x = e₁
  · subst h1
    by_cases h2 : x = e₂
    · subst h2; exact ⟨(x - x) * (x - e₃), by simp⟩
    by_cases h3 : x = e₃
    · subst h3; exact ⟨(x - e₂) * (x - x), by simp⟩
    rw [if_pos rfl, if_neg h2, if_neg h3]
    exact ⟨(x - e₂) * (x - e₃), by ring⟩
  by_cases h2 : x = e₂
  · subst h2
    by_cases h3 : x = e₃
    · subst h3; exact ⟨(x - e₁) * (x - x), by simp⟩
    rw [if_neg h1, if_pos rfl, if_neg h3]
    exact ⟨(x - e₁) * (x - e₃), by ring⟩
  by_cases h3 : x = e₃
  · subst h3
    rw [if_neg h1, if_neg h2, if_pos rfl]
    exact ⟨(x - e₁) * (x - e₂), by ring⟩
  rw [if_neg h1, if_neg h2, if_neg h3]
  exact ⟨y, by linear_combination hxy⟩

/-! ### Evaluation of `F[T]/f` at a root -/

/-- Evaluation `F[T]/f → F` at the root `e₁`. -/
noncomputable def evRoot (h : Split W e₁ e₂ e₃) : W.A →+* F :=
  AdjoinRoot.lift (RingHom.id F) e₁ (by rw [eval₂_id]; exact h.eval_f_e₁)

@[simp]
lemma evRoot_mk (h : Split W e₁ e₂ e₃) (p : F[X]) : evRoot h (AdjoinRoot.mk W.f p) = p.eval e₁ := by
  rw [evRoot, AdjoinRoot.lift_mk, eval₂_id]

/-- Evaluation at `e₁` on square classes of units. -/
noncomputable def evM (h : Split W e₁ e₂ e₃) : W.M →* Units.modPow F 2 :=
  Units.modPow.map (evRoot h).toMonoidHom 2

/-- Coordinates of a point vanish simultaneously only for the zero element of `F[T]/f`. -/
lemma eq_zero_of_ev (h : Split W e₁ e₂ e₃) [W.IsElliptic] [W.IsCharNeTwoNF] (b : W.A)
    (h1 : evRoot h b = 0) (h2 : evRoot h.swap12 b = 0) (h3 : evRoot h.rot b = 0) : b = 0 := by
  obtain ⟨r, s, t, rfl⟩ := W.exists_mk_eq b
  simp only [evRoot_mk, eval_add, eval_mul, eval_C, eval_pow, eval_X] at h1 h2 h3
  have d12 := sub_ne_zero.mpr h.ne12
  have d13 := sub_ne_zero.mpr h.ne13
  have d23 := sub_ne_zero.mpr h.ne23
  have hA : r * (e₁ + e₂) + s = 0 := by
    have : (e₁ - e₂) * (r * (e₁ + e₂) + s) = 0 := by linear_combination h1 - h2
    exact (mul_eq_zero.mp this).resolve_left d12
  have hB : r * (e₁ + e₃) + s = 0 := by
    have : (e₁ - e₃) * (r * (e₁ + e₃) + s) = 0 := by linear_combination h1 - h3
    exact (mul_eq_zero.mp this).resolve_left d13
  have hr : r = 0 := by
    have : (e₂ - e₃) * r = 0 := by linear_combination hA - hB
    exact (mul_eq_zero.mp this).resolve_left d23
  subst hr
  have hs : s = 0 := by linear_combination hA
  subst hs
  have ht : t = 0 := by linear_combination h1
  subst ht
  simp

/-- Interpolation: a unit of `F[T]/f` whose values at the three roots are squares is a square. -/
lemma isSquare_of_ev_isSquare (h : Split W e₁ e₂ e₃) [W.IsElliptic] [W.IsCharNeTwoNF] (a : W.A)
    (h1 : IsSquare (evRoot h a)) (h2 : IsSquare (evRoot h.swap12 a))
    (h3 : IsSquare (evRoot h.rot a)) : IsSquare a := by
  obtain ⟨s₁, hs₁⟩ := h1
  obtain ⟨s₂, hs₂⟩ := h2
  obtain ⟨s₃, hs₃⟩ := h3
  have d12 := sub_ne_zero.mpr h.ne12
  have d13 := sub_ne_zero.mpr h.ne13
  have d23 := sub_ne_zero.mpr h.ne23
  let p : F[X] := C (s₁ / ((e₁ - e₂) * (e₁ - e₃))) * ((X - C e₂) * (X - C e₃)) +
    C (s₂ / ((e₂ - e₁) * (e₂ - e₃))) * ((X - C e₁) * (X - C e₃)) +
    C (s₃ / ((e₃ - e₁) * (e₃ - e₂))) * ((X - C e₁) * (X - C e₂))
  have d21 : e₂ - e₁ ≠ 0 := sub_ne_zero.mpr h.ne12.symm
  have d31 : e₃ - e₁ ≠ 0 := sub_ne_zero.mpr h.ne13.symm
  have d32 : e₃ - e₂ ≠ 0 := sub_ne_zero.mpr h.ne23.symm
  have p1 : p.eval e₁ = s₁ := by
    simp only [p, eval_add, eval_mul, eval_C, eval_sub, eval_X, sub_self, mul_zero, zero_mul,
      add_zero]
    field_simp
  have p2 : p.eval e₂ = s₂ := by
    simp only [p, eval_add, eval_mul, eval_C, eval_sub, eval_X, sub_self, mul_zero, zero_mul,
      add_zero, zero_add]
    field_simp
  have p3 : p.eval e₃ = s₃ := by
    simp only [p, eval_add, eval_mul, eval_C, eval_sub, eval_X, sub_self, mul_zero, zero_mul,
      add_zero, zero_add]
    field_simp
  refine ⟨AdjoinRoot.mk W.f p, ?_⟩
  have := eq_zero_of_ev h (AdjoinRoot.mk W.f p * AdjoinRoot.mk W.f p - a)
    (by rw [map_sub, map_mul, evRoot_mk, p1, hs₁, sub_self])
    (by rw [map_sub, map_mul, evRoot_mk, p2, hs₂, sub_self])
    (by rw [map_sub, map_mul, evRoot_mk, p3, hs₃, sub_self])
  exact (sub_eq_zero.mp this).symm

/-! ### The explicit descent map -/

variable [DecidableEq F] [W.IsElliptic] [W.IsCharNeTwoNF]

/-- The value of the evaluation at `e₁` of Stoll's `x - T` class of a point. -/
lemma evRoot_μX_val (h : Split W e₁ e₂ e₃) (x : F) (hx : W.f.eval x = 0) :
    evRoot h (AdjoinRoot.mk W.f (C x - X + W.fCofactor x)) = coord x e₁ e₂ e₃ := by
  rw [evRoot_mk]
  simp only [eval_add, eval_sub, eval_C, eval_X, fCofactor, eval_pow, eval_mul]
  rw [h.eval_f] at hx
  by_cases h1 : x = e₁
  · subst h1; rw [coord_of_eq _ _ rfl, h.a₂, h.a₄]; ring
  · rw [coord_of_ne _ _ h1, h.a₂, h.a₄]
    have : (x - e₂) * (x - e₃) = 0 := by
      rcases mul_eq_zero.mp hx with h' | h'
      · rcases mul_eq_zero.mp h' with h'' | h''
        · exact absurd (sub_eq_zero.mp h'') h1
        · rw [h'', zero_mul]
      · rw [h', mul_zero]
    rcases mul_eq_zero.mp this with h' | h'
    · rw [sub_eq_zero.mp h']; ring
    · rw [sub_eq_zero.mp h']; ring

lemma evM_μ_some (h : Split W e₁ e₂ e₃) {x y : F} (hP : W.Nonsingular x y) :
    evM h (μ (.ofAdd (.some x y hP))) =
      QuotientGroup.mk (Units.mk0 (coord x e₁ e₂ e₃) (coord_ne_zero x h.ne12 h.ne13)) := by
  rw [μ_apply, μ₀_some, evM]
  by_cases hx : W.f.eval x = 0
  · rw [μX_of_eval_f_eq_zero hx, Units.modPow.map_unit]
    exact congrArg _ (Units.ext (by simpa using evRoot_μX_val h x hx))
  · rw [μX_of_eval_f_ne_zero hx, Units.modPow.map_unit]
    refine congrArg _ (Units.ext ?_)
    have h1 : x ≠ e₁ := fun h1 ↦ hx (by rw [h1]; exact h.eval_f_e₁)
    simp only [IsUnit.unit_spec, Units.val_mk0, coord_of_ne _ _ h1]
    change evRoot h (AdjoinRoot.mk W.f (C x - X)) = x - e₁
    rw [evRoot_mk]; simp

/-- The explicit 2-descent map `P ↦ (x - e₁, x - e₂)` (with the fix at 2-torsion points),
defined through Stoll's `μ`. -/
noncomputable def δ (h : Split W e₁ e₂ e₃) :
    Multiplicative W.Point →* Units.modPow F 2 × Units.modPow F 2 :=
  ((evM h).prod (evM h.swap12)).comp μ

/-- The (redundant) third coordinate `x - e₃`. -/
noncomputable def δ₃ (h : Split W e₁ e₂ e₃) : Multiplicative W.Point →* Units.modPow F 2 :=
  (evM h.rot).comp μ

@[simp]
lemma δ_zero (h : Split W e₁ e₂ e₃) : δ h (.ofAdd 0) = 1 := by
  rw [ofAdd_zero, map_one]

lemma δ_some (h : Split W e₁ e₂ e₃) {x y : F} (hP : W.Nonsingular x y) :
    δ h (.ofAdd (.some x y hP)) =
      (QuotientGroup.mk (Units.mk0 (coord x e₁ e₂ e₃) (coord_ne_zero x h.ne12 h.ne13)),
        QuotientGroup.mk (Units.mk0 (coord x e₂ e₁ e₃) (coord_ne_zero x h.ne12.symm h.ne23))) := by
  simp only [δ, MonoidHom.comp_apply, MonoidHom.prod_apply, evM_μ_some]

lemma δ₃_some (h : Split W e₁ e₂ e₃) {x y : F} (hP : W.Nonsingular x y) :
    δ₃ h (.ofAdd (.some x y hP)) =
      QuotientGroup.mk (Units.mk0 (coord x e₃ e₁ e₂) (coord_ne_zero x h.ne13.symm h.ne23.symm)) := by
  simp only [δ₃, MonoidHom.comp_apply, evM_μ_some]

/-- The product of the three coordinates is trivial. -/
lemma δ_mul_δ₃ (h : Split W e₁ e₂ e₃) (P : Multiplicative W.Point) :
    (δ h P).1 * (δ h P).2 * δ₃ h P = 1 := by
  obtain ⟨P, rfl⟩ := Multiplicative.ofAdd.surjective P
  match P with
  | 0 => simp
  | .some x y hP =>
    rw [δ_some, δ₃_some, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
      Units.modPow.mk_eq_one_iff_isSquare]
    simpa using isSquare_coord_mul h ((W.equation_iff_eval_f_eq_sq x y).mp hP.1)

lemma mk_eq_one_iff_isSquare' {u : Fˣ} :
    (QuotientGroup.mk u : Units.modPow F 2) = 1 ↔ IsSquare (u : F) :=
  Units.modPow.mk_eq_one_iff_isSquare

/-- `ker δ = 2 E(F)`. -/
theorem ker_δ (h : Split W e₁ e₂ e₃) :
    (δ h).ker = (nsmulAddMonoidHom 2 : W.Point →+ W.Point).range.toSubgroup := by
  rw [← ker_μ_eq]
  refine le_antisymm (fun P hP ↦ ?_) (fun P hP ↦ ?_)
  · rw [MonoidHom.mem_ker] at hP ⊢
    have h12 : (δ h P).1 = 1 ∧ (δ h P).2 = 1 := by rw [hP]; simp
    have h3 : δ₃ h P = 1 := by
      have := δ_mul_δ₃ h P
      rwa [h12.1, h12.2, one_mul, one_mul] at this
    obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (μ P)
    have e1 : evM h (μ P) = 1 := h12.1
    have e2 : evM h.swap12 (μ P) = 1 := h12.2
    have e3 : evM h.rot (μ P) = 1 := h3
    rw [← ha] at e1 e2 e3 ⊢
    simp only [evM, Units.modPow.map_mk, mk_eq_one_iff_isSquare', Units.coe_map,
      MonoidHom.coe_coe] at e1 e2 e3
    exact Units.modPow.mk_eq_one_iff_isSquare.mpr (isSquare_of_ev_isSquare h _ e1 e2 e3)
  · rw [MonoidHom.mem_ker] at hP ⊢
    simp [δ, hP]

/-! ### The image: the quartic system -/

lemma mk_mk0_eq_mk_iff {c : F} (hc : c ≠ 0) (u : Fˣ) :
    (QuotientGroup.mk (Units.mk0 c hc) : Units.modPow F 2) = QuotientGroup.mk u ↔
      ∃ w : F, w ≠ 0 ∧ c = u * w ^ 2 := by
  rw [eq_comm, Units.modPow.mk_eq_mk_iff_stoll]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w, w.ne_zero, by simpa using congrArg Units.val hw⟩
  · rintro ⟨w, hw0, hw⟩
    exact ⟨Units.mk0 w hw0, Units.ext (by simpa using hw)⟩

/-- The image of the descent map is cut out by the quartic system
`u z₁² - v z₂² = e₂ - e₁`, `u z₁² - u v z₃² = e₃ - e₁` (together with the trivial class, which
comes from the point at infinity). -/
theorem mem_range_δ_iff (h : Split W e₁ e₂ e₃) (u v : Fˣ) :
    ((QuotientGroup.mk u, QuotientGroup.mk v) : Units.modPow F 2 × Units.modPow F 2) ∈
        (δ h).range ↔
      ((QuotientGroup.mk u, QuotientGroup.mk v) : Units.modPow F 2 × Units.modPow F 2) = 1 ∨
        ∃ z₁ z₂ z₃ : F, (u : F) * z₁ ^ 2 - v * z₂ ^ 2 = e₂ - e₁ ∧
          (u : F) * z₁ ^ 2 - u * v * z₃ ^ 2 = e₃ - e₁ := by
  have d12 := sub_ne_zero.mpr h.ne12
  have d13 := sub_ne_zero.mpr h.ne13
  have d23 := sub_ne_zero.mpr h.ne23
  have hu := u.ne_zero
  have hv := v.ne_zero
  constructor
  · rintro ⟨P, hP⟩
    obtain ⟨P, rfl⟩ := Multiplicative.ofAdd.surjective P
    rcases P with _ | ⟨x, y, hxy⟩
    · left; rw [← hP]; exact δ_zero h
    · right
      have h3 := δ_mul_δ₃ h (.ofAdd (.some x y hxy))
      rw [δ_some] at hP
      rw [δ_some, δ₃_some] at h3
      obtain ⟨hP1, hP2⟩ := Prod.mk.inj hP
      obtain ⟨w₁, hw₁, c₁⟩ := (mk_mk0_eq_mk_iff _ u).mp hP1
      obtain ⟨w₂, hw₂, c₂⟩ := (mk_mk0_eq_mk_iff _ v).mp hP2
      simp only at h3
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, mk_eq_one_iff_isSquare'] at h3
      obtain ⟨s, hs⟩ := h3
      simp only [Units.val_mul, Units.val_mk0] at hs
      set k₁ := coord x e₁ e₂ e₃
      set k₂ := coord x e₂ e₁ e₃
      set k₃ := coord x e₃ e₁ e₂
      have hk₁ : k₁ ≠ 0 := coord_ne_zero x h.ne12 h.ne13
      have hk₂ : k₂ ≠ 0 := coord_ne_zero x h.ne12.symm h.ne23
      let w₃ := s / (u * v * w₁ * w₂)
      have c₃ : k₃ = u * v * w₃ ^ 2 := by
        have hD : (u : F) * v * w₁ * w₂ ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero hu hv) hw₁) hw₂
        rw [c₁, c₂] at hs
        simp only [w₃]
        rw [div_pow, mul_div_assoc', eq_div_iff (pow_ne_zero 2 hD)]
        linear_combination (↑u * ↑v) * hs
      refine ⟨if x = e₁ then 0 else w₁, if x = e₂ then 0 else w₂, if x = e₃ then 0 else w₃,
        ?_, ?_⟩
      · by_cases h1 : x = e₁
        · have h2 : x ≠ e₂ := fun h2 ↦ h.ne12 (h1 ▸ h2)
          rw [if_pos h1, if_neg h2]
          have : k₂ = x - e₂ := coord_of_ne _ _ h2
          linear_combination c₂ - this - h1
        · rw [if_neg h1]
          by_cases h2 : x = e₂
          · rw [if_pos h2]
            have : k₁ = x - e₁ := coord_of_ne _ _ h1
            linear_combination (-1 : F) * c₁ + this + h2
          · rw [if_neg h2]
            have t1 : k₁ = x - e₁ := coord_of_ne _ _ h1
            have t2 : k₂ = x - e₂ := coord_of_ne _ _ h2
            linear_combination (-1 : F) * c₁ + c₂ + t1 - t2
      · by_cases h1 : x = e₁
        · have h3 : x ≠ e₃ := fun h3 ↦ h.ne13 (h1 ▸ h3)
          rw [if_pos h1, if_neg h3]
          have : k₃ = x - e₃ := coord_of_ne _ _ h3
          linear_combination c₃ - this - h1
        · rw [if_neg h1]
          by_cases h3 : x = e₃
          · rw [if_pos h3]
            have : k₁ = x - e₁ := coord_of_ne _ _ h1
            linear_combination (-1 : F) * c₁ + this + h3
          · rw [if_neg h3]
            have t1 : k₁ = x - e₁ := coord_of_ne _ _ h1
            have t3 : k₃ = x - e₃ := coord_of_ne _ _ h3
            linear_combination (-1 : F) * c₁ + c₃ + t1 - t3
  · rintro (h1 | ⟨z₁, z₂, z₃, E₂, E₃⟩)
    · exact ⟨1, by rw [map_one, h1]⟩
    set x := e₁ + u * z₁ ^ 2 with hxdef
    have X1 : x - e₁ = u * z₁ ^ 2 := by rw [hxdef]; ring
    have X2 : x - e₂ = v * z₂ ^ 2 := by linear_combination E₂
    have X3 : x - e₃ = u * v * z₃ ^ 2 := by linear_combination E₃
    have heq : W.Equation x (u * v * z₁ * z₂ * z₃) := by
      rw [W.equation_iff_eval_f_eq_sq, h.eval_f, X1, X2, X3]; ring
    have hns : W.Nonsingular x (u * v * z₁ * z₂ * z₃) :=
      (equation_iff_nonsingular_of_Δ_ne_zero W.isUnit_Δ.ne_zero).mp heq
    refine ⟨.ofAdd (.some _ _ hns), ?_⟩
    rw [δ_some]
    refine Prod.ext ((mk_mk0_eq_mk_iff _ u).mpr ?_) ((mk_mk0_eq_mk_iff _ v).mpr ?_)
    · by_cases hx1 : x = e₁
      · have hz₁ : z₁ = 0 := by
          have : (u : F) * z₁ ^ 2 = 0 := by rw [← X1, hx1, sub_self]
          exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
            ((mul_eq_zero.mp this).resolve_left hu)
        have hz₂ : z₂ ≠ 0 := by
          rintro rfl
          apply d12; linear_combination X2 - hx1
        have hz₃ : z₃ ≠ 0 := by
          rintro rfl
          apply d13; linear_combination X3 - hx1
        refine ⟨v * z₂ * z₃, mul_ne_zero (mul_ne_zero hv hz₂) hz₃, ?_⟩
        rw [coord_of_eq _ _ hx1]
        rw [← hx1]
        linear_combination (x - e₃) * X2 + (v * z₂ ^ 2) * X3
      · refine ⟨z₁, fun hz ↦ hx1 ?_, ?_⟩
        · rw [← sub_eq_zero, X1, hz]; ring
        · rw [coord_of_ne _ _ hx1, X1]
    · by_cases hx2 : x = e₂
      · have hz₂ : z₂ = 0 := by
          have : (v : F) * z₂ ^ 2 = 0 := by rw [← X2, hx2, sub_self]
          exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
            ((mul_eq_zero.mp this).resolve_left hv)
        have hz₁ : z₁ ≠ 0 := by
          rintro rfl
          apply d12; linear_combination hx2 - X1
        have hz₃ : z₃ ≠ 0 := by
          rintro rfl
          apply d23; linear_combination X3 - hx2
        refine ⟨u * z₁ * z₃, mul_ne_zero (mul_ne_zero hu hz₁) hz₃, ?_⟩
        rw [coord_of_eq _ _ hx2, ← hx2]
        linear_combination (x - e₃) * X1 + (u * z₁ ^ 2) * X3
      · refine ⟨z₂, fun hz ↦ hx2 ?_, ?_⟩
        · rw [← sub_eq_zero, X2, hz]; ring
        · rw [coord_of_ne _ _ hx2, X2]

/-! ### Naturality under field extensions -/

omit [DecidableEq F] [W.IsElliptic] [W.IsCharNeTwoNF] in
lemma Split.baseChange (h : Split W e₁ e₂ e₃) (L : Type*) [Field L] [Algebra F L] :
    Split (W.baseChange L) (algebraMap F L e₁) (algebraMap F L e₂) (algebraMap F L e₃) :=
  ⟨by simp [h.a₂], by simp [h.a₄], by simp [h.a₆]⟩

omit [DecidableEq F] [W.IsElliptic] in
instance isCharNeTwoNF_baseChange (L : Type*) [Field L] [Algebra F L] :
    (W.baseChange L).IsCharNeTwoNF :=
  ⟨by simp [a₁_of_isCharNeTwoNF], by simp [a₃_of_isCharNeTwoNF]⟩

omit [DecidableEq F] [W.IsCharNeTwoNF] in
instance isElliptic_baseChange (L : Type*) [Field L] [Algebra F L] :
    (W.baseChange L).IsElliptic :=
  ⟨by simpa [WeierstrassCurve.baseChange] using W.isUnit_Δ.map (algebraMap F L)⟩

/-- Restriction of square classes along a field extension. -/
noncomputable def resM (L : Type*) [Field L] [Algebra F L] :
    Units.modPow F 2 →* Units.modPow L 2 :=
  Units.modPow.map (algebraMap F L).toMonoidHom 2

omit [W.IsElliptic] [W.IsCharNeTwoNF] in
lemma coord_algebraMap (L : Type*) [Field L] [Algebra F L] [DecidableEq L] (x e e' e'' : F) :
    coord (algebraMap F L x) (algebraMap F L e) (algebraMap F L e') (algebraMap F L e'') =
      algebraMap F L (coord x e e' e'') := by
  unfold coord
  by_cases hx : x = e
  · simp [hx]
  · rw [if_neg hx, if_neg (fun h ↦ hx ((algebraMap F L).injective h))]; simp

/-- The descent map commutes with base change. -/
theorem δ_baseChange (h : Split W e₁ e₂ e₃) (L : Type*) [Field L] [Algebra F L]
    [DecidableEq L] (P : W.Point) :
    δ (h.baseChange L) (.ofAdd (Point.baseChange (W' := W) F L P)) =
      Prod.map (resM L) (resM L) (δ h (.ofAdd P)) := by
  match P with
  | 0 =>
    show δ _ (.ofAdd (Point.baseChange (W' := W) F L 0)) = Prod.map (resM L) (resM L) (δ h (.ofAdd 0))
    rw [AddMonoidHom.map_zero, δ_zero, δ_zero]
    ext <;> simp
  | .some x y hP =>
    rw [δ_some]
    show δ (h.baseChange L) (.ofAdd (Point.some (algebraMap F L x) (algebraMap F L y) _)) = _
    refine (δ_some (h.baseChange L) _).trans ?_
    simp only [Prod.map, resM, Units.modPow.map_mk]
    refine Prod.ext ?_ ?_ <;> refine congrArg QuotientGroup.mk (Units.ext ?_)
    · simpa using (coord_algebraMap L x e₁ e₂ e₃)
    · simpa using (coord_algebraMap L x e₂ e₁ e₃)

end Field

end ManinKP.TwistSelmer

