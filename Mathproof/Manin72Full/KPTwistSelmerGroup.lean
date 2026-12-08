module

public import Mathproof.Manin72Full.KPTwistSelmerDescent

@[expose] public section

/-! # The 2-Selmer group of a curve with full 2-torsion, and of quadratic twists (lane 8)

Over a number field `K`, for `E : y² = (x - e₁)(x - e₂)(x - e₃)`:

* `localCondition h L` : the classes `(u, v) ∈ (Kˣ/□)²` whose restriction to the field extension
  `L` lies in the image of the local descent map `δ_L` on `E(L)`.
* `selmer h` : the intersection of the local conditions at ALL places: every finite place `v`
  (completion `v.adicCompletion K`) and every infinite place `w` (completion `w.Completion`).
  This is `Sel₂(E/K)` inside `(Kˣ/□)²` (Kummer classes in the explicit model).
* `range_δ_le_selmer` : the global descent image lies in the Selmer group; with `ker_δ` this is
  `E(K)/2E(K) ↪ Sel₂(E/K)`.
* `mem_selmer_iff` : `(u, v) ∈ Sel₂` iff at every place the quartic system
  `u z₁² - v z₂² = e₂ - e₁`, `u z₁² - u v z₃² = e₃ - e₁` is locally solvable (or the class is
  locally trivial).
* `twist a b d` : `y² = x(x - da)(x - db)`, isomorphic to the twisted model
  `d y² = x(x - a)(x - b)` by `(x, y) ↦ (dx, d²y)` (`twist_equation_iff`); `Split` for it is
  `twist_split`, and `mem_selmer_twist_iff` is the twisted quartic system
  `u z₁² - v z₂² = d a`, `u z₁² - u v z₃² = d b`.
-/

namespace ManinKP.TwistSelmer

open WeierstrassCurve WeierstrassCurve.Affine Polynomial IsDedekindDomain NumberField
open scoped NumberField

section General

variable {K : Type*} [Field K] [DecidableEq K] {W : Affine K} [W.IsElliptic] [W.IsCharNeTwoNF]
  {e₁ e₂ e₃ : K}

/-- The local condition at a field extension `L/K`: restriction lands in the local image. -/
noncomputable def localCondition (h : Split W e₁ e₂ e₃) (L : Type*) [Field L] [Algebra K L]
    [DecidableEq L] : Subgroup (Units.modPow K 2 × Units.modPow K 2) :=
  (δ (h.baseChange L)).range.comap ((resM L).prodMap (resM L))

theorem range_δ_le_localCondition (h : Split W e₁ e₂ e₃) (L : Type*) [Field L] [Algebra K L]
    [DecidableEq L] : (δ h).range ≤ localCondition h L := by
  rintro _ ⟨P, rfl⟩
  obtain ⟨P, rfl⟩ := Multiplicative.ofAdd.surjective P
  rw [localCondition, Subgroup.mem_comap]
  exact ⟨.ofAdd (Point.baseChange (W' := W) K L P), by
    rw [δ_baseChange]; rfl⟩

/-- Membership in a local condition: local solvability of the quartic system. -/
theorem mem_localCondition_iff (h : Split W e₁ e₂ e₃) (L : Type*) [Field L] [Algebra K L]
    [DecidableEq L] (u v : Kˣ) :
    ((QuotientGroup.mk u, QuotientGroup.mk v) : Units.modPow K 2 × Units.modPow K 2) ∈
        localCondition h L ↔
      (resM L (QuotientGroup.mk u), resM L (QuotientGroup.mk v)) = 1 ∨
        ∃ z₁ z₂ z₃ : L, algebraMap K L u * z₁ ^ 2 - algebraMap K L v * z₂ ^ 2 =
            algebraMap K L (e₂ - e₁) ∧
          algebraMap K L u * z₁ ^ 2 - algebraMap K L u * algebraMap K L v * z₃ ^ 2 =
            algebraMap K L (e₃ - e₁) := by
  rw [localCondition, Subgroup.mem_comap]
  have := mem_range_δ_iff (h.baseChange L) (Units.map (algebraMap K L).toMonoidHom u)
    (Units.map (algebraMap K L).toMonoidHom v)
  simp only [Units.coe_map, MonoidHom.coe_coe, RingHom.toMonoidHom_eq_coe] at this
  simp only [MonoidHom.prodMap, MonoidHom.prod_apply, MonoidHom.coe_comp, Function.comp_apply,
    MonoidHom.coe_fst, MonoidHom.coe_snd, resM, Units.modPow.map_mk, map_sub]
  exact this

section NumberField

variable [NumberField K]

open Classical in
/-- **The 2-Selmer group** `Sel₂(E/K) ⊆ (Kˣ/□)²`: the classes satisfying the local condition at
every finite place and every infinite place of `K`. -/
noncomputable def selmer (h : Split W e₁ e₂ e₃) : Subgroup (Units.modPow K 2 × Units.modPow K 2) :=
  (⨅ v : HeightOneSpectrum (𝓞 K), localCondition h (v.adicCompletion K)) ⊓
    ⨅ w : InfinitePlace K, localCondition h w.Completion

/-- The global descent image lies in the Selmer group. Together with `ker_δ`, this embeds
`E(K)/2E(K)` into `Sel₂(E/K)`. -/
theorem range_δ_le_selmer (h : Split W e₁ e₂ e₃) : (δ h).range ≤ selmer h := by
  classical
  exact le_inf (le_iInf fun v ↦ range_δ_le_localCondition h _)
    (le_iInf fun w ↦ range_δ_le_localCondition h _)

open Classical in
/-- **Explicit description of `Sel₂(E/K)`**: a class `(u, v)` is Selmer iff at every place the
quartic system `u z₁² - v z₂² = e₂ - e₁`, `u z₁² - u v z₃² = e₃ - e₁` is solvable over the
completion, or the class is locally trivial there. -/
theorem mem_selmer_iff (h : Split W e₁ e₂ e₃) (u v : Kˣ) :
    ((QuotientGroup.mk u, QuotientGroup.mk v) : Units.modPow K 2 × Units.modPow K 2) ∈
        selmer h ↔
      (∀ v' : HeightOneSpectrum (𝓞 K),
        (resM (v'.adicCompletion K) (QuotientGroup.mk u),
            resM (v'.adicCompletion K) (QuotientGroup.mk v)) = 1 ∨
          ∃ z₁ z₂ z₃ : v'.adicCompletion K,
            algebraMap K _ u * z₁ ^ 2 - algebraMap K _ v * z₂ ^ 2 = algebraMap K _ (e₂ - e₁) ∧
            algebraMap K _ u * z₁ ^ 2 - algebraMap K _ u * algebraMap K _ v * z₃ ^ 2 =
              algebraMap K _ (e₃ - e₁)) ∧
      (∀ w : InfinitePlace K,
        (resM w.Completion (QuotientGroup.mk u), resM w.Completion (QuotientGroup.mk v)) = 1 ∨
          ∃ z₁ z₂ z₃ : w.Completion,
            algebraMap K _ u * z₁ ^ 2 - algebraMap K _ v * z₂ ^ 2 = algebraMap K _ (e₂ - e₁) ∧
            algebraMap K _ u * z₁ ^ 2 - algebraMap K _ u * algebraMap K _ v * z₃ ^ 2 =
              algebraMap K _ (e₃ - e₁)) := by
  simp only [selmer, Subgroup.mem_inf, Subgroup.mem_iInf, mem_localCondition_iff]

/-- `E(K)/2E(K) ↪ Sel₂(E/K)`: a point whose descent class is trivial is divisible by 2. -/
theorem two_dvd_of_δ_eq_one (h : Split W e₁ e₂ e₃) (P : W.Point)
    (hP : δ h (.ofAdd P) = 1) : ∃ Q : W.Point, P = 2 • Q := by
  have : Multiplicative.ofAdd P ∈ (δ h).ker := hP
  rw [ker_δ] at this
  obtain ⟨Q, hQ⟩ := this
  exact ⟨Q, hQ.symm⟩

end NumberField

end General

/-! ### Quadratic twists -/

section Twist

variable {K : Type*} [Field K]

/-- The quadratic twist `y² = x(x - da)(x - db)` of `y² = x(x - a)(x - b)`. -/
def twist (a b d : K) : Affine K := ⟨0, -(d * a + d * b), 0, d * a * (d * b), 0⟩

instance (a b d : K) : (twist a b d).IsCharNeTwoNF := ⟨rfl, rfl⟩

theorem twist_split (a b d : K) : Split (twist a b d) 0 (d * a) (d * b) :=
  ⟨by simp [twist], by simp [twist], by simp [twist]⟩

theorem twist_isElliptic {a b d : K} (h2 : (2 : K) ≠ 0) (hd : d ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a ≠ b) : (twist a b d).IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  rw [Δ_eq_discr_f, (twist_split a b d).discr_f]
  have hab' : d * a - d * b ≠ 0 := by
    rw [← mul_sub]; exact mul_ne_zero hd (sub_ne_zero.mpr hab)
  refine mul_ne_zero ?_ (pow_ne_zero _ ?_)
  · have : (16 : K) = 2 ^ 4 := by norm_num
    rw [this]; exact pow_ne_zero _ h2
  · refine mul_ne_zero (mul_ne_zero ?_ ?_) hab'
    · simpa using mul_ne_zero hd ha
    · simpa using mul_ne_zero hd hb

/-- The twisted model `d y² = x(x - a)(x - b)` is isomorphic to `twist a b d` via
`(x, y) ↦ (dx, d²y)`. -/
theorem twist_equation_iff {a b d : K} (hd : d ≠ 0) (x y : K) :
    (twist a b d).Equation (d * x) (d ^ 2 * y) ↔ d * y ^ 2 = x * (x - a) * (x - b) := by
  rw [Affine.equation_iff_eval_f_eq_sq, (twist_split a b d).eval_f]
  constructor
  · intro H
    have : d ^ 3 * (d * y ^ 2 - x * (x - a) * (x - b)) = 0 := by linear_combination -H
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hd))
  · intro H
    linear_combination (-d ^ 3) * H

variable [DecidableEq K] [NumberField K]

open Classical in
/-- **Sel₂ of the quadratic twist `E^d`** (explicit): `(u, v)` is Selmer iff at every place of `K`
the twisted quartic system `u z₁² - v z₂² = d a`, `u z₁² - u v z₃² = d b` is locally solvable
(or the class is locally trivial). -/
theorem mem_selmer_twist_iff {a b d : K} [(twist a b d).IsElliptic] (u v : Kˣ) :
    ((QuotientGroup.mk u, QuotientGroup.mk v) : Units.modPow K 2 × Units.modPow K 2) ∈
        selmer (twist_split a b d) ↔
      (∀ v' : HeightOneSpectrum (𝓞 K),
        (resM (v'.adicCompletion K) (QuotientGroup.mk u),
            resM (v'.adicCompletion K) (QuotientGroup.mk v)) = 1 ∨
          ∃ z₁ z₂ z₃ : v'.adicCompletion K,
            algebraMap K _ u * z₁ ^ 2 - algebraMap K _ v * z₂ ^ 2 = algebraMap K _ (d * a) ∧
            algebraMap K _ u * z₁ ^ 2 - algebraMap K _ u * algebraMap K _ v * z₃ ^ 2 =
              algebraMap K _ (d * b)) ∧
      (∀ w : InfinitePlace K,
        (resM w.Completion (QuotientGroup.mk u), resM w.Completion (QuotientGroup.mk v)) = 1 ∨
          ∃ z₁ z₂ z₃ : w.Completion,
            algebraMap K _ u * z₁ ^ 2 - algebraMap K _ v * z₂ ^ 2 = algebraMap K _ (d * a) ∧
            algebraMap K _ u * z₁ ^ 2 - algebraMap K _ u * algebraMap K _ v * z₃ ^ 2 =
              algebraMap K _ (d * b)) := by
  have := mem_selmer_iff (twist_split a b d) u v
  simp only [sub_zero] at this
  exact this

end Twist

end ManinKP.TwistSelmer

