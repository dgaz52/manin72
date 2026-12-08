module

public import Mathproof.Manin72Full.KPBlueprint
public import Mathproof.Manin72Full.GlueStollWeakMordellWeil
import all Mathproof.Manin72Full.GlueStollWeakMordellWeil

@[expose] public section

/-! # 2-isogeny descent for `y² = x³ + αx² + βx` (Zywina route, blueprint Lane A, nodes Z1, Z2)

`E = isoCurve α β : y² = x³ + αx² + βx`, `E' = isoCurve' α β : y² = x³ − 2αx² + (α² − 4β)x`,
`φ : E → E'`, `(x, y) ↦ (y²/x², y(β − x²)/x²)`, kernel `{0, (0,0)}`; `φ̂ : E' → E` the dual
(the same construction on `E'`, followed by the scaling `(x, y) ↦ (x/4, y/8)`).
`isoKummer : E'(K) → K^×/K^×²`, `(x, y) ↦ x`, `(0,0) ↦ α² − 4β`, is Stoll's descent map `μ` of `E'`
followed by evaluation at the root `0` of `x³ − 2αx² + (α²−4β)x`.
-/

namespace ManinKP

open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped WeierstrassCurve.Affine

section Curves

variable {K : Type*} [Field K]

/-- `E : y² = x³ + αx² + βx`. -/
def isoCurve (α β : K) : WeierstrassCurve K := ⟨0, α, 0, β, 0⟩

/-- `E' : y² = x³ − 2αx² + (α² − 4β)x`. -/
def isoCurve' (α β : K) : WeierstrassCurve K := ⟨0, -2 * α, 0, α ^ 2 - 4 * β, 0⟩

theorem isoCurve'_eq (α β : K) : isoCurve' α β = isoCurve (-2 * α) (α ^ 2 - 4 * β) := rfl

theorem zywinaCurve_eq_isoCurve (a b d : K) :
    zywinaCurve a b d = isoCurve (4 * a * (a + b) * d) (2 * a * (a + b) ^ 2 * (a - b) * d ^ 2) :=
  rfl

instance isoCurve_isCharNeTwoNF (A B : K) : (isoCurve A B).IsCharNeTwoNF := ⟨rfl, rfl⟩

instance isoCurve'_isCharNeTwoNF (A B : K) : (isoCurve' A B).IsCharNeTwoNF := ⟨rfl, rfl⟩

theorem isoCurve_Δ (A B : K) : (isoCurve A B).Δ = 16 * B ^ 2 * (A ^ 2 - 4 * B) := by
  simp only [isoCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem isoCurve_isElliptic [CharZero K] {A B : K} (h : B * (A ^ 2 - 4 * B) ≠ 0) :
    (isoCurve A B).IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  rw [isoCurve_Δ]
  have hB : B ≠ 0 := left_ne_zero_of_mul h
  have hd : A ^ 2 - 4 * B ≠ 0 := right_ne_zero_of_mul h
  have h16 : (16 : K) ≠ 0 := by norm_num
  exact mul_ne_zero (mul_ne_zero h16 (pow_ne_zero _ hB)) hd

theorem iso_disc' [CharZero K] {α β : K} (h : β * (α ^ 2 - 4 * β) ≠ 0) :
    (α ^ 2 - 4 * β) * ((-2 * α) ^ 2 - 4 * (α ^ 2 - 4 * β)) ≠ 0 := by
  have hB : β ≠ 0 := left_ne_zero_of_mul h
  have hd : α ^ 2 - 4 * β ≠ 0 := right_ne_zero_of_mul h
  have e : (-2 * α) ^ 2 - 4 * (α ^ 2 - 4 * β) = 16 * β := by ring
  rw [e]
  exact mul_ne_zero hd (mul_ne_zero (by norm_num) hB)

theorem isoCurve'_isElliptic [CharZero K] {α β : K} (h : β * (α ^ 2 - 4 * β) ≠ 0) :
    (isoCurve' α β).IsElliptic :=
  isoCurve_isElliptic (iso_disc' h)

theorem iso_equation_iff {A B x y : K} :
    (isoCurve A B).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + A * x ^ 2 + B * x := by
  rw [equation_iff]
  simp [isoCurve]

theorem iso_negY (A B x y : K) : (isoCurve A B).toAffine.negY x y = -y := by
  simp [negY, isoCurve]

end Curves

section Line

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] {A B : K} [(isoCurve A B).IsElliptic]

/-- The `2`-torsion point `(0,0)`. -/
noncomputable def isoT (A B : K) [(isoCurve A B).IsElliptic] : (isoCurve A B).toAffine.Point :=
  .some 0 0 (equation_iff_nonsingular.mp (iso_equation_iff.mpr (by ring)))

theorem some_eq_isoT {y : K} (h : (isoCurve A B).toAffine.Nonsingular 0 y) :
    (Point.some 0 y h : (isoCurve A B).toAffine.Point) = isoT A B := by
  have hy : y = 0 := by
    have := iso_equation_iff.mp h.1
    simpa using this
  exact Point.some_eq_some _ rfl hy

theorem isoT_add_isoT : isoT A B + isoT A B = 0 :=
  Point.add_of_Y_eq rfl (by rw [iso_negY, neg_zero])

/-- Three points summing to `0` lie on a line `y = lx + m`, with Vieta's relations. -/
theorem iso_line_of_sum_eq_zero {x₁ y₁ x₂ y₂ x₃ y₃ : K}
    (h₁ : (isoCurve A B).toAffine.Nonsingular x₁ y₁)
    (h₂ : (isoCurve A B).toAffine.Nonsingular x₂ y₂)
    (h₃ : (isoCurve A B).toAffine.Nonsingular x₃ y₃)
    (hs : Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ + Point.some x₃ y₃ h₃ = 0) :
    ∃ l m : K, y₁ = l * x₁ + m ∧ y₂ = l * x₂ + m ∧ y₃ = l * x₃ + m ∧
      x₁ + x₂ + x₃ = l ^ 2 - A ∧ x₁ * x₂ + x₁ * x₃ + x₂ * x₃ = B - 2 * l * m ∧
      x₁ * x₂ * x₃ = m ^ 2 := by
  have hxy : ¬(x₁ = x₂ ∧ y₁ = (isoCurve A B).toAffine.negY x₂ y₂) := by
    rintro ⟨hx, hy⟩
    rw [Point.add_of_Y_eq hx hy, zero_add] at hs
    exact Point.some_ne_zero _ hs
  have h3 := eq_neg_of_add_eq_zero_right hs
  rw [Point.add_some hxy, Point.neg_some, Point.some.injEq] at h3
  obtain ⟨hx3, hy3⟩ := h3
  set l := (isoCurve A B).toAffine.slope x₁ x₂ y₁ y₂ with hl
  refine ⟨l, y₁ - l * x₁, by ring, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases hx : x₁ = x₂
    · have hy : y₁ ≠ (isoCurve A B).toAffine.negY x₂ y₂ := fun h => hxy ⟨hx, h⟩
      have := Y_eq_of_Y_ne h₁.1 h₂.1 hx hy
      rw [← hx, ← this]; ring
    · have hs' : l = (y₁ - y₂) / (x₁ - x₂) := slope_of_X_ne hx
      have hne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
      rw [hs']
      field_simp
      ring
  · rw [hy3, addY, iso_negY, iso_negY, neg_neg, negAddY, ← hx3]
    ring
  · rw [hx3]
    simp [addX, isoCurve]
  · have hc := addPolynomial_slope h₁.1 h₂.1 hxy
    rw [addPolynomial_eq, neg_inj, Cubic.prod_X_sub_C_eq, ← hl, ← hx3] at hc
    have hc' := (Cubic.toPoly_injective _ _).mp hc
    simp only [Cubic.mk.injEq, isoCurve] at hc'
    obtain ⟨-, -, e1, -⟩ := hc'
    linear_combination -e1
  · have hc := addPolynomial_slope h₁.1 h₂.1 hxy
    rw [addPolynomial_eq, neg_inj, Cubic.prod_X_sub_C_eq, ← hl, ← hx3] at hc
    have hc' := (Cubic.toPoly_injective _ _).mp hc
    simp only [Cubic.mk.injEq, isoCurve] at hc'
    obtain ⟨-, -, -, e0⟩ := hc'
    linear_combination e0

/-- Conversely, three points on a line `y = lx + m` with Vieta's relations sum to `0`. -/
theorem iso_sum_eq_zero_of_line {x₁ y₁ x₂ y₂ x₃ y₃ l m : K}
    (h₁ : (isoCurve A B).toAffine.Nonsingular x₁ y₁)
    (h₂ : (isoCurve A B).toAffine.Nonsingular x₂ y₂)
    (h₃ : (isoCurve A B).toAffine.Nonsingular x₃ y₃)
    (hy₁ : y₁ = l * x₁ + m) (hy₂ : y₂ = l * x₂ + m) (hy₃ : y₃ = l * x₃ + m)
    (e1 : x₁ + x₂ + x₃ = l ^ 2 - A) (e2 : x₁ * x₂ + x₁ * x₃ + x₂ * x₃ = B - 2 * l * m)
    (e3 : x₁ * x₂ * x₃ = m ^ 2) :
    Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ + Point.some x₃ y₃ h₃ = 0 := by
  have key : (isoCurve A B).toAffine.slope x₁ x₂ y₁ y₂ = l ∧
      ¬(x₁ = x₂ ∧ y₁ = (isoCurve A B).toAffine.negY x₂ y₂) := by
    by_cases hx : x₁ = x₂
    · subst hx
      have ht : 3 * x₁ ^ 2 + 2 * A * x₁ + B = 2 * l * y₁ := by
        linear_combination 2 * x₁ * e1 - e2 - 2 * l * hy₁
      have hy0 : y₁ ≠ 0 := by
        intro hy0
        have hf : (isoCurve A B).toAffine.f.eval x₁ = 0 := by
          have := iso_equation_iff.mp h₁.1
          rw [eval_f]
          simp only [isoCurve]
          rw [hy0] at this
          linear_combination -this
        apply deriv_f_ne_zero (W := (isoCurve A B).toAffine) hf
        simp only [isoCurve]
        rw [ht, hy0, mul_zero]
      have hy₁₂ : y₁ = y₂ := by rw [hy₁, hy₂]
      have hne : y₁ ≠ (isoCurve A B).toAffine.negY x₁ y₂ := by
        rw [iso_negY, ← hy₁₂]
        intro h
        apply hy0
        linear_combination h / 2
      refine ⟨?_, fun h => hne h.2⟩
      rw [slope_of_Y_ne rfl hne, iso_negY]
      simp only [isoCurve]
      have h2y : y₁ - -y₁ ≠ 0 := by
        intro h; apply hy0; linear_combination h / 2
      rw [div_eq_iff h2y]
      linear_combination ht
    · refine ⟨?_, fun h => hx h.1⟩
      rw [slope_of_X_ne hx]
      have hne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
      field_simp
      rw [hy₁, hy₂]
      ring
  obtain ⟨hsl, hxy⟩ := key
  rw [Point.add_some hxy]
  apply Point.add_of_Y_eq
  · rw [hsl]
    simp only [addX, isoCurve]
    linear_combination -e1
  · rw [addY, iso_negY, iso_negY, hsl, negAddY, hy₃]
    simp only [addX, isoCurve]
    linear_combination l * e1 - hy₁

end Line

theorem iso'_negY {K : Type*} [Field K] (α β x y : K) : (isoCurve' α β).toAffine.negY x y = -y := by
  simp [negY, isoCurve']

theorem vieta_sq {K : Type*} [CommRing K] {v₁ v₂ v₃ E₁ E₂ E₃ : K} (h₁ : v₁ + v₂ + v₃ = E₁)
    (h₂ : v₁ * v₂ + v₁ * v₃ + v₂ * v₃ = E₂) (h₃ : v₁ * v₂ * v₃ = E₃) :
    v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2 = E₁ ^ 2 - 2 * E₂ ∧
      v₁ ^ 2 * v₂ ^ 2 + v₁ ^ 2 * v₃ ^ 2 + v₂ ^ 2 * v₃ ^ 2 = E₂ ^ 2 - 2 * E₁ * E₃ ∧
      v₁ ^ 2 * v₂ ^ 2 * v₃ ^ 2 = E₃ ^ 2 := by
  refine ⟨by rw [← h₁, ← h₂]; ring, by rw [← h₁, ← h₂, ← h₃]; ring, by rw [← h₃]; ring⟩

section Phi

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] {α β : K}

theorem phi_nonsingular (h : β * (α ^ 2 - 4 * β) ≠ 0) {x y : K}
    (he : (isoCurve α β).toAffine.Equation x y) (hx : x ≠ 0) :
    (isoCurve' α β).toAffine.Nonsingular (y ^ 2 / x ^ 2) (y * (β - x ^ 2) / x ^ 2) := by
  haveI := isoCurve'_isElliptic h
  apply equation_iff_nonsingular.mp
  rw [isoCurve'_eq, iso_equation_iff]
  rw [iso_equation_iff] at he
  rw [show (y * (β - x ^ 2) / x ^ 2) ^ 2 = y ^ 2 * (β - x ^ 2) ^ 2 / (x ^ 2) ^ 2 by ring, he]
  field_simp
  ring

/-- The underlying map of `φ`. -/
noncomputable def phiFun (α β : K) (h : β * (α ^ 2 - 4 * β) ≠ 0) :
    (isoCurve α β).toAffine.Point → (isoCurve' α β).toAffine.Point
  | .zero => 0
  | .some x y hxy => if hx : x = 0 then 0 else
      .some (y ^ 2 / x ^ 2) (y * (β - x ^ 2) / x ^ 2) (phi_nonsingular h hxy.1 hx)

variable (h : β * (α ^ 2 - 4 * β) ≠ 0)

@[simp] theorem phiFun_zero : phiFun α β h 0 = 0 := rfl

theorem phiFun_some_zero {y : K} (hxy : (isoCurve α β).toAffine.Nonsingular 0 y) :
    phiFun α β h (.some 0 y hxy) = 0 := by
  simp [phiFun]

theorem phiFun_some {x y : K} (hxy : (isoCurve α β).toAffine.Nonsingular x y) (hx : x ≠ 0) :
    phiFun α β h (.some x y hxy) =
      .some (y ^ 2 / x ^ 2) (y * (β - x ^ 2) / x ^ 2) (phi_nonsingular h hxy.1 hx) := by
  simp [phiFun, hx]

theorem phiFun_neg (P : (isoCurve α β).toAffine.Point) :
    phiFun α β h (-P) = -phiFun α β h P := by
  rcases P with _ | ⟨x, y, hxy⟩
  · rfl
  · rw [Point.neg_some]
    by_cases hx : x = 0
    · subst hx
      rw [phiFun_some_zero, phiFun_some_zero, neg_zero]
    · rw [phiFun_some h _ hx, phiFun_some h _ hx, Point.neg_some]
      refine Point.some_eq_some _ ?_ ?_
      · rw [iso_negY]; ring
      · rw [iso_negY, iso'_negY]; ring

/-- A rational line `y = lx + m` through a point of `E` with `x, m ≠ 0` is carried by `φ` onto the
line `Y = ((β − lm)/m) X + (lα − m − l²β/m)`. -/
theorem phi_line {x y l m : K} (hm : m ≠ 0) (hx : x ≠ 0)
    (he : y ^ 2 = x ^ 3 + α * x ^ 2 + β * x) (hy : y = l * x + m) :
    y * (β - x ^ 2) / x ^ 2 = (β - l * m) / m * (y ^ 2 / x ^ 2) + (l * α - m - l ^ 2 * β / m) := by
  have key : m * (y * (β - x ^ 2)) =
      (β - l * m) * y ^ 2 + (l * α * m - m ^ 2 - l ^ 2 * β) * x ^ 2 := by
    rw [hy] at he ⊢
    linear_combination (l * m) * he
  have e : y * (β - x ^ 2) / x ^ 2 -
      ((β - l * m) / m * (y ^ 2 / x ^ 2) + (l * α - m - l ^ 2 * β / m)) =
      (m * (y * (β - x ^ 2)) - ((β - l * m) * y ^ 2 + (l * α * m - m ^ 2 - l ^ 2 * β) * x ^ 2)) /
        (m * x ^ 2) := by
    field_simp
    try ring
  rw [key, sub_self, zero_div] at e
  exact sub_eq_zero.mp e

theorem phiFun_sum_eq_zero {x₁ y₁ x₂ y₂ x₃ y₃ : K}
    (h₁ : (isoCurve α β).toAffine.Nonsingular x₁ y₁)
    (h₂ : (isoCurve α β).toAffine.Nonsingular x₂ y₂)
    (h₃ : (isoCurve α β).toAffine.Nonsingular x₃ y₃)
    (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hx₃ : x₃ ≠ 0)
    (hs : Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ + Point.some x₃ y₃ h₃ = 0) :
    phiFun α β h (.some x₁ y₁ h₁) + phiFun α β h (.some x₂ y₂ h₂) +
      phiFun α β h (.some x₃ y₃ h₃) = 0 := by
  haveI : (isoCurve α β).IsElliptic := isoCurve_isElliptic h
  haveI : (isoCurve (-2 * α) (α ^ 2 - 4 * β)).IsElliptic := isoCurve_isElliptic (iso_disc' h)
  obtain ⟨l, m, hy₁, hy₂, hy₃, e1, e2, e3⟩ := iso_line_of_sum_eq_zero h₁ h₂ h₃ hs
  have hm : m ≠ 0 := by
    intro hm
    rw [hm] at e3
    exact mul_ne_zero (mul_ne_zero hx₁ hx₂) hx₃ (by rw [e3]; ring)
  have he₁ := iso_equation_iff.mp h₁.1
  have he₂ := iso_equation_iff.mp h₂.1
  have he₃ := iso_equation_iff.mp h₃.1
  -- symmetric functions of `1/xᵢ`
  have s1 : 1 / x₁ + 1 / x₂ + 1 / x₃ = (β - 2 * l * m) / m ^ 2 := by
    rw [← e2, ← e3]; field_simp; ring
  have s2 : 1 / x₁ * (1 / x₂) + 1 / x₁ * (1 / x₃) + 1 / x₂ * (1 / x₃) = (l ^ 2 - α) / m ^ 2 := by
    rw [← e1, ← e3]; field_simp; ring
  have s3 : 1 / x₁ * (1 / x₂) * (1 / x₃) = 1 / m ^ 2 := by
    rw [← e3]; field_simp
  have hv₁ : y₁ / x₁ = l + m * (1 / x₁) := by rw [hy₁]; field_simp
  have hv₂ : y₂ / x₂ = l + m * (1 / x₂) := by rw [hy₂]; field_simp
  have hv₃ : y₃ / x₃ = l + m * (1 / x₃) := by rw [hy₃]; field_simp
  have ev1 : y₁ / x₁ + y₂ / x₂ + y₃ / x₃ = l + β / m := by
    rw [hv₁, hv₂, hv₃,
      show l + m * (1 / x₁) + (l + m * (1 / x₂)) + (l + m * (1 / x₃)) =
        3 * l + m * (1 / x₁ + 1 / x₂ + 1 / x₃) by ring, s1]
    field_simp; ring
  have ev2 : y₁ / x₁ * (y₂ / x₂) + y₁ / x₁ * (y₃ / x₃) + y₂ / x₂ * (y₃ / x₃) =
      2 * l * β / m - α := by
    rw [hv₁, hv₂, hv₃,
      show (l + m * (1 / x₁)) * (l + m * (1 / x₂)) + (l + m * (1 / x₁)) * (l + m * (1 / x₃)) +
          (l + m * (1 / x₂)) * (l + m * (1 / x₃)) =
        3 * l ^ 2 + 2 * l * m * (1 / x₁ + 1 / x₂ + 1 / x₃) +
          m ^ 2 * (1 / x₁ * (1 / x₂) + 1 / x₁ * (1 / x₃) + 1 / x₂ * (1 / x₃)) by ring, s1, s2]
    field_simp; ring
  have ev3 : y₁ / x₁ * (y₂ / x₂) * (y₃ / x₃) = -(l * α - m - l ^ 2 * β / m) := by
    rw [hv₁, hv₂, hv₃,
      show (l + m * (1 / x₁)) * (l + m * (1 / x₂)) * (l + m * (1 / x₃)) =
        l ^ 3 + l ^ 2 * m * (1 / x₁ + 1 / x₂ + 1 / x₃) +
          l * m ^ 2 * (1 / x₁ * (1 / x₂) + 1 / x₁ * (1 / x₃) + 1 / x₂ * (1 / x₃)) +
          m ^ 3 * (1 / x₁ * (1 / x₂) * (1 / x₃)) by ring, s1, s2, s3]
    field_simp; ring
  obtain ⟨f1, f2, f3⟩ := vieta_sq ev1 ev2 ev3
  simp only [div_pow] at f1 f2 f3
  rw [phiFun_some h _ hx₁, phiFun_some h _ hx₂, phiFun_some h _ hx₃]
  refine iso_sum_eq_zero_of_line (A := -2 * α) (B := α ^ 2 - 4 * β)
    (l := (β - l * m) / m) (m := l * α - m - l ^ 2 * β / m) _ _ _
    (phi_line hm hx₁ he₁ hy₁) (phi_line hm hx₂ he₂ hy₂) (phi_line hm hx₃ he₃ hy₃) ?_ ?_ ?_
  · rw [f1]; field_simp; ring
  · rw [f2]; field_simp; ring
  · rw [f3]; ring

variable [(isoCurve α β).IsElliptic]

theorem phiFun_isoT : phiFun α β h (isoT α β) = 0 := phiFun_some_zero h _

theorem phiFun_add_isoT (P : (isoCurve α β).toAffine.Point) :
    phiFun α β h (P + isoT α β) = phiFun α β h P := by
  rcases P with _ | ⟨x, y, hxy⟩
  · change phiFun α β h (0 + isoT α β) = phiFun α β h 0
    rw [zero_add, phiFun_isoT, phiFun_zero]
  by_cases hx : x = 0
  · subst hx
    rw [some_eq_isoT hxy, isoT_add_isoT, phiFun_zero, phiFun_isoT]
  · have hne : ¬(x = 0 ∧ y = (isoCurve α β).toAffine.negY 0 0) := fun h' => hx h'.1
    have he := iso_equation_iff.mp hxy.1
    have hB : β ≠ 0 := left_ne_zero_of_mul h
    unfold isoT
    rw [Point.add_some hne]
    have hsl : (isoCurve α β).toAffine.slope x 0 y 0 = y / x := by
      rw [slope_of_X_ne hx]; simp
    have hX : (isoCurve α β).toAffine.addX x 0 ((isoCurve α β).toAffine.slope x 0 y 0) = β / x := by
      rw [hsl]
      simp only [addX, isoCurve]
      rw [div_pow, he]
      field_simp
      ring
    have hY : (isoCurve α β).toAffine.addY x 0 y ((isoCurve α β).toAffine.slope x 0 y 0) =
        -(β * y / x ^ 2) := by
      rw [addY, iso_negY, negAddY, hX, hsl]
      field_simp
      ring
    have hX0 : (isoCurve α β).toAffine.addX x 0 ((isoCurve α β).toAffine.slope x 0 y 0) ≠ 0 := by
      rw [hX]; exact div_ne_zero hB hx
    rw [phiFun_some h _ hX0, phiFun_some h _ hx]
    refine Point.some_eq_some _ ?_ ?_
    · rw [hX, hY]; field_simp
    · rw [hX, hY]; field_simp; ring

theorem phiFun_add (P Q : (isoCurve α β).toAffine.Point) :
    phiFun α β h (P + Q) = phiFun α β h P + phiFun α β h Q := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · change phiFun α β h (0 + Q) = phiFun α β h 0 + phiFun α β h Q
    rw [zero_add, phiFun_zero, zero_add]
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · change phiFun α β h (_ + 0) = _ + phiFun α β h 0
    rw [add_zero, phiFun_zero, add_zero]
  by_cases hx₁ : x₁ = 0
  · subst hx₁
    rw [some_eq_isoT h₁, add_comm, phiFun_add_isoT, phiFun_isoT, zero_add]
  by_cases hx₂ : x₂ = 0
  · subst hx₂
    rw [some_eq_isoT h₂, phiFun_add_isoT, phiFun_isoT, add_zero]
  set P := Point.some x₁ y₁ h₁ with hP
  set Q := Point.some x₂ y₂ h₂ with hQ
  rcases hR : -(P + Q) with _ | ⟨x₃, y₃, h₃⟩
  · have hPQ : P + Q = 0 := neg_eq_zero.mp hR
    have hQ' : Q = -P := eq_neg_of_add_eq_zero_right hPQ
    rw [hPQ, phiFun_zero, hQ', phiFun_neg, add_neg_cancel]
  · have hPQ : P + Q = -Point.some x₃ y₃ h₃ := by rw [← hR, neg_neg]
    by_cases hx₃ : x₃ = 0
    · subst hx₃
      rw [some_eq_isoT h₃] at hPQ
      have hTT : -isoT α β = isoT α β := neg_eq_of_add_eq_zero_right isoT_add_isoT
      rw [hTT] at hPQ
      have hQ' : Q = -P + isoT α β := by rw [← hPQ]; abel
      rw [hPQ, phiFun_isoT, hQ', phiFun_add_isoT, phiFun_neg, add_neg_cancel]
    · have hs : P + Q + Point.some x₃ y₃ h₃ = 0 := by rw [hPQ, neg_add_cancel]
      have := phiFun_sum_eq_zero h h₁ h₂ h₃ hx₁ hx₂ hx₃ hs
      rw [hPQ, phiFun_neg]
      exact (eq_neg_of_add_eq_zero_left this).symm

end Phi

/-- **The `2`-isogeny** `φ : E → E'`, `(x, y) ↦ (y²/x², y(β − x²)/x²)`, kernel `{0, (0,0)}`. -/
noncomputable def phi {K : Type*} [Field K] [CharZero K] [DecidableEq K] (α β : K)
    (h : β * (α ^ 2 - 4 * β) ≠ 0) :
    (isoCurve α β).toAffine.Point →+ (isoCurve' α β).toAffine.Point :=
  haveI := isoCurve_isElliptic h
  { toFun := phiFun α β h
    map_zero' := rfl
    map_add' := phiFun_add h }

theorem phi_apply {K : Type*} [Field K] [CharZero K] [DecidableEq K] (α β : K)
    (h : β * (α ^ 2 - 4 * β) ≠ 0) (P : (isoCurve α β).toAffine.Point) :
    phi α β h P = phiFun α β h P := rfl


section Kernel

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] {α β : K}
  (h : β * (α ^ 2 - 4 * β) ≠ 0)

theorem phiFun_eq_zero_of_x {x y : K} (hxy : (isoCurve α β).toAffine.Nonsingular x y) (hx : x = 0) :
    phiFun α β h (.some x y hxy) = 0 := by
  subst hx; exact phiFun_some_zero h hxy

theorem phi_eq_zero_iff (P : (isoCurve α β).toAffine.Point) :
    haveI := isoCurve_isElliptic h
    phi α β h P = 0 ↔ P = 0 ∨ P = isoT α β := by
  haveI := isoCurve_isElliptic h
  rcases P with _ | ⟨x, y, hxy⟩
  · exact ⟨fun _ => Or.inl rfl, fun _ => rfl⟩
  · by_cases hx : x = 0
    · subst hx
      rw [phi_apply, phiFun_some_zero, some_eq_isoT hxy]
      exact ⟨fun _ => Or.inr rfl, fun _ => rfl⟩
    · rw [phi_apply, phiFun_some h _ hx]
      refine ⟨fun h0 => absurd h0 (Point.some_ne_zero _), fun h0 => ?_⟩
      rcases h0 with h0 | h0
      · exact absurd h0 (Point.some_ne_zero _)
      · unfold isoT at h0
        rw [Point.some.injEq] at h0
        exact absurd h0.1 hx

/-- If `(0, Y)` is in the image of `φ` then `x² + αx + β` has a root in `K`. -/
theorem exists_root_of_phi_eq {Y : K} (hQ : (isoCurve' α β).toAffine.Nonsingular 0 Y)
    {P : (isoCurve α β).toAffine.Point} (hP : phi α β h P = .some 0 Y hQ) :
    ∃ x : K, x ≠ 0 ∧ x ^ 2 + α * x + β = 0 := by
  rcases P with _ | ⟨x, y, hxy⟩
  · exact absurd hP.symm (Point.some_ne_zero _)
  · by_cases hx : x = 0
    · rw [phi_apply, phiFun_eq_zero_of_x h hxy hx] at hP
      exact absurd hP.symm (Point.some_ne_zero _)
    · rw [phi_apply, phiFun_some h _ hx, Point.some.injEq] at hP
      have hy : y = 0 := by
        have := hP.1
        rw [div_eq_zero_iff] at this
        rcases this with h1 | h1
        · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1
        · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1) hx
      have he := iso_equation_iff.mp hxy.1
      rw [hy] at he
      refine ⟨x, hx, ?_⟩
      have : x * (x ^ 2 + α * x + β) = 0 := by linear_combination -he
      exact (mul_eq_zero.mp this).resolve_left hx

end Kernel

section Hat

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/-- The scaling `(x, y) ↦ (x/4, y/8)`, as a change of variables with `u = 1/2`. -/
noncomputable def isoScale {K : Type*} [Field K] [CharZero K] : VariableChange K :=
  ⟨Units.mk0 (1 / 2 : K) (one_div_ne_zero two_ne_zero), 0, 0, 0⟩

theorem isoScale_smul (α β : K) :
    (isoScale : VariableChange K) • isoCurve α β = isoCurve' (-2 * α) (α ^ 2 - 4 * β) := by
  ext <;> simp [isoScale, isoCurve, isoCurve', variableChange_a₁, variableChange_a₂,
    variableChange_a₃, variableChange_a₄, variableChange_a₆] <;> ring

/-- **The dual isogeny** `φ̂ : E' → E`: the isogeny `φ` of `E'` followed by `(x, y) ↦ (x/4, y/8)`,
i.e. `(X, Y) ↦ (Y²/(4X²), Y(α² − 4β − X²)/(8X²))`. -/
noncomputable def phiHat (α β : K) (h : β * (α ^ 2 - 4 * β) ≠ 0) :
    (isoCurve' α β).toAffine.Point →+ (isoCurve α β).toAffine.Point :=
  haveI := isoCurve_isElliptic h
  (Point.mapVariableChange (isoCurve α β) isoScale).comp
    ((Point.equivOfEq (isoScale_smul α β).symm).toAddMonoidHom.comp
      (phi (-2 * α) (α ^ 2 - 4 * β) (iso_disc' h)))


variable {α β : K} (h : β * (α ^ 2 - 4 * β) ≠ 0)

theorem phiHat_apply (Q : (isoCurve' α β).toAffine.Point) :
    haveI := isoCurve_isElliptic h
    phiHat α β h Q = Point.mapVariableChange (isoCurve α β) isoScale
      (Point.equivOfEq (isoScale_smul α β).symm (phi (-2 * α) (α ^ 2 - 4 * β) (iso_disc' h) Q)) :=
  rfl

theorem phiHat_some {X Y x' y' : K} (hQ : (isoCurve' α β).toAffine.Nonsingular X Y) (hX : X ≠ 0)
    (hns : (isoCurve α β).toAffine.Nonsingular x' y')
    (hx' : x' = Y ^ 2 / (4 * X ^ 2)) (hy' : y' = Y * (α ^ 2 - 4 * β - X ^ 2) / (8 * X ^ 2)) :
    phiHat α β h (.some X Y hQ) = .some x' y' hns := by
  haveI := isoCurve_isElliptic h
  haveI : (isoCurve (-2 * α) (α ^ 2 - 4 * β)).IsElliptic := isoCurve_isElliptic (iso_disc' h)
  show Point.mapVariableChangeFun (isoCurve α β) isoScale (Point.equivOfEq (isoScale_smul α β).symm
    (phiFun (-2 * α) (α ^ 2 - 4 * β) (iso_disc' h)
      (Point.some X Y hQ : (isoCurve (-2 * α) (α ^ 2 - 4 * β)).toAffine.Point))) = _
  rw [phiFun_some (iso_disc' h) hQ hX, Point.equivOfEq_some, Point.mapVariableChangeFun_some]
  refine Point.some_eq_some _ ?_ ?_
  · rw [hx']; simp only [isoScale, Units.val_mk0]; field_simp; ring
  · rw [hy']; simp only [isoScale, Units.val_mk0]; field_simp; ring

theorem phiHat_eq_zero_iff (Q : (isoCurve' α β).toAffine.Point) :
    haveI : (isoCurve (-2 * α) (α ^ 2 - 4 * β)).IsElliptic := isoCurve_isElliptic (iso_disc' h)
    phiHat α β h Q = 0 ↔ Q = 0 ∨ Q = isoT (-2 * α) (α ^ 2 - 4 * β) := by
  haveI := isoCurve_isElliptic h
  haveI : (isoCurve (-2 * α) (α ^ 2 - 4 * β)).IsElliptic := isoCurve_isElliptic (iso_disc' h)
  refine Iff.trans ?_ (phi_eq_zero_iff (α := -2 * α) (β := α ^ 2 - 4 * β) (iso_disc' h) Q)
  rw [phiHat_apply]
  constructor
  · intro h0
    have h1 := Point.mapVariableChangeFun_injective (isoCurve α β) isoScale
      (h0.trans (Point.mapVariableChangeFun_zero (isoCurve α β) isoScale).symm)
    exact (Point.equivOfEq (isoScale_smul α β).symm).injective (h1.trans (map_zero _).symm)
  · intro h0
    rw [h0, map_zero, map_zero]

theorem phiHat_comp_phi : (phiHat α β h).comp (phi α β h) = 2 • AddMonoidHom.id _ := by
  haveI := isoCurve_isElliptic h
  haveI : (isoCurve (-2 * α) (α ^ 2 - 4 * β)).IsElliptic := isoCurve_isElliptic (iso_disc' h)
  have hB : β ≠ 0 := left_ne_zero_of_mul h
  refine AddMonoidHom.ext fun P => ?_
  show phiHat α β h (phi α β h P) = 2 • P
  rcases P with _ | ⟨x, y, hxy⟩
  · change phiHat α β h (phi α β h 0) = 2 • (0 : (isoCurve α β).toAffine.Point)
    simp
  by_cases hx : x = 0
  · subst hx
    rw [phi_apply, phiFun_some_zero, map_zero, some_eq_isoT hxy, two_nsmul, isoT_add_isoT]
  by_cases hy : y = 0
  · subst hy
    rw [phi_apply, phiFun_some h _ hx]
    have h0 : phiHat α β h (Point.some (0 ^ 2 / x ^ 2) (0 * (β - x ^ 2) / x ^ 2)
        (phi_nonsingular h hxy.1 hx)) = 0 := by
      rw [phiHat_eq_zero_iff]
      right
      unfold isoT
      exact Point.some_eq_some _ (by simp) (by simp)
    rw [h0, two_nsmul]
    exact (Point.add_of_Y_eq rfl (by rw [iso_negY, neg_zero])).symm
  -- generic point
  have he := iso_equation_iff.mp hxy.1
  have hX : y ^ 2 / x ^ 2 ≠ 0 := div_ne_zero (pow_ne_zero 2 hy) (pow_ne_zero 2 hx)
  have hne : y ≠ (isoCurve α β).toAffine.negY x y := by
    rw [iso_negY]; intro h'; apply hy; linear_combination h' / 2
  rw [phi_apply, phiFun_some h _ hx, two_nsmul, Point.add_some (fun h' => hne h'.2)]
  refine phiHat_some h _ hX _ ?_ ?_
  · rw [slope_of_Y_ne rfl hne]
    obtain ⟨v, rfl⟩ : ∃ v, y = v * x := ⟨y / x, by field_simp⟩
    have hv : v ≠ 0 := by rintro rfl; exact hy (zero_mul x)
    have hβ : β = v ^ 2 * x - x ^ 2 - α * x :=
      mul_left_cancel₀ hx (by linear_combination -he)
    subst hβ
    simp only [iso_negY]
    simp only [addX, isoCurve]
    field_simp
    ring
  · rw [slope_of_Y_ne rfl hne]
    obtain ⟨v, rfl⟩ : ∃ v, y = v * x := ⟨y / x, by field_simp⟩
    have hv : v ≠ 0 := by rintro rfl; exact hy (zero_mul x)
    have hβ : β = v ^ 2 * x - x ^ 2 - α * x :=
      mul_left_cancel₀ hx (by linear_combination -he)
    subst hβ
    simp only [addY, iso_negY]
    simp only [addX, negAddY, isoCurve]
    field_simp
    ring

end Hat

section Kummer

variable {K : Type*} [Field K] [DecidableEq K] {A B : K} [(isoCurve A B).IsElliptic]

/-- Evaluation at the root `0` of `x³ + Ax² + Bx`: `K[X]/(f) → K`. -/
noncomputable def evalZero (A B : K) : (isoCurve A B).toAffine.A →+* K :=
  AdjoinRoot.lift (RingHom.id K) 0 (by simp [f, isoCurve])

theorem evalZero_mk (A B : K) (p : K[X]) :
    evalZero A B (AdjoinRoot.mk (isoCurve A B).toAffine.f p) = p.eval 0 := by
  rw [evalZero, AdjoinRoot.lift_mk]; rfl

/-- The connecting map `E(K) → K^×/K^×²`, `(x, y) ↦ x`, `(0, 0) ↦ B`, `0 ↦ 1`: Stoll's descent
map `μ` followed by evaluation at the root `0`. -/
noncomputable def kummer (A B : K) [(isoCurve A B).IsElliptic] :
    (isoCurve A B).toAffine.Point →+ Additive (Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range) where
  toFun P := Additive.ofMul
    (Units.modPow.map (evalZero A B).toMonoidHom 2 (μ (W := (isoCurve A B).toAffine) (.ofAdd P)))
  map_zero' := by simp
  map_add' P Q := by simp [ofAdd_add, ofMul_mul]

theorem kummer_some {x y : K} (hxy : (isoCurve A B).toAffine.Nonsingular x y) (hx : x ≠ 0) :
    kummer A B (.some x y hxy) = Additive.ofMul (QuotientGroup.mk (Units.mk0 x hx)) := by
  simp only [kummer, AddMonoidHom.coe_mk, ZeroHom.coe_mk, μ_apply, μ₀_some]
  congr 1
  by_cases hf : (isoCurve A B).toAffine.f.eval x = 0
  · rw [μX_of_eval_f_eq_zero hf, Units.modPow.map_unit]
    congr 1
    ext
    simp only [IsUnit.unit_spec, Units.val_mk0, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
    rw [evalZero_mk]
    rw [eval_f] at hf
    simp only [isoCurve] at hf
    have hq : x ^ 2 + A * x + B = 0 := by
      have : x * (x ^ 2 + A * x + B) = 0 := by linear_combination hf
      exact (mul_eq_zero.mp this).resolve_left hx
    simp [fCofactor, isoCurve]
    linear_combination hq
  · rw [μX_of_eval_f_ne_zero hf, Units.modPow.map_unit]
    congr 1
    ext
    simp only [IsUnit.unit_spec, Units.val_mk0, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
    rw [evalZero_mk]
    simp

theorem kummer_some_zero {y : K} (hxy : (isoCurve A B).toAffine.Nonsingular 0 y) (hB : B ≠ 0) :
    kummer A B (.some 0 y hxy) = Additive.ofMul (QuotientGroup.mk (Units.mk0 B hB)) := by
  simp only [kummer, AddMonoidHom.coe_mk, ZeroHom.coe_mk, μ_apply, μ₀_some]
  congr 1
  have hf : (isoCurve A B).toAffine.f.eval 0 = 0 := by simp [f, isoCurve]
  rw [μX_of_eval_f_eq_zero hf, Units.modPow.map_unit]
  congr 1
  ext
  simp only [IsUnit.unit_spec, Units.val_mk0, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
  rw [evalZero_mk]
  simp [fCofactor, isoCurve]

theorem ofMul_mk_eq_zero_iff {u : Kˣ} :
    (Additive.ofMul (QuotientGroup.mk u : Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range) = 0) ↔
      IsSquare (u : K) := by
  rw [← ofMul_one, EmbeddingLike.apply_eq_iff_eq]
  exact Units.modPow.mk_eq_one_iff_isSquare

end Kummer


section Descent

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] {α β : K}

/-- **The connecting homomorphism** `δ : E'(K) → K^×/K^×²`, `(x, y) ↦ x`, `(0,0) ↦ α² − 4β`,
`0 ↦ 1` (Stoll's `μ` for `E'` followed by evaluation at the root `0`). -/
noncomputable def isoKummer (α β : K) (h : β * (α ^ 2 - 4 * β) ≠ 0) :
    (isoCurve' α β).toAffine.Point →+ Additive (Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range) :=
  haveI := isoCurve_isElliptic (iso_disc' h)
  kummer (-2 * α) (α ^ 2 - 4 * β)

variable (h : β * (α ^ 2 - 4 * β) ≠ 0)

/-- **2-isogeny descent** (Silverman X.4.9): `ker δ = φ(E(K))`. -/
theorem ker_isoKummer : (isoKummer α β h).ker = (phi α β h).range := by
  haveI := isoCurve_isElliptic h
  haveI : (isoCurve (-2 * α) (α ^ 2 - 4 * β)).IsElliptic := isoCurve_isElliptic (iso_disc' h)
  have hB : β ≠ 0 := left_ne_zero_of_mul h
  have hB' : α ^ 2 - 4 * β ≠ 0 := right_ne_zero_of_mul h
  ext Q
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
  rcases Q with _ | ⟨X, Y, hQ⟩
  · exact ⟨fun _ => ⟨0, map_zero _⟩, fun _ => map_zero _⟩
  have he' := iso_equation_iff.mp
    (hQ.1 : (isoCurve (-2 * α) (α ^ 2 - 4 * β)).toAffine.Equation X Y)
  by_cases hX : X = 0
  · subst hX
    have hY : Y = 0 := by
      have : Y ^ 2 = 0 := by rw [he']; ring
      exact (pow_eq_zero_iff (n := 2) (by norm_num)).mp this
    show kummer (-2 * α) (α ^ 2 - 4 * β) (Point.some 0 Y hQ) = 0 ↔ _
    erw [kummer_some_zero (A := -2 * α) (B := α ^ 2 - 4 * β) (y := Y) hQ hB']
    rw [ofMul_mk_eq_zero_iff, Units.val_mk0]
    constructor
    · rintro ⟨s, hs⟩
      have hq : ((s - α) / 2) ^ 2 + α * ((s - α) / 2) + β = 0 := by
        have e : ((s - α) / 2) ^ 2 + α * ((s - α) / 2) + β = (s * s - (α ^ 2 - 4 * β)) / 4 := by
          ring
        rw [e, ← hs, sub_self, zero_div]
      have hx0 : (s - α) / 2 ≠ 0 := by
        intro h0
        rw [h0] at hq
        apply hB
        linear_combination hq
      have hns : (isoCurve α β).toAffine.Nonsingular ((s - α) / 2) 0 :=
        equation_iff_nonsingular.mp
          (iso_equation_iff.mpr (by linear_combination (-((s - α) / 2)) * hq))
      refine ⟨Point.some _ _ hns, ?_⟩
      rw [phi_apply, phiFun_some h _ hx0]
      exact Point.some_eq_some _ (by simp) (by simp [hY])
    · rintro ⟨P, hP⟩
      obtain ⟨x, -, hq⟩ := exists_root_of_phi_eq h hQ hP
      exact ⟨2 * x + α, by linear_combination (-4) * hq⟩
  · show kummer (-2 * α) (α ^ 2 - 4 * β) (Point.some X Y hQ) = 0 ↔ _
    erw [kummer_some (A := -2 * α) (B := α ^ 2 - 4 * β) hQ hX]
    rw [ofMul_mk_eq_zero_iff, Units.val_mk0]
    constructor
    · rintro ⟨u, rfl⟩
      have hu : u ≠ 0 := by rintro rfl; exact hX (mul_zero 0)
      obtain ⟨x, rfl⟩ : ∃ x, Y = u * (u ^ 2 - α - 2 * x) :=
        ⟨(u ^ 2 - α - Y / u) / 2, by field_simp; ring⟩
      have hβ : β = x * (u ^ 2 - α - x) :=
        mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : K) ≠ 0) (pow_ne_zero 2 hu))
          (by linear_combination he')
      subst hβ
      have hx : x ≠ 0 := left_ne_zero_of_mul hB
      have hns : (isoCurve α (x * (u ^ 2 - α - x))).toAffine.Nonsingular x (u * x) :=
        equation_iff_nonsingular.mp (iso_equation_iff.mpr (by ring))
      refine ⟨Point.some _ _ hns, ?_⟩
      rw [phi_apply, phiFun_some h _ hx]
      exact Point.some_eq_some _ (by field_simp) (by field_simp; ring)
    · rintro ⟨P, hP⟩
      rcases P with _ | ⟨x, y, hxy⟩
      · exact absurd (hP.symm.trans (map_zero _)) (Point.some_ne_zero _)
      by_cases hx : x = 0
      · rw [phi_apply, phiFun_eq_zero_of_x h hxy hx] at hP
        exact absurd hP.symm (Point.some_ne_zero _)
      rw [phi_apply, phiFun_some h _ hx, Point.some.injEq] at hP
      exact ⟨y / x, by rw [← hP.1]; ring⟩

theorem card_ker_two_of_noRoot [(isoCurve α β).IsElliptic]
    (hroot : ∀ x : K, x ^ 2 + α * x + β ≠ 0) :
    Nat.card (nsmulAddMonoidHom (α := (isoCurve α β).toAffine.Point) 2).ker = 2 := by
  rw [card_ker_nsmul_two (W := (isoCurve α β).toAffine)]
  have : Nat.card {x : K // (isoCurve α β).toAffine.f.eval x = 0} = 1 := by
    rw [Nat.card_eq_one_iff_exists]
    refine ⟨⟨0, by simp [f, isoCurve]⟩, fun ⟨x, hx⟩ => Subtype.ext ?_⟩
    rw [eval_f] at hx
    simp only [isoCurve] at hx
    by_contra hx0
    exact hroot x ((mul_eq_zero.mp
      (show x * (x ^ 2 + α * x + β) = 0 by linear_combination hx)).resolve_left hx0)
  rw [this]

theorem card_ker_phiHat :
    Nat.card (phiHat α β h).ker = 2 := by
  haveI := isoCurve_isElliptic h
  haveI : (isoCurve (-2 * α) (α ^ 2 - 4 * β)).IsElliptic := isoCurve_isElliptic (iso_disc' h)
  have hT : (isoT (-2 * α) (α ^ 2 - 4 * β) : (isoCurve' α β).toAffine.Point) ∈ (phiHat α β h).ker :=
    (phiHat_eq_zero_iff h _).mpr (Or.inr rfl)
  rw [Nat.card_eq_two_iff]
  refine ⟨⟨0, zero_mem _⟩, ⟨_, hT⟩, ?_, ?_⟩
  · intro h0
    have := congrArg Subtype.val h0
    unfold isoT at this
    exact Point.some_ne_zero _ this.symm
  · ext ⟨q, hq⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true, Subtype.ext_iff]
    exact (phiHat_eq_zero_iff h q).mp hq

theorem isoT'_not_mem_range (hroot : ∀ x : K, x ^ 2 + α * x + β ≠ 0) :
    haveI : (isoCurve (-2 * α) (α ^ 2 - 4 * β)).IsElliptic := isoCurve_isElliptic (iso_disc' h)
    (isoT (-2 * α) (α ^ 2 - 4 * β) : (isoCurve' α β).toAffine.Point) ∉ (phi α β h).range := by
  haveI : (isoCurve (-2 * α) (α ^ 2 - 4 * β)).IsElliptic := isoCurve_isElliptic (iso_disc' h)
  rintro ⟨P, hP⟩
  unfold isoT at hP
  obtain ⟨x, -, hq⟩ := exists_root_of_phi_eq h _ hP
  exact hroot x hq

end Descent

/-- **Rank count** (Zywina (2.2), Silverman X.6.2): if `x² + αx + β` has no root in `K`
(so `E(K)[2] = {0, (0,0)}`), then `rk E(K) + 2 = log₂ #E'(K)/φE(K) + log₂ #E(K)/φ̂E'(K)`. -/
theorem rank_add_two_eq {K : Type*} [Field K] [NumberField K] [DecidableEq K] {α β : K}
    (h : β * (α ^ 2 - 4 * β) ≠ 0) (hroot : ∀ x : K, x ^ 2 + α * x + β ≠ 0) :
    Module.finrank ℤ (isoCurve α β).toAffine.Point + 2 =
      Nat.log 2 (Nat.card ((isoCurve' α β).toAffine.Point ⧸ (phi α β h).range)) +
      Nat.log 2 (Nat.card ((isoCurve α β).toAffine.Point ⧸ (phiHat α β h).range)) := by
  haveI := isoCurve_isElliptic h
  haveI : (isoCurve (-2 * α) (α ^ 2 - 4 * β)).IsElliptic := isoCurve_isElliptic (iso_disc' h)
  haveI : AddGroup.FG (isoCurve α β).toAffine.Point :=
    fg_point_of_numberField (W := (isoCurve α β).toAffine)
  set r := Module.finrank ℤ (isoCurve α β).toAffine.Point
  set H := (phi α β h).range
  set Kψ := (phiHat α β h).ker
  have h2 : (nsmulAddMonoidHom (α := (isoCurve α β).toAffine.Point) 2).range.index = 2 ^ (r + 1) := by
    rw [AddSubgroup.index_range_nsmul_of_fg_stoll _ two_ne_zero, card_ker_two_of_noRoot hroot, pow_succ]
  have hmap : (nsmulAddMonoidHom (α := (isoCurve α β).toAffine.Point) 2).range =
      H.map (phiHat α β h) := by
    rw [AddMonoidHom.map_range, phiHat_comp_phi]
    congr 1
  have hidx : (H.map (phiHat α β h)).index = (H ⊔ Kψ).index * (phiHat α β h).range.index :=
    AddSubgroup.index_map _ _
  have hinf : H.addSubgroupOf Kψ = ⊥ := by
    rw [eq_bot_iff]
    rintro ⟨q, hq⟩ hqH
    rw [AddSubgroup.mem_addSubgroupOf] at hqH
    rw [AddSubgroup.mem_bot]
    rcases (phiHat_eq_zero_iff h q).mp hq with h0 | h0
    · exact Subtype.ext h0
    · exact absurd (h0 ▸ hqH) (isoT'_not_mem_range h hroot)
  have hrel : H.relIndex (Kψ ⊔ H) = 2 := by
    have e1 : Nat.card (Kψ ⧸ H.addSubgroupOf Kψ) = H.relIndex (Kψ ⊔ H) :=
      Nat.card_congr (QuotientAddGroup.quotientInfEquivSumNormalQuotient Kψ H).toEquiv
    rw [← e1, hinf, Nat.card_congr (QuotientAddGroup.quotientBot).toEquiv]
    exact card_ker_phiHat h
  have hH : H.index = 2 * (H ⊔ Kψ).index := by
    rw [← AddSubgroup.relIndex_mul_index (le_sup_right : H ≤ Kψ ⊔ H), hrel, sup_comm]
  have hprod : H.index * (phiHat α β h).range.index = 2 ^ (r + 2) := by
    rw [hH, mul_assoc, ← hidx, ← hmap, h2]
    ring
  change r + 2 = Nat.log 2 H.index + Nat.log 2 (phiHat α β h).range.index
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro _ hprod)
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro_left _ hprod)
  have hij : i + j = r + 2 :=
    Nat.pow_right_injective le_rfl (show 2 ^ (i + j) = 2 ^ (r + 2) by rw [pow_add, ← hi, ← hj, hprod])
  rw [hi, hj, Nat.log_pow one_lt_two, Nat.log_pow one_lt_two]
  omega


end ManinKP
