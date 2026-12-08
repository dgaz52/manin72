module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

@[expose] public section

/-!
# Lane 3, part 1: the formal parameter `t = x / y` on a short Weierstrass curve

Pure field algebra.  For two affine points whose sum is affine, the
parameter of the sum is the sum of the parameters plus an explicit
correction term built from the slope `ℓ` and the intercept `μ` of the
chord (or tangent) line `y = ℓ x + μ`.
-/

namespace ManinKP.Approx

open WeierstrassCurve WeierstrassCurve.Affine Polynomial

variable {F : Type*} [Field F]

/-- A Weierstrass curve in short form `y² = x³ + a₄ x + a₆`. -/
def IsShort (W : WeierstrassCurve.Affine F) : Prop :=
  W.a₁ = 0 ∧ W.a₂ = 0 ∧ W.a₃ = 0

/-- The formal parameter `t = x / y` of a point, with `t(0) = 0`. -/
def tCoord {W : WeierstrassCurve.Affine F} : W.Point → F
  | .zero => 0
  | .some x y _ => x / y

@[simp] theorem tCoord_zero {W : WeierstrassCurve.Affine F} :
    tCoord (0 : W.Point) = 0 := rfl

@[simp] theorem tCoord_some {W : WeierstrassCurve.Affine F} {x y : F}
    (h : W.Nonsingular x y) : tCoord (Point.some x y h) = x / y := rfl

variable {W : WeierstrassCurve.Affine F}

theorem equation_short (hW : IsShort W) {x y : F} (h : W.Equation x y) :
    y ^ 2 = x ^ 3 + W.a₄ * x + W.a₆ := by
  obtain ⟨h1, h2, h3⟩ := hW
  rw [equation_iff, h1, h2, h3] at h
  linear_combination h

theorem negY_short (hW : IsShort W) (x y : F) : W.negY x y = -y := by
  obtain ⟨h1, -, h3⟩ := hW
  simp [negY, h1, h3]

theorem tCoord_neg (hW : IsShort W) (P : W.Point) : tCoord (-P) = -tCoord P := by
  cases P with
  | zero => show tCoord (0 : W.Point) = -tCoord (0 : W.Point); simp
  | some x y h =>
    rw [Point.neg_some]
    show x / W.negY x y = -(x / y)
    rw [negY_short hW]
    ring

/-- The chord/tangent line facts behind the addition law, for short curves. -/
theorem add_line_facts [DecidableEq F] (hW : IsShort W) {x₁ y₁ x₂ y₂ : F}
    (h₁ : W.Equation x₁ y₁) (h₂ : W.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = W.negY x₂ y₂)) :
    y₂ = W.slope x₁ x₂ y₁ y₂ * x₂ + (y₁ - W.slope x₁ x₂ y₁ y₂ * x₁) ∧
    W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂) = W.slope x₁ x₂ y₁ y₂ ^ 2 - x₁ - x₂ ∧
    x₁ * x₂ + x₁ * W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂) +
        x₂ * W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂) =
      W.a₄ - 2 * W.slope x₁ x₂ y₁ y₂ * (y₁ - W.slope x₁ x₂ y₁ y₂ * x₁) ∧
    x₁ * x₂ * W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂) =
      (y₁ - W.slope x₁ x₂ y₁ y₂ * x₁) ^ 2 - W.a₆ ∧
    W.addY x₁ x₂ y₁ (W.slope x₁ x₂ y₁ y₂) =
      -(W.slope x₁ x₂ y₁ y₂ * W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂) +
        (y₁ - W.slope x₁ x₂ y₁ y₂ * x₁)) := by
  have hp := W.addPolynomial_slope h₁ h₂ hxy
  rw [addPolynomial_eq, neg_inj, Cubic.prod_X_sub_C_eq, Cubic.toPoly_injective] at hp
  simp only [Cubic.mk.injEq] at hp
  obtain ⟨-, -, hc, hd⟩ := hp
  obtain ⟨ha1, ha2, ha3⟩ := hW
  set ℓ := W.slope x₁ x₂ y₁ y₂ with hℓ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · by_cases hx : x₁ = x₂
    · have hy : y₁ ≠ W.negY x₂ y₂ := fun h => hxy ⟨hx, h⟩
      have := Y_eq_of_Y_ne h₁ h₂ hx hy
      rw [← hx, ← this]
      ring
    · have hsl : ℓ = (y₁ - y₂) / (x₁ - x₂) := slope_of_X_ne hx
      have hne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
      have : ℓ * (x₁ - x₂) = y₁ - y₂ := by rw [hsl]; field_simp
      linear_combination this
  · simp [addX, ha1, ha2]
  · rw [ha1, ha3] at hc
    linear_combination -hc
  · rw [ha3] at hd
    linear_combination hd
  · simp only [addY, negAddY, negY, ha1, ha3]
    ring

/-- The symmetric-function identity for the three intersection points of a
line `y = ℓ x + μ` with `y² = x³ + a x + b`. -/
theorem tsum_identity (a b ℓ μ x₁ x₂ x₃ : F) (he1 : x₃ = ℓ ^ 2 - x₁ - x₂)
    (he2 : x₁ * x₂ + x₁ * x₃ + x₂ * x₃ = a - 2 * ℓ * μ) (he3 : x₁ * x₂ * x₃ = μ ^ 2 - b)
    (h1 : ℓ * x₁ + μ ≠ 0) (h2 : ℓ * x₂ + μ ≠ 0) (h3 : ℓ * x₃ + μ ≠ 0) :
    (ℓ * x₁ + μ) * (ℓ * x₂ + μ) * (ℓ * x₃ + μ) = μ ^ 3 + a * ℓ ^ 2 * μ - b * ℓ ^ 3 ∧
    x₁ / (ℓ * x₁ + μ) + x₂ / (ℓ * x₂ + μ) + x₃ / (ℓ * x₃ + μ) =
      (2 * a * ℓ * μ - 3 * b * ℓ ^ 2) / (μ ^ 3 + a * ℓ ^ 2 * μ - b * ℓ ^ 3) := by
  have hP : (ℓ * x₁ + μ) * (ℓ * x₂ + μ) * (ℓ * x₃ + μ) = μ ^ 3 + a * ℓ ^ 2 * μ - b * ℓ ^ 3 := by
    linear_combination ℓ ^ 3 * he3 + ℓ ^ 2 * μ * he2 + ℓ * μ ^ 2 * he1
  refine ⟨hP, ?_⟩
  have hnum : x₁ * ((ℓ * x₂ + μ) * (ℓ * x₃ + μ)) + x₂ * ((ℓ * x₁ + μ) * (ℓ * x₃ + μ)) +
      x₃ * ((ℓ * x₁ + μ) * (ℓ * x₂ + μ)) = 2 * a * ℓ * μ - 3 * b * ℓ ^ 2 := by
    linear_combination 3 * ℓ ^ 2 * he3 + 2 * ℓ * μ * he2 + μ ^ 2 * he1
  rw [← hP, ← hnum]
  rw [div_add_div _ _ h1 h2, div_add_div _ _ (mul_ne_zero h1 h2) h3]
  congr 1
  ring

end ManinKP.Approx
