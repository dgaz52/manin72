module

public import Mathproof.Manin72Full.DischargeKummerLocal

@[expose] public section

/-! # Lane P3c: orthogonality of the 2-isogeny Kummer images, over every field with `2 ≠ 0`

For `E : y² = x³ + αx² + βx`, `E' : Y² = X³ − 2αX² + (α² − 4β)X`, affine points `(x, y) ∈ E(F)`,
`(X, Y) ∈ E'(F)` with `x, X ≠ 0`, the Hilbert symbol `(x, X)` is trivial (Cassels 1965 (7.17) in
the local case). Elementary proof, found by computing a function `h` on `E'` over `L = F(√x)`
with `div h = (T') − (O) + (R) − (R + T')`, where `φ̂(R) = (x, y)` and `σR = R + T'`, so that
`h · h^σ = X`: with `t = √x`, `R = (r, 2rt)`, `r = α + 2x + 2yt/x`,
`h = (Y − 2tX) / (X − α − 2x + 2yt/x)`. Clearing denominators gives the polynomial identity

  `x (Y² − 4xX²) = X (x (X − α − 2x)² − 4y²)`                        (`key_identity`)

and hence, when `D := x (X − α − 2x)² − 4y² ≠ 0`, `X = u² − x w²` with
`u = (x A Y + 4xXy)/D`, `w = (2yY + 2xXA)/D`, `A = X − α − 2x`; when `D = 0`, `x = (Y/2X)²`.

Consequence: `KummerOrthogonalFinite` is PROVED, and Cassels' Selmer ratio needs only
`KummerSizeFinite` beyond QR, MF and the dyadic norm index.
-/

namespace ManinKP.DischargeCassels

open IsDedekindDomain NumberField ManinKP.ZywinaPhiHat ManinKP.ZywinaSelmer

section Orth

variable {F : Type*} [Field F]

theorem key_identity {α β x y X Y : F} (hxy : y ^ 2 = x ^ 3 + α * x ^ 2 + β * x)
    (hXY : Y ^ 2 = X ^ 3 + (-2 * α) * X ^ 2 + (α ^ 2 - 4 * β) * X) :
    x * (Y ^ 2 - 4 * x * X ^ 2) = X * (x * (X - α - 2 * x) ^ 2 - 4 * y ^ 2) := by
  linear_combination x * hXY + 4 * X * hxy

/-- `X = (U/D)² − x (W/D)²` from `U² − x W² = X D²`. -/
theorem norm_witness {x X D U W : F} (hD : D ≠ 0) (h : U ^ 2 - x * W ^ 2 = X * D ^ 2) :
    HilbertSolvable F x X := by
  refine ⟨W / D, 1, U / D, Or.inr (Or.inl one_ne_zero), ?_⟩
  have hD2 : D ^ 2 ≠ 0 := pow_ne_zero 2 hD
  have : (U / D) ^ 2 - x * (W / D) ^ 2 = X := by
    rw [div_pow, div_pow, ← mul_div_assoc, div_sub_div_same, div_eq_iff hD2]
    exact h
  linear_combination (-1 : F) * this

/-- **Orthogonality of the Kummer images on affine points, over any field with `2 ≠ 0`.** -/
theorem kummerPointOrthogonal_of_two_ne_zero (h2 : (2 : F) ≠ 0) : KummerPointOrthogonal F := by
  intro α β _ x y X Y hx hX hxy hXY
  have key := key_identity hxy hXY
  by_cases hD : x * (X - α - 2 * x) ^ 2 - 4 * y ^ 2 = 0
  · -- `x = (Y / 2X)²` is a square
    have hY : Y ^ 2 = 4 * x * X ^ 2 := by
      rw [hD, mul_zero] at key
      have := (mul_eq_zero.1 key).resolve_left hx
      linear_combination this
    have h2X : 2 * X ≠ 0 := mul_ne_zero h2 hX
    refine ⟨1, 0, Y / (2 * X), Or.inl one_ne_zero, ?_⟩
    rw [div_pow, eq_div_iff (pow_ne_zero 2 h2X), hY]
    ring
  · exact norm_witness (U := x * (X - α - 2 * x) * Y + 4 * x * X * y)
      (W := 2 * y * Y + 2 * x * X * (X - α - 2 * x)) hD
      (by linear_combination (x * (X - α - 2 * x) ^ 2 - 4 * y ^ 2) * key)

/-- **`KummerOrthogonalFinite` PROVED** (elementary, every finite place). -/
theorem kummerOrthogonalFinite_proved : KummerOrthogonalFinite := fun K _ _ v =>
  kummerPointOrthogonal_of_two_ne_zero (DischargeReciprocity.two_ne_zero_of_algebra (K := K))

/-- **Cassels' Selmer-ratio formula** from QR, MF, the dyadic norm index and the local size
bound `KummerSizeFinite` alone. -/
theorem casselsSelmerRatio_of_size (hQR : QuadraticReciprocityK)
    (hMF : MultiquadraticFrobenius) (hDy : DyadicQuadraticNormIndex)
    (hS : KummerSizeFinite) : CasselsSelmerRatio :=
  casselsSelmerRatio_of_local hQR hMF hDy kummerOrthogonalFinite_proved hS

end Orth

end ManinKP.DischargeCassels

