module

public import Mathlib

@[expose] public section

/-! # K3: the dual lattice of `𝔡a` is `(𝔡a)⁻¹𝔇⁻¹`

Unconditional. With Mathlib's trace dual `FractionalIdeal.dual ℤ ℚ` (taken with respect to
`Tr_{K/ℚ}`) and the different `𝔇 = differentIdeal ℤ (𝓞 K)`:

* `mem_dual_iff`: `ξ ∈ dual(I) ↔ ∀ x ∈ I, Tr(ξ x) ∈ ℤ`.
* `dual_coeIdeal_mul`: `dual(𝔡a) = 𝔇⁻¹ · 𝔡⁻¹ · a⁻¹`.

These give the precise meaning of "ξ near the dual lattice of `𝔡a`" in the Type I count.
-/

namespace ManinKP.Kai

open NumberField
open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

local notation "FI" => FractionalIdeal (𝓞 K)⁰ K

/-- Membership in the trace dual. -/
theorem mem_dual_iff {I : FI} (hI : I ≠ 0) (ξ : K) :
    ξ ∈ FractionalIdeal.dual ℤ ℚ I ↔
      ∀ x ∈ I, Algebra.trace ℚ K (ξ * x) ∈ (algebraMap ℤ ℚ).range := by
  rw [FractionalIdeal.mem_dual hI]
  rfl

/-- The trace dual of a fractional ideal is `𝔇⁻¹ I⁻¹`. -/
theorem dual_eq_different_inv_mul_inv (I : FI) :
    FractionalIdeal.dual ℤ ℚ I =
      ((differentIdeal ℤ (𝓞 K) : Ideal (𝓞 K)) : FI)⁻¹ * I⁻¹ := by
  rw [FractionalIdeal.dual_eq_mul_inv, coeIdeal_differentIdeal ℤ ℚ, inv_inv]

/-- **Dual lattice of `𝔡a`.** `dual(𝔡a) = 𝔇⁻¹ 𝔡⁻¹ a⁻¹`. -/
theorem dual_coeIdeal_mul (d a : Ideal (𝓞 K)) :
    FractionalIdeal.dual ℤ ℚ ((d * a : Ideal (𝓞 K)) : FI) =
      ((differentIdeal ℤ (𝓞 K) : Ideal (𝓞 K)) : FI)⁻¹ * (d : FI)⁻¹ * (a : FI)⁻¹ := by
  rw [dual_eq_different_inv_mul_inv, FractionalIdeal.coeIdeal_mul, mul_inv, mul_assoc]

/-- The dual of `𝔡a` contains the dual of `a` (larger lattice, smaller dual). -/
theorem dual_le_dual_mul (d a : Ideal (𝓞 K)) (hd : d ≠ ⊥) (ha : a ≠ ⊥) :
    FractionalIdeal.dual ℤ ℚ (a : FI) ≤
      FractionalIdeal.dual ℤ ℚ ((d * a : Ideal (𝓞 K)) : FI) := by
  have ha' : (a : FI) ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr ha
  have hda : ((d * a : Ideal (𝓞 K)) : FI) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr (mul_ne_zero hd ha)
  rw [FractionalIdeal.dual_le_dual ℤ ℚ ha' hda]
  rw [FractionalIdeal.coeIdeal_le_coeIdeal]
  exact Ideal.mul_le_right (I := d) (J := a)

end ManinKP.Kai
