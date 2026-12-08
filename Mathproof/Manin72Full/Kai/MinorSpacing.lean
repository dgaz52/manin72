module

public import Mathproof.Manin72Full.Kai.MinorDual
public import Mathproof.Manin72Full.Kai.MinorUnits

@[expose] public section

/-! # K3: spacing of dual-lattice points (the arithmetic input of Mitsui's count)

Unconditional. `FI = FractionalIdeal (𝓞 K)⁰ K`, `𝔇 = differentIdeal ℤ (𝓞 K)`.

* `absNorm_le_abs_norm_of_mem`: `x ∈ J`, `x ≠ 0` ⇒ `N(J) ≤ |N_{K/ℚ}(x)|` (fractional `J`).
* `absNorm_dual_coeIdeal`: `N(dual I) = (N𝔇 · N I)⁻¹` for an integral ideal `I ≠ 0`.
* `abs_norm_le_canNorm_pow`: `|N_{K/ℚ}(x)| ≤ ‖x‖_can^n`.
* `dual_spacing`: if `ξ₁ ∈ dual(𝔡₁a)`, `ξ₂ ∈ dual(𝔡₂a)`, `ξ₁ ≠ ξ₂`, then
  `(N𝔇 · N𝔡₁ · N𝔡₂ · Na)⁻¹ ≤ ‖ξ₁ − ξ₂‖_can^n`.
  So two distinct approximants of `θ` from the duals of `𝔡₁a`, `𝔡₂a` cannot both be close to `θ`.
-/

namespace ManinKP.Kai

open NumberField Module ManinKP.PrimeAP3
open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

local notation "FI" => FractionalIdeal (𝓞 K)⁰ K

theorem one_le_absNorm_of_le_one {I : FI} (hI : I ≤ 1) (h0 : I ≠ 0) :
    1 ≤ FractionalIdeal.absNorm I := by
  obtain ⟨I₀, rfl⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hI
  rw [FractionalIdeal.coeIdeal_absNorm]
  have hI₀ : I₀ ≠ ⊥ := by
    rintro rfl; exact h0 (by simp)
  have : Ideal.absNorm I₀ ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr this

/-- `N(J) ≤ |N(x)|` for a nonzero element `x` of a fractional ideal `J`. -/
theorem absNorm_le_abs_norm_of_mem {J : FI} {x : K} (hx : x ∈ J) (hx0 : x ≠ 0) :
    FractionalIdeal.absNorm J ≤ |Algebra.norm ℚ x| := by
  have hJ : J ≠ 0 := by
    rintro rfl; exact hx0 ((FractionalIdeal.mem_zero_iff _).mp hx)
  have hs0 : FractionalIdeal.spanSingleton (𝓞 K)⁰ x ≠ 0 :=
    (FractionalIdeal.spanSingleton_ne_zero_iff).mpr hx0
  set I : FI := J⁻¹ * FractionalIdeal.spanSingleton (𝓞 K)⁰ x with hIdef
  have hsJ : FractionalIdeal.spanSingleton (𝓞 K)⁰ x ≤ J :=
    (FractionalIdeal.spanSingleton_le_iff_mem).mpr hx
  have hI1 : I ≤ 1 := by
    calc I ≤ J⁻¹ * J := by rw [hIdef]; gcongr
      _ = 1 := inv_mul_cancel₀ hJ
  have hI0 : I ≠ 0 := mul_ne_zero (inv_ne_zero hJ) hs0
  have hJI : J * I = FractionalIdeal.spanSingleton (𝓞 K)⁰ x := by
    rw [hIdef, mul_inv_cancel_left₀ hJ]
  have h := congrArg FractionalIdeal.absNorm hJI
  rw [map_mul, FractionalIdeal.absNorm_span_singleton] at h
  rw [← h]
  exact le_mul_of_one_le_right (FractionalIdeal.absNorm_nonneg _)
    (one_le_absNorm_of_le_one hI1 hI0)

/-- `N(dual I) = (N𝔇 · N I)⁻¹`. -/
theorem absNorm_dual_coeIdeal (I : Ideal (𝓞 K)) :
    FractionalIdeal.absNorm (FractionalIdeal.dual ℤ ℚ (I : FI)) =
      ((Ideal.absNorm (differentIdeal ℤ (𝓞 K)) * Ideal.absNorm I : ℕ) : ℚ)⁻¹ := by
  rw [dual_eq_different_inv_mul_inv, map_mul, map_inv₀, map_inv₀,
    FractionalIdeal.coeIdeal_absNorm, FractionalIdeal.coeIdeal_absNorm, Nat.cast_mul, mul_inv]

/-- `|N(x)| ≤ ‖x‖_can^n`. -/
theorem abs_norm_le_canNorm_pow (x : K) :
    |((Algebra.norm ℚ x : ℚ) : ℝ)| ≤ canNorm x ^ finrank ℚ K := by
  rw [← Rat.cast_abs, ← InfinitePlace.prod_eq_abs_norm, ← InfinitePlace.sum_mult_eq,
    ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun w _ => by positivity) fun w _ =>
    pow_le_pow_left₀ (apply_nonneg _ _) (place_le_canNorm w x) _

/-- **Spacing of dual points.** Distinct points of `dual(𝔡₁a)` and `dual(𝔡₂a)` are at canonical
distance at least `(N𝔇 · N𝔡₁ · N𝔡₂ · Na)^{-1/n}`. -/
theorem dual_spacing {d₁ d₂ a : Ideal (𝓞 K)} (hd₁ : d₁ ≠ ⊥) (hd₂ : d₂ ≠ ⊥) (ha : a ≠ ⊥)
    {ξ₁ ξ₂ : K} (h₁ : ξ₁ ∈ FractionalIdeal.dual ℤ ℚ ((d₁ * a : Ideal (𝓞 K)) : FI))
    (h₂ : ξ₂ ∈ FractionalIdeal.dual ℤ ℚ ((d₂ * a : Ideal (𝓞 K)) : FI)) (hne : ξ₁ ≠ ξ₂) :
    (((Ideal.absNorm (differentIdeal ℤ (𝓞 K)) * (Ideal.absNorm d₁ * Ideal.absNorm d₂ *
        Ideal.absNorm a) : ℕ) : ℝ))⁻¹ ≤ canNorm (ξ₁ - ξ₂) ^ finrank ℚ K := by
  set J : Ideal (𝓞 K) := d₂ * (d₁ * a)
  have hJ' : J = d₁ * (d₂ * a) := mul_left_comm _ _ _
  have m₁ : ξ₁ ∈ FractionalIdeal.dual ℤ ℚ (J : FI) :=
    dual_le_dual_mul d₂ (d₁ * a) hd₂ (mul_ne_zero hd₁ ha) h₁
  have m₂ : ξ₂ ∈ FractionalIdeal.dual ℤ ℚ (J : FI) := by
    rw [hJ']; exact dual_le_dual_mul d₁ (d₂ * a) hd₁ (mul_ne_zero hd₂ ha) h₂
  have hsub : ξ₁ - ξ₂ ∈ FractionalIdeal.dual ℤ ℚ (J : FI) :=
    (FractionalIdeal.dual ℤ ℚ (J : FI) : Submodule (𝓞 K) K).sub_mem m₁ m₂
  have hle := absNorm_le_abs_norm_of_mem hsub (sub_ne_zero.mpr hne)
  rw [absNorm_dual_coeIdeal] at hle
  have hNJ : Ideal.absNorm J = Ideal.absNorm d₁ * Ideal.absNorm d₂ * Ideal.absNorm a := by
    simp only [J, map_mul]; ring
  rw [hNJ] at hle
  have hle' : ((((Ideal.absNorm (differentIdeal ℤ (𝓞 K)) * (Ideal.absNorm d₁ *
      Ideal.absNorm d₂ * Ideal.absNorm a) : ℕ) : ℚ)⁻¹ : ℚ) : ℝ) ≤
      ((|Algebra.norm ℚ (ξ₁ - ξ₂)| : ℚ) : ℝ) := by exact_mod_cast hle
  push_cast at hle'
  refine le_trans ?_ (abs_norm_le_canNorm_pow (ξ₁ - ξ₂))
  push_cast
  exact hle'

end ManinKP.Kai
