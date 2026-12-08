module

public import Mathproof.Manin72Full.Kai.GrossenLCardBridge
public import Mathproof.Manin72Full.Kai.HeckeBridgeLCond

import all PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.GrossencharacterTheta
import all PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.UnitaryHeckeWeight
@[expose] public section

/-!
# Lane F20, part 1: uniform bounds for `heckeCard` at the level of the idelic character

* `heckeHeight_le` : the infinity-type height from bounds on `heckeRawIm` and `heckeComplexFreq`;
* `heckeRawIm_sq`, `heckeComplexFreq_sq` : the parameters of `χ ^ 2`;
* `finiteConductor_sq_dvd` : `𝔣(χ²) ∣ 𝔣(χ)`;
* `unitaryHeckeWeight_eq_of_eq_normPow` : the weight of `normPow (I t)`;
* `eq_normPow_of_mul_normPow`, `mul_normPow_mul_self_eq_one` : algebra of norm twists;
* `heckeHeight_le_of_mul_self_eq_one` : a quadratic character has height `≤ [K : ℚ]`.
-/

open Complex NumberField NumberField.InfinitePlace IsDedekindDomain
  TauCeti TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter TauCeti.LFunctions
open scoped BigOperators NumberField

namespace ManinKP.Kai

noncomputable section

attribute [local instance] Classical.propDecidable

variable {K : Type*} [Field K] [NumberField K]

/-! ### Height -/

theorem abs_heckeAvgImShift_le (χ : HeckeCharacter K) {R : ℝ}
    (hR : ∀ w : InfinitePlace K, |heckeRawIm χ w| ≤ R) : |heckeAvgImShift χ| ≤ R := by
  have hn : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  rw [heckeAvgImShift_def, abs_div, abs_of_pos hn, div_le_iff₀ hn]
  calc |∑ w : InfinitePlace K, (mult w : ℝ) * heckeRawIm χ w|
      ≤ ∑ w : InfinitePlace K, |(mult w : ℝ) * heckeRawIm χ w| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ w : InfinitePlace K, (mult w : ℝ) * R := Finset.sum_le_sum fun w _ ↦ by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_left (hR w) (Nat.cast_nonneg _)
    _ = R * (Module.finrank ℚ K : ℝ) := by
        rw [← Finset.sum_mul, sum_mult_eq_finrank]; ring

theorem harmonicPlaceDeg_le (χ : HeckeCharacter K) {Kc : ℝ} (hKc : 0 ≤ Kc)
    (hK : ∀ w : {w : InfinitePlace K // w.IsComplex}, |(heckeComplexFreq χ w : ℝ)| ≤ Kc)
    (w : InfinitePlace K) :
    (harmonicPlaceDeg (heckeRealParity χ) (heckeComplexFreq χ) w : ℝ) ≤ 1 + Kc := by
  unfold harmonicPlaceDeg
  split_ifs with hw hp
  · rw [Nat.cast_one]; linarith
  · rw [Nat.cast_zero]; linarith
  · have h := hK ⟨w, InfinitePlace.not_isReal_iff_isComplex.mp hw⟩
    rw [Nat.cast_natAbs, Int.cast_abs]
    linarith

/-- **Height bound.** -/
theorem heckeHeight_le (χ : HeckeCharacter K) {R Kc : ℝ} (hKc : 0 ≤ Kc)
    (hR : ∀ w : InfinitePlace K, |heckeRawIm χ w| ≤ R)
    (hK : ∀ w : {w : InfinitePlace K // w.IsComplex}, |(heckeComplexFreq χ w : ℝ)| ≤ Kc) :
    heckeHeight χ ≤ (Module.finrank ℚ K : ℝ) * (1 + Kc + 2 * R) + R := by
  have hA := abs_heckeAvgImShift_le χ hR
  have hR0 : 0 ≤ R := (abs_nonneg _).trans hA
  have hterm : ∀ w : InfinitePlace K,
      (harmonicPlaceDeg (heckeRealParity χ) (heckeComplexFreq χ) w : ℝ) + |heckeImagExp χ w| ≤
        (mult w : ℝ) * (1 + Kc + 2 * R) := by
    intro w
    have h1 := harmonicPlaceDeg_le χ hKc hK w
    have h2 : |heckeImagExp χ w| ≤ 2 * R := by
      rw [heckeImagExp_def]
      have h3 := norm_sub_le (heckeAvgImShift χ) (heckeRawIm χ w)
      simp only [Real.norm_eq_abs] at h3
      linarith [hR w]
    have hm : (1 : ℝ) ≤ (mult w : ℝ) := by
      unfold mult
      split_ifs <;> norm_num
    nlinarith
  unfold heckeHeight
  calc (∑ w : InfinitePlace K,
          ((harmonicPlaceDeg (heckeRealParity χ) (heckeComplexFreq χ) w : ℝ) +
            |heckeImagExp χ w|)) + |heckeAvgImShift χ|
      ≤ (∑ w : InfinitePlace K, (mult w : ℝ) * (1 + Kc + 2 * R)) + R :=
        add_le_add (Finset.sum_le_sum fun w _ ↦ hterm w) hA
    _ = (Module.finrank ℚ K : ℝ) * (1 + Kc + 2 * R) + R := by
        rw [← Finset.sum_mul, sum_mult_eq_finrank]

/-! ### Squares -/

theorem heckeRawIm_mul_self (χ : HeckeCharacter K) (w : InfinitePlace K) :
    heckeRawIm (χ * χ) w = 2 * heckeRawIm χ w := by
  unfold heckeRawIm
  split_ifs with hw
  · simp [HeckeCharacter.infinityType_mul]; ring
  · simp [HeckeCharacter.infinityType_mul]; ring

theorem heckeComplexFreq_mul_self (χ : HeckeCharacter K)
    (w : {w : InfinitePlace K // w.IsComplex}) :
    heckeComplexFreq (χ * χ) w = 2 * heckeComplexFreq χ w := by
  simp [heckeComplexFreq, HeckeCharacter.infinityType_mul]; ring

theorem heckeRawIm_one (w : InfinitePlace K) : heckeRawIm (1 : HeckeCharacter K) w = 0 := by
  simp [heckeRawIm]

theorem heckeComplexFreq_one (w : {w : InfinitePlace K // w.IsComplex}) :
    heckeComplexFreq (1 : HeckeCharacter K) w = 0 := by
  simp [heckeComplexFreq]

/-- `𝔣(χ²) ∣ 𝔣(χ)`. -/
theorem finiteConductor_mul_self_dvd (χ : HeckeCharacter K) :
    (χ * χ).finiteConductor ∣ χ.finiteConductor := by
  rw [Ideal.dvd_iff_le]
  refine (le_iInf fun v ↦ ?_).trans
    (Ideal.iInf_maxPowDividing_eq (χ * χ).finiteConductor_ne_bot).le
  rw [HeightOneSpectrum.maxPowDividing, (χ * χ).count_finiteConductor]
  exact (Ideal.dvd_iff_le.mp ((χ.pow_dvd_finiteConductor_iff v _).mpr le_rfl)).trans
    (Ideal.pow_le_pow_right ((conductorExponent_mul_le χ χ v).trans (max_self _).le))

theorem absNorm_le_of_dvd_gc {I J : Ideal (𝓞 K)} (hJ : J ≠ ⊥) (h : I ∣ J) :
    Ideal.absNorm I ≤ Ideal.absNorm J := by
  have h0 : Ideal.absNorm J ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact hJ
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero h0)
    (Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp h))

/-! ### Norm twists -/

theorem unitaryHeckeWeight_congr {χ χ' : HeckeCharacter K} (h : χ = χ') (hχ : χ.shift = 0)
    (hχ' : χ'.shift = 0) : unitaryHeckeWeight χ hχ = unitaryHeckeWeight χ' hχ' := by
  subst h
  rfl

theorem heckeCard_congr {χ χ' : HeckeCharacter K} (h : χ = χ') (hχ : χ.shift = 0)
    (hχ' : χ'.shift = 0) : heckeCard χ hχ = heckeCard χ' hχ' := by
  subst h
  rfl

theorem hecke_one_mul (χ : HeckeCharacter K) : (1 : HeckeCharacter K) * χ = χ := by
  refine ContinuousMonoidHom.ext fun x ↦ ?_
  rw [ContinuousMonoidHom.mul_apply, ContinuousMonoidHom.coe_one, Pi.one_apply, one_mul]

/-- The weight of `normPow (I t)` is `N^{-It}`. -/
theorem unitaryHeckeWeight_eq_of_eq_normPow {χ : HeckeCharacter K} (hχ : χ.shift = 0) {t : ℝ}
    (h : χ = HeckeCharacter.normPow K (Complex.I * t)) (v : HeightOneSpectrum (𝓞 K)) :
    (unitaryHeckeWeight χ hχ).1 v.asIdeal =
      ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-(Complex.I * (t : ℂ))) := by
  have e : χ = (1 : HeckeCharacter K) * HeckeCharacter.normPow K (Complex.I * t) := by
    rw [hecke_one_mul]; exact h
  rw [unitaryHeckeWeight_congr e hχ (shift_mul_normPow_I_mul HeckeCharacter.shift_one t),
    unitaryHeckeWeight_mul_normPow 1 HeckeCharacter.shift_one t, UnitaryIdealWeight.val_normTwist,
    MultiplicativeIdealWeight.normTwist_apply, unitaryHeckeWeight_one, UnitaryIdealWeight.val_one,
    MultiplicativeIdealWeight.one_apply, if_neg v.ne_bot, one_mul]

/-- `χ · ‖·‖^a = ‖·‖^b` gives `χ = ‖·‖^{b - a}`. -/
theorem eq_normPow_of_mul_normPow {χ : HeckeCharacter K} {a b : ℂ}
    (h : χ * HeckeCharacter.normPow K a = HeckeCharacter.normPow K b) :
    χ = HeckeCharacter.normPow K (b - a) := by
  have hn : HeckeCharacter.normPow K b =
      HeckeCharacter.normPow K (b - a) * HeckeCharacter.normPow K a := by
    rw [← HeckeCharacter.normPow_add, sub_add_cancel]
  refine ContinuousMonoidHom.ext fun x ↦ ?_
  have h1 := congrArg (fun f : HeckeCharacter K ↦ f x) h
  have h2 := congrArg (fun f : HeckeCharacter K ↦ f x) hn
  simp only [ContinuousMonoidHom.mul_apply] at h1 h2
  exact mul_right_cancel (h1.trans h2)

/-- `χ = 1 · ‖·‖^{-a}` when `χ · ‖·‖^a = 1`. -/
theorem eq_normPow_of_mul_normPow_eq_one {χ : HeckeCharacter K} {a : ℂ}
    (h : χ * HeckeCharacter.normPow K a = 1) : χ = HeckeCharacter.normPow K (0 - a) :=
  eq_normPow_of_mul_normPow (h.trans HeckeCharacter.normPow_zero.symm)

/-- If `χ² = ‖·‖^{It}` then `χ' = χ ‖·‖^{-It/2}` is quadratic. -/
theorem mul_normPow_mul_self_eq_one {χ : HeckeCharacter K} {t : ℝ}
    (h : χ * χ = HeckeCharacter.normPow K (Complex.I * t)) :
    (χ * HeckeCharacter.normPow K (Complex.I * ((-t / 2 : ℝ) : ℂ))) *
      (χ * HeckeCharacter.normPow K (Complex.I * ((-t / 2 : ℝ) : ℂ))) = 1 := by
  have hn : HeckeCharacter.normPow K (Complex.I * t) *
      (HeckeCharacter.normPow K (Complex.I * ((-t / 2 : ℝ) : ℂ)) *
        HeckeCharacter.normPow K (Complex.I * ((-t / 2 : ℝ) : ℂ))) = 1 := by
    rw [← HeckeCharacter.normPow_add, ← HeckeCharacter.normPow_add,
      show Complex.I * (t : ℂ) + (Complex.I * ((-t / 2 : ℝ) : ℂ) +
        Complex.I * ((-t / 2 : ℝ) : ℂ)) = 0 by push_cast; ring,
      HeckeCharacter.normPow_zero]
  refine ContinuousMonoidHom.ext fun x ↦ ?_
  have h1 := congrArg (fun f : HeckeCharacter K ↦ f x) h
  have h2 := congrArg (fun f : HeckeCharacter K ↦ f x) hn
  simp only [ContinuousMonoidHom.mul_apply, ContinuousMonoidHom.coe_one, Pi.one_apply] at h1 h2 ⊢
  rw [← h2, ← h1, mul_mul_mul_comm]

/-! ### Quadratic characters -/

theorem heckeRawIm_eq_zero_of_mul_self {χ : HeckeCharacter K} (h : χ * χ = 1)
    (w : InfinitePlace K) : heckeRawIm χ w = 0 := by
  have h1 := heckeRawIm_mul_self χ w
  rw [h, heckeRawIm_one] at h1
  linarith

theorem heckeComplexFreq_eq_zero_of_mul_self {χ : HeckeCharacter K} (h : χ * χ = 1)
    (w : {w : InfinitePlace K // w.IsComplex}) : heckeComplexFreq χ w = 0 := by
  have h1 := heckeComplexFreq_mul_self χ w
  rw [h, heckeComplexFreq_one] at h1
  omega

theorem heckeHeight_le_of_mul_self_eq_one {χ : HeckeCharacter K} (h : χ * χ = 1) :
    heckeHeight χ ≤ (Module.finrank ℚ K : ℝ) := by
  have h1 := heckeHeight_le χ (R := 0) (Kc := 0) le_rfl
    (fun w ↦ by rw [heckeRawIm_eq_zero_of_mul_self h w, abs_zero])
    (fun w ↦ by rw [heckeComplexFreq_eq_zero_of_mul_self h w, Int.cast_zero, abs_zero])
  linarith

end

end ManinKP.Kai
