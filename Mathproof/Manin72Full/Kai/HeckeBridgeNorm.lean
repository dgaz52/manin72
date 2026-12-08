module

public import Mathproof.Manin72Full.Kai.HeckeBridgeDecomp
public import Mathproof.Manin72Full.Kai.HeckeBridgeFinite
public import Mathlib.NumberTheory.NumberField.Norm

@[expose] public section

/-! # F3 bridge, part 4: norm-type infinity types

For `T.IsNormType t`, `λ_T(x) = |N x|^{it}`, and `J ↦ N(J)^{it}` is a Grössencharacter of infinity
type `T` at every modulus (`GrossenChar.ofNorm`): the "principal" character whose `L`-function has
the pole.
-/

namespace ManinKP.Kai

open TauCeti TauCeti.GlobalNumberFields NumberField NumberField.InfinitePlace IsDedekindDomain

variable {K : Type*} [Field K] [NumberField K]

/-- The parameter `t` of a norm type is unique. -/
theorem InfType.IsNormType.unique {T : InfType K} {t t' : ℝ} (h : T.IsNormType t)
    (h' : T.IsNormType t') : t = t' := by
  obtain ⟨w⟩ : Nonempty (InfinitePlace K) := inferInstance
  have h1 := (h w).1
  rw [(h' w).1] at h1
  have hm : ((mult w : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr mult_pos.ne'
  exact (mul_right_cancel₀ hm h1).symm

/-- `λ_T(x) = |N x|^{it}` for a norm type. -/
theorem InfType.eval_of_isNormType {T : InfType K} {t : ℝ} (hT : T.IsNormType t) {x : K}
    (hx : x ≠ 0) :
    T.eval x =
      Complex.exp (((t * Real.log ((|Algebra.norm ℚ x| : ℚ) : ℝ) : ℝ) : ℂ) * Complex.I) := by
  have hfac : ∀ w : InfinitePlace K,
      (w.embedding x / (‖w.embedding x‖ : ℂ)) ^ T.k w *
        Complex.exp (Complex.I * ((T.t w * Real.log ‖w.embedding x‖ : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((t * ((mult w : ℝ) * Real.log (w x)) : ℝ) : ℂ)) := by
    intro w
    have hang : (w.embedding x / (‖w.embedding x‖ : ℂ)) ^ T.k w = 1 := by
      rcases w.isReal_or_isComplex with hw | hw
      · have hne : InfinitePlace.embedding_of_isReal hw x ≠ 0 := (map_ne_zero _).mpr hx
        rw [← InfinitePlace.embedding_of_isReal_apply hw x]
        exact sign_zpow_eq_one _ hne _ fun ho =>
          absurd ((hT w).2.1 hw) (Int.not_even_iff_odd.mpr ho)
      · rw [(hT w).2.2 hw, zpow_zero]
    rw [hang, one_mul, (hT w).1, InfinitePlace.norm_embedding_eq, mul_assoc]
  unfold InfType.eval
  rw [Finset.prod_congr rfl fun w _ => hfac w, ← Complex.exp_sum]
  congr 1
  have hlog : Real.log ((|Algebra.norm ℚ x| : ℚ) : ℝ) =
      ∑ w : InfinitePlace K, (mult w : ℝ) * Real.log (w x) := by
    rw [← InfinitePlace.prod_eq_abs_norm, Real.log_prod]
    · exact Finset.sum_congr rfl fun w _ => by rw [Real.log_pow]
    · intro w _
      refine pow_ne_zero _ ?_
      rw [← InfinitePlace.norm_embedding_eq]
      exact norm_ne_zero_iff.mpr ((map_ne_zero _).mpr hx)
  rw [hlog, Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun w _ => mul_comm _ _

theorem abs_norm_eq_absNorm (α : 𝓞 K) :
    ((|Algebra.norm ℚ (α : K)| : ℚ) : ℝ) = (Ideal.absNorm (Ideal.span {α}) : ℝ) := by
  rw [Ideal.absNorm_span_singleton, ← Algebra.coe_norm_int, Nat.cast_natAbs]
  simp

/-- **The norm character** `J ↦ N(J)^{it}`, a Grössencharacter of any modulus with infinity type
of norm type `t`. -/
noncomputable def GrossenChar.ofNorm (𝔪 : Modulus K) {T : InfType K} {t : ℝ}
    (hT : T.IsNormType t) : GrossenChar 𝔪 T where
  toHom :=
    { toFun := fun J => Circle.exp (t * Real.log (Ideal.absNorm (J : Ideal (𝓞 K))))
      map_one' := by simp
      map_mul' := fun I J => by
        have hI : ((Ideal.absNorm (I : Ideal (𝓞 K)) : ℕ) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr fun h =>
            ne_bot_of_mem_integralIdealsPrimeTo I (Ideal.absNorm_eq_zero_iff.mp h)
        have hJ : ((Ideal.absNorm (J : Ideal (𝓞 K)) : ℕ) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr fun h =>
            ne_bot_of_mem_integralIdealsPrimeTo J (Ideal.absNorm_eq_zero_iff.mp h)
        rw [Submonoid.coe_mul, map_mul Ideal.absNorm, Nat.cast_mul, Real.log_mul hI hJ, mul_add,
          Circle.exp_add] }
  map_principal J α _ _ hJ := by
    have hα0 : (α : K) ≠ 0 :=
      RingOfIntegers.coe_ne_zero_iff.mpr (ne_zero_of_coe_eq_span_singleton hJ)
    show ((Circle.exp (t * Real.log (Ideal.absNorm (J : Ideal (𝓞 K))))) : ℂ) = T.eval (α : K)
    rw [Circle.coe_exp, InfType.eval_of_isNormType hT hα0, abs_norm_eq_absNorm, hJ]

theorem GrossenChar.ofNorm_val (𝔪 : Modulus K) {T : InfType K} {t : ℝ} (hT : T.IsNormType t)
    {J : Ideal (𝓞 K)} (hJ : J ∈ integralIdealsPrimeTo 𝔪) :
    (GrossenChar.ofNorm 𝔪 hT).val J =
      ((Ideal.absNorm J : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I) := by
  have hne0 : J ≠ ⊥ := ne_bot_of_mem_integralIdealsPrimeTo ⟨J, hJ⟩
  have hne : ((Ideal.absNorm J : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr fun h => hne0 (Ideal.absNorm_eq_zero_iff.mp h))
  rw [GrossenChar.val_of_mem _ hJ, Complex.cpow_def_of_ne_zero hne,
    ← Complex.ofReal_log (Nat.cast_nonneg _)]
  show ((Circle.exp (t * Real.log (Ideal.absNorm J))) : ℂ) = _
  rw [Circle.coe_exp]
  congr 1
  push_cast
  ring

/-- For a norm type, `λ_T` of a nonzero integer is `N((α))^{it}`. -/
theorem InfType.eval_eq_absNorm_cpow {T : InfType K} {t : ℝ} (hT : T.IsNormType t) {α : 𝓞 K}
    (hα : α ≠ 0) :
    T.eval (α : K) =
      ((Ideal.absNorm (Ideal.span {α}) : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I) := by
  have hne0 : Ideal.span {α} ≠ (⊥ : Ideal (𝓞 K)) := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact hα
  have hne : ((Ideal.absNorm (Ideal.span {α}) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr fun h => hne0 (Ideal.absNorm_eq_zero_iff.mp h))
  rw [InfType.eval_of_isNormType hT (RingOfIntegers.coe_ne_zero_iff.mpr hα), abs_norm_eq_absNorm,
    Complex.cpow_def_of_ne_zero hne, ← Complex.ofReal_log (Nat.cast_nonneg _)]
  congr 1
  push_cast
  ring

end ManinKP.Kai
