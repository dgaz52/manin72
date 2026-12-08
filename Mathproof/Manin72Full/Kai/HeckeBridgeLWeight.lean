module

public import Mathproof.Manin72Full.Kai.HeckeBridgeNorm

import all TauCeti.NumberTheory.ArithmeticDirichletSeries.Weight
import all Mathlib.Data.Complex.Basic
@[expose] public section

/-! # F3 bridge to L-functions, part 1: the ideal weight of a Grössencharacter

* `GrossenChar.unitaryWeight ψ : TauCeti.UnitaryIdealWeight K`, with value `ψ.val J` at every
  ideal `J` (zero at the ideals not prime to the modulus). This is the type TauCeti's
  `heckeLFunctionC`, `normCoeff` and PaperLib's `unitaryHeckeWeight` use.
* `InfType.IsNormSignType T t`: `λ_T = |N|^{it} · (signs at real places)`.
* `GrossenChar.exists_rayClassCharacter_normTwist`: for such `T`, `ψ = N^{it} · χ` with `χ` a ray
  class character of `signMod 𝔪 T`, as an identity of unitary ideal weights. This is the only case
  in which `ψ N^{-it}` can be real, i.e. the exceptional case for Siegel's theorem.
-/

namespace ManinKP.Kai

open TauCeti TauCeti.GlobalNumberFields NumberField NumberField.InfinitePlace IsDedekindDomain

variable {K : Type*} [Field K] [NumberField K] {𝔪 : Modulus K} {T : InfType K}

/-- `ψ.val` as a completely multiplicative ideal weight. -/
noncomputable def GrossenChar.weight (ψ : GrossenChar 𝔪 T) : MultiplicativeIdealWeight K where
  toMonoidWithZeroHom :=
    { toFun := ψ.val
      map_zero' := ψ.val_of_not_mem fun h => ne_bot_of_mem_integralIdealsPrimeTo ⟨_, h⟩ rfl
      map_one' := ψ.val_one
      map_mul' := ψ.val_mul }
  finite_setOf_apply_eq_zero := by
    refine (𝔪.support.finite_toSet).subset fun 𝔭 h𝔭 => ?_
    by_contra hn
    have hmem : 𝔭.asIdeal ∈ integralIdealsPrimeTo 𝔪 :=
      NumberFieldArithmetic.mem_integralIdealsAway_iff_isPrimeTo.mpr
        (Ideal.isPrimeTo_asIdeal_iff.mpr hn)
    have h1 := ψ.norm_val_of_mem hmem
    have h0 : ψ.val 𝔭.asIdeal = 0 := h𝔭
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1

@[simp] theorem GrossenChar.weight_apply (ψ : GrossenChar 𝔪 T) (J : Ideal (𝓞 K)) :
    ψ.weight J = ψ.val J := rfl

/-- **The unitary ideal weight of a Grössencharacter.** -/
noncomputable def GrossenChar.unitaryWeight (ψ : GrossenChar 𝔪 T) : UnitaryIdealWeight K :=
  ⟨ψ.weight, fun 𝔭 h𝔭 => by
    by_cases hmem : 𝔭.asIdeal ∈ integralIdealsPrimeTo 𝔪
    · exact ψ.norm_val_of_mem hmem
    · exact absurd (show ψ.weight 𝔭.asIdeal = 0 from ψ.val_of_not_mem hmem) h𝔭⟩

@[simp] theorem GrossenChar.unitaryWeight_apply (ψ : GrossenChar 𝔪 T) (J : Ideal (𝓞 K)) :
    ψ.unitaryWeight.1 J = ψ.val J := rfl

/-- `λ_T = |N|^{it} · ∏_{w real} sign^{k_w}`: radial part of norm type, no angular part at the
complex places. -/
def InfType.IsNormSignType (T : InfType K) (t : ℝ) : Prop :=
  ∀ w : InfinitePlace K, T.t w = t * (mult w : ℝ) ∧ (w.IsComplex → T.k w = 0)

/-- `λ_T` splits into its angular and radial parts. -/
theorem InfType.eval_split (T : InfType K) (x : K) :
    T.eval x = (⟨T.k, fun _ => 0⟩ : InfType K).eval x * (⟨fun _ => 0, T.t⟩ : InfType K).eval x := by
  unfold InfType.eval
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  simp

theorem InfType.IsNormSignType.signPart {t : ℝ} (hT : T.IsNormSignType t) :
    (⟨T.k, fun _ => 0⟩ : InfType K).IsSignType :=
  fun w => ⟨rfl, (hT w).2⟩

theorem InfType.IsNormSignType.normPart {t : ℝ} (hT : T.IsNormSignType t) :
    (⟨fun _ => 0, T.t⟩ : InfType K).IsNormType t :=
  fun w => ⟨(hT w).1, fun _ => ⟨0, rfl⟩, fun _ => rfl⟩

/-- `ψ / N^{it}`, a Grössencharacter of sign type. -/
noncomputable def GrossenChar.divNorm (ψ : GrossenChar 𝔪 T) {t : ℝ} (hT : T.IsNormSignType t) :
    GrossenChar 𝔪 (⟨T.k, fun _ => 0⟩ : InfType K) where
  toHom := ψ.toHom / (GrossenChar.ofNorm 𝔪 hT.normPart).toHom
  map_principal J α hα hpos hJ := by
    have hα0 : (α : K) ≠ 0 :=
      RingOfIntegers.coe_ne_zero_iff.mpr (ne_zero_of_coe_eq_span_singleton hJ)
    have hne : (⟨fun _ => 0, T.t⟩ : InfType K).eval (α : K) ≠ 0 := by
      rw [← norm_ne_zero_iff, InfType.norm_eval _ _ hα0]
      exact one_ne_zero
    rw [MonoidHom.div_apply, Circle.coe_div, ψ.map_principal J α hα hpos hJ,
      (GrossenChar.ofNorm 𝔪 hT.normPart).map_principal J α hα hpos hJ, T.eval_split (α : K)]
    exact mul_div_cancel_right₀ _ hne

/-- **Exceptional case.** A Grössencharacter whose infinity type is of norm × sign type is
`N^{it}` times a ray class character of `signMod 𝔪 T`, as unitary ideal weights:
`ψ.val J = χ(J) · N(J)^{it}` for every ideal `J`. -/
theorem GrossenChar.exists_rayClassCharacter_normTwist (ψ : GrossenChar 𝔪 T) {t : ℝ}
    (hT : T.IsNormSignType t) :
    ∃ χ : RayClassCharacter (signMod 𝔪 T),
      ψ.unitaryWeight =
        UnitaryIdealWeight.normTwist (-((t : ℂ) * Complex.I)) (by simp)
          χ.toUnitaryIdealWeight := by
  obtain ⟨χ, hχ⟩ := (ψ.divNorm hT).exists_rayClassCharacter hT.signPart
  refine ⟨χ, Subtype.ext (DFunLike.ext _ _ fun J => ?_)⟩
  have h1 : (UnitaryIdealWeight.normTwist (-((t : ℂ) * Complex.I)) (by simp)
        χ.toUnitaryIdealWeight).1 J =
      (ψ.divNorm hT).val J * ((Ideal.absNorm J : ℕ) : ℂ) ^ (-(-((t : ℂ) * Complex.I))) :=
    congrArg (· * ((Ideal.absNorm J : ℕ) : ℂ) ^ (-(-((t : ℂ) * Complex.I)))) (hχ J)
  refine Eq.trans ?_ h1.symm
  show ψ.val J = _
  by_cases hJ : J ∈ integralIdealsPrimeTo 𝔪
  · have hN := GrossenChar.ofNorm_val 𝔪 hT.normPart hJ
    rw [GrossenChar.val_of_mem _ hJ] at hN
    rw [ψ.val_of_mem hJ, GrossenChar.val_of_mem _ hJ]
    show (ψ.toHom ⟨J, hJ⟩ : ℂ) =
      ((ψ.toHom ⟨J, hJ⟩ / (GrossenChar.ofNorm 𝔪 hT.normPart).toHom ⟨J, hJ⟩ : Circle) : ℂ) * _
    rw [neg_neg, Circle.coe_div, ← Complex.ofReal_natCast, ← hN,
      div_mul_cancel₀ _ (Circle.coe_ne_zero _)]
  · rw [ψ.val_of_not_mem hJ, GrossenChar.val_of_not_mem _ hJ, zero_mul]

/-- Dirichlet coefficients in the exceptional case: `a_n(ψ) = a_n(χ) · n^{it}`. -/
theorem GrossenChar.exists_rayClassCharacter_normCoeff (ψ : GrossenChar 𝔪 T) {t : ℝ}
    (hT : T.IsNormSignType t) :
    ∃ χ : RayClassCharacter (signMod 𝔪 T), ∀ n : ℕ,
      normCoeff K ψ.unitaryWeight.toIdealArithmeticFunction n =
        normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction n *
          (n : ℂ) ^ ((t : ℂ) * Complex.I) := by
  obtain ⟨χ, hχ⟩ := ψ.exists_rayClassCharacter_normTwist hT
  refine ⟨χ, fun n => ?_⟩
  rw [hχ, UnitaryIdealWeight.normCoeff_normTwist, neg_neg]

end ManinKP.Kai
