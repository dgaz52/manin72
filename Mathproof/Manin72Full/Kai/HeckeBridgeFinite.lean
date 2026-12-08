module

public import Mathproof.Manin72Full.Kai.HeckeBridgeDefs

import all TauCeti.RingTheory.DedekindDomain.Ideal.Basic
import all TauCeti.NumberTheory.NumberField.Global.RayClass.Modulus
import all TauCeti.RingTheory.DedekindDomain.Ideal.Away
@[expose] public section

/-! # F3 bridge, part 3: finite-order Grössencharacters are ray class characters

An infinity type is of *sign type* when it has no radial part and no angular part at the complex
places: then `λ_T(x) = ∏_{w real} sign(σ_w x)^{k_w}`. A Grössencharacter mod `𝔪` of sign type `T`
is a ray class character of the modulus `signMod 𝔪 T` (same finite part; infinite part enlarged
by the real places with `k_w` odd), with the same values on all ideals
(`GrossenChar.exists_rayClassCharacter`). So K2's `siegel_zero_free`, stated for TauCeti
`RayClassCharacter`, applies to it.
-/

namespace ManinKP.Kai

open TauCeti TauCeti.GlobalNumberFields NumberField NumberField.InfinitePlace IsDedekindDomain

variable {K : Type*} [Field K] [NumberField K]

/-- `λ_T` has finite order: no radial part, no angular part at complex places. -/
def InfType.IsSignType (T : InfType K) : Prop :=
  ∀ w : InfinitePlace K, T.t w = 0 ∧ (w.IsComplex → T.k w = 0)

open Classical in
/-- The modulus `𝔪` with the real places where `k_w` is odd added to the infinite part. -/
noncomputable def signMod (𝔪 : Modulus K) (T : InfType K) : Modulus K where
  finitePart := 𝔪.finitePart
  finitePart_ne_bot := 𝔪.finitePart_ne_bot
  infinitePart := 𝔪.infinitePart ∪
    Finset.univ.filter fun w : {w : InfinitePlace K // w.IsReal} => Odd (T.k w.1)

@[simp] theorem signMod_finitePart (𝔪 : Modulus K) (T : InfType K) :
    (signMod 𝔪 T).finitePart = 𝔪.finitePart := rfl

theorem signMod_support (𝔪 : Modulus K) (T : InfType K) : (signMod 𝔪 T).support = 𝔪.support := by
  rfl

theorem sign_zpow_eq_one (r : ℝ) (hr : r ≠ 0) (k : ℤ) (h : Odd k → 0 < r) :
    ((r : ℂ) / ((‖(r : ℂ)‖ : ℝ) : ℂ)) ^ k = 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  rcases lt_or_gt_of_ne hr with hneg | hpos
  · have hk : Even k := by
      rw [← Int.not_odd_iff_even]
      exact fun ho => absurd (h ho) (not_lt.mpr hneg.le)
    have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
    rw [abs_of_neg hneg, Complex.ofReal_neg, div_neg, div_self hr']
    exact hk.neg_one_zpow
  · have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
    rw [abs_of_pos hpos, div_self hr', one_zpow]

/-- A sign-type `λ_T` is `1` on elements positive at the real places with `k_w` odd. -/
theorem InfType.eval_eq_one_of_isSignType {T : InfType K} (hT : T.IsSignType) {x : K}
    (hx : x ≠ 0)
    (hpos : ∀ (w : InfinitePlace K) (hw : w.IsReal), Odd (T.k w) →
      0 < InfinitePlace.embedding_of_isReal hw x) : T.eval x = 1 := by
  unfold InfType.eval
  refine Finset.prod_eq_one fun w _ => ?_
  rw [(hT w).1]
  have hexp : Complex.exp (Complex.I * (((0 : ℝ) * Real.log ‖w.embedding x‖ : ℝ) : ℂ)) = 1 := by
    simp
  rw [hexp, mul_one]
  rcases w.isReal_or_isComplex with hw | hw
  · have hne : InfinitePlace.embedding_of_isReal hw x ≠ 0 := (map_ne_zero _).mpr hx
    rw [← InfinitePlace.embedding_of_isReal_apply hw x]
    exact sign_zpow_eq_one _ hne _ (hpos w hw)
  · rw [(hT w).2 hw, zpow_zero]

/-- **A Grössencharacter of sign type is a ray class character** of `signMod 𝔪 T`, with the same
values on all ideals. -/
theorem GrossenChar.exists_rayClassCharacter {𝔪 : Modulus K} {T : InfType K}
    (ψ : GrossenChar 𝔪 T) (hT : T.IsSignType) :
    ∃ χ : RayClassCharacter (signMod 𝔪 T),
      ∀ J : Ideal (𝓞 K), χ.toUnitaryIdealWeight.1 J = ψ.val J := by
  classical
  let φ : integralIdealsPrimeTo (signMod 𝔪 T) →* ℂˣ := Circle.toUnits.comp ψ.toHom
  have hφ : ∀ J, idealClass (signMod 𝔪 T) J = 1 → φ J = 1 := by
    intro J hJ
    obtain ⟨α, hα, hpos, hJα⟩ := (idealClass_eq_one_iff_exists_generator J).mp hJ
    have hα0 : (α : K) ≠ 0 :=
      RingOfIntegers.coe_ne_zero_iff.mpr (ne_zero_of_coe_eq_span_singleton hJα)
    apply Units.ext
    show ((ψ.toHom J : Circle) : ℂ) = 1
    rw [ψ.map_principal J α hα (fun w hw => hpos w (Finset.mem_union_left _ hw)) hJα]
    exact InfType.eval_eq_one_of_isSignType hT hα0 fun w hw hodd =>
      hpos ⟨w, hw⟩ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hodd⟩))
  refine ⟨idealClassLift φ hφ, fun J => ?_⟩
  rw [RayClassCharacter.val_toUnitaryIdealWeight]
  by_cases hJ : J ∈ integralIdealsPrimeTo 𝔪
  · have hP : Ideal.IsPrimeTo J ((signMod 𝔪 T).support : Set (HeightOneSpectrum (𝓞 K))) :=
      NumberFieldArithmetic.mem_integralIdealsAway_iff_isPrimeTo.mp hJ
    rw [RayClassCharacter.toMultiplicativeIdealWeight_apply_of_isPrimeTo _ hP,
      RayClassCharacter.onIdeals_apply, idealClassLift_idealClass, ψ.val_of_mem hJ]
    rfl
  · have hP : ¬ Ideal.IsPrimeTo J ((signMod 𝔪 T).support : Set (HeightOneSpectrum (𝓞 K))) :=
      fun h => hJ (NumberFieldArithmetic.mem_integralIdealsAway_iff_isPrimeTo.mpr h)
    rw [RayClassCharacter.toMultiplicativeIdealWeight_apply_of_not_isPrimeTo _ hP,
      ψ.val_of_not_mem hJ]

end ManinKP.Kai
