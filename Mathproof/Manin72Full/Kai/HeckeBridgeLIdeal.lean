module

public import Mathproof.Manin72Full.Kai.HeckeBridgeLWeight
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Residue
import all TauCeti.NumberTheory.NumberField.Global.RayClass.Residue

import all TauCeti.RingTheory.DedekindDomain.Ideal.Away
import all Mathlib.Data.Real.Basic
import all Mathlib.Data.Complex.Basic
import all Mathlib.RingTheory.FractionalIdeal.Basic
@[expose] public section

/-! # F3 bridge to L-functions, part 2: a Grössencharacter on fractional ideals

`GrossenChar.fracHom ψ : idealsPrimeTo 𝔪 →* Circle` extends `ψ` from the integral ideals prime to
`𝔪` to the group of fractional ideals prime to `𝔪` (universal property of the localization,
TauCeti `integralIdealsAwayLocalizationMap`). On a principal fractional ideal `(x)`, `x ∈ K^×`
congruent to one modulo `𝔪` (no real places in `𝔪`), it is `λ_T(x)` (`fracHom_principal`).
-/

namespace ManinKP.Kai

open TauCeti TauCeti.GlobalNumberFields NumberField NumberField.InfinitePlace IsDedekindDomain
open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K] {𝔪 : Modulus K} {T : InfType K}

/-- `ψ` on the fractional ideals prime to `𝔪`. -/
noncomputable def GrossenChar.fracHom (ψ : GrossenChar 𝔪 T) : idealsPrimeTo 𝔪 →* Circle :=
  (NumberFieldArithmetic.integralIdealsAwayLocalizationMap K 𝔪.support).lift (g := ψ.toHom)
    (fun _ => Group.isUnit _)

theorem GrossenChar.fracHom_integral (ψ : GrossenChar 𝔪 T) (J : integralIdealsPrimeTo 𝔪) :
    ψ.fracHom (NumberFieldArithmetic.integralIdealsAwayHom K 𝔪.support J) = ψ.toHom J :=
  (NumberFieldArithmetic.integralIdealsAwayLocalizationMap K 𝔪.support).lift_eq
    (fun _ => Group.isUnit _) J

theorem span_mem_primeTo_of_sub_one {c : 𝓞 K} (hc0 : c ≠ 0) (h : c - 1 ∈ 𝔪.finitePart) :
    Ideal.span {c} ∈ integralIdealsPrimeTo 𝔪 := by
  refine (Modulus.mem_integralIdealsPrimeTo.trans Modulus.isCoprimeTo_iff_sup_eq_top).mpr ⟨?_, ?_⟩
  · intro h0
    exact hc0 (Ideal.span_singleton_eq_bot.mp h0)
  · rw [Ideal.eq_top_iff_one]
    have h1 : c + -(c - 1) = 1 := by ring
    have h2 : c + -(c - 1) ∈ Ideal.span {c} ⊔ 𝔪.finitePart :=
      Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self c))
        (Ideal.mem_sup_right (neg_mem h))
    rwa [h1] at h2

/-- On a principal fractional ideal with generator congruent to one, `ψ` is `λ_T`. -/
theorem GrossenChar.fracHom_principal (ψ : GrossenChar 𝔪 T) (hinf : 𝔪.infinitePart = ∅) (x : Kˣ)
    (hx : IsCongrOne 𝔪 x) :
    ψ.fracHom ⟨toPrincipalIdeal (𝓞 K) K x, hx.toPrincipalIdeal_mem_idealsPrimeTo⟩ =
      T.evalCircle x := by
  obtain ⟨a, b, ha, hb, hb0, -, hab⟩ :=
    hx.exists_sub_one_mem_and_ne_zero_and_isTotallyPositive_and_algebraMap_eq_mul
  have hpos : ∀ (c : 𝓞 K), ∀ w ∈ 𝔪.infinitePart,
      0 < InfinitePlace.embedding_of_isReal w.2 (algebraMap (𝓞 K) K c) :=
    fun c w hw => absurd hw (by rw [hinf]; exact Finset.notMem_empty _)
  have hbK : (b : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hb0
  have hab' : (a : K) = (b : K) * (x : K) := hab
  have ha0 : a ≠ 0 := by
    intro h
    have h1 : (a : K) = 0 := by rw [h]; rfl
    rw [hab'] at h1
    exact mul_ne_zero hbK x.ne_zero h1
  let Ja : integralIdealsPrimeTo 𝔪 := ⟨Ideal.span {a}, span_mem_primeTo_of_sub_one ha0 ha⟩
  let Jb : integralIdealsPrimeTo 𝔪 := ⟨Ideal.span {b}, span_mem_primeTo_of_sub_one hb0 hb⟩
  have hfrac : NumberFieldArithmetic.integralIdealsAwayHom K 𝔪.support Ja =
      NumberFieldArithmetic.integralIdealsAwayHom K 𝔪.support Jb *
        ⟨toPrincipalIdeal (𝓞 K) K x, hx.toPrincipalIdeal_mem_idealsPrimeTo⟩ := by
    apply Subtype.ext
    apply Units.ext
    rw [Subgroup.coe_mul, Units.val_mul, NumberFieldArithmetic.coe_integralIdealsAwayHom,
      NumberFieldArithmetic.coe_integralIdealsAwayHom, coe_toPrincipalIdeal]
    show ((Ideal.span {a} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) =
      ((Ideal.span {b} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) *
        FractionalIdeal.spanSingleton (𝓞 K)⁰ (x : K)
    rw [FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.coeIdeal_span_singleton,
      FractionalIdeal.spanSingleton_mul_spanSingleton, hab]
  have hmul : ψ.toHom Ja = ψ.toHom Jb *
      ψ.fracHom ⟨toPrincipalIdeal (𝓞 K) K x, hx.toPrincipalIdeal_mem_idealsPrimeTo⟩ := by
    rw [← ψ.fracHom_integral Ja, ← ψ.fracHom_integral Jb, ← map_mul, hfrac]
  have h2 : ((ψ.toHom Ja : Circle) : ℂ) = ((ψ.toHom Jb : Circle) : ℂ) *
      ((ψ.fracHom ⟨toPrincipalIdeal (𝓞 K) K x, hx.toPrincipalIdeal_mem_idealsPrimeTo⟩ :
        Circle) : ℂ) := by
    rw [hmul, Circle.coe_mul]
  rw [ψ.map_principal Ja a ha (hpos a) rfl, ψ.map_principal Jb b hb (hpos b) rfl, hab',
    T.eval_mul _ _ hbK x.ne_zero] at h2
  have hTb : T.eval (b : K) ≠ 0 := by
    rw [← norm_ne_zero_iff, T.norm_eval _ hbK]
    exact one_ne_zero
  apply Circle.ext
  exact (mul_left_cancel₀ hTb h2).symm

end ManinKP.Kai
