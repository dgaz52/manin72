module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.HeckeLatticeWeight
import all PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.HeckeLatticeWeight
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.ThreeFourOne
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.ThreeFourOne

public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.NumberTheory.LSeries.Deriv
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convolution.Analytic
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.Convolution.Analytic
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convolution.Multiplicative
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.Convolution.Multiplicative
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Analytic
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Analytic
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Restrict
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Restrict
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.UnitQuotient
import all TauCeti.NumberTheory.LFunctions.DedekindZeta.UnitQuotient
public import TauCeti.NumberTheory.LSeries.Landau
import all TauCeti.NumberTheory.LSeries.Landau
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Basic
import all TauCeti.NumberTheory.NumberField.Global.RayClass.Basic
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Exact
import all TauCeti.NumberTheory.NumberField.Global.RayClass.Exact
public import TauCeti.RingTheory.DedekindDomain.Ideal.Basic
import all TauCeti.RingTheory.DedekindDomain.Ideal.Basic
public import Mathproof.Manin72Full.Kai.GrossenLKernel

import all PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.GrossencharacterMellin
import all TauCeti.RingTheory.DedekindDomain.Ideal.Away
import all Mathlib.Data.Real.Basic
@[expose] public section

/-!
# Hecke L-functions of unitary Grössencharacters: entire continuation of order `≤ 1`  (lane F7)

For a normalised unitary Hecke character `χ : HeckeCharacter K` (`χ.shift = 0`,
`heckeAvgImShift χ = 0`; arbitrary infinity type) we prove that
`s (s - 1) · heckeGammaFactor(s) · L(s, χ)` extends to an entire function of order `≤ 1`
(`exists_entire_orderLE_one_completedHecke`).

The identity on `Re s > 1` (ideal-class decomposition and unit unfolding) is PaperLib's
(google-deepmind/formal-papers @73c76b4): the blocks `hunfold` and `hL_eq` below are taken verbatim
from the proof of `exists_analyticOnNhd_sub_one_mul_LSeries_normalized` in
`HeckeAnalytic/HeckeCharacterL.lean`, with its private `localWeightedFEPair` replaced by the public
`weightedMellinFEPair` (same `f`, `f₀`).  New here: the statement on all of `ℂ` and the order bound
(`orderLE_weightedMellinFEPair_Λ₀_half`).
-/

open Complex Filter IsDedekindDomain MeasureTheory NumberField NumberField.InfinitePlace
  NumberField.InfinitePlace.Completion NumberField.mixedEmbedding
  NumberField.mixedEmbedding.fundamentalCone NumberField.Units Set Submodule
  TauCeti TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
  TauCeti.NumberField.mixedEmbedding TauCeti.LFunctions Topology
open scoped BigOperators ComplexOrder NumberField Pointwise nonZeroDivisors

namespace ManinKP.Kai

noncomputable section

attribute [local instance] Classical.propDecidable

variable {K : Type*} [Field K] [NumberField K]

theorem absNorm_pos_nz (J : (Ideal (𝓞 K))⁰) : 0 < Ideal.absNorm (J : Ideal (𝓞 K)) :=
  Nat.pos_of_ne_zero ((Ideal.absNorm_eq_zero_iff (I := (J : Ideal (𝓞 K)))).not.mpr
    (nonZeroDivisors.coe_ne_zero J))

/-! ### 1. Ideal-class decomposition and analytic continuation -/

/-- Every ideal class in `ClassGroup (𝓞 K)` has an integral ideal representative coprime to
`χ.finiteConductor`. -/
theorem exists_rep_coprime (χ : HeckeCharacter K) (c : ClassGroup (𝓞 K)) :
    ∃ J : (Ideal (𝓞 K))⁰, (finiteConductorModulus χ).IsCoprimeTo (J : Ideal (𝓞 K)) ∧
      ClassGroup.mk0 J = c := by
  obtain ⟨r, rfl⟩ := rayClassToClassGroup_surjective (finiteConductorModulus χ) c
  obtain ⟨J, rfl⟩ := idealClass_surjective (finiteConductorModulus χ) r
  have hcop : (finiteConductorModulus χ).IsCoprimeTo (J : Ideal (𝓞 K)) :=
    Modulus.mem_integralIdealsPrimeTo.mp J.2
  refine ⟨⟨J.1, mem_nonZeroDivisors_of_ne_zero (Modulus.isCoprimeTo_iff.mp hcop).1⟩, hcop, ?_⟩
  rw [idealClass_apply, rayClassToClassGroup_rayClassMk, ← ClassGroup.mk_mk0 (K := K)]
  congr 1

theorem orderLE_id : TauCeti.OrderLE (fun s : ℂ ↦ s) 1 :=
  (TauCeti.orderLE_zero_of_isBigO_pow (n := 1)
    (by simp only [pow_one]; exact Asymptotics.isBigO_refl _ _)).mono zero_le_one

/-- **Entire continuation of order `≤ 1`** of `s (s - 1) γ(s) L(s, χ)` for a normalised unitary
Hecke character with arbitrary infinity type. -/
theorem exists_entire_orderLE_one_completedHecke
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) (havg : heckeAvgImShift χ = 0) :
    ∃ Ξ : ℂ → ℂ, Differentiable ℂ Ξ ∧ TauCeti.OrderLE Ξ 1 ∧
      ∀ s : ℂ, 1 < s.re →
        Ξ s = s * (s - 1) *
          (heckeGammaFactor (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ) s *
            LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction) s) := by
  set p := heckeRealParity χ
  set m := heckeComplexFreq χ
  set v := heckeImagExp χ
  have hv_sum : ∑ w : InfinitePlace K, (mult w : ℝ) * v w = 0 :=
    sum_mult_heckeImagExp_eq_zero χ
  set D := unitFundamentalDomain K
  have hD : IsUnitFundamentalDomain K D := isUnitFundamentalDomain_unitFundamentalDomain
  choose J hJ_cop hJ_cls using fun c : ClassGroup (𝓞 K) ↦ exists_rep_coprime χ c⁻¹
  set 𝔣0 : (Ideal (𝓞 K))⁰ := ⟨χ.finiteConductor,
    mem_nonZeroDivisors_of_ne_zero χ.finiteConductor_ne_bot⟩
  let M (c : ClassGroup (𝓞 K)) : Submodule ℤ (mixedSpace K) :=
    idealLattice K (FractionalIdeal.mk0 K (J c))
  let L (c : ClassGroup (𝓞 K)) : Submodule ℤ (mixedSpace K) :=
    idealLattice K (FractionalIdeal.mk0 K (J c * 𝔣0))
  have hLM (c : ClassGroup (𝓞 K)) : L c ≤ M c := idealLattice_mul_le (J c) 𝔣0
  have hfinQ (c : ClassGroup (𝓞 K)) :
      Finite (M c ⧸ (L c).comap (M c).subtype) := by
    have hfin_q : Finite (𝓞 K ⧸ χ.finiteConductor) :=
      Ring.HasFiniteQuotients.finiteQuotient χ.finiteConductor_ne_bot
    exact Finite.of_equiv (𝓞 K ⧸ χ.finiteConductor)
      (latticeQuotientEquivQuotient χ (J c) (hJ_cop c)).symm.toEquiv
  let instF (c : ClassGroup (𝓞 K)) : Fintype (M c ⧸ (L c).comap (M c).subtype) :=
    Fintype.ofFinite _
  let fePair (c : ClassGroup (𝓞 K)) : WeakFEPair ℂ :=
    weightedMellinFEPair p m v hv_sum hD (hLM c) (finiteCondLatticeWeight_add_mem χ (J c))
  let classCoeff (c : ClassGroup (𝓞 K)) : ℂ :=
    ((χ.idealCharacter ⟨FractionalIdeal.mk0 K (J c), coe_mk0_mem_idealsPrimeTo (hJ_cop c)⟩)⁻¹ : ℂˣ)
  let Ψ (c : ClassGroup (𝓞 K)) (s : ℂ) : ℂ :=
    s * (s - 1) * (fePair c).Λ₀ (s / 2) - 2 * (s - 1) * (fePair c).f₀ + 2 * s * (fePair c).g₀
  let num (s : ℂ) : ℂ :=
    ∑ c : ClassGroup (𝓞 K),
      classCoeff c * ((Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ s) * Ψ c s
  let den (s : ℂ) : ℂ := (torsionOrder K : ℂ) * heckeGammaFactor p m v s
  have ht0 : (torsionOrder K : ℂ) ≠ 0 := by
    have hpos : 0 < torsionOrder K := by
      rw [torsionOrder]; exact Nat.card_pos
    exact Nat.cast_ne_zero.mpr hpos.ne'
  have hN0 (c : ClassGroup (𝓞 K)) : (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (absNorm_pos_nz (J c)).ne'
  refine ⟨fun s ↦ (torsionOrder K : ℂ)⁻¹ * num s, ?_, ?_, ?_⟩
  · -- entire
    have hΛ (c : ClassGroup (𝓞 K)) : Differentiable ℂ (fun z : ℂ ↦ (fePair c).Λ₀ (z / 2)) :=
      (fePair c).differentiable_Λ₀.comp (differentiable_id.div_const 2)
    have hΨ (c : ClassGroup (𝓞 K)) : Differentiable ℂ (Ψ c) :=
      (((differentiable_id.mul (differentiable_id.sub_const 1)).mul (hΛ c)).sub
        (((differentiable_const (2 : ℂ)).mul (differentiable_id.sub_const 1)).mul_const _)).add
        (((differentiable_const (2 : ℂ)).mul differentiable_id).mul_const _)
    have hcpow (c : ClassGroup (𝓞 K)) :
        Differentiable ℂ (fun z : ℂ ↦ (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ z) :=
      differentiable_id.const_cpow (Or.inl (hN0 c))
    have hnum : Differentiable ℂ num :=
      Differentiable.fun_sum fun c _ ↦ ((differentiable_const _).mul (hcpow c)).mul (hΨ c)
    exact (differentiable_const _).mul hnum
  · -- order `≤ 1`
    have hs1 : TauCeti.OrderLE (fun s : ℂ ↦ s - 1) 1 :=
      orderLE_id.sub (TauCeti.orderLE_const 1 1)
    have hΛ (c : ClassGroup (𝓞 K)) :
        TauCeti.OrderLE (fun z : ℂ ↦ (fePair c).Λ₀ (z / 2)) 1 :=
      orderLE_weightedMellinFEPair_Λ₀_half p m v hv_sum hD (hLM c)
        (finiteCondLatticeWeight_add_mem χ (J c))
    have hΨ (c : ClassGroup (𝓞 K)) : TauCeti.OrderLE (Ψ c) 1 :=
      (((orderLE_id.mul hs1).mul (hΛ c)).sub
        (((TauCeti.orderLE_const 2 1).mul hs1).mul (TauCeti.orderLE_const _ 1))).add
        (((TauCeti.orderLE_const 2 1).mul orderLE_id).mul (TauCeti.orderLE_const _ 1))
    have hcpow (c : ClassGroup (𝓞 K)) :
        TauCeti.OrderLE (fun z : ℂ ↦ (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ z) 1 := by
      have hfun : (fun z : ℂ ↦ (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ z) =
          fun z : ℂ ↦ Complex.exp (Complex.log (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) * z) :=
        funext fun z ↦ Complex.cpow_def_of_ne_zero (hN0 c) z
      rw [hfun]
      exact TauCeti.orderLE_cexp_mul _
    have hnum : TauCeti.OrderLE num 1 :=
      TauCeti.OrderLE.sum fun c _ ↦
        ((TauCeti.orderLE_const (classCoeff c) 1).mul (hcpow c)).mul (hΨ c)
    exact hnum.const_mul _
  · -- the identity on `1 < Re s`
    intro s hs
    change (torsionOrder K : ℂ)⁻¹ * num s = _
    have hs0 : 0 < s.re := zero_lt_one.trans hs
    have hs_ne0 : s ≠ 0 := fun h ↦ by simp [h] at hs0
    have hs_ne1 : s ≠ 1 := fun h ↦ by simp [h] at hs
    have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs_ne1
    have h1s : (1 / 2 : ℂ) - s / 2 ≠ 0 := by
      intro h
      apply hs_ne1
      linear_combination -2 * h
    have e2 : (1 : ℂ) / (1 / 2 - s / 2) = -2 / (s - 1) := by
      rw [div_eq_div_iff h1s hs1']
      ring
    have e3 : s * (2 / s) = 2 := by
      rw [mul_div_assoc', mul_div_cancel_left₀ _ hs_ne0]
    have e4 : (s - 1) * (-2 / (s - 1)) = -2 := by
      rw [mul_div_assoc', mul_div_cancel_left₀ _ hs1']
    have key : ∀ a f g : ℂ, s * (s - 1) * a - 2 * (s - 1) * f + 2 * s * g =
        s * (s - 1) * (a - 1 / (s / 2) * f - 1 / ((1 : ℂ) / 2 - s / 2) * g) := by
      intro a f g
      rw [one_div_div, e2]
      linear_combination (s - 1) * f * e3 + s * g * e4
    have hΦ_eq (c : ClassGroup (𝓞 K)) :
        Ψ c s = s * (s - 1) * mellin (fun u : ℝ ↦ (fePair c).f u - (fePair c).f₀) (s / 2) := by
      have hhalf : (fePair c).k < (s / 2).re := by
        change (1 / 2 : ℝ) < (s / 2).re
        rw [Complex.div_ofNat_re]; linarith
      have hm := ((fePair c).hasMellin hhalf).2
      have hε : (fePair c).ε = 1 := rfl
      have hk : (fePair c).k = 1 / 2 := rfl
      rw [hm]
      simp only [WeakFEPair.Λ, hε, hk, smul_eq_mul]
      push_cast
      exact key _ _ _
    have hunfold (c : ClassGroup (𝓞 K)) :
        classCoeff c * ((Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ s) *
          mellin (fun u : ℝ ↦ (fePair c).f u - (fePair c).f₀) (s / 2) =
        den s * ∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c},
          (unitaryHeckeWeight χ hχ).1 (𝔟 : Ideal (𝓞 K)) *
            (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s) := by
      have hm_eq := mellin_weightedMellinKernel_sub_const p m v hv_sum hD (J c)
        zero_le_one (norm_finiteCondLatticeWeight_le_one hχ (J c))
        (finiteCondLatticeWeight_unit_compat hχ havg (J c)) hs
      have hfe_f : (fun u : ℝ ↦ (fePair c).f u - (fePair c).f₀) =
          fun u : ℝ ↦ weightedMellinKernel p m v D (M c) (finiteCondLatticeWeight χ (J c)) u -
            weightedMellinConst p m v D (M c) (finiteCondLatticeWeight χ (J c)) := rfl
      rw [hfe_f, hm_eq]
      have ha_val (a : idealSet K (J c)) :
          finiteCondLatticeWeight χ (J c) ⟨a.1, a.2.2⟩ * archChar p m v a.1 =
            (unitaryHeckeWeight χ hχ).1 ((idealSetEquivPrincipal K (J c) a).1 : Ideal (𝓞 K)) := by
        set x0 : 𝓞 K := idealLatticePreimage (J c) ⟨a.1, a.2.2⟩
        have hx0 := idealLatticePreimage_spec (J c) ⟨a.1, a.2.2⟩
        have hI_eq : ((idealSetEquivPrincipal K (J c) a).1 : Ideal (𝓞 K)) = Ideal.span {x0} :=
          idealSetEquivPrincipal_apply_fst a hx0.2
        have hx0_ne : x0 ≠ 0 := by
          intro h0
          have hbot : ((idealSetEquivPrincipal K (J c) a).1 : Ideal (𝓞 K)) = ⊥ := by
            rw [hI_eq, h0, Ideal.span_singleton_eq_bot]
          exact nonZeroDivisors.ne_zero (idealSetEquivPrincipal K (J c) a).1.1.2 hbot
        rw [finiteCondLatticeWeight_eq χ (J c) ⟨a.1, a.2.2⟩ hx0.2, hI_eq]
        have hcop_iff : (finiteConductorModulus χ).IsCoprimeTo (Ideal.span ({x0} : Set (𝓞 K))) ↔
            ∀ v ∈ (finiteConductorModulus χ).support, x0 ∉ v.asIdeal := by
          rw [Modulus.isCoprimeTo_iff]
          constructor
          · intro h v hv hmem
            exact h.2 v hv
              (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem v.asIdeal).mpr hmem))
          · intro h
            refine ⟨by simpa [Ideal.span_singleton_eq_bot] using hx0_ne, fun v hv hdvd ↦ ?_⟩
            exact h v hv ((Ideal.span_singleton_le_iff_mem v.asIdeal).mp (Ideal.le_of_dvd hdvd))
        by_cases hcop : (finiteConductorModulus χ).IsCoprimeTo (Ideal.span ({x0} : Set (𝓞 K)))
        · have hx0K : (x0 : K) ≠ 0 := by exact_mod_cast hx0_ne
          set xK : Kˣ := Units.mk0 (x0 : K) hx0K
          have hprin : toPrincipalIdeal (𝓞 K) K xK =
              FractionalIdeal.mk0 K ⟨Ideal.span {x0},
                mem_nonZeroDivisors_of_ne_zero (Modulus.isCoprimeTo_iff.mp hcop).1⟩ := by
            apply Units.ext
            rw [coe_toPrincipalIdeal]
            simp [xK]
          have hxK_mem :
              toPrincipalIdeal (𝓞 K) K xK ∈ idealsPrimeTo (finiteConductorModulus χ) := by
            rw [hprin]; exact coe_mk0_mem_idealsPrimeTo hcop
          rw [val_unitaryHeckeWeight, heckeMultiplicativeWeight_apply_of_isCoprimeTo χ hcop,
            finiteCondWeightRing_apply_of_ne_zero χ hx0_ne (hcop_iff.mp hcop), ← hx0.2]
          change _ * archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
              (mixedEmbedding K (xK : K)) = _
          rw [← prod_infiniteComponent_inv_eq_archChar hχ havg xK, ← Units.val_mul,
            ← idealCharacter_apply_toPrincipalIdeal_general χ xK hxK_mem]
          congr 2
          exact Subtype.ext hprin
        · have hnot : ¬ ∀ v ∈ (finiteConductorModulus χ).support, x0 ∉ v.asIdeal :=
            fun h ↦ hcop (hcop_iff.mpr h)
          rw [val_unitaryHeckeWeight, heckeMultiplicativeWeight_apply_of_not_isCoprimeTo χ hcop,
            finiteCondWeightRing_apply_of_not_coprime χ hnot, zero_mul]
      set F_I : {I : (Ideal (𝓞 K))⁰ // (J c : Ideal (𝓞 K)) ∣ I ∧ IsPrincipal (I : Ideal (𝓞 K))} →
          ℂ := fun I ↦ (unitaryHeckeWeight χ hχ).1 (I : Ideal (𝓞 K)) *
            (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-s)
      have hFn : Summable fun I ↦ ‖F_I I‖ := by
        have hbase :=
          ((summable_idealTerm_of_unitary_of_one_lt_re (unitaryHeckeWeight χ hχ) hs).norm).subtype
            (fun I : (Ideal (𝓞 K))⁰ ↦ (J c : Ideal (𝓞 K)) ∣ I ∧ IsPrincipal (I : Ideal (𝓞 K)))
        refine hbase.congr fun I ↦ ?_
        simp only [Function.comp_apply, F_I, idealTerm_def,
          UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
          MultiplicativeIdealWeight.toIdealArithmeticFunction_apply, Complex.cpow_neg,
          div_eq_mul_inv]
      have h1_sum : Summable fun _ : torsion K ↦ ‖(1 : ℂ)‖ := Summable.of_finite
      have htsum_idealSet :
          (∑' a : idealSet K (J c),
            finiteCondLatticeWeight χ (J c) ⟨a.1, a.2.2⟩ * archChar p m v a.1 *
              ((mixedEmbedding.norm a.1 : ℝ) : ℂ) ^ (-s)) =
            (torsionOrder K : ℂ) * ∑' I, F_I I := by
        have hcongr : (∑' a : idealSet K (J c),
            finiteCondLatticeWeight χ (J c) ⟨a.1, a.2.2⟩ * archChar p m v a.1 *
              ((mixedEmbedding.norm a.1 : ℝ) : ℂ) ^ (-s)) =
            ∑' a : idealSet K (J c), F_I (idealSetEquivPrincipal K (J c) a).1 * 1 := by
          refine tsum_congr fun a ↦ ?_
          rw [ha_val a, ← absNorm_idealSetEquivPrincipal_fst a, Complex.ofReal_natCast, mul_one]
        rw [hcongr, (idealSetEquivPrincipal K (J c)).tsum_eq
          (fun q ↦ F_I q.1 * (1 : ℂ)), ← tsum_mul_tsum_of_summable_norm hFn h1_sum]
        rw [tsum_const, torsionOrder, nsmul_eq_mul, mul_one, mul_comm]
      have hclass_iff (𝔟 : (Ideal (𝓞 K))⁰) :
          ClassGroup.mk0 𝔟 = c ↔ IsPrincipal ((𝔟 : Ideal (𝓞 K)) * (J c : Ideal (𝓞 K))) := by
        have h1 : ClassGroup.mk0 𝔟 = c ↔ ClassGroup.mk0 (𝔟 * J c) = 1 := by
          rw [map_mul, hJ_cls c, mul_inv_eq_one]
        rw [h1, ClassGroup.mk0_eq_one_iff]
        rfl
      let e_dvd : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c} ≃
          {I : (Ideal (𝓞 K))⁰ // (J c : Ideal (𝓞 K)) ∣ I ∧ IsPrincipal (I : Ideal (𝓞 K))} :=
        (Equiv.subtypeEquivRight hclass_iff).trans <|
          ((Equiv.dvd (J c)).subtypeEquiv (q := fun I ↦ IsPrincipal (I.1 : Ideal (𝓞 K)))
            fun 𝔟 ↦ by rw [Equiv.dvd_apply, Submonoid.coe_mul, mul_comm]).trans <|
          (Equiv.subtypeSubtypeEquivSubtypeInter (fun I ↦ J c ∣ I)
            fun I : (Ideal (𝓞 K))⁰ ↦ IsPrincipal (I : Ideal (𝓞 K))).trans <|
          Equiv.subtypeEquivRight fun _ ↦ by rw [nonZeroDivisors_dvd_iff_dvd_coe]
      have htsum_dvd : (∑' I, F_I I) =
          (unitaryHeckeWeight χ hχ).1 (J c : Ideal (𝓞 K)) *
            ((Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ (-s)) *
            ∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c},
              (unitaryHeckeWeight χ hχ).1 (𝔟 : Ideal (𝓞 K)) *
                (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s) := by
        rw [← e_dvd.tsum_eq, ← tsum_mul_left]
        refine tsum_congr fun 𝔟 ↦ ?_
        have he_val : ((e_dvd 𝔟).1 : Ideal (𝓞 K)) = (J c : Ideal (𝓞 K)) * (𝔟 : Ideal (𝓞 K)) := rfl
        simp only [F_I, he_val, map_mul, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
        ring
      rw [htsum_idealSet, htsum_dvd]
      have hcoeff_mul : classCoeff c * (unitaryHeckeWeight χ hχ).1 (J c : Ideal (𝓞 K)) = 1 := by
        rw [val_unitaryHeckeWeight, heckeMultiplicativeWeight_apply_of_isCoprimeTo χ (hJ_cop c)]
        dsimp only [classCoeff]
        rw [← Units.val_mul]
        have hinv : (χ.idealCharacter ⟨FractionalIdeal.mk0 K (J c),
            coe_mk0_mem_idealsPrimeTo (hJ_cop c)⟩)⁻¹ *
            χ.idealCharacter ⟨FractionalIdeal.mk0 K ⟨(J c : Ideal (𝓞 K)),
              mem_nonZeroDivisors_of_ne_zero (Modulus.isCoprimeTo_iff.mp (hJ_cop c)).1⟩,
              coe_mk0_mem_idealsPrimeTo (hJ_cop c)⟩ = 1 := inv_mul_cancel _
        rw [hinv, Units.val_one]
      have hN_mul : (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ s *
          (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ (-s) = 1 := by
        have hN0 : (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (absNorm_pos_nz (J c)).ne'
        rw [← Complex.cpow_add _ _ hN0, add_neg_cancel, Complex.cpow_zero]
      dsimp only [den]
      calc classCoeff c * (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ s *
            (heckeGammaFactor p m v s * ((torsionOrder K : ℂ) *
              ((unitaryHeckeWeight χ hχ).1 (J c : Ideal (𝓞 K)) *
                (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ (-s) *
                ∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c},
                  (unitaryHeckeWeight χ hχ).1 (𝔟 : Ideal (𝓞 K)) *
                    (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s))))
          = (classCoeff c * (unitaryHeckeWeight χ hχ).1 (J c : Ideal (𝓞 K))) *
            ((Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ s *
              (Ideal.absNorm (J c : Ideal (𝓞 K)) : ℂ) ^ (-s)) *
            ((torsionOrder K : ℂ) * heckeGammaFactor p m v s *
              ∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c},
                (unitaryHeckeWeight χ hχ).1 (𝔟 : Ideal (𝓞 K)) *
                  (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s)) := by ring
        _ = (torsionOrder K : ℂ) * heckeGammaFactor p m v s *
              ∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c},
                (unitaryHeckeWeight χ hχ).1 (𝔟 : Ideal (𝓞 K)) *
                  (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s) := by
            rw [hcoeff_mul, hN_mul, one_mul, one_mul]
    have hL_eq : LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction) s =
        ∑ c : ClassGroup (𝓞 K),
          ∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c},
            (unitaryHeckeWeight χ hχ).1 (𝔟 : Ideal (𝓞 K)) *
              (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s) := by
      have hsum_all := summable_idealTerm_of_unitary_of_one_lt_re (unitaryHeckeWeight χ hχ) hs
      rw [LSeries_normCoeff K hsum_all]
      let e_fib : (Σ c : ClassGroup (𝓞 K), {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c}) ≃
          (Ideal (𝓞 K))⁰ := Equiv.sigmaFiberEquiv ClassGroup.mk0
      rw [← e_fib.tsum_eq]
      have hsum_sig := e_fib.summable_iff.mpr hsum_all
      change (∑' p : (Σ c : ClassGroup (𝓞 K), {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c}),
          (idealTerm K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction s ∘ e_fib) p) = _
      rw [Summable.tsum_sigma' (fun c ↦ hsum_sig.comp_injective sigma_mk_injective) hsum_sig,
        tsum_fintype]
      refine Finset.sum_congr rfl fun c _ ↦ tsum_congr fun 𝔟 ↦ ?_
      simp [e_fib, idealTerm_def, Complex.cpow_neg, div_eq_mul_inv]
    have hnum_eq : num s = s * (s - 1) * den s *
        ∑ c : ClassGroup (𝓞 K),
          ∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c},
            (unitaryHeckeWeight χ hχ).1 (𝔟 : Ideal (𝓞 K)) *
              (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [hΦ_eq c]
      have := hunfold c
      linear_combination s * (s - 1) * this
    rw [hnum_eq, hL_eq, inv_mul_eq_div, div_eq_iff ht0]
    dsimp only [den]
    ring

end

end ManinKP.Kai
