module

public import Mathproof.Manin72Full.Kai.GrossenLClass

import all PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.GrossencharacterMellin
import all TauCeti.RingTheory.DedekindDomain.Ideal.Away
import all Mathlib.Data.Real.Basic
@[expose] public section

/-!
# The entire function `Ξ_χ` of a Grössencharacter as a definition  (lane F16)

F7's `exists_entire_orderLE_one_completedHecke` (`GrossenLClass.lean`) is existential.  Here the
same construction is a `def`:

`heckeXi χ s = w⁻¹ Σ_c classCoeff(J_c) · N(J_c)^s · Ψ_c(s)`,
`Ψ_c(s) = s (s - 1) Λ₀_c(s/2) - 2 (s - 1) f₀_c + 2 s g₀_c`,

with `J_c = heckeClassRep χ c` an integral ideal prime to the conductor in the class `c⁻¹`, and
`heckeFEPair χ J hJ` the Mellin pair of the theta kernel on `σ(J)` with weight
`finiteCondLatticeWeight χ J`, defined for EVERY `J` prime to the conductor.  The per-class
unfolding `heckeClass_unfold` is stated for an arbitrary such `J` (needed for the functional
equation).  The unfolding blocks are PaperLib's (google-deepmind/formal-papers @73c76b4,
`HeckeAnalytic/HeckeCharacterL.lean`, proof of `exists_analyticOnNhd_sub_one_mul_LSeries_normalized`),
as in F7's file.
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

theorem absNorm_pos_nzd (J : (Ideal (𝓞 K))⁰) : 0 < Ideal.absNorm (J : Ideal (𝓞 K)) :=
  Nat.pos_of_ne_zero ((Ideal.absNorm_eq_zero_iff (I := (J : Ideal (𝓞 K)))).not.mpr
    (nonZeroDivisors.coe_ne_zero J))

/-- Every ideal class has an integral representative prime to `χ.finiteConductor`. -/
theorem exists_classRep_coprime (χ : HeckeCharacter K) (c : ClassGroup (𝓞 K)) :
    ∃ J : (Ideal (𝓞 K))⁰, (finiteConductorModulus χ).IsCoprimeTo (J : Ideal (𝓞 K)) ∧
      ClassGroup.mk0 J = c := by
  obtain ⟨r, rfl⟩ := rayClassToClassGroup_surjective (finiteConductorModulus χ) c
  obtain ⟨J, rfl⟩ := idealClass_surjective (finiteConductorModulus χ) r
  have hcop : (finiteConductorModulus χ).IsCoprimeTo (J : Ideal (𝓞 K)) :=
    Modulus.mem_integralIdealsPrimeTo.mp J.2
  refine ⟨⟨J.1, mem_nonZeroDivisors_of_ne_zero (Modulus.isCoprimeTo_iff.mp hcop).1⟩, hcop, ?_⟩
  rw [idealClass_apply, rayClassToClassGroup_rayClassMk, ← ClassGroup.mk_mk0 (K := K)]
  congr 1

/-- The chosen integral representative, prime to the conductor, of the class `c⁻¹`. -/
def heckeClassRep (χ : HeckeCharacter K) (c : ClassGroup (𝓞 K)) : (Ideal (𝓞 K))⁰ :=
  Classical.choose (exists_classRep_coprime χ c⁻¹)

theorem heckeClassRep_coprime (χ : HeckeCharacter K) (c : ClassGroup (𝓞 K)) :
    (finiteConductorModulus χ).IsCoprimeTo (heckeClassRep χ c : Ideal (𝓞 K)) :=
  (Classical.choose_spec (exists_classRep_coprime χ c⁻¹)).1

theorem heckeClassRep_class (χ : HeckeCharacter K) (c : ClassGroup (𝓞 K)) :
    ClassGroup.mk0 (heckeClassRep χ c) = c⁻¹ :=
  (Classical.choose_spec (exists_classRep_coprime χ c⁻¹)).2

/-- The finite conductor as a nonzero ideal. -/
abbrev heckeCond0 (χ : HeckeCharacter K) : (Ideal (𝓞 K))⁰ :=
  ⟨χ.finiteConductor, mem_nonZeroDivisors_of_ne_zero χ.finiteConductor_ne_bot⟩

/-- Finiteness of `σ(J) / σ(J𝔣)`. -/
@[instance_reducible] def heckeQuotFintype (χ : HeckeCharacter K) (J : (Ideal (𝓞 K))⁰)
    (hJ : (finiteConductorModulus χ).IsCoprimeTo (J : Ideal (𝓞 K))) :
    Fintype (idealLattice K (FractionalIdeal.mk0 K J) ⧸
      (idealLattice K (FractionalIdeal.mk0 K (J * heckeCond0 χ))).comap
        (idealLattice K (FractionalIdeal.mk0 K J)).subtype) :=
  haveI : Finite (𝓞 K ⧸ χ.finiteConductor) :=
    Ring.HasFiniteQuotients.finiteQuotient χ.finiteConductor_ne_bot
  haveI : Finite (idealLattice K (FractionalIdeal.mk0 K J) ⧸
      (idealLattice K (FractionalIdeal.mk0 K (J * heckeCond0 χ))).comap
        (idealLattice K (FractionalIdeal.mk0 K J)).subtype) :=
    Finite.of_equiv (𝓞 K ⧸ χ.finiteConductor) (latticeQuotientEquivQuotient χ J hJ).symm.toEquiv
  Fintype.ofFinite _

/-- The Mellin pair of the class of `J`: theta kernel on `σ(J)` with the finite-part weight of
`χ`, period lattice `σ(J𝔣)`. -/
def heckeFEPair (χ : HeckeCharacter K) (J : (Ideal (𝓞 K))⁰)
    (hJ : (finiteConductorModulus χ).IsCoprimeTo (J : Ideal (𝓞 K))) : WeakFEPair ℂ :=
  letI := heckeQuotFintype χ J hJ
  weightedMellinFEPair (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
    (sum_mult_heckeImagExp_eq_zero χ)
    (isUnitFundamentalDomain_unitFundamentalDomain (K := K))
    (idealLattice_mul_le J (heckeCond0 χ)) (finiteCondLatticeWeight_add_mem χ J)

/-- `χ(J)⁻¹`. -/
def heckeClassCoeff (χ : HeckeCharacter K) (J : (Ideal (𝓞 K))⁰)
    (hJ : (finiteConductorModulus χ).IsCoprimeTo (J : Ideal (𝓞 K))) : ℂ :=
  ((χ.idealCharacter ⟨FractionalIdeal.mk0 K J, coe_mk0_mem_idealsPrimeTo hJ⟩)⁻¹ : ℂˣ)

/-- `s (s - 1) Λ(s/2)` of a Mellin pair of weight `1/2`, as an entire function. -/
def heckePsi (P : WeakFEPair ℂ) (s : ℂ) : ℂ :=
  s * (s - 1) * P.Λ₀ (s / 2) - 2 * (s - 1) * P.f₀ + 2 * s * P.g₀

/-- **The entire function `Ξ_χ`**; equal to `s (s - 1) γ(s) L(s, χ)` on `Re s > 1`
(`heckeXi_eq`). -/
def heckeXi (χ : HeckeCharacter K) (s : ℂ) : ℂ :=
  (torsionOrder K : ℂ)⁻¹ * ∑ c : ClassGroup (𝓞 K),
    heckeClassCoeff χ (heckeClassRep χ c) (heckeClassRep_coprime χ c) *
      ((Ideal.absNorm (heckeClassRep χ c : Ideal (𝓞 K)) : ℂ) ^ s) *
      heckePsi (heckeFEPair χ (heckeClassRep χ c) (heckeClassRep_coprime χ c)) s

/-- The partial Dirichlet series of `χ` over the integral ideals of the class `c`. -/
def heckeClassL (χ : HeckeCharacter K) (hχ : χ.shift = 0) (c : ClassGroup (𝓞 K)) (s : ℂ) : ℂ :=
  ∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c},
    (unitaryHeckeWeight χ hχ).1 (𝔟 : Ideal (𝓞 K)) *
      (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s)

theorem differentiable_heckePsi (P : WeakFEPair ℂ) : Differentiable ℂ (heckePsi P) := by
  have hΛ : Differentiable ℂ (fun z : ℂ ↦ P.Λ₀ (z / 2)) :=
    P.differentiable_Λ₀.comp (differentiable_id.div_const 2)
  exact (((differentiable_id.mul (differentiable_id.sub_const 1)).mul hΛ).sub
    (((differentiable_const (2 : ℂ)).mul (differentiable_id.sub_const 1)).mul_const _)).add
    (((differentiable_const (2 : ℂ)).mul differentiable_id).mul_const _)

theorem orderLE_id' : TauCeti.OrderLE (fun s : ℂ ↦ s) 1 :=
  (TauCeti.orderLE_zero_of_isBigO_pow (n := 1)
    (by simp only [pow_one]; exact Asymptotics.isBigO_refl _ _)).mono zero_le_one

theorem orderLE_heckePsi_heckeFEPair (χ : HeckeCharacter K) (J : (Ideal (𝓞 K))⁰)
    (hJ : (finiteConductorModulus χ).IsCoprimeTo (J : Ideal (𝓞 K))) :
    TauCeti.OrderLE (heckePsi (heckeFEPair χ J hJ)) 1 := by
  let _ := heckeQuotFintype χ J hJ
  have hs1 : TauCeti.OrderLE (fun s : ℂ ↦ s - 1) 1 :=
    orderLE_id'.sub (TauCeti.orderLE_const 1 1)
  have hΛ : TauCeti.OrderLE (fun z : ℂ ↦ (heckeFEPair χ J hJ).Λ₀ (z / 2)) 1 :=
    orderLE_weightedMellinFEPair_Λ₀_half (heckeRealParity χ) (heckeComplexFreq χ)
      (heckeImagExp χ) (sum_mult_heckeImagExp_eq_zero χ)
      (isUnitFundamentalDomain_unitFundamentalDomain (K := K))
      (idealLattice_mul_le J (heckeCond0 χ)) (finiteCondLatticeWeight_add_mem χ J)
  exact (((orderLE_id'.mul hs1).mul hΛ).sub
    (((TauCeti.orderLE_const 2 1).mul hs1).mul (TauCeti.orderLE_const _ 1))).add
    (((TauCeti.orderLE_const 2 1).mul orderLE_id').mul (TauCeti.orderLE_const _ 1))

theorem differentiable_heckeXi (χ : HeckeCharacter K) : Differentiable ℂ (heckeXi χ) := by
  have hcpow (c : ClassGroup (𝓞 K)) : Differentiable ℂ
      (fun z : ℂ ↦ (Ideal.absNorm (heckeClassRep χ c : Ideal (𝓞 K)) : ℂ) ^ z) :=
    differentiable_id.const_cpow
      (Or.inl (Nat.cast_ne_zero.mpr (absNorm_pos_nzd (heckeClassRep χ c)).ne'))
  exact (differentiable_const _).mul
    (Differentiable.fun_sum fun c _ ↦
      ((differentiable_const _).mul (hcpow c)).mul (differentiable_heckePsi _))

theorem orderLE_heckeXi (χ : HeckeCharacter K) : TauCeti.OrderLE (heckeXi χ) 1 := by
  have hcpow (c : ClassGroup (𝓞 K)) : TauCeti.OrderLE
      (fun z : ℂ ↦ (Ideal.absNorm (heckeClassRep χ c : Ideal (𝓞 K)) : ℂ) ^ z) 1 := by
    have hfun : (fun z : ℂ ↦ (Ideal.absNorm (heckeClassRep χ c : Ideal (𝓞 K)) : ℂ) ^ z) =
        fun z : ℂ ↦ Complex.exp
          (Complex.log (Ideal.absNorm (heckeClassRep χ c : Ideal (𝓞 K)) : ℂ) * z) :=
      funext fun z ↦ Complex.cpow_def_of_ne_zero
        (Nat.cast_ne_zero.mpr (absNorm_pos_nzd (heckeClassRep χ c)).ne') z
    rw [hfun]
    exact TauCeti.orderLE_cexp_mul _
  have hnum : TauCeti.OrderLE (fun s : ℂ ↦ ∑ c : ClassGroup (𝓞 K),
      heckeClassCoeff χ (heckeClassRep χ c) (heckeClassRep_coprime χ c) *
        ((Ideal.absNorm (heckeClassRep χ c : Ideal (𝓞 K)) : ℂ) ^ s) *
        heckePsi (heckeFEPair χ (heckeClassRep χ c) (heckeClassRep_coprime χ c)) s) 1 :=
    TauCeti.OrderLE.sum fun c _ ↦
      ((TauCeti.orderLE_const _ 1).mul (hcpow c)).mul (orderLE_heckePsi_heckeFEPair χ _ _)
  exact hnum.const_mul _

/-- On `Re s > 1`, `Ψ(s) = s (s - 1) · mellin (f - f₀) (s/2)`. -/
theorem heckePsi_eq_mellin (P : WeakFEPair ℂ) (hk : P.k = 1 / 2) (hε : P.ε = 1) {s : ℂ}
    (hs : 1 < s.re) :
    heckePsi P s = s * (s - 1) * mellin (fun u : ℝ ↦ P.f u - P.f₀) (s / 2) := by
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
  have hhalf : P.k < (s / 2).re := by
    rw [hk, Complex.div_ofNat_re]; linarith
  have hm := (P.hasMellin hhalf).2
  rw [hm, heckePsi]
  simp only [WeakFEPair.Λ, hε, hk, smul_eq_mul]
  push_cast
  exact key _ _ _

/-- **Per-class unfolding** for an arbitrary integral `J` prime to the conductor, in the class
`c⁻¹` (PaperLib's `hunfold` block). -/
theorem heckeClass_unfold {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (havg : heckeAvgImShift χ = 0) (J : (Ideal (𝓞 K))⁰)
    (hJ : (finiteConductorModulus χ).IsCoprimeTo (J : Ideal (𝓞 K)))
    (c : ClassGroup (𝓞 K)) (hc : ClassGroup.mk0 J = c⁻¹) {s : ℂ} (hs : 1 < s.re) :
    heckeClassCoeff χ J hJ * ((Ideal.absNorm (J : Ideal (𝓞 K)) : ℂ) ^ s) *
        mellin (fun u : ℝ ↦ (heckeFEPair χ J hJ).f u - (heckeFEPair χ J hJ).f₀) (s / 2) =
      (torsionOrder K : ℂ) *
        heckeGammaFactor (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ) s *
        heckeClassL χ hχ c s := by
  set p := heckeRealParity χ
  set m := heckeComplexFreq χ
  set v := heckeImagExp χ
  have hv_sum : ∑ w : InfinitePlace K, (mult w : ℝ) * v w = 0 :=
    sum_mult_heckeImagExp_eq_zero χ
  have hD : IsUnitFundamentalDomain K (unitFundamentalDomain K) :=
    isUnitFundamentalDomain_unitFundamentalDomain
  have hm_eq := mellin_weightedMellinKernel_sub_const p m v hv_sum hD J
    zero_le_one (norm_finiteCondLatticeWeight_le_one hχ J)
    (finiteCondLatticeWeight_unit_compat hχ havg J) hs
  have hfe_f : (fun u : ℝ ↦ (heckeFEPair χ J hJ).f u - (heckeFEPair χ J hJ).f₀) =
      fun u : ℝ ↦ weightedMellinKernel p m v (unitFundamentalDomain K)
          (idealLattice K (FractionalIdeal.mk0 K J)) (finiteCondLatticeWeight χ J) u -
        weightedMellinConst p m v (unitFundamentalDomain K)
          (idealLattice K (FractionalIdeal.mk0 K J)) (finiteCondLatticeWeight χ J) := rfl
  rw [hfe_f, hm_eq]
  have ha_val (a : idealSet K J) :
      finiteCondLatticeWeight χ J ⟨a.1, a.2.2⟩ * archChar p m v a.1 =
        (unitaryHeckeWeight χ hχ).1 ((idealSetEquivPrincipal K J a).1 : Ideal (𝓞 K)) := by
    set x0 : 𝓞 K := idealLatticePreimage J ⟨a.1, a.2.2⟩
    have hx0 := idealLatticePreimage_spec J ⟨a.1, a.2.2⟩
    have hI_eq : ((idealSetEquivPrincipal K J a).1 : Ideal (𝓞 K)) = Ideal.span {x0} :=
      idealSetEquivPrincipal_apply_fst a hx0.2
    have hx0_ne : x0 ≠ 0 := by
      intro h0
      have hbot : ((idealSetEquivPrincipal K J a).1 : Ideal (𝓞 K)) = ⊥ := by
        rw [hI_eq, h0, Ideal.span_singleton_eq_bot]
      exact nonZeroDivisors.ne_zero (idealSetEquivPrincipal K J a).1.1.2 hbot
    rw [finiteCondLatticeWeight_eq χ J ⟨a.1, a.2.2⟩ hx0.2, hI_eq]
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
  set F_I : {I : (Ideal (𝓞 K))⁰ // (J : Ideal (𝓞 K)) ∣ I ∧ IsPrincipal (I : Ideal (𝓞 K))} →
      ℂ := fun I ↦ (unitaryHeckeWeight χ hχ).1 (I : Ideal (𝓞 K)) *
        (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-s)
  have hFn : Summable fun I ↦ ‖F_I I‖ := by
    have hbase :=
      ((summable_idealTerm_of_unitary_of_one_lt_re (unitaryHeckeWeight χ hχ) hs).norm).subtype
        (fun I : (Ideal (𝓞 K))⁰ ↦ (J : Ideal (𝓞 K)) ∣ I ∧ IsPrincipal (I : Ideal (𝓞 K)))
    refine hbase.congr fun I ↦ ?_
    simp only [Function.comp_apply, F_I, idealTerm_def,
      UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
      MultiplicativeIdealWeight.toIdealArithmeticFunction_apply, Complex.cpow_neg,
      div_eq_mul_inv]
  have h1_sum : Summable fun _ : torsion K ↦ ‖(1 : ℂ)‖ := Summable.of_finite
  have htsum_idealSet :
      (∑' a : idealSet K J,
        finiteCondLatticeWeight χ J ⟨a.1, a.2.2⟩ * archChar p m v a.1 *
          ((mixedEmbedding.norm a.1 : ℝ) : ℂ) ^ (-s)) =
        (torsionOrder K : ℂ) * ∑' I, F_I I := by
    have hcongr : (∑' a : idealSet K J,
        finiteCondLatticeWeight χ J ⟨a.1, a.2.2⟩ * archChar p m v a.1 *
          ((mixedEmbedding.norm a.1 : ℝ) : ℂ) ^ (-s)) =
        ∑' a : idealSet K J, F_I (idealSetEquivPrincipal K J a).1 * 1 := by
      refine tsum_congr fun a ↦ ?_
      rw [ha_val a, ← absNorm_idealSetEquivPrincipal_fst a, Complex.ofReal_natCast, mul_one]
    rw [hcongr, (idealSetEquivPrincipal K J).tsum_eq
      (fun q ↦ F_I q.1 * (1 : ℂ)), ← tsum_mul_tsum_of_summable_norm hFn h1_sum]
    rw [tsum_const, torsionOrder, nsmul_eq_mul, mul_one, mul_comm]
  have hclass_iff (𝔟 : (Ideal (𝓞 K))⁰) :
      ClassGroup.mk0 𝔟 = c ↔ IsPrincipal ((𝔟 : Ideal (𝓞 K)) * (J : Ideal (𝓞 K))) := by
    have h1 : ClassGroup.mk0 𝔟 = c ↔ ClassGroup.mk0 (𝔟 * J) = 1 := by
      rw [map_mul, hc, mul_inv_eq_one]
    rw [h1, ClassGroup.mk0_eq_one_iff]
    rfl
  let e_dvd : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c} ≃
      {I : (Ideal (𝓞 K))⁰ // (J : Ideal (𝓞 K)) ∣ I ∧ IsPrincipal (I : Ideal (𝓞 K))} :=
    (Equiv.subtypeEquivRight hclass_iff).trans <|
      ((Equiv.dvd J).subtypeEquiv (q := fun I ↦ IsPrincipal (I.1 : Ideal (𝓞 K)))
        fun 𝔟 ↦ by rw [Equiv.dvd_apply, Submonoid.coe_mul, mul_comm]).trans <|
      (Equiv.subtypeSubtypeEquivSubtypeInter (fun I ↦ J ∣ I)
        fun I : (Ideal (𝓞 K))⁰ ↦ IsPrincipal (I : Ideal (𝓞 K))).trans <|
      Equiv.subtypeEquivRight fun _ ↦ by rw [nonZeroDivisors_dvd_iff_dvd_coe]
  have htsum_dvd : (∑' I, F_I I) =
      (unitaryHeckeWeight χ hχ).1 (J : Ideal (𝓞 K)) *
        ((Ideal.absNorm (J : Ideal (𝓞 K)) : ℂ) ^ (-s)) * heckeClassL χ hχ c s := by
    rw [heckeClassL, ← e_dvd.tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun 𝔟 ↦ ?_
    have he_val : ((e_dvd 𝔟).1 : Ideal (𝓞 K)) = (J : Ideal (𝓞 K)) * (𝔟 : Ideal (𝓞 K)) := rfl
    simp only [F_I, he_val, map_mul, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
    ring
  rw [htsum_idealSet, htsum_dvd]
  have hcoeff_mul : heckeClassCoeff χ J hJ * (unitaryHeckeWeight χ hχ).1 (J : Ideal (𝓞 K)) = 1 := by
    rw [val_unitaryHeckeWeight, heckeMultiplicativeWeight_apply_of_isCoprimeTo χ hJ]
    dsimp only [heckeClassCoeff]
    rw [← Units.val_mul]
    have hinv : (χ.idealCharacter ⟨FractionalIdeal.mk0 K J,
        coe_mk0_mem_idealsPrimeTo hJ⟩)⁻¹ *
        χ.idealCharacter ⟨FractionalIdeal.mk0 K ⟨(J : Ideal (𝓞 K)),
          mem_nonZeroDivisors_of_ne_zero (Modulus.isCoprimeTo_iff.mp hJ).1⟩,
          coe_mk0_mem_idealsPrimeTo hJ⟩ = 1 := inv_mul_cancel _
    rw [hinv, Units.val_one]
  have hN_mul : (Ideal.absNorm (J : Ideal (𝓞 K)) : ℂ) ^ s *
      (Ideal.absNorm (J : Ideal (𝓞 K)) : ℂ) ^ (-s) = 1 := by
    have hN0 : (Ideal.absNorm (J : Ideal (𝓞 K)) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (absNorm_pos_nzd J).ne'
    rw [← Complex.cpow_add _ _ hN0, add_neg_cancel, Complex.cpow_zero]
  linear_combination ((torsionOrder K : ℂ) * heckeGammaFactor p m v s * heckeClassL χ hχ c s *
      ((Ideal.absNorm (J : Ideal (𝓞 K)) : ℂ) ^ s * (Ideal.absNorm (J : Ideal (𝓞 K)) : ℂ) ^ (-s))) *
        hcoeff_mul +
    ((torsionOrder K : ℂ) * heckeGammaFactor p m v s * heckeClassL χ hχ c s) * hN_mul

/-- Decomposition of the L-series over ideal classes (PaperLib's `hL_eq` block). -/
theorem LSeries_eq_sum_heckeClassL (χ : HeckeCharacter K) (hχ : χ.shift = 0) {s : ℂ}
    (hs : 1 < s.re) :
    LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction) s =
      ∑ c : ClassGroup (𝓞 K), heckeClassL χ hχ c s := by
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
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [heckeClassL]
  refine tsum_congr fun 𝔟 ↦ ?_
  simp [e_fib, idealTerm_def, Complex.cpow_neg, div_eq_mul_inv]

theorem heckeFEPair_k (χ : HeckeCharacter K) (J : (Ideal (𝓞 K))⁰)
    (hJ : (finiteConductorModulus χ).IsCoprimeTo (J : Ideal (𝓞 K))) :
    (heckeFEPair χ J hJ).k = 1 / 2 := by rfl

theorem heckeFEPair_ε (χ : HeckeCharacter K) (J : (Ideal (𝓞 K))⁰)
    (hJ : (finiteConductorModulus χ).IsCoprimeTo (J : Ideal (𝓞 K))) :
    (heckeFEPair χ J hJ).ε = 1 := by rfl

/-- **`Ξ_χ(s) = s (s - 1) γ(s) L(s, χ)` on `Re s > 1`** (normalised unitary `χ`). -/
theorem heckeXi_eq {χ : HeckeCharacter K} (hχ : χ.shift = 0) (havg : heckeAvgImShift χ = 0)
    {s : ℂ} (hs : 1 < s.re) :
    heckeXi χ s = s * (s - 1) *
      (heckeGammaFactor (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ) s *
        LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction) s) := by
  have ht0 : (torsionOrder K : ℂ) ≠ 0 := by
    have hpos : 0 < torsionOrder K := by
      rw [torsionOrder]; exact Nat.card_pos
    exact Nat.cast_ne_zero.mpr hpos.ne'
  have hterm (c : ClassGroup (𝓞 K)) :
      heckeClassCoeff χ (heckeClassRep χ c) (heckeClassRep_coprime χ c) *
          ((Ideal.absNorm (heckeClassRep χ c : Ideal (𝓞 K)) : ℂ) ^ s) *
          heckePsi (heckeFEPair χ (heckeClassRep χ c) (heckeClassRep_coprime χ c)) s =
        s * (s - 1) * ((torsionOrder K : ℂ) *
          heckeGammaFactor (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ) s *
          heckeClassL χ hχ c s) := by
    rw [heckePsi_eq_mellin _ (heckeFEPair_k χ _ _) (heckeFEPair_ε χ _ _) hs,
      ← heckeClass_unfold hχ havg (heckeClassRep χ c) (heckeClassRep_coprime χ c) c
        (heckeClassRep_class χ c) hs]
    ring
  rw [heckeXi, Finset.sum_congr rfl fun c _ ↦ hterm c, ← Finset.mul_sum, ← Finset.mul_sum,
    LSeries_eq_sum_heckeClassL χ hχ hs]
  field_simp

end

end ManinKP.Kai
