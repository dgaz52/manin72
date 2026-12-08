module

public import Mathproof.Manin72Full.Kai.GrossenLFEConj
public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.GaussSum
import all PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.GaussSum
public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.HeckeLatticeWeight
import all PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.HeckeLatticeWeight

import all PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.GrossencharacterMellin
@[expose] public section

/-!
# Grössencharacter functional equation, step 4: the lattice Gauss sum  (lane F15)

For a Hecke character `χ` with finite conductor `𝔣`, a nonzero integral ideal `J` prime to `𝔣`,
`M = σ(J)`, `L = σ(J𝔣)` and the weight `c = finiteCondLatticeWeight χ J`, the Gauss-type weight
`cosetDualWeight L M c ξ` of the dual kernel is ONE Mathlib `gaussSum` on `𝓞 K ⧸ 𝔣`:

* `heckeFiniteMulChar χ : MulChar (𝓞 K ⧸ 𝔣) ℂ`, the finite part `a ↦ finiteCondWeightRing χ a`;
* `cosetDualWeight_finiteCond_eq_gaussSum`: if `⟨σ a, ξ⟩ = Tr(a η)` on `J` with `η ∈ (J𝔣𝔡)⁻¹`, and
  `e ∈ J`, `e ≡ 1 mod 𝔣`, then
  `cosetDualWeight L M c ξ = gaussSum (heckeFiniteMulChar χ) (traceAddChar 𝔣 (e η))`
  (`traceAddChar` is PaperLib's, `GaussSum.lean`);
* `cosetDualWeight_finiteCond_scaleTrace`: the case `ξ = scaleTrace K (1/n) (σ b)`, `η = b / n`;
* `gaussSum_heckeFiniteMulChar_mul`: `χ_f(a) · g(a y) = g(y)` for `a` prime to `𝔣`;
* `cosetDualWeight_finiteCond_unit_compat`: the unit compatibility `hc_unit` asked for by
  `mellin_weightedDualMellinKernel_sub_const` (lane F9).

The proof of `isUnit_mk_finiteConductor_iff` is PaperLib's (`hisUnit_iff` inside
`sum_finiteCondLatticeWeight_eq_zero_of_finiteConductor_ne_top`, google-deepmind/formal-papers
@73c76b4).
-/

open Complex IsDedekindDomain NumberField NumberField.InfinitePlace
  NumberField.InfinitePlace.Completion NumberField.mixedEmbedding
  NumberField.Units Set Submodule
  TauCeti TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
  TauCeti.NumberField.mixedEmbedding TauCeti.LFunctions Topology
open scoped BigOperators ComplexConjugate NumberField nonZeroDivisors

namespace ManinKP.Kai

noncomputable section

attribute [local instance] Classical.propDecidable

variable {K : Type*} [Field K] [NumberField K]

/-! ### The finite part as a multiplicative character of `𝓞 K ⧸ 𝔣` -/

theorem isUnit_mk_finiteConductor_iff (χ : HeckeCharacter K) (r : 𝓞 K) :
    IsUnit (Ideal.Quotient.mk χ.finiteConductor r) ↔
      ∀ v ∈ (finiteConductorModulus χ).support, r ∉ v.asIdeal := by
  constructor
  · intro hu v hv hr
    obtain ⟨s, hs⟩ := isUnit_iff_exists_inv.mp hu
    obtain ⟨s', rfl⟩ := Ideal.Quotient.mk_surjective s
    have h1 : Ideal.Quotient.mk χ.finiteConductor (r * s' - 1) = 0 := by
      rw [map_sub, map_mul, map_one, hs, sub_self]
    have hmem : r * s' - 1 ∈ v.asIdeal :=
      Ideal.le_of_dvd ((mem_support_finiteConductorModulus_iff χ v).mp hv)
        (Ideal.Quotient.eq_zero_iff_mem.mp h1)
    have h1v : (1 : 𝓞 K) ∈ v.asIdeal := by
      have h1eq : (1 : 𝓞 K) = r * s' - (r * s' - 1) := by ring
      rw [h1eq]
      exact v.asIdeal.sub_mem (v.asIdeal.mul_mem_right s' hr) hmem
    exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1v isUnit_one)
  · intro hcop
    have hsup : Ideal.span ({r} : Set (𝓞 K)) ⊔ χ.finiteConductor = ⊤ := by
      by_contra hne
      obtain ⟨𝔪, h𝔪_max, hle⟩ := Ideal.exists_le_maximal _ hne
      have h𝔪_bot : 𝔪 ≠ ⊥ := fun hb ↦
        χ.finiteConductor_ne_bot (le_bot_iff.mp (le_sup_right.trans (hb ▸ hle)))
      let v : HeightOneSpectrum (𝓞 K) := ⟨𝔪, h𝔪_max.isPrime, h𝔪_bot⟩
      have hv_sup : v ∈ (finiteConductorModulus χ).support :=
        (mem_support_finiteConductorModulus_iff χ v).mpr
          (Ideal.dvd_iff_le.mpr (le_sup_right.trans hle))
      exact hcop v hv_sup ((le_sup_left.trans hle) (Ideal.subset_span rfl))
    obtain ⟨a, ha, f, hf, haf⟩ :=
      Submodule.mem_sup.mp (hsup ▸ Submodule.mem_top : (1 : 𝓞 K) ∈ _)
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp ha
    refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk χ.finiteConductor s, ?_⟩
    rw [← map_mul, ← map_one (Ideal.Quotient.mk χ.finiteConductor), Ideal.Quotient.eq]
    have hsub : r * s - 1 = -f := by linear_combination haf
    rw [hsub]; exact χ.finiteConductor.neg_mem hf

theorem finiteCondWeightRing_one (χ : HeckeCharacter K) : finiteCondWeightRing χ 1 = 1 := by
  have h1cop : ∀ v ∈ (finiteConductorModulus χ).support, (1 : 𝓞 K) ∉ v.asIdeal :=
    fun v _ h1 ↦ v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
  rw [finiteCondWeightRing_apply_of_ne_zero χ one_ne_zero h1cop, Finset.prod_eq_one, inv_one,
    Units.val_one]
  intro v _
  convert map_one (χ.finiteComponent v)
  exact Units.ext (by simp)

theorem finiteCondWeightRing_mul (χ : HeckeCharacter K) (a b : 𝓞 K) :
    finiteCondWeightRing χ (a * b) = finiteCondWeightRing χ a * finiteCondWeightRing χ b := by
  by_cases ha : ∀ v ∈ (finiteConductorModulus χ).support, a ∉ v.asIdeal
  · by_cases hb : ∀ v ∈ (finiteConductorModulus χ).support, b ∉ v.asIdeal
    · exact finiteCondWeightRing_mul_of_coprime χ ha hb
    · rw [finiteCondWeightRing_apply_of_not_coprime χ hb, mul_zero]
      exact finiteCondWeightRing_apply_of_not_coprime χ fun h ↦
        hb fun v hv hm ↦ h v hv (v.asIdeal.mul_mem_left a hm)
  · rw [finiteCondWeightRing_apply_of_not_coprime χ ha, zero_mul]
    exact finiteCondWeightRing_apply_of_not_coprime χ fun h ↦
      ha fun v hv hm ↦ h v hv (v.asIdeal.mul_mem_right b hm)

theorem finiteCondWeightRing_eq_of_mk_eq (χ : HeckeCharacter K) {a b : 𝓞 K}
    (h : Ideal.Quotient.mk χ.finiteConductor a = Ideal.Quotient.mk χ.finiteConductor b) :
    finiteCondWeightRing χ a = finiteCondWeightRing χ b :=
  finiteCondWeightRing_eq_of_sub_mem χ (Ideal.Quotient.eq.mp h)

/-- `finiteCondWeightRing χ` as a function on `𝓞 K ⧸ 𝔣`. -/
def heckeFiniteFun (χ : HeckeCharacter K) : 𝓞 K ⧸ χ.finiteConductor → ℂ :=
  Quotient.lift (finiteCondWeightRing χ) (fun _ _ h ↦
    finiteCondWeightRing_eq_of_mk_eq χ (Quotient.sound h))

theorem heckeFiniteFun_mk (χ : HeckeCharacter K) (r : 𝓞 K) :
    heckeFiniteFun χ (Ideal.Quotient.mk χ.finiteConductor r) = finiteCondWeightRing χ r := rfl

/-- The finite part of a Hecke character as a multiplicative character of `𝓞 K ⧸ 𝔣`,
`𝔣 = χ.finiteConductor`: `a ↦ ∏_{v ∣ 𝔣} χ_v(a)⁻¹` on the units, `0` elsewhere. -/
def heckeFiniteMulChar (χ : HeckeCharacter K) : MulChar (𝓞 K ⧸ χ.finiteConductor) ℂ where
  toFun := heckeFiniteFun χ
  map_one' := by
    rw [← map_one (Ideal.Quotient.mk χ.finiteConductor), heckeFiniteFun_mk]
    exact finiteCondWeightRing_one χ
  map_mul' x y := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul, heckeFiniteFun_mk, heckeFiniteFun_mk, heckeFiniteFun_mk]
    exact finiteCondWeightRing_mul χ a b
  map_nonunit' x hx := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [heckeFiniteFun_mk]
    exact finiteCondWeightRing_apply_of_not_coprime χ
      (fun h ↦ hx ((isUnit_mk_finiteConductor_iff χ a).mpr h))

theorem heckeFiniteMulChar_mk (χ : HeckeCharacter K) (a : 𝓞 K) :
    heckeFiniteMulChar χ (Ideal.Quotient.mk χ.finiteConductor a) = finiteCondWeightRing χ a := rfl

/-! ### Trace-dual bookkeeping -/

theorem mul_mem_dual_conductor {J 𝔣 : Ideal (𝓞 K)} {e : 𝓞 K} (he : e ∈ J) {η : K}
    (hη : η ∈ FractionalIdeal.dual ℤ ℚ ((J * 𝔣 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)) :
    algebraMap (𝓞 K) K e * η ∈ FractionalIdeal.dual ℤ ℚ (𝔣 : FractionalIdeal (𝓞 K)⁰ K) := by
  by_cases h0 : J * 𝔣 = ⊥
  · rw [h0, FractionalIdeal.coeIdeal_bot, FractionalIdeal.dual_zero,
      FractionalIdeal.mem_zero_iff] at hη
    rw [hη, mul_zero]
    exact FractionalIdeal.zero_mem _
  · have h𝔣 : 𝔣 ≠ ⊥ := fun h ↦ h0 (by rw [h, Ideal.mul_bot])
    rw [FractionalIdeal.mem_dual (FractionalIdeal.coeIdeal_ne_zero.mpr h0)] at hη
    rw [FractionalIdeal.mem_dual (FractionalIdeal.coeIdeal_ne_zero.mpr h𝔣)]
    intro z hz
    obtain ⟨f, hf, rfl⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 K)⁰).mp hz
    obtain ⟨k, hk⟩ := hη (algebraMap (𝓞 K) K (e * f))
      (FractionalIdeal.mem_coeIdeal_of_mem (𝓞 K)⁰ (Ideal.mul_mem_mul he hf))
    refine ⟨k, hk.trans ?_⟩
    rw [Algebra.traceForm_apply, Algebra.traceForm_apply]
    congr 1
    rw [map_mul (algebraMap (𝓞 K) K)]
    ring

theorem traceAddChar_congr {𝔣 : Ideal (𝓞 K)} {y₁ y₂ : K} (h : y₁ = y₂)
    (hy₁ : y₁ ∈ FractionalIdeal.dual ℤ ℚ (𝔣 : FractionalIdeal (𝓞 K)⁰ K))
    (hy₂ : y₂ ∈ FractionalIdeal.dual ℤ ℚ (𝔣 : FractionalIdeal (𝓞 K)⁰ K)) :
    traceAddChar 𝔣 y₁ hy₁ = traceAddChar 𝔣 y₂ hy₂ := by
  subst h; rfl

/-! ### G0 + G1: the lattice Gauss sum is a Gauss sum on `𝓞 K ⧸ 𝔣` -/

/-- **The Gauss-sum weight of the dual kernel.**  If `ξ` pairs with `σ(J)` through the trace form
against `η ∈ (J𝔣𝔡)⁻¹`, and `e ∈ J`, `e ≡ 1 mod 𝔣`, then `cosetDualWeight` is the Gauss sum of the
finite part of `χ` against the additive character `t ↦ exp(2πi Tr(t e η))` of `𝓞 K ⧸ 𝔣`. -/
theorem cosetDualWeight_finiteCond_eq_gaussSum (χ : HeckeCharacter K) (J : (Ideal (𝓞 K))⁰)
    (hJ : (finiteConductorModulus χ).IsCoprimeTo (J : Ideal (𝓞 K)))
    [Fintype (idealLattice K (FractionalIdeal.mk0 K J) ⧸
      (idealLattice K (FractionalIdeal.mk0 K (J * ⟨χ.finiteConductor,
        mem_nonZeroDivisors_of_ne_zero χ.finiteConductor_ne_bot⟩))).comap
        (idealLattice K (FractionalIdeal.mk0 K J)).subtype)]
    [Fintype (𝓞 K ⧸ χ.finiteConductor)]
    {e : 𝓞 K} (heJ : e ∈ (J : Ideal (𝓞 K))) (he1 : e - 1 ∈ χ.finiteConductor)
    {η : K} (hη : η ∈ FractionalIdeal.dual ℤ ℚ
      (((J : Ideal (𝓞 K)) * χ.finiteConductor : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K))
    {ξ : mixedSpace K}
    (hξ : ∀ a : 𝓞 K, a ∈ (J : Ideal (𝓞 K)) →
      mixedInner K (mixedEmbedding K (algebraMap (𝓞 K) K a)) ξ =
        ((Algebra.trace ℚ K (algebraMap (𝓞 K) K a * η) : ℚ) : ℝ)) :
    cosetDualWeight
        (idealLattice K (FractionalIdeal.mk0 K (J * ⟨χ.finiteConductor,
          mem_nonZeroDivisors_of_ne_zero χ.finiteConductor_ne_bot⟩)))
        (idealLattice K (FractionalIdeal.mk0 K J)) (finiteCondLatticeWeight χ J) ξ =
      gaussSum (heckeFiniteMulChar χ)
        (traceAddChar χ.finiteConductor (algebraMap (𝓞 K) K e * η)
          (mul_mem_dual_conductor heJ hη)) := by
  rw [cosetDualWeight, gaussSum]
  refine Fintype.sum_equiv (latticeQuotientEquivQuotient χ J hJ).toEquiv _ _ fun q ↦ ?_
  have hx := idealLatticePreimage_spec J q.out
  have he_eq : (latticeQuotientEquivQuotient χ J hJ).toEquiv q =
      Ideal.Quotient.mk χ.finiteConductor (idealLatticePreimage J q.out) := by
    change latticeQuotientEquivQuotient χ J hJ q = _
    have hq : Submodule.Quotient.mk q.out = q := Quotient.out_eq q
    conv_lhs => rw [← hq]
    exact latticeQuotientEquivQuotient_mk χ J hJ q.out
  have hin : mixedInner K (q.out : mixedSpace K) ξ =
      ((Algebra.trace ℚ K
        (algebraMap (𝓞 K) K (idealLatticePreimage J q.out) * η) : ℚ) : ℝ) := by
    rw [← hx.2]
    exact hξ _ hx.1
  have hc : finiteCondLatticeWeight χ J q.out =
      finiteCondWeightRing χ (idealLatticePreimage J q.out) := rfl
  obtain ⟨k, hk⟩ := trace_mul_mem_int_of_mem_dual hη
    (x := idealLatticePreimage J q.out * (e - 1)) (Ideal.mul_mem_mul hx.1 he1)
  have htr : Algebra.trace ℚ K (algebraMap (𝓞 K) K (idealLatticePreimage J q.out) *
        (algebraMap (𝓞 K) K e * η)) =
      Algebra.trace ℚ K (algebraMap (𝓞 K) K (idealLatticePreimage J q.out) * η) + k := by
    rw [← hk, ← map_add]
    congr 1
    rw [map_mul (algebraMap (𝓞 K) K), map_sub (algebraMap (𝓞 K) K),
      map_one (algebraMap (𝓞 K) K)]
    ring
  rw [he_eq, heckeFiniteMulChar_mk, traceAddChar_mk, hc, hin, htr]
  congr 1
  push_cast
  rw [mul_add, Complex.exp_add,
    show (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) = (k : ℂ) * (2 * Real.pi * Complex.I) by ring,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The Gauss-sum weight at the points `scaleTrace K (1/n) (σ b)` of the dual lattice. -/
theorem cosetDualWeight_finiteCond_scaleTrace (χ : HeckeCharacter K) (J : (Ideal (𝓞 K))⁰)
    (hJ : (finiteConductorModulus χ).IsCoprimeTo (J : Ideal (𝓞 K)))
    [Fintype (idealLattice K (FractionalIdeal.mk0 K J) ⧸
      (idealLattice K (FractionalIdeal.mk0 K (J * ⟨χ.finiteConductor,
        mem_nonZeroDivisors_of_ne_zero χ.finiteConductor_ne_bot⟩))).comap
        (idealLattice K (FractionalIdeal.mk0 K J)).subtype)]
    [Fintype (𝓞 K ⧸ χ.finiteConductor)]
    {e : 𝓞 K} (heJ : e ∈ (J : Ideal (𝓞 K))) (he1 : e - 1 ∈ χ.finiteConductor)
    {n : ℕ} (hn : n ≠ 0) {b : K}
    (hη : b / (n : K) ∈ FractionalIdeal.dual ℤ ℚ
      (((J : Ideal (𝓞 K)) * χ.finiteConductor : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)) :
    cosetDualWeight
        (idealLattice K (FractionalIdeal.mk0 K (J * ⟨χ.finiteConductor,
          mem_nonZeroDivisors_of_ne_zero χ.finiteConductor_ne_bot⟩)))
        (idealLattice K (FractionalIdeal.mk0 K J)) (finiteCondLatticeWeight χ J)
        (scaleTrace K (n : ℝ)⁻¹ (mixedEmbedding K b)) =
      gaussSum (heckeFiniteMulChar χ)
        (traceAddChar χ.finiteConductor (algebraMap (𝓞 K) K e * (b / (n : K)))
          (mul_mem_dual_conductor heJ hη)) := by
  refine cosetDualWeight_finiteCond_eq_gaussSum χ J hJ heJ he1 hη fun a _ ↦ ?_
  have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h1 : algebraMap (𝓞 K) K a * (b / (n : K)) =
      ((n : ℚ)⁻¹) • (algebraMap (𝓞 K) K a * b) := by
    rw [Algebra.smul_def, map_inv₀, map_natCast]
    ring
  rw [mixedInner_mixedEmbedding_scaleTrace, h1, map_smul, smul_eq_mul]
  push_cast
  rfl

/-! ### G2 (unit shift) and G4 (unit compatibility) -/

/-- `χ_f(a) · g(a y) = g(y)` for `a` prime to the conductor. -/
theorem gaussSum_heckeFiniteMulChar_mul (χ : HeckeCharacter K)
    [Fintype (𝓞 K ⧸ χ.finiteConductor)] {y : K}
    (hy : y ∈ FractionalIdeal.dual ℤ ℚ (χ.finiteConductor : FractionalIdeal (𝓞 K)⁰ K))
    {a : 𝓞 K} (ha : ∀ v ∈ (finiteConductorModulus χ).support, a ∉ v.asIdeal) :
    finiteCondWeightRing χ a *
        gaussSum (heckeFiniteMulChar χ)
          (traceAddChar χ.finiteConductor (algebraMap (𝓞 K) K a * y)
            (algebraMap_mul_mem_dual hy a)) =
      gaussSum (heckeFiniteMulChar χ) (traceAddChar χ.finiteConductor y hy) := by
  obtain ⟨u, hu⟩ := (isUnit_mk_finiteConductor_iff χ a).mpr ha
  rw [← traceAddChar_mulShift hy a, ← heckeFiniteMulChar_mk, ← hu]
  exact gaussSum_mulShift (heckeFiniteMulChar χ) _ u

/-- The finite part at a global unit is the inverse of the infinity type. -/
theorem finiteCondWeightRing_unit_mul_archChar {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (havg : heckeAvgImShift χ = 0) (u : (𝓞 K)ˣ) :
    finiteCondWeightRing χ (u : 𝓞 K) *
      archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
        (mixedEmbedding K (algebraMap (𝓞 K) K (u : 𝓞 K))) = 1 := by
  have hu_cop : ∀ v ∈ (finiteConductorModulus χ).support, (u : 𝓞 K) ∉ v.asIdeal := fun v _ hm ↦
    v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hm u.isUnit)
  have huK : ((u : 𝓞 K) : K) ≠ 0 := by exact_mod_cast u.ne_zero
  set uK : Kˣ := Units.mk0 ((u : 𝓞 K) : K) huK
  have hprin_u : toPrincipalIdeal (𝓞 K) K uK = 1 := by
    rw [toPrincipalIdeal_eq_iff, Units.val_one]
    change FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K (u : 𝓞 K)) = 1
    rw [← FractionalIdeal.coeIdeal_span_singleton, Ideal.span_singleton_eq_top.mpr u.isUnit,
      FractionalIdeal.coeIdeal_top]
  have hu_mem : toPrincipalIdeal (𝓞 K) K uK ∈ idealsPrimeTo (finiteConductorModulus χ) := by
    rw [hprin_u]; exact Subgroup.one_mem _
  have hu_id := idealCharacter_apply_toPrincipalIdeal_general χ uK hu_mem
  have h1 : (χ.idealCharacter ⟨toPrincipalIdeal (𝓞 K) K uK, hu_mem⟩ : ℂ) = 1 := by
    have heq : (⟨toPrincipalIdeal (𝓞 K) K uK, hu_mem⟩ : idealsPrimeTo (finiteConductorModulus χ)) =
        1 := Subtype.ext hprin_u
    rw [heq, map_one, Units.val_one]
  change finiteCondWeightRing χ (u : 𝓞 K) *
      archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
        (mixedEmbedding K (uK : K)) = 1
  rw [finiteCondWeightRing_apply_of_ne_zero χ u.ne_zero hu_cop,
    ← prod_infiniteComponent_inv_eq_archChar hχ havg uK, ← Units.val_mul, ← hu_id, h1]

/-- The conjugate infinity type at `u b`, `u` a global unit. -/
theorem archChar_neg_unit_mul {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (havg : heckeAvgImShift χ = 0) (u : (𝓞 K)ˣ) {b : 𝓞 K} (hb0 : b ≠ 0) :
    archChar (heckeRealParity χ) (-heckeComplexFreq χ) (-heckeImagExp χ)
        (mixedEmbedding K (algebraMap (𝓞 K) K ((u : 𝓞 K) * b))) =
      finiteCondWeightRing χ (u : 𝓞 K) *
        archChar (heckeRealParity χ) (-heckeComplexFreq χ) (-heckeImagExp χ)
          (mixedEmbedding K (algebraMap (𝓞 K) K b)) := by
  have : Finite (𝓞 K ⧸ χ.finiteConductor) :=
    Ring.HasFiniteQuotients.finiteQuotient χ.finiteConductor_ne_bot
  have huK : ((u : 𝓞 K) : K) ≠ 0 := by exact_mod_cast u.ne_zero
  have hbK : ((b : 𝓞 K) : K) ≠ 0 := by exact_mod_cast hb0
  set uK : Kˣ := Units.mk0 ((u : 𝓞 K) : K) huK
  set bK : Kˣ := Units.mk0 ((b : 𝓞 K) : K) hbK
  have hu_prod : finiteCondWeightRing χ (u : 𝓞 K) *
      archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
        (mixedEmbedding K (uK : K)) = 1 := finiteCondWeightRing_unit_mul_archChar hχ havg u
  have hmul : archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
        (mixedEmbedding K ((uK * bK : Kˣ) : K)) =
      archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
          (mixedEmbedding K (uK : K)) *
        archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
          (mixedEmbedding K (bK : K)) := by
    rw [← prod_infiniteComponent_inv_eq_archChar hχ havg (uK * bK),
      ← prod_infiniteComponent_inv_eq_archChar hχ havg uK,
      ← prod_infiniteComponent_inv_eq_archChar hχ havg bK,
      ← Units.val_mul, ← mul_inv, ← Finset.prod_mul_distrib]
    congr 2
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [← map_mul, ← map_mul]
  have hcu_star : conj (finiteCondWeightRing χ (u : 𝓞 K)) =
      (finiteCondWeightRing χ (u : 𝓞 K))⁻¹ := by
    rw [starRingEnd_apply, ← heckeFiniteMulChar_mk, MulChar.star_apply',
      MulChar.inv_apply_eq_inv']
  have hAu : conj (archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
      (mixedEmbedding K (uK : K))) = finiteCondWeightRing χ (u : 𝓞 K) := by
    rw [eq_inv_of_mul_eq_one_right hu_prod, map_inv₀, hcu_star, inv_inv]
  have e1 : mixedEmbedding K (algebraMap (𝓞 K) K ((u : 𝓞 K) * b)) =
      mixedEmbedding K ((uK * bK : Kˣ) : K) :=
    congrArg _ (map_mul (algebraMap (𝓞 K) K) _ _)
  calc archChar (heckeRealParity χ) (-heckeComplexFreq χ) (-heckeImagExp χ)
        (mixedEmbedding K (algebraMap (𝓞 K) K ((u : 𝓞 K) * b)))
      = conj (archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
          (mixedEmbedding K ((uK * bK : Kˣ) : K))) :=
        (congrArg (archChar (heckeRealParity χ) (-heckeComplexFreq χ) (-heckeImagExp χ)) e1).trans
          (conj_archChar _ _ _ _).symm
    _ = conj (archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
          (mixedEmbedding K (uK : K))) *
        conj (archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
          (mixedEmbedding K (bK : K))) := by
        rw [hmul, map_mul]
    _ = finiteCondWeightRing χ (u : 𝓞 K) *
        archChar (heckeRealParity χ) (-heckeComplexFreq χ) (-heckeImagExp χ)
          (mixedEmbedding K (algebraMap (𝓞 K) K b)) :=
        congrArg₂ (· * ·) hAu (conj_archChar _ _ _ _)

theorem unit_compat_aux {W1 W0 G1 G0 A1 A0 c : ℂ} (h1 : W1 = G1) (h0 : W0 = G0)
    (hG : c * G1 = G0) (hA : A1 = c * A0) : W1 * A1 = W0 * A0 := by
  rw [h1, h0, ← hG, hA]; ring

/-- **Unit compatibility of the Gauss-sum weight** (`hc_unit` of
`mellin_weightedDualMellinKernel_sub_const`, with `r = 1 / n` and the infinity type of `χ`).
`hJ'` says that `J' ⊆ n · (J𝔣𝔡)⁻¹`. -/
theorem cosetDualWeight_finiteCond_unit_compat {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (havg : heckeAvgImShift χ = 0) (J : (Ideal (𝓞 K))⁰)
    (hJ : (finiteConductorModulus χ).IsCoprimeTo (J : Ideal (𝓞 K)))
    [Fintype (idealLattice K (FractionalIdeal.mk0 K J) ⧸
      (idealLattice K (FractionalIdeal.mk0 K (J * ⟨χ.finiteConductor,
        mem_nonZeroDivisors_of_ne_zero χ.finiteConductor_ne_bot⟩))).comap
        (idealLattice K (FractionalIdeal.mk0 K J)).subtype)]
    (J' : (Ideal (𝓞 K))⁰) {n : ℕ} (hn : n ≠ 0)
    (hJ' : ∀ b : 𝓞 K, b ∈ (J' : Ideal (𝓞 K)) →
      algebraMap (𝓞 K) K b / (n : K) ∈ FractionalIdeal.dual ℤ ℚ
        (((J : Ideal (𝓞 K)) * χ.finiteConductor : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K))
    (u : (𝓞 K)ˣ) (x : idealLattice K (FractionalIdeal.mk0 K J')) :
    cosetDualWeight
          (idealLattice K (FractionalIdeal.mk0 K (J * ⟨χ.finiteConductor,
            mem_nonZeroDivisors_of_ne_zero χ.finiteConductor_ne_bot⟩)))
          (idealLattice K (FractionalIdeal.mk0 K J)) (finiteCondLatticeWeight χ J)
          (scaleTrace K (n : ℝ)⁻¹
            ((u.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J') x :
              idealLattice K (FractionalIdeal.mk0 K J')) : mixedSpace K)) *
        archChar (heckeRealParity χ) (-heckeComplexFreq χ) (-heckeImagExp χ)
          (u • (x : mixedSpace K)) =
      cosetDualWeight
          (idealLattice K (FractionalIdeal.mk0 K (J * ⟨χ.finiteConductor,
            mem_nonZeroDivisors_of_ne_zero χ.finiteConductor_ne_bot⟩)))
          (idealLattice K (FractionalIdeal.mk0 K J)) (finiteCondLatticeWeight χ J)
          (scaleTrace K (n : ℝ)⁻¹ (x : mixedSpace K)) *
        archChar (heckeRealParity χ) (-heckeComplexFreq χ) (-heckeImagExp χ)
          (x : mixedSpace K) := by
  have : Finite (𝓞 K ⧸ χ.finiteConductor) :=
    Ring.HasFiniteQuotients.finiteQuotient χ.finiteConductor_ne_bot
  let _ : Fintype (𝓞 K ⧸ χ.finiteConductor) := Fintype.ofFinite _
  have hJ_sup : (J : Ideal (𝓞 K)) ⊔ χ.finiteConductor = ⊤ :=
    (Modulus.isCoprimeTo_iff_sup_eq_top.mp hJ).2
  obtain ⟨e, heJ, f, hf, hef⟩ :=
    Submodule.mem_sup.mp (hJ_sup ▸ Submodule.mem_top : (1 : 𝓞 K) ∈ _)
  have he1 : e - 1 ∈ χ.finiteConductor := by
    have hsub : e - 1 = -f := by linear_combination hef
    rw [hsub]; exact χ.finiteConductor.neg_mem hf
  have hx := idealLatticePreimage_spec J' x
  have hxb : (x : mixedSpace K) =
      mixedEmbedding K (algebraMap (𝓞 K) K (idealLatticePreimage J' x)) := hx.2.symm
  rw [Units.unitSMulIdealLatticeEquiv_apply]
  by_cases hb0 : idealLatticePreimage J' x = 0
  · have hx0 : (x : mixedSpace K) = 0 := by rw [hxb, hb0, map_zero, map_zero]
    rw [hx0, smul_zero]
  · have hub : u • (x : mixedSpace K) =
        mixedEmbedding K (algebraMap (𝓞 K) K ((u : 𝓞 K) * idealLatticePreimage J' x)) := by
      rw [hxb, mixedEmbedding.unitSMul_smul, ← map_mul]
      exact congrArg _ (map_mul (algebraMap (𝓞 K) K) (u : 𝓞 K) _).symm
    have hη := hJ' _ hx.1
    have hηu := hJ' _ (Ideal.mul_mem_left _ (u : 𝓞 K) hx.1)
    have hu_cop : ∀ v ∈ (finiteConductorModulus χ).support, (u : 𝓞 K) ∉ v.asIdeal :=
      fun v _ hm ↦ v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hm u.isUnit)
    have hy := mul_mem_dual_conductor heJ hη
    have hG : finiteCondWeightRing χ (u : 𝓞 K) *
        gaussSum (heckeFiniteMulChar χ)
          (traceAddChar χ.finiteConductor
            (algebraMap (𝓞 K) K e *
              (algebraMap (𝓞 K) K ((u : 𝓞 K) * idealLatticePreimage J' x) / (n : K)))
            (mul_mem_dual_conductor heJ hηu)) =
        gaussSum (heckeFiniteMulChar χ)
          (traceAddChar χ.finiteConductor
            (algebraMap (𝓞 K) K e * (algebraMap (𝓞 K) K (idealLatticePreimage J' x) / (n : K)))
            (mul_mem_dual_conductor heJ hη)) := by
      rw [traceAddChar_congr
        (show algebraMap (𝓞 K) K e *
            (algebraMap (𝓞 K) K ((u : 𝓞 K) * idealLatticePreimage J' x) / (n : K)) =
          algebraMap (𝓞 K) K (u : 𝓞 K) *
            (algebraMap (𝓞 K) K e *
              (algebraMap (𝓞 K) K (idealLatticePreimage J' x) / (n : K))) by
          rw [map_mul]; ring) _ (algebraMap_mul_mem_dual hy (u : 𝓞 K))]
      exact gaussSum_heckeFiniteMulChar_mul χ hy hu_cop
    rw [hub, hxb]
    exact unit_compat_aux
      (cosetDualWeight_finiteCond_scaleTrace χ J hJ heJ he1 hn hηu)
      (cosetDualWeight_finiteCond_scaleTrace χ J hJ heJ he1 hn hη) hG
      (archChar_neg_unit_mul hχ havg u hb0)

end

end ManinKP.Kai
