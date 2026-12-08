module

public import Mathproof.Manin72Full.Kai.HeckeBridgeGen
public import Mathproof.Manin72Full.Kai.HeckeBridgeReduce
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Exact
import all TauCeti.NumberTheory.NumberField.Global.RayClass.Exact

import all TauCeti.RingTheory.DedekindDomain.Ideal.Away
import all TauCeti.NumberTheory.NumberField.Global.RayClass.Basic
import all TauCeti.NumberTheory.NumberField.Global.RayClass.CongruenceQuotient
import all TauCeti.NumberTheory.NumberField.Global.RayClass.Residue
@[expose] public section

/-! # F3 bridge, part 8: the coefficient of the norm character (`PrincipalCoeff`)

For a norm-type `Φ λ_T` (`λ_T = |N|^{it}`), the class function `idealVal · conj N^{it}` on the ray
class group mod `(q)` is supported on the coset over `[a]⁻¹ ∈ Cl_K`, which is a torsor under the
image of `(𝓞/q)^×`; on it the function is `N(a)^{it} Φ(x₀ γ)`. Summing and using
`sum_genGrid` gives `Σ_r = #Cl_q · N(a)^{it} · genAvg / h_K`.

* `principalCoeff : PrincipalCoeff`
* `heckePrimeSumError_of_grossenPNT' : GrossenPNT → HeckePrimeSumError`
-/

namespace ManinKP.Kai

open TauCeti TauCeti.GlobalNumberFields NumberField NumberField.InfinitePlace IsDedekindDomain
  Module ManinKP.PrimeAP3
open scoped nonZeroDivisors

/-- Fibre counting for a homomorphism: if `f` vanishes off the coset `r₀ · range ρ`, then
`Σ_g f(r₀ ρ(g)) = #ker ρ · Σ_r f(r)`. -/
theorem sum_comp_hom_eq {G R : Type*} [Group G] [Group R] [Fintype G] [Fintype R]
    (ρ : G →* R) (r0 : R) (f : R → ℂ) (hf : ∀ r, r0⁻¹ * r ∉ ρ.range → f r = 0) :
    ∑ g, f (r0 * ρ g) = (Nat.card ρ.ker : ℂ) * ∑ r, f r := by
  classical
  have hk : Nat.card ρ.ker = (Finset.univ.filter fun g => g ∈ ρ.ker).card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_of_subtype _ (by simp)
  have h0 : ∑ g, f (r0 * ρ g) =
      ∑ r, ∑ g ∈ Finset.univ.filter (fun g => r0 * ρ g = r), f (r0 * ρ g) :=
    (Finset.sum_fiberwise _ _ _).symm
  rw [h0, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have h1 : ∀ g ∈ Finset.univ.filter (fun g => r0 * ρ g = r), f (r0 * ρ g) = f r :=
    fun g hg => by rw [(Finset.mem_filter.mp hg).2]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
  by_cases hr : r0⁻¹ * r ∈ ρ.range
  · obtain ⟨g0, hg0⟩ := hr
    have hc : (Finset.univ.filter fun g => r0 * ρ g = r).card = Nat.card ρ.ker := by
      rw [hk]
      refine Finset.card_bij' (fun g _ => g0⁻¹ * g) (fun g _ => g0 * g) ?_ ?_ ?_ ?_
      · intro g hg
        have hg' := (Finset.mem_filter.mp hg).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [MonoidHom.mem_ker, map_mul, map_inv, hg0, ← hg', inv_mul_cancel_left, inv_mul_cancel]
      · intro g hg
        have hg' := (Finset.mem_filter.mp hg).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [map_mul, hg0, MonoidHom.mem_ker.mp hg', mul_one, mul_inv_cancel_left]
      · intro g _
        exact mul_inv_cancel_left _ _
      · intro g _
        exact inv_mul_cancel_left _ _
    rw [hc]
  · rw [hf r hr, mul_zero, mul_zero]

variable {K : Type*} [Field K] [NumberField K]

/-- The ordinary ideal class under the ray class of an integral ideal. -/
theorem rayClassToClassGroup_idealClass (𝔪 : Modulus K) (J : integralIdealsPrimeTo 𝔪)
    (h0 : (J : Ideal (𝓞 K)) ∈ (Ideal (𝓞 K))⁰) :
    rayClassToClassGroup 𝔪 (idealClass 𝔪 J) = ClassGroup.mk0 ⟨(J : Ideal (𝓞 K)), h0⟩ := by
  rw [idealClass_apply, rayClassToClassGroup_rayClassMk, ← ClassGroup.mk_mk0 (K := K)]
  congr 1

/-- `a J` is principal iff the ray class of `J` lies over `[a]⁻¹`. -/
theorem isPrincipal_mul_iff {a : Ideal (𝓞 K)} (ha0 : a ∈ (Ideal (𝓞 K))⁰) (𝔪 : Modulus K)
    (J : integralIdealsPrimeTo 𝔪) :
    (a * (J : Ideal (𝓞 K))).IsPrincipal ↔
      rayClassToClassGroup 𝔪 (idealClass 𝔪 J) = (ClassGroup.mk0 ⟨a, ha0⟩)⁻¹ := by
  have hJ : (J : Ideal (𝓞 K)) ∈ (Ideal (𝓞 K))⁰ :=
    mem_nonZeroDivisors_iff_ne_zero.mpr (ne_bot_of_mem_integralIdealsPrimeTo J)
  rw [rayClassToClassGroup_idealClass 𝔪 J hJ, eq_inv_iff_mul_eq_one,
    mul_comm (ClassGroup.mk0 ⟨(J : Ideal (𝓞 K)), hJ⟩), ← map_mul]
  exact (ClassGroup.mk0_eq_one_iff (Submonoid.mul_mem _ ha0 hJ)).symm

variable (q : ℕ) [NeZero q]

instance qMod_infinitePart_isEmpty : IsEmpty {w // w ∈ (qMod K q).infinitePart} :=
  ⟨fun w => absurd (show w.1 ∈ (∅ : Finset _) from w.2) (Finset.notMem_empty _)⟩

variable (K) in
/-- `(𝓞/q)^× → Cl_{(q)}`, `γ ↦` the ray class of `(c)`, `c ≡ γ`. -/
noncomputable def resRay : (𝓞 K ⧸ (qMod K q).finitePart)ˣ →* RayClassGroup (qMod K q) :=
  (residueSignRayClass (qMod K q)).comp (MonoidHom.inl _ _)

theorem range_resRay : (resRay K q).range = (rayClassToClassGroup (qMod K q)).ker := by
  rw [← range_residueSignRayClass]
  ext r
  constructor
  · rintro ⟨γ, rfl⟩
    exact ⟨(γ, 1), rfl⟩
  · rintro ⟨g, rfl⟩
    refine ⟨g.1, ?_⟩
    show residueSignRayClass (qMod K q) (g.1, 1) = residueSignRayClass (qMod K q) g
    congr 1
    exact Prod.ext rfl (Subsingleton.elim _ _)

theorem span_mem_primeTo {c c' : 𝓞 K} (hc0 : c ≠ 0) (h : c * c' - 1 ∈ qIdeal K q) :
    Ideal.span {c} ∈ integralIdealsPrimeTo (qMod K q) := by
  refine (Modulus.mem_integralIdealsPrimeTo.trans Modulus.isCoprimeTo_iff_sup_eq_top).mpr ⟨?_, ?_⟩
  · intro h0
    exact hc0 (Ideal.span_singleton_eq_bot.mp h0)
  · rw [Ideal.eq_top_iff_one]
    have h1 : c * c' + -(c * c' - 1) = 1 := by ring
    have h2 : c * c' + -(c * c' - 1) ∈ Ideal.span {c} ⊔ (qMod K q).finitePart :=
      Ideal.add_mem _
        (Ideal.mem_sup_left (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self c)))
        (Ideal.mem_sup_right (show -(c * c' - 1) ∈ (qMod K q).finitePart from neg_mem h))
    rwa [h1] at h2

theorem resRay_eq_idealClass (γ : (𝓞 K ⧸ (qMod K q).finitePart)ˣ) {c : 𝓞 K}
    (hc : Ideal.Quotient.mk (qMod K q).finitePart c = γ)
    (hm : Ideal.span {c} ∈ integralIdealsPrimeTo (qMod K q)) :
    resRay K q γ = idealClass (qMod K q) ⟨Ideal.span {c}, hm⟩ := by
  obtain ⟨x, hx, hcl⟩ := exists_idealClass_eq_principalRayClass (𝔪 := qMod K q)
    (J := ⟨Ideal.span {c}, hm⟩) (β := c) rfl
  rw [hcl, ← residueSignRayClass_residueSignHom]
  show residueSignRayClass (qMod K q) (γ, 1) = _
  congr 1
  apply Prod.ext
  · show γ = residueHom (qMod K q) x
    apply Units.ext
    rw [coe_residueHom, residue_eq x (a := c) (b := 1)
      (by rw [sub_self]; exact Ideal.zero_mem _)
      (by rw [map_one, one_mul]; exact hx.symm), hc]
  · exact Subsingleton.elim _ _

section Main

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a : Ideal (𝓞 K)} (β : Basis ι ℤ a)
  (Φ : (ι → ℤ) → ℂ)

/-- In norm type, `idealVal(J) · conj N(J)^{it} = Φ(x) · N(a)^{it}` when `a J = (x)`. -/
theorem classG_ofNorm {T : InfType K} {t : ℝ} (hT : T.IsNormType t) (hU : UnitTwisted β Φ T)
    (J : integralIdealsPrimeTo (qMod K q)) {x : 𝓞 K} (hx0 : x ≠ 0)
    (hx : Ideal.span {x} = a * (J : Ideal (𝓞 K))) :
    classG β Φ T (GrossenChar.ofNorm (qMod K q) hT) J =
      resPart β Φ x * ((Ideal.absNorm a : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I) := by
  have hz : (((GrossenChar.ofNorm (qMod K q) hT).toHom J : Circle) : ℂ) =
      ((Ideal.absNorm (J : Ideal (𝓞 K)) : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I) := by
    have h := GrossenChar.ofNorm_val (qMod K q) hT J.2
    rw [GrossenChar.val_of_mem _ J.2] at h
    exact h
  have hzz : (((GrossenChar.ofNorm (qMod K q) hT).toHom J : Circle) : ℂ) *
      (starRingEnd ℂ) (((GrossenChar.ofNorm (qMod K q) hT).toHom J : Circle) : ℂ) = 1 := by
    rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
  unfold classG
  rw [idealVal_eq_of_span β Φ T hU _ x hx0 hx]
  unfold heckeVal
  rw [InfType.eval_eq_absNorm_cpow hT hx0, hx, map_mul Ideal.absNorm, Nat.cast_mul,
    Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← hz]
  rw [mul_assoc, mul_assoc, hzz, mul_one]

end Main

/-- **The coefficient of the norm character.** -/
theorem principalCoeff : PrincipalCoeff := by
  intro K _ _ ι _ _ a ha β q _ Φ T t hT hΦ hU
  classical
  have hI : (qMod K q).finitePart ≠ ⊥ := (qMod K q).finitePart_ne_bot
  haveI : Finite (𝓞 K ⧸ (qMod K q).finitePart) := Ring.HasFiniteQuotients.finiteQuotient hI
  haveI : Fintype (𝓞 K ⧸ (qMod K q).finitePart)ˣ := Fintype.ofFinite _
  haveI : Fintype (RayClassGroup (qMod K q)) := Fintype.ofFinite _
  -- an integral ideal `J0` prime to `q` with `a J0 = (x0)`
  have ha0 : a ∈ (Ideal (𝓞 K))⁰ := mem_nonZeroDivisors_iff_ne_zero.mpr ha
  obtain ⟨r0, hr0⟩ := rayClassToClassGroup_surjective (qMod K q) (ClassGroup.mk0 ⟨a, ha0⟩)⁻¹
  obtain ⟨J0, hJ0⟩ := idealClass_surjective (qMod K q) r0
  have hprin : (a * (J0 : Ideal (𝓞 K))).IsPrincipal :=
    (isPrincipal_mul_iff ha0 (qMod K q) J0).mpr (by rw [hJ0, hr0])
  obtain ⟨x0, hx0span⟩ : ∃ x0 : 𝓞 K, Ideal.span {x0} = a * (J0 : Ideal (𝓞 K)) := by
    haveI := hprin
    exact ⟨_, Ideal.span_singleton_generator _⟩
  have hJ0ne : (J0 : Ideal (𝓞 K)) ≠ ⊥ := ne_bot_of_mem_integralIdealsPrimeTo J0
  have hx0ne : x0 ≠ 0 := by
    intro h
    have h1 : a * (J0 : Ideal (𝓞 K)) = ⊥ := by
      rw [← hx0span, h]
      exact Ideal.span_singleton_eq_bot.mpr rfl
    exact (Ideal.mul_eq_bot.mp h1).elim ha hJ0ne
  have hx0a : x0 ∈ a := by
    have h1 : x0 ∈ a * (J0 : Ideal (𝓞 K)) := by
      rw [← hx0span]
      exact Ideal.mem_span_singleton_self x0
    exact Ideal.mul_le_left h1
  have hcop : (J0 : Ideal (𝓞 K)) ⊔ qIdeal K q = ⊤ :=
    (Modulus.isCoprimeTo_iff_sup_eq_top.mp (Modulus.mem_integralIdealsPrimeTo.mp J0.2)).2
  have hgen : Ideal.span {x0} ⊔ qIdeal K q * a = a := by
    rw [hx0span, mul_comm (qIdeal K q) a, ← Ideal.mul_sup, hcop, Ideal.mul_top]
  -- nonzero representatives of the residue units
  have hs : ∀ γ : (𝓞 K ⧸ (qMod K q).finitePart)ˣ, ∃ c : 𝓞 K, c ≠ 0 ∧
      Ideal.Quotient.mk (qMod K q).finitePart c = (γ : 𝓞 K ⧸ (qMod K q).finitePart) := by
    intro γ
    obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (γ : 𝓞 K ⧸ (qMod K q).finitePart)
    by_cases h0 : c = 0
    · refine ⟨((q : ℕ) : 𝓞 K), Nat.cast_ne_zero.mpr (NeZero.ne q), ?_⟩
      have hq : Ideal.Quotient.mk (qMod K q).finitePart ((q : ℕ) : 𝓞 K) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr
          (show ((q : ℕ) : 𝓞 K) ∈ qIdeal K q from Ideal.mem_span_singleton_self _)
      rw [hq, ← hc, h0, map_zero]
    · exact ⟨c, h0, hc⟩
  choose s hs0 hsγ using hs
  have hunit : ∀ γ : (𝓞 K ⧸ (qMod K q).finitePart)ˣ, s γ * s γ⁻¹ - 1 ∈ qIdeal K q := by
    intro γ
    show s γ * s γ⁻¹ - 1 ∈ (qMod K q).finitePart
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hsγ, hsγ, map_one, Units.mul_inv,
      sub_self]
  have hm : ∀ γ : (𝓞 K ⧸ (qMod K q).finitePart)ˣ,
      Ideal.span {s γ} ∈ integralIdealsPrimeTo (qMod K q) :=
    fun γ => span_mem_primeTo q (hs0 γ) (hunit γ)
  obtain ⟨hsum, hcard⟩ := sum_genGrid β q ha hx0a hgen Φ hΦ s (fun γ => ⟨_, hunit γ⟩)
    (fun γ γ' h => by
      apply Units.ext
      rw [← hsγ γ, ← hsγ γ']
      exact Ideal.Quotient.eq.mpr h)
    (fun c c' hcc => by
      have hcc' : Ideal.Quotient.mk (qMod K q).finitePart c *
          Ideal.Quotient.mk (qMod K q).finitePart c' = 1 := by
        rw [← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk (qMod K q).finitePart),
          ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
        exact hcc
      have hγ : ∃ γ : (𝓞 K ⧸ (qMod K q).finitePart)ˣ,
          (γ : 𝓞 K ⧸ (qMod K q).finitePart) = Ideal.Quotient.mk (qMod K q).finitePart c :=
        ⟨⟨_, _, hcc', by rw [mul_comm]; exact hcc'⟩, rfl⟩
      obtain ⟨γ, hγ⟩ := hγ
      exact ⟨γ, Ideal.Quotient.eq.mp (hγ.symm.trans (hsγ γ).symm)⟩)
  -- the class function on the coset `r0 · resRay(γ)`
  have hev : ∀ γ : (𝓞 K ⧸ (qMod K q).finitePart)ˣ,
      classFn β Φ T (GrossenChar.ofNorm (qMod K q) hT) (r0 * resRay K q γ) =
        resPart β Φ (x0 * s γ) * ((Ideal.absNorm a : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I) := by
    intro γ
    have h1 : r0 * resRay K q γ =
        idealClass (qMod K q) (J0 * ⟨Ideal.span {s γ}, hm γ⟩) := by
      rw [map_mul, hJ0, resRay_eq_idealClass q γ (hsγ γ) (hm γ)]
    rw [h1, classFn_idealClass β Φ T ha hΦ hU]
    refine classG_ofNorm q β Φ hT hU _ (mul_ne_zero hx0ne (hs0 γ)) ?_
    show Ideal.span {x0 * s γ} = a * ((J0 : Ideal (𝓞 K)) * Ideal.span {s γ})
    rw [← mul_assoc, ← hx0span, Ideal.span_singleton_mul_span_singleton]
  -- off the coset the class function vanishes
  have hvan : ∀ r : RayClassGroup (qMod K q), r0⁻¹ * r ∉ (resRay K q).range →
      classFn β Φ T (GrossenChar.ofNorm (qMod K q) hT) r = 0 := by
    intro r hr
    obtain ⟨J, rfl⟩ := idealClass_surjective (qMod K q) r
    rw [classFn_idealClass β Φ T ha hΦ hU]
    have hp : ¬ (a * (J : Ideal (𝓞 K))).IsPrincipal := by
      intro hp
      apply hr
      rw [range_resRay, MonoidHom.mem_ker, map_mul, map_inv, hr0,
        (isPrincipal_mul_iff ha0 (qMod K q) J).mp hp, inv_inv]
      exact mul_inv_cancel _
    unfold classG idealVal
    rw [dif_neg hp, zero_mul]
  have hgrp := sum_comp_hom_eq (resRay K q) r0
    (classFn β Φ T (GrossenChar.ofNorm (qMod K q) hT)) hvan
  rw [Finset.sum_congr rfl (fun γ _ => hev γ), ← Finset.sum_mul, hsum] at hgrp
  -- cardinalities
  have hk : Nat.card (resRay K q).ker * Nat.card (rayClassToClassGroup (qMod K q)).ker =
      (genGrid β q).card := by
    rw [← range_resRay, ← Subgroup.index_ker, Subgroup.card_mul_index, Nat.card_eq_fintype_card,
      hcard]
  have hR : Nat.card (rayClassToClassGroup (qMod K q)).ker * classNumber K =
      Nat.card (RayClassGroup (qMod K q)) := by
    have h1 : Nat.card (rayClassToClassGroup (qMod K q)).range = classNumber K := by
      rw [MonoidHom.range_eq_top.mpr (rayClassToClassGroup_surjective (qMod K q)),
        Subgroup.card_top]
      show Nat.card (ClassGroup (𝓞 K)) = Fintype.card (ClassGroup (𝓞 K))
      exact Nat.card_eq_fintype_card
    rw [← h1, ← Subgroup.index_ker, Subgroup.card_mul_index]
  have hkpos : (Nat.card (resRay K q).ker : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hmpos : (Nat.card (rayClassToClassGroup (qMod K q)).ker : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hhpos : ((classNumber K : ℕ) : ℂ) ≠ 0 := by
    refine Nat.cast_ne_zero.mpr ?_
    show Fintype.card (ClassGroup (𝓞 K)) ≠ 0
    exact Fintype.card_ne_zero
  have hY : ∑ r : RayClassGroup (qMod K q),
      classFn β Φ T (GrossenChar.ofNorm (qMod K q) hT) r =
        (∑ u ∈ genGrid β q, Φ (fun i => (u i : ℤ))) *
          ((Ideal.absNorm a : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I) /
            (Nat.card (resRay K q).ker : ℂ) :=
    eq_div_of_mul_eq hkpos ((mul_comm _ _).trans hgrp.symm)
  rw [finsum_eq_sum_of_fintype, hY]
  unfold genAvg
  rw [← hR, ← hk]
  push_cast
  first
    | (field_simp; done)
    | (field_simp; ring)

/-- `HeckePrimeSumError` from the prime number theorem for Grössencharacters alone. -/
theorem heckePrimeSumError_of_grossenPNT' (hG : GrossenPNT) : HeckePrimeSumError :=
  heckePrimeSumError_of_grossenPNT hG principalCoeff

end ManinKP.Kai
