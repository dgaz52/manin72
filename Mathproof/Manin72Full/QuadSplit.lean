module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.DirichletDensity
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.NumberTheory.RamificationInertia.Valuation
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.DedekindDomain.AdicValuation
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients
public import Mathlib.RingTheory.RamificationInertia.Basic
public import Mathproof.Manin72Full.TauHilbertLocal
public import Mathproof.Manin72Full.ZywinaSelmer

import all Mathlib.NumberTheory.NumberField.DirichletDensity

@[expose] public section

/-!
# Multiquadratic Frobenius: the algebraic core (lane P1, 2026-12-07)

Reduces `ManinKP.ZywinaSelmer.MultiquadraticFrobenius` to four analytic density inputs
(`ManinKP.MultiquadDensity.DensityInputs`) and proves the density-`1/2` input from the
TauCeti contraction theorem (passed as `ManinKP.QuadSplit.ContractionStmt`).

Route (no Kummer theory, no general Chebotarev):
* quadratic splitting: `K(√d)/K` built as `AdjoinRoot`; a prime of inertia degree one forces
  `d` to be a residue square, and a residue square at `p ∤ 2d` gives two primes over `p`
  (the nontrivial automorphism moves each one);
* local squares: `IsLocSq p d ↔ d` is a square mod `p` for `p ∤ 2d` (Hensel, `TauHilbert`);
* Fourier over `(ℤ/2)^m`: `2^m · 1_G = Σ_s ε_s · (residue symbol of ∏_{i∈s} dᵢ)`, so `G` has
  density `2^{-m} · #{s : ∏_{i∈s} dᵢ ∈ K²} > 0`, hence infinitely many primes.
-/

open IsDedekindDomain NumberField

namespace ManinKP.QuadSplit

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]

theorem isSquare_of_inertiaDeg_eq_one (α : 𝓞 F) (d : 𝓞 K)
    (hα : α * α = algebraMap (𝓞 K) (𝓞 F) d) (P : HeightOneSpectrum (𝓞 F))
    (hf : P.asIdeal.inertiaDeg (𝓞 K) = 1) :
    IsSquare (Ideal.Quotient.mk (P.asIdeal.under (𝓞 K)) d) := by
  set p := P.asIdeal.under (𝓞 K) with hp
  haveI : p.IsMaximal := (P.under (𝓞 K)).isMaximal
  haveI : P.asIdeal.IsMaximal := P.isMaximal
  haveI : P.asIdeal.LiesOver p := ⟨rfl⟩
  haveI : Finite (𝓞 F ⧸ P.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient P.ne_bot
  haveI : Finite (𝓞 K ⧸ p) := Ring.HasFiniteQuotients.finiteQuotient (P.under (𝓞 K)).ne_bot
  have hcard := Ideal.cardQuot_pow_inertiaDeg (R := 𝓞 K) (S := 𝓞 F) p P.asIdeal
  rw [hf, pow_one] at hcard
  let φ := algebraMap (𝓞 K ⧸ p) (𝓞 F ⧸ P.asIdeal)
  have hinj : Function.Injective φ := Ideal.algebraMap_quotient_injective
  have hsurj : Function.Surjective φ := by
    refine (hinj.bijective_of_nat_card_le ?_).2
    rw [← Submodule.cardQuot_apply, ← Submodule.cardQuot_apply]
    exact hcard.ge
  obtain ⟨b, hb⟩ := hsurj (Ideal.Quotient.mk P.asIdeal α)
  refine ⟨b, hinj ?_⟩
  rw [map_mul, hb, ← map_mul, hα]
  rfl

end ManinKP.QuadSplit

open IsDedekindDomain NumberField
open scoped Pointwise

namespace ManinKP.QuadSplit

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]

instance smulCommClassOK : SMulCommClass (F ≃ₐ[K] F) (𝓞 K) (𝓞 F) where
  smul_comm g r x := by
    ext
    simp only [Algebra.smul_def, map_mul, algebraMap.smul', smul_mul',
      ← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 F) F, IsScalarTower.algebraMap_apply (𝓞 K) K F,
      smul_algebraMap]

theorem smul_algebraMap_OK (τ : F ≃ₐ[K] F) (b : 𝓞 K) :
    τ • algebraMap (𝓞 K) (𝓞 F) b = algebraMap (𝓞 K) (𝓞 F) b := by
  rw [Algebra.algebraMap_eq_smul_one, smul_comm, smul_one]

/-- Over a prime `p ∤ 2d` at which `d` is a square mod `p`, the conjugate `τ • P` of a prime `P`
over `p` is a different prime. -/
theorem smul_ne_self (α : 𝓞 F) (d : 𝓞 K) (hα : α * α = algebraMap (𝓞 K) (𝓞 F) d)
    (τ : F ≃ₐ[K] F) (hτ : τ • α = -α) (p : Ideal (𝓞 K)) (h2 : (2 : 𝓞 K) ∉ p) (hd : d ∉ p)
    (hsq : IsSquare (Ideal.Quotient.mk p d)) (P : Ideal (𝓞 F)) [P.IsPrime]
    (hP : P.under (𝓞 K) = p) : τ • P ≠ P := by
  intro hfix
  obtain ⟨c, hc⟩ := hsq
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective c
  have hdb : d - b * b ∈ p := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hc, map_mul, sub_self]
  have hmem : ∀ x : 𝓞 K, algebraMap (𝓞 K) (𝓞 F) x ∈ P ↔ x ∈ p := by
    intro x; rw [← hP]; rfl
  set B := algebraMap (𝓞 K) (𝓞 F) b
  have hprod : (α - B) * (α + B) ∈ P := by
    have : (α - B) * (α + B) = algebraMap (𝓞 K) (𝓞 F) (d - b * b) := by
      rw [map_sub, map_mul, ← hα]; ring
    rw [this, hmem]; exact hdb
  have hτB : τ • B = B := smul_algebraMap_OK τ b
  have hτP : ∀ x ∈ P, τ • x ∈ P := fun x hx => hfix ▸ Ideal.smul_mem_pointwise_smul τ x P hx
  have h2b : 2 * b ∈ p := by
    rw [← hmem]
    rcases Ideal.IsPrime.mem_or_mem ‹P.IsPrime› hprod with h | h
    · have h' := hτP _ h
      rw [smul_sub, hτ, hτB] at h'
      have := P.neg_mem (P.add_mem h h')
      convert this using 1
      rw [map_mul, map_ofNat]; ring
    · have h' := hτP _ h
      rw [smul_add, hτ, hτB] at h'
      have := P.add_mem h h'
      convert this using 1
      rw [map_mul, map_ofNat]; ring
  haveI : p.IsPrime := hP ▸ Ideal.IsPrime.under (𝓞 K) P
  rcases Ideal.IsPrime.mem_or_mem this h2b with h | h
  · exact h2 h
  · apply hd
    have := p.add_mem hdb (p.mul_mem_left b h)
    simpa using this

/-- The primes of `𝓞 F` over a height-one prime `p`, as height-one primes. -/
def underEquivPrimesOver (p : HeightOneSpectrum (𝓞 K)) :
    {P : HeightOneSpectrum (𝓞 F) // P.under (𝓞 K) = p} ≃ p.asIdeal.primesOver (𝓞 F) where
  toFun P := ⟨P.1.asIdeal, P.1.isPrime, ⟨by have h := congrArg HeightOneSpectrum.asIdeal P.2; exact h.symm⟩⟩
  invFun Q := ⟨⟨Q.1, Q.2.1, fun h => p.ne_bot (by
      have := Q.2.2.over; rw [this, h]; exact Ideal.comap_bot_of_injective _
        (FaithfulSMul.algebraMap_injective _ _))⟩, by
      ext1; exact Q.2.2.over.symm⟩
  left_inv P := rfl
  right_inv Q := rfl

theorem fiber_card (α : 𝓞 F) (d : 𝓞 K) (hα : α * α = algebraMap (𝓞 K) (𝓞 F) d)
    (τ : F ≃ₐ[K] F) (hτ : τ • α = -α) [IsGalois K F] (hdeg : Module.finrank K F = 2)
    (p : HeightOneSpectrum (𝓞 K)) (h2 : (2 : 𝓞 K) ∉ p.asIdeal) (hd : d ∉ p.asIdeal)
    (hsq : IsSquare (Ideal.Quotient.mk p.asIdeal d)) :
    (∀ P : HeightOneSpectrum (𝓞 F), P.under (𝓞 K) = p → P.asIdeal.inertiaDeg (𝓞 K) = 1) ∧
      Nat.card {P : HeightOneSpectrum (𝓞 F) // P.under (𝓞 K) = p} = 2 := by
  have hG : Nat.card (F ≃ₐ[K] F) = 2 := (IsGalois.card_aut_eq_finrank K F).trans hdeg
  have key := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p.asIdeal (𝓞 F)
    (F ≃ₐ[K] F)
  rw [hG] at key
  obtain ⟨⟨Q, hQ⟩⟩ := Ideal.nonempty_primesOver (S := 𝓞 F) p.asIdeal
  haveI : Q.IsPrime := hQ.1
  haveI : Q.LiesOver p.asIdeal := hQ.2
  have hQu : Q.under (𝓞 K) = p.asIdeal := hQ.2.over.symm
  have hne := smul_ne_self α d hα τ hτ p.asIdeal h2 hd hsq Q hQu
  have hτQ : τ • Q ∈ p.asIdeal.primesOver (𝓞 F) :=
    ⟨Ideal.IsPrime.smul τ, ⟨by rw [Ideal.under_smul, hQu]⟩⟩
  have hfin := IsDedekindDomain.primesOver_finite p.asIdeal (𝓞 F)
  have hge : 2 ≤ (p.asIdeal.primesOver (𝓞 F)).ncard := by
    rw [← Set.ncard_pair hne]
    exact Set.ncard_le_ncard (by
      intro x hx; rcases hx with rfl | rfl
      · exact hτQ
      · exact hQ) hfin
  have hef : p.asIdeal.ramificationIdxIn (𝓞 F) * p.asIdeal.inertiaDegIn (𝓞 F) = 1 := by
    rcases Nat.lt_or_ge (p.asIdeal.ramificationIdxIn (𝓞 F) * p.asIdeal.inertiaDegIn (𝓞 F)) 2
      with h | h
    · interval_cases h' : p.asIdeal.ramificationIdxIn (𝓞 F) * p.asIdeal.inertiaDegIn (𝓞 F)
      · simp [h'] at key
      · rfl
    · nlinarith
  have hcard : (p.asIdeal.primesOver (𝓞 F)).ncard = 2 := by rw [hef, mul_one] at key; exact key
  refine ⟨fun P hP => ?_, ?_⟩
  · haveI : P.asIdeal.LiesOver p.asIdeal := ⟨by rw [← hP]; rfl⟩
    rw [← Ideal.inertiaDegIn_eq_inertiaDeg p.asIdeal P.asIdeal (F ≃ₐ[K] F)]
    exact Nat.eq_one_of_mul_eq_one_left hef
  · rw [Nat.card_congr (underEquivPrimesOver p), Nat.card_coe_set_eq, hcard]

end ManinKP.QuadSplit

open IsDedekindDomain NumberField Polynomial

namespace ManinKP.QuadSplit

variable {K : Type} [Field K] [NumberField K]

theorem exists_quadratic (d : 𝓞 K) (hns : ¬ IsSquare (algebraMap (𝓞 K) K d)) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : Algebra K F) (_ : IsGalois K F)
      (α : 𝓞 F) (τ : F ≃ₐ[K] F), Module.finrank K F = 2 ∧
        α * α = algebraMap (𝓞 K) (𝓞 F) d ∧ τ • α = -α := by
  set D : K := algebraMap (𝓞 K) K d with hD
  have hD0 : D ≠ 0 := fun h => hns ⟨0, by rw [h, mul_zero]⟩
  set g : K[X] := X ^ 2 - C D with hg
  have hmon : g.Monic := monic_X_pow_sub_C D two_ne_zero
  have hirr : Irreducible g := X_pow_sub_C_irreducible_of_prime Nat.prime_two
    (fun b hb => hns ⟨b, by rw [← hb]; ring⟩)
  haveI : Fact (Irreducible g) := ⟨hirr⟩
  let F := AdjoinRoot g
  let pb := AdjoinRoot.powerBasis' hmon
  haveI : Module.Finite K F := pb.finite
  haveI : NumberField F := NumberField.of_module_finite K F
  have hdeg : Module.finrank K F = 2 := by
    rw [pb.finrank]
    show g.natDegree = 2
    exact natDegree_X_pow_sub_C (R := K) _
  set r : F := AdjoinRoot.root g with hr
  have hr2 : r * r = algebraMap K F D := by
    have h := AdjoinRoot.eval₂_root g
    rw [hg, eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at h
    rw [← pow_two]; exact h
  have hrint : IsIntegral ℤ r := by
    refine IsIntegral.of_pow two_pos ?_
    rw [pow_two, hr2]
    exact d.2.map (IsScalarTower.toAlgHom ℤ K F)
  let α : 𝓞 F := ⟨r, hrint⟩
  have hα : α * α = algebraMap (𝓞 K) (𝓞 F) d := by
    ext1
    change r * r = algebraMap (𝓞 K) F d
    rw [hr2, hD, ← IsScalarTower.algebraMap_apply]
  have hroot : aeval (-r) (X ^ 2 - C D : K[X]) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, neg_sq, pow_two, hr2, sub_self]
  let σ : F →ₐ[K] F := AdjoinRoot.liftAlgHom g (Algebra.ofId K F) (-r) (by
    rw [← hroot, aeval_def]; rfl)
  have hσr : σ r = -r := AdjoinRoot.liftAlgHom_root _ _ _ _
  have hσσ : σ.comp σ = AlgHom.id K F := by
    apply AdjoinRoot.algHom_ext
    show σ (σ (AdjoinRoot.root g)) = AdjoinRoot.root g
    rw [← hr, hσr, map_neg, hσr, neg_neg]
  let τ : F ≃ₐ[K] F := AlgEquiv.ofAlgHom σ σ hσσ hσσ
  have hτr : τ r = -r := hσr
  have hr0 : r ≠ 0 := by
    intro h; apply hD0
    have := hr2; rw [h, zero_mul] at this
    exact (FaithfulSMul.algebraMap_injective K F) (by rw [← this, map_zero])
  have hτ1 : τ ≠ 1 := by
    intro h
    have : τ r = r := by rw [h]; rfl
    rw [hτr] at this
    exact hr0 (by linear_combination -this / 2)
  haveI : IsGalois K F := by
    apply IsGalois.of_card_aut_eq_finrank
    rw [hdeg]
    apply le_antisymm
    · rw [← hdeg, Nat.card_eq_fintype_card]; exact AlgEquiv.card_le
    · exact Nat.succ_le_of_lt (Finite.one_lt_card_iff_nontrivial.mpr ⟨⟨τ, 1, hτ1⟩⟩)
  refine ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, α, τ, hdeg, hα, ?_⟩
  ext1
  change τ r = -r
  exact hτr

end ManinKP.QuadSplit

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField

namespace ManinKP.QuadSplit

variable {K : Type*} [Field K] [NumberField K]

theorem adic_val_coe (p : HeightOneSpectrum (𝓞 K)) (x : K) :
    Valued.v (algebraMap K (p.adicCompletion K) x) = p.valuation K x :=
  valuedAdicCompletion_eq_valuation' p x

theorem adic_val_int (p : HeightOneSpectrum (𝓞 K)) (x : 𝓞 K) :
    Valued.v (algebraMap K (p.adicCompletion K) (algebraMap (𝓞 K) K x)) = p.intValuation x := by
  rw [adic_val_coe, valuation_of_algebraMap]

theorem adic_val_int_lt_one_iff (p : HeightOneSpectrum (𝓞 K)) (x : 𝓞 K) :
    Valued.v (algebraMap K (p.adicCompletion K) (algebraMap (𝓞 K) K x)) < 1 ↔ x ∈ p.asIdeal := by
  rw [adic_val_int, intValuation_lt_one_iff_mem]

theorem adic_val_int_eq_one_iff (p : HeightOneSpectrum (𝓞 K)) (x : 𝓞 K) :
    Valued.v (algebraMap K (p.adicCompletion K) (algebraMap (𝓞 K) K x)) = 1 ↔ x ∉ p.asIdeal := by
  rw [adic_val_int, intValuation_eq_one_iff]

/-- **Local squares at odd unramified-for-`d` places are residue squares.** -/
theorem isLocSq_iff_residue (p : HeightOneSpectrum (𝓞 K)) (hp2 : (2 : 𝓞 K) ∉ p.asIdeal)
    (d : 𝓞 K) (hd : d ∉ p.asIdeal) :
    ZywinaSelmer.IsLocSq p (algebraMap (𝓞 K) K d) ↔ IsSquare (Ideal.Quotient.mk p.asIdeal d) := by
  set ι : 𝓞 K → p.adicCompletion K := fun x => algebraMap K _ (algebraMap (𝓞 K) K x) with hι
  have hι_ring : ∀ x y, ι (x - y * y) = ι x - ι y * ι y := by
    intro x y; simp [hι, map_sub, map_mul]
  have hdv : Valued.v (ι d) = 1 := (adic_val_int_eq_one_iff p d).2 hd
  constructor
  · rintro ⟨s, hs⟩
    have hs1 : Valued.v s = 1 := by
      have h := congrArg Valued.v hs
      rw [map_mul] at h
      change Valued.v (ι d) = _ at h
      rw [hdv] at h
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : Valued.v s * Valued.v s < 1 := by
          calc Valued.v s * Valued.v s ≤ Valued.v s * 1 :=
                mul_le_mul' le_rfl (le_of_lt hlt)
            _ < 1 := by rw [mul_one]; exact hlt
        rw [← h] at this; exact lt_irrefl _ this
      · have : 1 < Valued.v s * Valued.v s := by
          calc (1 : _) < Valued.v s := hgt
            _ = Valued.v s * 1 := (mul_one _).symm
            _ ≤ Valued.v s * Valued.v s := mul_le_mul' le_rfl (le_of_lt hgt)
        rw [← h] at this; exact lt_irrefl _ this
    -- approximate `s` by an element of `K`, then by an element of `𝓞 K`
    have hnhds : {x : p.adicCompletion K | Valued.v (x - s) < 1} ∈ nhds s :=
      Valued.mem_nhds.2 ⟨1, fun x hx => by simpa using hx⟩
    obtain ⟨_, hy, ⟨y, rfl⟩⟩ := mem_closure_iff_nhds.1
      (HeightOneSpectrum.denseRange_algebraMap K p s) _ hnhds
    have hy' : Valued.v (algebraMap K (p.adicCompletion K) y - s) < 1 := hy
    have hyv : p.valuation K y ≤ 1 := by
      rw [← adic_val_coe]
      have : algebraMap K (p.adicCompletion K) y = (algebraMap K _ y - s) + s := by ring
      rw [this]
      exact (Valued.v.map_add _ _).trans (max_le hy'.le hs1.le)
    obtain ⟨a, ha⟩ := exists_valuation_sub_lt_of_integer p hyv 1
    have ha' : Valued.v (ι a - algebraMap K (p.adicCompletion K) y) < 1 := by
      rw [hι, ← map_sub, adic_val_coe]; exact_mod_cast ha
    have hsa : Valued.v (ι a - s) < 1 := by
      have : ι a - s = (ι a - algebraMap K _ y) + (algebraMap K _ y - s) := by ring
      rw [this]
      exact lt_of_le_of_lt (Valued.v.map_add _ _) (max_lt ha' hy')
    have hsum : Valued.v (ι a + s) ≤ 1 := by
      have : ι a + s = (ι a - s) + s + s := by ring
      rw [this]
      exact (Valued.v.map_add _ _).trans (max_le ((Valued.v.map_add _ _).trans
        (max_le hsa.le hs1.le)) hs1.le)
    have hkey : Valued.v (ι (d - a * a)) < 1 := by
      rw [hι_ring]
      have : ι d - ι a * ι a = -((ι a - s) * (ι a + s)) := by
        change algebraMap K _ (algebraMap (𝓞 K) K d) - _ = _
        rw [hs]; ring
      rw [this, Valuation.map_neg, map_mul]
      calc Valued.v (ι a - s) * Valued.v (ι a + s) ≤ Valued.v (ι a - s) * 1 :=
            mul_le_mul' le_rfl hsum
        _ < 1 := by rw [mul_one]; exact hsa
    have hmem := (adic_val_int_lt_one_iff p _).1 hkey
    refine ⟨Ideal.Quotient.mk _ a, ?_⟩
    rw [← map_mul, Ideal.Quotient.eq]; exact hmem
  · rintro ⟨c, hc⟩
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective c
    have hdb : d - b * b ∈ p.asIdeal := by
      rw [← Ideal.Quotient.eq, map_mul]; exact hc
    have hb : b ∉ p.asIdeal := by
      intro hb; apply hd
      have := p.asIdeal.add_mem hdb (p.asIdeal.mul_mem_left b hb)
      simpa using this
    have hbv : Valued.v (ι b) = 1 := (adic_val_int_eq_one_iff p b).2 hb
    have hb0 : ι b ≠ 0 := by intro h; rw [h, map_zero] at hbv; exact zero_ne_one hbv
    have ht : Valued.v (ι d * (ι b * ι b)⁻¹ - 1) < 1 := by
      have : ι d * (ι b * ι b)⁻¹ - 1 = ι (d - b * b) * (ι b * ι b)⁻¹ := by
        rw [hι_ring]; field_simp
      rw [this, map_mul, map_inv₀, map_mul, hbv, mul_one, inv_one, mul_one]
      exact (adic_val_int_lt_one_iff p _).2 hdb
    obtain ⟨r, hr⟩ := TauHilbert.adicCompletion_isSquare_of_val_sub_one_lt p hp2 _ ht
    refine ⟨r * ι b, ?_⟩
    change ι d = _
    have : ι d = (ι d * (ι b * ι b)⁻¹) * (ι b * ι b) := by field_simp
    rw [this, hr]; ring

end ManinKP.QuadSplit

open IsDedekindDomain NumberField Filter Topology

namespace ManinKP.MultiquadDensity

variable {K : Type*} [Field K] [NumberField K]

/-- The prime sum over a set, as a sum over all primes of an indicator. -/
theorem primeIdealZetaSum_eq_tsum_indicator (A : Set (HeightOneSpectrum (𝓞 K))) (s : ℝ) :
    A.primeIdealZetaSum s = ∑' p : HeightOneSpectrum (𝓞 K),
      A.indicator (fun _ => (1 : ℝ)) p * (Ideal.absNorm p.asIdeal : ℝ) ^ (-s) := by
  rw [NumberField.Set.primeIdealZetaSum_def, tsum_subtype A (fun p => (Ideal.absNorm p.asIdeal : ℝ) ^ (-s))]
  congr 1; ext p
  by_cases hp : p ∈ A <;> simp [hp]

/-- **Dirichlet density is linear in indicator identities.** If `1_G = ∑ⱼ cⱼ 1_{Aⱼ}` pointwise
and every `Aⱼ` has density `δⱼ`, then `G` has density `∑ⱼ cⱼ δⱼ`. -/
theorem hasDirichletDensity_of_indicator_eq {ι : Type*} (t : Finset ι)
    (hsum : ∀ s : ℝ, 1 < s → Summable fun p : HeightOneSpectrum (𝓞 K) =>
      (Ideal.absNorm p.asIdeal : ℝ) ^ (-s))
    (A : ι → Set (HeightOneSpectrum (𝓞 K))) (δ c : ι → ℝ)
    (hA : ∀ j ∈ t, (A j).HasDirichletDensity (δ j)) (G : Set (HeightOneSpectrum (𝓞 K)))
    (hid : ∀ p, G.indicator (fun _ => (1 : ℝ)) p =
      ∑ j ∈ t, c j * (A j).indicator (fun _ => (1 : ℝ)) p) :
    G.HasDirichletDensity (∑ j ∈ t, c j * δ j) := by
  unfold NumberField.Set.HasDirichletDensity
  have hlin : ∀ s : ℝ, 1 < s → G.primeIdealZetaSum s =
      ∑ j ∈ t, c j * (A j).primeIdealZetaSum s := by
    intro s hs
    have hw := hsum s hs
    have hsA : ∀ j, Summable fun p : HeightOneSpectrum (𝓞 K) =>
        c j * ((A j).indicator (fun _ => (1 : ℝ)) p * (Ideal.absNorm p.asIdeal : ℝ) ^ (-s)) := by
      intro j
      refine Summable.mul_left _ (hw.of_nonneg_of_le (fun p => ?_) (fun p => ?_))
      · exact mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) p) (by positivity)
      · by_cases hp : p ∈ A j <;> simp [hp]; positivity
    rw [primeIdealZetaSum_eq_tsum_indicator]
    simp_rw [primeIdealZetaSum_eq_tsum_indicator, hid, Finset.sum_mul, mul_assoc]
    rw [Summable.tsum_finsetSum (fun j _ => hsA j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [tsum_mul_left]
  have hT : Tendsto (fun s : ℝ => ∑ j ∈ t, c j * ((A j).primeIdealZetaSum s /
      (Set.univ : Set (HeightOneSpectrum (𝓞 K))).primeIdealZetaSum s)) (𝓝[>] 1)
      (𝓝 (∑ j ∈ t, c j * δ j)) :=
    tendsto_finsetSum _ fun j hj => (hA j hj).const_mul (c j)
  refine hT.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [hlin s hs, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- `±1` according to whether `x` is a square mod `p`. -/
noncomputable def sqSign (p : HeightOneSpectrum (𝓞 K)) (x : 𝓞 K) : ℝ :=
  open Classical in if IsSquare (Ideal.Quotient.mk p.asIdeal x) then 1 else -1

theorem sqSign_prod (p : HeightOneSpectrum (𝓞 K)) {ι : Type*} (s : Finset ι) (d : ι → 𝓞 K)
    (hd : ∀ i ∈ s, d i ∉ p.asIdeal) :
    sqSign p (∏ i ∈ s, d i) = ∏ i ∈ s, sqSign p (d i) := by
  classical
  letI : Field (𝓞 K ⧸ p.asIdeal) := Ideal.Quotient.field p.asIdeal
  haveI : Finite (𝓞 K ⧸ p.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient p.ne_bot
  letI : Fintype (𝓞 K ⧸ p.asIdeal) := Fintype.ofFinite _
  have key : ∀ x : 𝓞 K, x ∉ p.asIdeal →
      sqSign p x = ((quadraticChar (𝓞 K ⧸ p.asIdeal) (Ideal.Quotient.mk p.asIdeal x) : ℤ) : ℝ) := by
    intro x hx
    have h0 : Ideal.Quotient.mk p.asIdeal x ≠ 0 := by
      rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
    unfold sqSign
    rw [quadraticChar_apply, quadraticCharFun]
    simp only [h0, if_false]
    split_ifs <;> simp
  have hprod : (∏ i ∈ s, d i) ∉ p.asIdeal := by
    intro h
    obtain ⟨i, hi, hmem⟩ := (Ideal.IsPrime.prod_mem_iff (hp := p.isPrime)).1 h
    exact hd i hi hmem
  rw [key _ hprod, map_prod, map_prod, Int.cast_prod]
  exact Finset.prod_congr rfl fun i hi => (key _ (hd i hi)).symm

/-- `±1` sign of `e ∈ ℤ/2`. -/
noncomputable def zsign (e : ZMod 2) : ℝ := (-1) ^ e.val

theorem zsign_add (a b : ZMod 2) : zsign (a + b) = zsign a * zsign b := by
  unfold zsign
  rw [ZMod.val_add, ← pow_add, neg_one_pow_eq_pow_mod_two (n := a.val + b.val)]

theorem zsign_eq_one_iff (e : ZMod 2) : zsign e = 1 ↔ e = 0 := by
  unfold zsign
  rw [← ZMod.val_eq_zero]
  have h := ZMod.val_lt e
  interval_cases h' : e.val <;> norm_num

theorem zsign_eq_neg_one_iff (e : ZMod 2) : zsign e = -1 ↔ e ≠ 0 := by
  unfold zsign
  rw [Ne, ← ZMod.val_eq_zero]
  have h := ZMod.val_lt e
  interval_cases h' : e.val <;> norm_num

theorem zsign_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (ε : ι → ZMod 2) :
    ∏ i ∈ s, zsign (ε i) = zsign (∑ i ∈ s, ε i) := by
  induction s using Finset.induction_on with
  | empty => simp [zsign]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zsign_add]

/-- Per-prime Fourier identity. -/
theorem one_add_prod {m : ℕ} (σ χ : Fin m → ℝ) :
    ∏ i, (1 + σ i * χ i) = ∑ s ∈ (Finset.univ : Finset (Fin m)).powerset,
      ∏ i ∈ s, (σ i * χ i) := by
  simp_rw [add_comm (1 : ℝ)]
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.prod_const_one, mul_one]

/-- Finite modification preserves density. -/
theorem hasDirichletDensity_of_subset_finite_diff
    (hsum : ∀ s : ℝ, 1 < s → Summable fun p : HeightOneSpectrum (𝓞 K) =>
      (Ideal.absNorm p.asIdeal : ℝ) ^ (-s))
    (hfin0 : ∀ S : Set (HeightOneSpectrum (𝓞 K)), S.Finite → S.HasDirichletDensity 0)
    {A B : Set (HeightOneSpectrum (𝓞 K))} {δ : ℝ} (hA : A.HasDirichletDensity δ)
    (hBA : B ⊆ A) (hfin : (A \ B).Finite) : B.HasDirichletDensity δ := by
  have h := hasDirichletDensity_of_indicator_eq (Finset.univ : Finset Bool) hsum
    (fun j => if j then A else A \ B) (fun j => if j then δ else 0)
    (fun j => if j then 1 else -1)
    (by intro j _; cases j
        · simpa using hfin0 _ hfin
        · simpa using hA) B
    (by
      intro p
      simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, one_mul, neg_one_mul]
      by_cases hpB : p ∈ B
      · have hpA : p ∈ A := hBA hpB
        simp [hpB, hpA]
      · by_cases hpA : p ∈ A
        · simp [hpB, hpA]
        · simp [hpB, hpA])
  simpa using h

/-- An integral element that is a square in `K` is a square in `𝓞 K`. -/
theorem isSquare_of_isSquare_algebraMap (x : 𝓞 K) (h : IsSquare (algebraMap (𝓞 K) K x)) :
    IsSquare x := by
  obtain ⟨y, hy⟩ := h
  have hint : IsIntegral ℤ y := by
    refine IsIntegral.of_pow (n := 2) two_pos ?_
    rw [pow_two, ← hy]
    exact RingOfIntegers.isIntegral_coe x
  refine ⟨⟨y, hint⟩, ?_⟩
  exact RingOfIntegers.ext hy

/-- The set of primes dividing a nonzero element is finite. -/
theorem finite_primes_mem (x : 𝓞 K) (hx : x ≠ 0) :
    {p : HeightOneSpectrum (𝓞 K) | x ∈ p.asIdeal}.Finite := by
  refine (Ideal.finite_factors (I := Ideal.span {x}) ?_).subset ?_
  · rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
  · intro p hp
    exact Ideal.dvd_span_singleton.2 hp

theorem sign_eq_iff (a b : ℝ) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    a = b ↔ (a = 1 ↔ b = 1) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

theorem prod_one_add_eq {m : ℕ} (σ χ : Fin m → ℝ) (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (hχ : ∀ i, χ i = 1 ∨ χ i = -1) :
    ∏ i, (1 + σ i * χ i) = if ∀ i, σ i = χ i then (2 : ℝ) ^ m else 0 := by
  split_ifs with h
  · rw [Finset.prod_congr rfl (g := fun _ => (2 : ℝ)), Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    intro i _
    rw [h i]
    rcases hχ i with hc | hc <;> rw [hc] <;> norm_num
  · push_neg at h
    obtain ⟨i, hi⟩ := h
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have key : σ i * χ i = -1 := by
      rcases hσ i with hs | hs <;> rcases hχ i with hc | hc <;> simp_all
    rw [key]; norm_num

theorem zsign_cases (e : ZMod 2) : zsign e = 1 ∨ zsign e = -1 := by
  unfold zsign
  rcases neg_one_pow_eq_or ℝ e.val with h | h <;> simp [h]

theorem sqSign_cases (p : HeightOneSpectrum (𝓞 K)) (x : 𝓞 K) :
    sqSign p x = 1 ∨ sqSign p x = -1 := by
  unfold sqSign; split_ifs <;> simp

theorem sqSign_eq_one_iff (p : HeightOneSpectrum (𝓞 K)) (x : 𝓞 K) :
    sqSign p x = 1 ↔ IsSquare (Ideal.Quotient.mk p.asIdeal x) := by
  unfold sqSign; split_ifs with h <;> simp [h]; norm_num

/-- **Core: positive density of a residue sign pattern.** -/
theorem infinite_residue_pattern
    (hsum : ∀ s : ℝ, 1 < s → Summable fun p : HeightOneSpectrum (𝓞 K) =>
      (Ideal.absNorm p.asIdeal : ℝ) ^ (-s))
    (huniv : (Set.univ : Set (HeightOneSpectrum (𝓞 K))).HasDirichletDensity 1)
    (hfin0 : ∀ S : Set (HeightOneSpectrum (𝓞 K)), S.Finite → S.HasDirichletDensity 0)
    (hhalf : ∀ x : 𝓞 K, x ≠ 0 → ¬ IsSquare (algebraMap (𝓞 K) K x) →
      {p : HeightOneSpectrum (𝓞 K) | (2 : 𝓞 K) ∉ p.asIdeal ∧ x ∉ p.asIdeal ∧
        IsSquare (Ideal.Quotient.mk p.asIdeal x)}.HasDirichletDensity (1 / 2))
    (m : ℕ) (d : Fin m → 𝓞 K) (hd : ∀ i, d i ≠ 0) (ε : Fin m → ZMod 2)
    (hcons : ∀ s : Finset (Fin m), IsSquare (algebraMap (𝓞 K) K (∏ i ∈ s, d i)) →
      ∑ i ∈ s, ε i = 0) :
    {p : HeightOneSpectrum (𝓞 K) | (2 : 𝓞 K) ∉ p.asIdeal ∧ (∀ i, d i ∉ p.asIdeal) ∧
      ∀ i, (IsSquare (Ideal.Quotient.mk p.asIdeal (d i)) ↔ ε i = 0)}.Infinite := by
  classical
  set good : Set (HeightOneSpectrum (𝓞 K)) :=
    {p | (2 : 𝓞 K) ∉ p.asIdeal ∧ ∀ i, d i ∉ p.asIdeal} with hgood
  set G : Set (HeightOneSpectrum (𝓞 K)) := {p | (2 : 𝓞 K) ∉ p.asIdeal ∧
      (∀ i, d i ∉ p.asIdeal) ∧ ∀ i, (IsSquare (Ideal.Quotient.mk p.asIdeal (d i)) ↔ ε i = 0)}
    with hG
  let D : Finset (Fin m) → 𝓞 K := fun s => ∏ i ∈ s, d i
  have hD0 : ∀ s, D s ≠ 0 := fun s => Finset.prod_ne_zero_iff.2 fun i _ => hd i
  have h2 : (2 : 𝓞 K) ≠ 0 := two_ne_zero
  -- bad primes are finite
  have hbad : (Set.univ \ good).Finite := by
    refine (finite_primes_mem (2 * ∏ i, d i) (mul_ne_zero h2 (hD0 Finset.univ))).subset ?_
    intro p hp
    simp only [Set.mem_diff, Set.mem_univ, true_and, hgood, Set.mem_setOf_eq, not_and_or,
      not_forall, not_not] at hp
    simp only [Set.mem_setOf_eq]
    rcases hp with hp | ⟨i, hi⟩
    · exact Ideal.mul_mem_right _ _ hp
    · refine Ideal.mul_mem_left _ _ ?_
      exact (Ideal.IsPrime.prod_mem_iff (hp := p.isPrime)).2 ⟨i, Finset.mem_univ _, hi⟩
  have hgood1 : good.HasDirichletDensity 1 :=
    hasDirichletDensity_of_subset_finite_diff hsum hfin0 huniv (Set.subset_univ _) hbad
  have hDgood : ∀ s, ∀ p ∈ good, D s ∉ p.asIdeal := by
    intro s p hp hmem
    obtain ⟨i, _, hi⟩ := (Ideal.IsPrime.prod_mem_iff (hp := p.isPrime)).1 hmem
    exact hp.2 i hi
  let sq : Finset (Fin m) → Prop := fun s => IsSquare (algebraMap (𝓞 K) K (D s))
  let E : Finset (Fin m) → Set (HeightOneSpectrum (𝓞 K)) :=
    fun s => {p | p ∈ good ∧ IsSquare (Ideal.Quotient.mk p.asIdeal (D s))}
  let δ : Finset (Fin m) → ℝ := fun s => if sq s then 1 else 1 / 2
  have hE : ∀ s, (E s).HasDirichletDensity (δ s) := by
    intro s
    by_cases hs : sq s
    · have hEq : E s = good := by
        ext p
        refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
        obtain ⟨y, hy⟩ := isSquare_of_isSquare_algebraMap (D s) hs
        exact ⟨Ideal.Quotient.mk p.asIdeal y, by rw [hy, map_mul]⟩
      simp only [δ, hs, if_true]
      rw [hEq]; exact hgood1
    · simp only [δ, hs, if_false]
      refine hasDirichletDensity_of_subset_finite_diff hsum hfin0 (hhalf (D s) (hD0 s) hs) ?_
        (hbad.subset ?_)
      · intro p hp
        exact ⟨hp.1.1, hDgood s p hp.1, hp.2⟩
      · intro p hp
        refine ⟨Set.mem_univ _, fun hpg => hp.2 ⟨hpg, hp.1.2.2⟩⟩
  let c : Finset (Fin m) → ℝ := fun s => zsign (∑ i ∈ s, ε i)
  let k : ℝ := ((2 : ℝ) ^ m)⁻¹
  have hk : k * (2 : ℝ) ^ m = 1 := inv_mul_cancel₀ (by positivity)
  -- the per-prime identity
  have hmain : ∀ p, (2 : ℝ) ^ m * G.indicator (fun _ => (1 : ℝ)) p =
      ∑ s, 2 * c s * (E s).indicator (fun _ => (1 : ℝ)) p -
        (∑ s, c s) * good.indicator (fun _ => (1 : ℝ)) p := by
    intro p
    by_cases hp : p ∈ good
    · have hEs : ∀ s, (E s).indicator (fun _ => (1 : ℝ)) p = (sqSign p (D s) + 1) / 2 := by
        intro s
        by_cases hsq : IsSquare (Ideal.Quotient.mk p.asIdeal (D s))
        · have : p ∈ E s := ⟨hp, hsq⟩
          rw [Set.indicator_of_mem this, (sqSign_eq_one_iff p _).2 hsq]; norm_num
        · have : p ∉ E s := fun h => hsq h.2
          rw [Set.indicator_of_notMem this]
          rcases sqSign_cases p (D s) with h | h
          · exact absurd ((sqSign_eq_one_iff p _).1 h) hsq
          · rw [h]; norm_num
      have hrhs : ∑ s, 2 * c s * (E s).indicator (fun _ => (1 : ℝ)) p -
          (∑ s, c s) * good.indicator (fun _ => (1 : ℝ)) p =
          ∏ i, (1 + zsign (ε i) * sqSign p (d i)) := by
        rw [Set.indicator_of_mem hp, one_add_prod, Finset.powerset_univ, mul_one,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [hEs s, Finset.prod_mul_distrib, zsign_sum,
          ← sqSign_prod p s d (fun i _ => hp.2 i)]
        ring
      rw [hrhs, prod_one_add_eq _ _ (fun i => zsign_cases _) (fun i => sqSign_cases p _)]
      have hiff : (∀ i, zsign (ε i) = sqSign p (d i)) ↔ p ∈ G := by
        constructor
        · intro h
          refine ⟨hp.1, hp.2, fun i => ?_⟩
          rw [← sqSign_eq_one_iff, ← zsign_eq_one_iff]
          exact ((sign_eq_iff _ _ (zsign_cases _) (sqSign_cases p _)).1 (h i)).symm
        · intro h i
          refine (sign_eq_iff _ _ (zsign_cases _) (sqSign_cases p _)).2 ?_
          rw [sqSign_eq_one_iff, zsign_eq_one_iff]
          exact (h.2.2 i).symm
      by_cases hpG : p ∈ G
      · rw [if_pos (hiff.2 hpG), Set.indicator_of_mem hpG, mul_one]
      · rw [if_neg (fun h => hpG (hiff.1 h)), Set.indicator_of_notMem hpG, mul_zero]
    · have hpG : p ∉ G := fun h => hp ⟨h.1, h.2.1⟩
      have hpE : ∀ s, p ∉ E s := fun s h => hp h.1
      rw [Set.indicator_of_notMem hpG, Set.indicator_of_notMem hp]
      simp [Set.indicator_of_notMem (hpE _)]
  -- assemble the density
  let A : Option (Finset (Fin m)) → Set (HeightOneSpectrum (𝓞 K)) :=
    fun j => j.elim good E
  let δ' : Option (Finset (Fin m)) → ℝ := fun j => j.elim 1 δ
  let c' : Option (Finset (Fin m)) → ℝ := fun j => j.elim (-∑ s, k * c s) (fun s => k * (2 * c s))
  have hGd := hasDirichletDensity_of_indicator_eq (Finset.univ) hsum A δ' c'
    (by intro j _; cases j
        · exact hgood1
        · exact hE _) G
    (by
      intro p
      rw [Fintype.sum_option]
      have hkC : ∑ s, k * c s = k * ∑ s, c s := by rw [Finset.mul_sum]
      have hkS : ∑ s, c' (some s) * (A (some s)).indicator (fun _ => (1 : ℝ)) p =
          k * ∑ s, 2 * c s * (E s).indicator (fun _ => (1 : ℝ)) p := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [c', A, Option.elim]
        ring
      rw [hkS]
      simp only [c', A, Option.elim]
      linear_combination k * hmain p - G.indicator (fun _ => (1 : ℝ)) p * hk +
        good.indicator (fun _ => (1 : ℝ)) p * hkC)
  -- the density is positive
  have hval : ∑ j, c' j * δ' j = k * ∑ s, (if sq s then (1 : ℝ) else 0) := by
    rw [Fintype.sum_option, Finset.mul_sum]
    simp only [c', δ', Option.elim, mul_one]
    rw [neg_add_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hs : sq s
    · have hc : c s = 1 := (zsign_eq_one_iff _).2 (hcons s hs)
      simp only [δ, hs, if_true, hc]; ring
    · simp only [δ, hs, if_false]; ring
  have hpos : 0 < ∑ j, c' j * δ' j := by
    rw [hval]
    refine mul_pos (by positivity) ?_
    have h0 : sq ∅ := by simp [sq, D]
    calc (0 : ℝ) < (if sq ∅ then 1 else 0) := by simp [h0]
      _ ≤ ∑ s, (if sq s then (1 : ℝ) else 0) :=
        Finset.single_le_sum (f := fun s => if sq s then (1 : ℝ) else 0)
          (fun s _ => by split_ifs <;> norm_num) (Finset.mem_univ _)
  intro hfin
  have h1 := hGd.dirichletDensity_eq
  have h2 := (hfin0 G hfin).dirichletDensity_eq
  rw [h1] at h2
  exact hpos.ne' h2

end ManinKP.MultiquadDensity

namespace ManinKP.MultiquadDensity

/-- The four analytic inputs over `K` (all supplied by the TauCeti Dirichlet-density library):
convergence of the prime zeta sum, density `1` of all primes, density `0` of finite sets, and
density `1/2` of the primes at which a nonsquare is a residue square. -/
def DensityInputs (K : Type*) [Field K] [NumberField K] : Prop :=
  (∀ s : ℝ, 1 < s → Summable fun p : HeightOneSpectrum (𝓞 K) =>
      (Ideal.absNorm p.asIdeal : ℝ) ^ (-s)) ∧
  (Set.univ : Set (HeightOneSpectrum (𝓞 K))).HasDirichletDensity 1 ∧
  (∀ S : Set (HeightOneSpectrum (𝓞 K)), S.Finite → S.HasDirichletDensity 0) ∧
  (∀ x : 𝓞 K, x ≠ 0 → ¬ IsSquare (algebraMap (𝓞 K) K x) →
      {p : HeightOneSpectrum (𝓞 K) | (2 : 𝓞 K) ∉ p.asIdeal ∧ x ∉ p.asIdeal ∧
        IsSquare (Ideal.Quotient.mk p.asIdeal x)}.HasDirichletDensity (1 / 2))

theorem isSquare_mul_sq_iff {L : Type*} [Field L] (a c : L) (hc : c ≠ 0) :
    IsSquare (a * c ^ 2) ↔ IsSquare a := by
  constructor
  · intro h
    have : a = a * c ^ 2 * (c⁻¹ * c⁻¹) := by field_simp
    rw [this]
    exact h.mul ⟨c⁻¹, rfl⟩
  · intro h
    exact h.mul ⟨c, sq c⟩

/-- **`MultiquadraticFrobenius` from the density inputs.** -/
theorem multiquadraticFrobenius_of_densityInputs
    (H : ∀ (K : Type) [Field K] [NumberField K], DensityInputs K) :
    ZywinaSelmer.MultiquadraticFrobenius := by
  intro K _ _ m u ε hu hcons T
  obtain ⟨hsum, huniv, hfin0, hhalf⟩ := H K
  have hdiv : ∀ i, ∃ ab : 𝓞 K × 𝓞 K, ab.2 ≠ 0 ∧
      u i = algebraMap (𝓞 K) K ab.1 / algebraMap (𝓞 K) K ab.2 := by
    intro i
    obtain ⟨a, b, hb, h⟩ := IsFractionRing.div_surjective (A := 𝓞 K) (u i)
    exact ⟨(a, b), nonZeroDivisors.ne_zero hb, h.symm⟩
  choose ab hb0 hab using hdiv
  set d : Fin m → 𝓞 K := fun i => (ab i).1 * (ab i).2 with hd_def
  have hbK : ∀ i, algebraMap (𝓞 K) K (ab i).2 ≠ 0 := fun i => by
    rw [Ne, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 K) K)]; exact hb0 i
  -- `uᵢ = dᵢ · (bᵢ⁻¹)²`
  have hud : ∀ i, u i = algebraMap (𝓞 K) K (d i) * ((algebraMap (𝓞 K) K (ab i).2)⁻¹) ^ 2 := by
    intro i
    rw [hab i, hd_def]
    simp only [map_mul]
    field_simp
  have hd0 : ∀ i, d i ≠ 0 := by
    intro i h
    apply hu i
    rw [hud i, h, map_zero, zero_mul]
  have hcons' : ∀ s : Finset (Fin m), IsSquare (algebraMap (𝓞 K) K (∏ i ∈ s, d i)) →
      ∑ i ∈ s, ε i = 0 := by
    intro s hs
    apply hcons s
    have hprod : ∏ i ∈ s, u i = algebraMap (𝓞 K) K (∏ i ∈ s, d i) *
        (∏ i ∈ s, (algebraMap (𝓞 K) K (ab i).2)⁻¹) ^ 2 := by
      rw [map_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => hud i
    rw [hprod, isSquare_mul_sq_iff _ _ (Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (hbK i))]
    exact hs
  have hinf := infinite_residue_pattern hsum huniv hfin0 hhalf m d hd0 ε hcons'
  obtain ⟨p, hpG, hpT⟩ := (hinf.diff T.finite_toSet).nonempty
  refine ⟨p, hpT, fun i => ?_⟩
  have hloc : ZywinaSelmer.IsLocSq p (u i) ↔ ZywinaSelmer.IsLocSq p (algebraMap (𝓞 K) K (d i)) := by
    unfold ZywinaSelmer.IsLocSq
    rw [hud i, map_mul, map_pow, isSquare_mul_sq_iff]
    rw [Ne, map_eq_zero_iff _ (algebraMap K (p.adicCompletion K)).injective]
    exact inv_ne_zero (hbK i)
  rw [hloc, ManinKP.QuadSplit.isLocSq_iff_residue p hpG.1 (d i) (hpG.2.1 i)]
  exact hpG.2.2 i

end ManinKP.MultiquadDensity

namespace ManinKP.QuadSplit

open ManinKP.MultiquadDensity

/-- The contraction statement (TauCeti `NumberField.Set.hasDirichletDensity_contraction`),
specialised to an extension `F/K`, as a hypothesis. -/
def ContractionStmt (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [Algebra K F] (T : Set (HeightOneSpectrum (𝓞 F)))
    (S Z : Set (HeightOneSpectrum (𝓞 K))) (c : ℕ), Z.HasDirichletDensity 0 →
    (∀ 𝔓 ∈ T, 𝔓.asIdeal.inertiaDeg (𝓞 K) = 1 → 𝔓.under (𝓞 K) ∉ Z → 𝔓.under (𝓞 K) ∈ S) →
    c ≠ 0 →
    (∀ 𝔭 ∈ S \ Z, Nat.card {𝔓 // 𝔓.under (𝓞 K) = 𝔭 ∧ 𝔓 ∈ T ∧
      𝔓.asIdeal.inertiaDeg (𝓞 K) = 1} = c) →
    ∀ δ : ℝ, T.HasDirichletDensity δ ↔ S.HasDirichletDensity (δ / c)

/-- **Quadratic Chebotarev, Dirichlet form.** For a nonsquare `x ∈ 𝓞 K`, the primes `p ∤ 2x` at
which `x` is a square mod `p` have Dirichlet density `1/2`. -/
theorem hasDirichletDensity_residue_square {K : Type} [Field K] [NumberField K]
    (hcontr : ContractionStmt K)
    (hunivF : ∀ (F : Type) [Field F] [NumberField F],
      (Set.univ : Set (HeightOneSpectrum (𝓞 F))).HasDirichletDensity 1)
    (hfin0 : ∀ S : Set (HeightOneSpectrum (𝓞 K)), S.Finite → S.HasDirichletDensity 0)
    (x : 𝓞 K) (hx0 : x ≠ 0) (hns : ¬ IsSquare (algebraMap (𝓞 K) K x)) :
    {p : HeightOneSpectrum (𝓞 K) | (2 : 𝓞 K) ∉ p.asIdeal ∧ x ∉ p.asIdeal ∧
      IsSquare (Ideal.Quotient.mk p.asIdeal x)}.HasDirichletDensity (1 / 2) := by
  obtain ⟨F, _, _, _, _, α, τ, hdeg, hα, hτ⟩ := exists_quadratic x hns
  set Z : Set (HeightOneSpectrum (𝓞 K)) := {p | (2 : 𝓞 K) ∈ p.asIdeal ∨ x ∈ p.asIdeal} with hZ
  have hZfin : Z.Finite := by
    refine (finite_primes_mem (2 * x) (mul_ne_zero two_ne_zero hx0)).subset ?_
    intro p hp
    rcases hp with hp | hp
    · exact Ideal.mul_mem_right _ _ hp
    · exact Ideal.mul_mem_left _ _ hp
  have h := hcontr F Set.univ
    {p : HeightOneSpectrum (𝓞 K) | (2 : 𝓞 K) ∉ p.asIdeal ∧ x ∉ p.asIdeal ∧
      IsSquare (Ideal.Quotient.mk p.asIdeal x)} Z 2 (hfin0 Z hZfin)
    (by
      intro 𝔓 _ hf hnZ
      simp only [hZ, Set.mem_setOf_eq, not_or] at hnZ
      exact ⟨hnZ.1, hnZ.2, isSquare_of_inertiaDeg_eq_one α x hα 𝔓 hf⟩)
    two_ne_zero
    (by
      intro 𝔭 h𝔭
      obtain ⟨⟨h2, hx, hsq⟩, _⟩ := h𝔭
      obtain ⟨hall, hcard⟩ := fiber_card α x hα τ hτ hdeg 𝔭 h2 hx hsq
      rw [← hcard]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun P =>
        ⟨fun h => h.1, fun h => ⟨h, Set.mem_univ _, hall P h⟩⟩))
    1
  have h' := h.1 (hunivF F)
  norm_num at h'
  simpa using h'

end ManinKP.QuadSplit
