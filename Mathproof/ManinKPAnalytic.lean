module

public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Data.Finite.Sigma
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace ManinKP

open Polynomial

/-- The explicit polynomial in Poonen, "Rank stability makes rings of integers
diophantine", Lemma 2.1, has a root modulo every nonzero integer. -/
theorem exists_int_dvd_guard (c : ℤ) (hc : c ≠ 0) :
    ∃ x : ℤ, c ∣ (2 * x - 1) * (3 * x - 1) := by
  let n := c.natAbs
  have hn : n ≠ 0 := by simpa [n] using hc
  let k := n.factorization 2
  let a : ℕ := 2 ^ k
  let b : ℕ := n / a
  have hab : a * b = n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have h2b : Nat.Coprime 2 b := Nat.coprime_ordCompl Nat.prime_two hn
  have habC : IsCoprime (a : ℤ) (b : ℤ) := by
    exact (h2b.pow_left k).isCoprime
  have h3a : IsCoprime (3 : ℤ) (a : ℤ) := by
    exact ((by decide : Nat.Coprime 3 2).pow_right k).isCoprime
  obtain ⟨r, s, hrs⟩ := habC
  obtain ⟨u, v, huv⟩ := h3a
  obtain ⟨w, z, hwz⟩ := h2b.isCoprime
  let x := u * (s * (b : ℤ)) + w * (r * (a : ℤ))
  have hA : (a : ℤ) ∣ 3 * x - 1 := by
    refine ⟨-v + 3 * r * (w - u), ?_⟩
    rw [show x = u + r * (a : ℤ) * (w - u) by
      dsimp [x]
      rw [show s * (b : ℤ) = 1 - r * (a : ℤ) by linarith]
      ring]
    linear_combination huv
  have hB : (b : ℤ) ∣ 2 * x - 1 := by
    refine ⟨-z + 2 * s * (u - w), ?_⟩
    rw [show x = w + s * (b : ℤ) * (u - w) by
      dsimp [x]
      rw [show r * (a : ℤ) = 1 - s * (b : ℤ) by linarith]
      ring]
    linear_combination hwz
  refine ⟨x, Int.dvd_natAbs_self.trans ?_⟩
  have hProd : ((a : ℤ) * (b : ℤ)) ∣ (2 * x - 1) * (3 * x - 1) := by
    rw [mul_comm (a : ℤ) (b : ℤ)]
    exact mul_dvd_mul hB hA
  exact (by exact_mod_cast hab : (a : ℤ) * (b : ℤ) = (n : ℤ)) ▸ hProd

variable {R : Type*} [CommRing R] [IsDomain R]

/-- A nonzero integral element divides a nonzero rational integer. The
constant coefficient of the minimal polynomial provides the integer. -/
theorem exists_ne_zero_int_dvd_of_isIntegral {a : R} (hi : IsIntegral ℤ a) (ha : a ≠ 0) :
    ∃ c : ℤ, c ≠ 0 ∧ a ∣ (c : R) := by
  let p := minpoly ℤ a
  have hp0 : p.coeff 0 ≠ 0 := by
    intro hz
    have heq : p.divX * X = p := by simpa [hz] using divX_mul_X_add p
    have hzero : aeval a p.divX = 0 := by
      have he := congrArg (aeval a) heq
      change aeval a (p.divX * X) = aeval a p at he
      rw [map_mul, aeval_X, show aeval a p = 0 from minpoly.aeval ℤ a] at he
      exact (mul_eq_zero.mp he).resolve_right ha
    have hmon : p.divX.Monic := by
      have hm : p.leadingCoeff = 1 := (minpoly.monic hi).leadingCoeff
      rwa [← heq, leadingCoeff_mul_X] at hm
    exact (not_le_of_gt (degree_divX_lt (minpoly.ne_zero hi))) (minpoly.min ℤ a hmon hzero)
  refine ⟨p.coeff 0, hp0, -aeval a p.divX, ?_⟩
  have h := congrArg (aeval a) (X_mul_divX_add p)
  change aeval a (X * p.divX + C (p.coeff 0)) = aeval a p at h
  rw [map_add, map_mul, aeval_X, aeval_C, show aeval a p = 0 from minpoly.aeval ℤ a] at h
  rw [algebraMap_int_eq] at h
  rw [mul_neg, eq_neg_iff_add_eq_zero]
  simpa [add_comm] using h

variable [CharZero R]

/-- Uniform Diophantine denominator guard in a characteristic-zero integral
domain integral over the integers. Specializes to every number ring. -/
theorem ne_zero_iff_guard [Algebra.IsIntegral ℤ R] (a : R) :
    a ≠ 0 ↔ ∃ x y : R, (2 * x - 1) * (3 * x - 1) = y * a := by
  constructor
  · intro ha
    obtain ⟨c, hc, hd⟩ := exists_ne_zero_int_dvd_of_isIntegral
      (Algebra.IsIntegral.isIntegral a) ha
    obtain ⟨x, hx⟩ := exists_int_dvd_guard c hc
    have hxR := (algebraMap ℤ R).map_dvd hx
    obtain ⟨y, hy⟩ := hd.trans hxR
    exact ⟨x, y, by simpa [mul_comm] using hy⟩
  · rintro ⟨x, y, h⟩ rfl
    have hh : (2 * x - 1) * (3 * x - 1) = 0 := by simpa using h
    have hnon (k : ℤ) (hk : ¬ IsUnit k) : (k : R) * x - 1 ≠ 0 := by
      intro hz
      have hu : IsUnit (algebraMap ℤ R k) := by
        rw [algebraMap_int_eq]
        exact IsUnit.of_mul_eq_one x (sub_eq_zero.mp hz)
      exact hk ((isUnit_map_iff (algebraMap ℤ R) k).mp hu)
    rcases mul_eq_zero.mp hh with h2 | h3
    · exact hnon 2 (by decide) (by simpa using h2)
    · exact hnon 3 (by decide) (by simpa using h3)

open scoped NumberField in
theorem numberRing_ne_zero_iff_guard (K : Type*) [Field K] [NumberField K]
    (a : 𝓞 K) :
    a ≠ 0 ↔ ∃ x y : 𝓞 K, (2 * x - 1) * (3 * x - 1) = y * a :=
  ne_zero_iff_guard a

section FullRank

variable {M : Type*} [AddCommGroup M] [Module.Finite ℤ M]

/-- The finite-index step used in Poonen's rank-stability argument. This
applies to Mordell–Weil groups, including their torsion. -/
theorem finite_quotient_of_equal_rank (N : Submodule ℤ M)
    (h : Module.finrank ℤ N = Module.finrank ℤ M) : Finite (M ⧸ N) := by
  apply Module.finite_of_fg_torsion
  apply Module.finrank_eq_zero_iff_isTorsion.mp
  have hN := N.finrank_quotient_add_finrank
  rwa [h, Nat.add_eq_right] at hN

/-- A finite-index subgroup contains all multiples by one fixed positive
integer. The multiplier is the order of the quotient group. -/
theorem exists_pos_nsmul_mem_of_equal_rank (N : Submodule ℤ M)
    (h : Module.finrank ℤ N = Module.finrank ℤ M) :
    ∃ d : ℕ, 0 < d ∧ ∀ x : M, d • x ∈ N := by
  let : Finite (M ⧸ N) := finite_quotient_of_equal_rank N h
  let : Fintype (M ⧸ N) := Fintype.ofFinite _
  refine ⟨Fintype.card (M ⧸ N), Fintype.card_pos, fun x => ?_⟩
  rw [← Submodule.Quotient.mk_eq_zero]
  change N.mkQ (Fintype.card (M ⧸ N) • x) = 0
  rw [map_nsmul]
  exact card_nsmul_eq_zero

/-- Poonen's finite union of translates of the full ambient multiple subgroup.
In the Mordell–Weil application the translating points are fixed constants,
and the variable ranges over the ambient group. -/
theorem exists_finite_nsmul_cosets_of_equal_rank (N : Submodule ℤ M)
    (h : Module.finrank ℤ N = Module.finrank ℤ M) :
    ∃ (d : ℕ) (C : Finset M), 0 < d ∧
      ∀ x : M, x ∈ N ↔ ∃ c ∈ C, ∃ y : M, x = c + d • y := by
  classical
  obtain ⟨d, hd, hmul⟩ := exists_pos_nsmul_mem_of_equal_rank N h
  let H : AddSubgroup M := (nsmulAddMonoidHom (α := M) d).range
  let : AddGroup.FG M := Module.Finite.iff_addGroup_fg.mp inferInstance
  let : H.FiniteIndex := AddSubgroup.finiteIndex_range_nsmulAddMonoidHom_of_fg M hd.ne'
  let q : M →+ M ⧸ H := QuotientAddGroup.mk' H
  let Cq := Set.range fun c : N => q c
  let : Fintype Cq := Fintype.ofFinite _
  let rep (z : Cq) : N := z.property.choose
  have hrep (z : Cq) : q (rep z) = z := z.property.choose_spec
  refine ⟨d, Finset.univ.image fun z : Cq => (rep z : M), hd, fun x => ⟨?_, ?_⟩⟩
  · intro hx
    let z : Cq := ⟨q x, ⟨⟨x, hx⟩, rfl⟩⟩
    have he : q x = q (rep z) := (hrep z).symm
    have hzero : q (x - rep z) = 0 := by rw [map_sub, he, sub_self]
    have hH : x - rep z ∈ H := by
      exact (QuotientAddGroup.eq_zero_iff (x - (rep z : M))).mp hzero
    obtain ⟨y, hy⟩ := hH
    refine ⟨rep z, Finset.mem_image.mpr ⟨z, Finset.mem_univ _, rfl⟩, y, ?_⟩
    rw [show d • y = x - rep z from hy, add_sub_cancel]
  · rintro ⟨c, hc, y, rfl⟩
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hc
    exact N.add_mem (rep z).property (hmul y)

end FullRank

section GaloisIntersection

universe u

open NumberField
open scoped NumberField

/-- In a Galois number field, the maximal totally real subfield is the
intersection of a finite family of index-two subfields, as in Shlapentokh's
reduction reproduced in Poonen, Theorem 5.1. The family may be empty. -/
theorem exists_finite_quadratic_intersection (K : Type u) [Field K] [NumberField K]
    [IsGalois ℚ K] :
    ∃ (ι : Type u) (_ : Finite ι) (L : ι → IntermediateField ℚ K),
      (∀ i, Module.finrank (L i) K = 2) ∧
      ∀ x : K, x ∈ maximalRealSubfield K ↔ ∀ i, x ∈ L i := by
  let I := {σ : K ≃ₐ[ℚ] K // ∃ φ : K →+* ℂ, ComplexEmbedding.IsConj φ σ ∧ σ ≠ 1}
  let L (i : I) : IntermediateField ℚ K := IntermediateField.fixedField (Subgroup.zpowers i.val)
  refine ⟨I, inferInstance, L, ?_, fun x => ?_⟩
  · intro i
    obtain ⟨φ, hφ, hne⟩ := i.property
    change Module.finrank (IntermediateField.fixedField (Subgroup.zpowers i.val)) K = 2
    rw [IntermediateField.finrank_fixedField_eq_card, Nat.card_zpowers]
    exact ComplexEmbedding.orderOf_isConj_two_of_ne_one hφ hne
  · rw [mem_maximalRealSubfield_iff]
    constructor
    · intro hx i
      obtain ⟨φ, hφ, _⟩ := i.property
      have heq : i.val x = x := φ.injective ((hφ.eq x).trans (hx φ))
      exact (IntermediateField.mem_fixedField_iff _ x).mpr fun σ hσ =>
        smul_eq_self_of_mem_zpowers hσ heq
    · intro hx φ
      obtain ⟨σ, hσ⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq
        (k := ℚ) φ (ComplexEmbedding.conjugate φ) (Subsingleton.elim _ _)
      have hconj : ComplexEmbedding.IsConj φ σ.symm := hσ.symm
      by_cases he : σ.symm = 1
      · have hr := (ComplexEmbedding.isConj_one_iff).mp (he ▸ hconj)
        exact RingHom.congr_fun (ComplexEmbedding.isReal_iff.mp hr) x
      · let i : I := ⟨σ.symm, φ, hconj, he⟩
        have hfix := (IntermediateField.mem_fixedField_iff _ x).mp (hx i)
          i.val (Subgroup.mem_zpowers _)
        exact (hconj.eq x).symm.trans (congrArg φ hfix)

/-- Being the image of an integer of the smaller field is equivalent to
having its underlying value in that field. -/
theorem ringOfIntegers_mem_range_iff {K L : Type*} [Field K] [Field L]
    (f : K →+* L) (x : 𝓞 L) :
    x ∈ Set.range (RingOfIntegers.mapRingHom f) ↔ (x : L) ∈ Set.range f := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨(y : K), rfl⟩
  · rintro ⟨y, hy⟩
    have hi : IsIntegral ℤ y :=
      (isIntegral_algHom_iff f.toIntAlgHom f.injective).mp (hy ▸ x.property)
    exact ⟨⟨y, hi⟩, RingOfIntegers.ext hy⟩

/-- The intersection of the rings of integers of the quadratic fixed
fields is the ring of integers of the maximal totally real subfield,
viewed inside the ambient ring of integers. -/
theorem ringOfIntegers_finite_quadratic_intersection (K : Type u) [Field K]
    [NumberField K] [IsGalois ℚ K] :
    ∃ (ι : Type u) (_ : Finite ι) (L : ι → IntermediateField ℚ K),
      (∀ i, Module.finrank (L i) K = 2) ∧
      ∀ x : 𝓞 K,
        x ∈ Set.range (RingOfIntegers.mapRingHom (maximalRealSubfield K).subtype) ↔
          ∀ i, x ∈ Set.range (RingOfIntegers.mapRingHom (L i).val.toRingHom) := by
  obtain ⟨ι, hf, L, hd, hL⟩ := exists_finite_quadratic_intersection K
  refine ⟨ι, hf, L, hd, fun x => ?_⟩
  simp only [ringOfIntegers_mem_range_iff]
  have hc (E : Subfield K) :
      (x : K) ∈ Set.range E.subtype ↔ (x : K) ∈ E := by
    exact ⟨fun ⟨y, hy⟩ => hy ▸ y.property, fun h => ⟨⟨(x : K), h⟩, rfl⟩⟩
  exact (hc _).trans ((hL (x : K)).trans (forall_congr' fun i => (hc (L i).toSubfield).symm))

end GaloisIntersection

section SystemDiophantine

universe u v
variable {R : Type u} [CommRing R]

/-- Definability by finitely many polynomial equations with finitely many
existentially quantified witnesses and one free variable. -/
def SystemDiophantine (S : Set R) : Prop :=
  ∃ (m n : Type v) (_ : Finite m) (_ : Finite n) (p : m → MvPolynomial (Unit ⊕ n) R),
    ∀ x : R, x ∈ S ↔ ∃ w : n → R, ∀ j : m, MvPolynomial.eval (Sum.elim (fun _ => x) w) (p j) = 0

/-- A finite intersection of polynomial-system predicates has an explicit
polynomial-system definition, by giving each formula its own witness variables. -/
theorem systemDiophantine_iInter {ι : Type v} [Finite ι] (S : ι → Set R)
    (h : ∀ i, SystemDiophantine.{u,v} (S i)) :
    SystemDiophantine.{u,v} (⋂ i, S i) := by
  classical
  choose m n hm hn p hp using h
  let : ∀ i, Finite (m i) := hm
  let : ∀ i, Finite (n i) := hn
  let f (i : ι) : Unit ⊕ n i → Unit ⊕ (Σ i, n i) := Sum.map id (Sigma.mk i)
  refine ⟨Σ i, m i, Σ i, n i, inferInstance, inferInstance,
    fun j => MvPolynomial.rename (f j.1) (p j.1 j.2), fun x => ?_⟩
  have he (w : (Σ i, n i) → R) (i : ι) :
      Sum.elim (fun _ : Unit => x) w ∘ f i =
      Sum.elim (fun _ : Unit => x) (fun k => w ⟨i, k⟩) := by
    funext a
    cases a <;> rfl
  constructor
  · intro hx
    have hs (i : ι) := (hp i x).mp (Set.mem_iInter.mp hx i)
    choose w hw using hs
    refine ⟨fun j => w j.1 j.2, fun j => ?_⟩
    rw [MvPolynomial.eval_rename, he]
    exact hw j.1 j.2
  · rintro ⟨w, hw⟩
    apply Set.mem_iInter.mpr
    intro i
    refine (hp i x).mpr ⟨fun k => w ⟨i, k⟩, fun j => ?_⟩
    simpa only [MvPolynomial.eval_rename, he] using hw ⟨i, j⟩

open NumberField
open scoped NumberField

/-- The finite-intersection step of Shlapentokh's descent, for predicates
given by finite existential polynomial systems. -/
theorem systemDiophantine_realRing_of_quadratic (K : Type u) [Field K] [NumberField K]
    [IsGalois ℚ K]
    (h : ∀ L : IntermediateField ℚ K, Module.finrank L K = 2 →
      SystemDiophantine.{u,u} (Set.range (RingOfIntegers.mapRingHom L.val.toRingHom))) :
    SystemDiophantine.{u,u}
      (Set.range (RingOfIntegers.mapRingHom (maximalRealSubfield K).subtype)) := by
  obtain ⟨ι, hf, L, hd, he⟩ := ringOfIntegers_finite_quadratic_intersection K
  let : Finite ι := hf
  let S (i : ι) : Set (𝓞 K) := Set.range (RingOfIntegers.mapRingHom (L i).val.toRingHom)
  have hE : Set.range (RingOfIntegers.mapRingHom (maximalRealSubfield K).subtype) =
      ⋂ i, S i := Set.ext fun x => (he x).trans Set.mem_iInter.symm
  rw [hE]
  exact systemDiophantine_iInter S fun i => h (L i) (hd i)

end SystemDiophantine

end ManinKP






