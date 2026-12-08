module

public import Mathproof.Manin72Full.GlueAssembly

@[expose] public section

/-! # Manin 7.2 from the LITERAL Koymans–Pagano Corollary 2.5 (lane 4, step 6)

`KoymansPaganoRankStability` (all quadratic `L/K`) is Zywina's theorem. Koymans–Pagano prove rank
stability only for special pairs: Theorem 2.4 (`L = K(i)`, `K` with ≥ 32 real places) and its
Corollary 2.5 (arXiv 2412.01768v3, p. 5):

  Let `K` be a number field and set `L := K(i)`. Assume (i) `L` is Galois over `ℚ`, (ii) `K` has a
  real place, (iii) `K` contains `K₀ := ℚ(√5, √7, √11, √13, √17, √19)`. Then there exists an
  elliptic curve `E` over `K` such that `rk E(K) = rk E(L) > 0`.

`KoymansPaganoCorollary25` states exactly this. We redo the paper's Theorem 2.6 reduction: for a
number field `F`, pass to a Galois `L ⊇ F(i, √5, …, √19)`; the fields used by the Shlapentokh descent
are the fixed fields `K_σ` of complex conjugations `σ ≠ 1`, and each satisfies (i)–(iii) with
`L = K_σ(i)`. -/

namespace ManinKP

open NumberField IntermediateField
open scoped NumberField

/-- The primes whose square roots generate Koymans–Pagano's `K₀`. -/
def kpPrimes : Finset ℕ := {5, 7, 11, 13, 17, 19}

/-- Koymans–Pagano, Corollary 2.5 (arXiv 2412.01768), literally: `L = K(i)` is expressed as
`[L : K] = 2` and `i ∈ L` (then `i ∉ K` since `K` has a real place), and `K ⊇ K₀` as
`√p ∈ K` for the six primes. NOT formalized; an explicit hypothesis, never an axiom. -/
def KoymansPaganoCorollary25 : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [DecidableEq K] [DecidableEq L],
    Module.finrank K L = 2 → (∃ i : L, i ^ 2 = -1) → IsGalois ℚ L →
    (∃ w : InfinitePlace K, w.IsReal) →
    (∀ p ∈ kpPrimes, ∃ x : K, x ^ 2 = (p : K)) →
    RankStableCurve K L

/-- The global form implies the literal corollary (sanity check of the two statements). -/
theorem koymansPaganoCorollary25_of_rankStability (h : KoymansPaganoRankStability) :
    KoymansPaganoCorollary25 := by
  intro K L _ _ _ _ _ _ _ hd _ _ _ _
  exact h K L hd

/-- A square root of a positive rational is totally real. -/
theorem mem_maximalRealSubfield_of_sq_eq {K : Type*} [Field K] [NumberField K] (x : K) (q : ℚ)
    (hq : 0 < q) (hx : x ^ 2 = (q : K)) : x ∈ maximalRealSubfield K := by
  rw [mem_maximalRealSubfield_iff]
  intro φ
  have h2 : (φ x) ^ 2 = (q : ℂ) := by rw [← map_pow, hx, map_ratCast]
  have hre := congrArg Complex.re h2
  have him := congrArg Complex.im h2
  simp only [sq, Complex.mul_re, Complex.mul_im, Complex.ratCast_re, Complex.ratCast_im] at hre him
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h0 : (φ x).im = 0 := by
    by_contra hne
    have : (φ x).re = 0 := by
      have : (φ x).re * (φ x).im = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right hne
    rw [this] at hre
    nlinarith [sq_nonneg (φ x).im]
  exact Complex.conj_eq_iff_im.mpr h0

/-- The descent family of `exists_finite_quadratic_intersection`, with the two extra properties
Koymans–Pagano need: each field has a real place and contains the maximal real subfield. -/
theorem exists_finite_conj_intersection (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    ∃ (ι : Type) (_ : Finite ι) (L : ι → IntermediateField ℚ K),
      (∀ i, Module.finrank (L i) K = 2) ∧
      (∀ i, ∃ w : InfinitePlace (L i), w.IsReal) ∧
      ∀ x : K, x ∈ maximalRealSubfield K ↔ ∀ i, x ∈ L i := by
  let I := {σ : K ≃ₐ[ℚ] K // ∃ φ : K →+* ℂ, ComplexEmbedding.IsConj φ σ ∧ σ ≠ 1}
  let L (i : I) : IntermediateField ℚ K := IntermediateField.fixedField (Subgroup.zpowers i.val)
  refine ⟨I, inferInstance, L, ?_, ?_, fun x => ?_⟩
  · intro i
    obtain ⟨φ, hφ, hne⟩ := i.property
    change Module.finrank (IntermediateField.fixedField (Subgroup.zpowers i.val)) K = 2
    rw [IntermediateField.finrank_fixedField_eq_card, Nat.card_zpowers]
    exact ComplexEmbedding.orderOf_isConj_two_of_ne_one hφ hne
  · intro i
    obtain ⟨φ, hφ, _⟩ := i.property
    refine ⟨InfinitePlace.mk (φ.comp (L i).val.toRingHom), ?_⟩
    rw [InfinitePlace.isReal_mk_iff, ComplexEmbedding.isReal_iff]
    ext y
    change star (φ (y : K)) = φ (y : K)
    have hy : i.val (y : K) = y :=
      (IntermediateField.mem_fixedField_iff _ _).mp y.property i.val (Subgroup.mem_zpowers _)
    rw [← hφ.eq, hy]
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

/-- The relative definitions the KP descent needs: only for index-two subfields with a real place
containing the maximal real subfield. -/
def KPQuadraticIntegerRingSystems : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K],
    (∃ i : K, i ^ 2 = -1) → (∀ p ∈ kpPrimes, ∃ x : K, x ^ 2 = (p : K)) →
    ∀ (L : IntermediateField ℚ K), Module.finrank L K = 2 →
      (∃ w : InfinitePlace L, w.IsReal) → (∀ x ∈ maximalRealSubfield K, x ∈ L) →
      SystemDiophantine.{0,0} (Set.range (RingOfIntegers.mapRingHom L.val.toRingHom))

theorem integerSystems_of_galois_kp (hreal : TotallyRealIntegerSystems)
    (hq : KPQuadraticIntegerRingSystems)
    (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (hi : ∃ i : K, i ^ 2 = -1) (hsq : ∀ p ∈ kpPrimes, ∃ x : K, x ^ 2 = (p : K)) :
    SystemDiophantine.{0,0} (integerImage (𝓞 K)) := by
  let E := maximalRealSubfield K
  let f : 𝓞 E →+* 𝓞 K := RingOfIntegers.mapRingHom E.subtype
  have hf : Function.Injective f := by
    intro x y h
    apply RingOfIntegers.ext
    apply E.subtype.injective
    exact congrArg (fun a : 𝓞 K => (a : K)) h
  have hR : SystemDiophantine.{0,0}
      (Set.range (RingOfIntegers.mapRingHom (maximalRealSubfield K).subtype)) := by
    obtain ⟨ι, hfin, L, hd, hreal', he⟩ := exists_finite_conj_intersection K
    let : Finite ι := hfin
    let S (i : ι) : Set (𝓞 K) := Set.range (RingOfIntegers.mapRingHom (L i).val.toRingHom)
    have hE : Set.range (RingOfIntegers.mapRingHom (maximalRealSubfield K).subtype) =
        ⋂ i, S i := by
      ext x
      simp only [S, Set.mem_iInter, ringOfIntegers_mem_range_iff]
      have hc (F : Subfield K) : (x : K) ∈ Set.range F.subtype ↔ (x : K) ∈ F :=
        ⟨fun ⟨y, hy⟩ => hy ▸ y.property, fun h => ⟨⟨(x : K), h⟩, rfl⟩⟩
      exact (hc _).trans ((he (x : K)).trans
        (forall_congr' fun i => (hc (L i).toSubfield).symm))
    rw [hE]
    exact systemDiophantine_iInter S fun i =>
      hq K hi hsq (L i) (hd i) (hreal' i) fun x hx => (he x).mp hx i
  exact systemDiophantine_integerImage_of_range f hf hR (hreal E)

end ManinKP

