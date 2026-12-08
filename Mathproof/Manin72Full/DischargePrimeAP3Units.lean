module

public import Mathproof.Manin72Full.DischargePrimeAP3Hyp

@[expose] public section

/-! # Lane P4e: step (2b), non-units modulo `p` on the residue grid

`card_nonunit_grid_le`: for a prime `p` and a `ℤ`-basis `b` of `𝓞 K` (`n = #ι`),
`#{r ∈ {0,…,p−1}^n : Σ rᵢ bᵢ is not a unit mod p𝓞_K} ≤ n · p^{n−1}`.

Route (pure finite ring theory, no norms): in a finite commutative ring `R` with `p = 0`,
* every maximal ideal has `|𝔪| · p ≤ |R|` (`R/𝔪` is a field of characteristic `p`);
* there are at most `log_p |R|` maximal ideals (Chinese remainder theorem);
* the non-units are the union of the maximal ideals.
For `R = 𝓞_K / p` the grid maps bijectively onto `R`, so `|R| = p^n`.
This is the local input `|A(a/p)| ≤ n/(p − n)` of the singular-series tail (P4d `lsum_tail_bound`).
-/

namespace ManinKP.PrimeAP3

open NumberField Module Finset

section FiniteRing

variable {R : Type*} [CommRing R] [Finite R]

lemma card_quot_maximal_ge (p : ℕ) (hp : p.Prime) (hpR : (p : R) = 0) (m : Ideal R)
    [m.IsMaximal] : p ≤ Nat.card (R ⧸ m) := by
  letI : Field (R ⧸ m) := Ideal.Quotient.field m
  have h0 : ((p : ℕ) : R ⧸ m) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk m), hpR, map_zero]
  haveI : CharP (R ⧸ m) p := (CharP.charP_iff_prime_eq_zero hp).2 h0
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Finite (R ⧸ m) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
  have hinj : Function.Injective (ZMod.castHom (dvd_refl p) (R ⧸ m)) :=
    (ZMod.castHom _ _).injective
  calc p = Nat.card (ZMod p) := (Nat.card_zmod p).symm
    _ ≤ _ := Nat.card_le_card_of_injective _ hinj

lemma card_maximal_mul_le (p : ℕ) (hp : p.Prime) (hpR : (p : R) = 0) (m : Ideal R)
    [m.IsMaximal] : Nat.card m * p ≤ Nat.card R := by
  rw [Submodule.card_eq_card_quotient_mul_card m]
  exact Nat.mul_le_mul_left _ (card_quot_maximal_ge p hp hpR m)

/-- The maximal ideals of a finite ring. -/
noncomputable def maxIdeals (R : Type*) [CommRing R] [Finite R] : Finset (Ideal R) :=
  (Set.toFinite {m : Ideal R | m.IsMaximal}).toFinset

lemma mem_maxIdeals {m : Ideal R} : m ∈ maxIdeals R ↔ m.IsMaximal := by
  simp [maxIdeals]

lemma pow_card_maxIdeals_le (p : ℕ) (hp : p.Prime) (hpR : (p : R) = 0) :
    p ^ (maxIdeals R).card ≤ Nat.card R := by
  set T := maxIdeals R
  let f : T → Ideal R := fun m => (m : Ideal R)
  have hmax : ∀ m : T, (f m).IsMaximal := fun m => mem_maxIdeals.1 m.2
  have hcop : Pairwise fun m m' => IsCoprime (f m) (f m') := by
    intro m m' hne
    haveI := hmax m; haveI := hmax m'
    exact Ideal.isCoprime_of_isMaximal (fun h => hne (Subtype.ext h))
  have e := Ideal.quotientInfRingEquivPiQuotient f hcop
  have h1 : Nat.card (R ⧸ ⨅ i, f i) ≤ Nat.card R :=
    Nat.card_le_card_of_surjective _ Ideal.Quotient.mk_surjective
  have h2 : Nat.card (R ⧸ ⨅ i, f i) = ∏ m : T, Nat.card (R ⧸ f m) := by
    rw [Nat.card_congr e.toEquiv, Nat.card_pi]
  have h3 : p ^ T.card ≤ ∏ m : T, Nat.card (R ⧸ f m) := by
    calc p ^ T.card = ∏ _m : T, p := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
      _ ≤ _ := Finset.prod_le_prod' fun m _ => by
          haveI := hmax m; exact card_quot_maximal_ge p hp hpR (f m)
  omega

lemma card_nonunits_le [DecidableEq R] [Fintype R] (p : ℕ) (hp : p.Prime) (hpR : (p : R) = 0)
    (n : ℕ) (hR : Nat.card R ≤ p ^ n) :
    (univ.filter fun x : R => ¬ IsUnit x).card ≤ n * p ^ (n - 1) := by
  classical
  set T := maxIdeals R
  have hsub : (univ.filter fun x : R => ¬ IsUnit x) ⊆
      T.biUnion fun m => univ.filter fun x => x ∈ m := by
    intro x hx
    have hx' := (Finset.mem_filter.1 hx).2
    obtain ⟨m, hm, hxm⟩ := exists_max_ideal_of_mem_nonunits hx'
    exact Finset.mem_biUnion.2 ⟨m, mem_maxIdeals.2 hm, Finset.mem_filter.2 ⟨mem_univ _, hxm⟩⟩
  have hT : T.card ≤ n := by
    have := (pow_card_maxIdeals_le p hp hpR).trans hR
    exact (Nat.pow_le_pow_iff_right hp.one_lt).1 this
  have hm : ∀ m ∈ T, (univ.filter fun x : R => x ∈ m).card ≤ p ^ (n - 1) := by
    intro m hmT
    haveI := mem_maxIdeals.1 hmT
    have hc : (univ.filter fun x : R => x ∈ m).card = Nat.card m := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hc]
    have h := (card_maximal_mul_le p hp hpR m).trans hR
    rcases n with _ | n
    · -- `|R| ≤ 1`: `m` contains `0`, so `p ≤ 1`, impossible
      rw [pow_zero] at h
      rw [Nat.zero_sub, pow_zero]
      nlinarith [hp.two_le]
    · rw [pow_succ] at h
      simpa using Nat.le_of_mul_le_mul_right h hp.pos
  calc _ ≤ (T.biUnion fun m => univ.filter fun x : R => x ∈ m).card := card_le_card hsub
    _ ≤ ∑ m ∈ T, (univ.filter fun x : R => x ∈ m).card := card_biUnion_le
    _ ≤ ∑ _m ∈ T, p ^ (n - 1) := sum_le_sum hm
    _ = T.card * p ^ (n - 1) := by rw [sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ hT

end FiniteRing

section Grid

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The element `Σ rᵢ bᵢ` of `𝓞 K` for a residue vector `r`. -/
noncomputable def gridElt (b : Basis ι ℤ (𝓞 K)) (r : ι → ℕ) : 𝓞 K := ∑ i, ((r i : ℤ)) • b i

lemma mem_span_p_iff_dvd_repr (b : Basis ι ℤ (𝓞 K)) (p : ℕ) (x : 𝓞 K) :
    x ∈ Ideal.span {((p : ℤ) : 𝓞 K)} → ∀ i, (p : ℤ) ∣ b.repr x i := by
  intro hx i
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 hx
  refine ⟨b.repr y i, ?_⟩
  have : y * ((p : ℤ) : 𝓞 K) = (p : ℤ) • y := by rw [zsmul_eq_mul, mul_comm]
  rw [this, map_zsmul, Finsupp.smul_apply, smul_eq_mul]

lemma gridElt_injective (b : Basis ι ℤ (𝓞 K)) (p : ℕ) {r s : ι → ℕ} (hr : r ∈ grid ι p)
    (hs : s ∈ grid ι p)
    (h : Ideal.Quotient.mk (Ideal.span {((p : ℤ) : 𝓞 K)}) (gridElt b r) =
      Ideal.Quotient.mk (Ideal.span {((p : ℤ) : 𝓞 K)}) (gridElt b s)) : r = s := by
  rw [Ideal.Quotient.eq] at h
  have hd := mem_span_p_iff_dvd_repr b p _ h
  funext i
  have hri := Finset.mem_range.1 (Fintype.mem_piFinset.1 hr i)
  have hsi := Finset.mem_range.1 (Fintype.mem_piFinset.1 hs i)
  have hrep : b.repr (gridElt b r - gridElt b s) i = (r i : ℤ) - s i := by
    rw [map_sub, Finsupp.sub_apply, gridElt, gridElt, b.repr_sum_self, b.repr_sum_self]
  have h1 := hd i
  rw [hrep] at h1
  have h3 : |(r i : ℤ) - s i| < p := by rw [abs_lt]; constructor <;> omega
  have := Int.eq_zero_of_abs_lt_dvd h1 h3
  omega

lemma gridElt_surjective (b : Basis ι ℤ (𝓞 K)) (p : ℕ) (hp : 0 < p) (y : 𝓞 K) :
    ∃ r ∈ grid ι p, Ideal.Quotient.mk (Ideal.span {((p : ℤ) : 𝓞 K)}) (gridElt b r) =
      Ideal.Quotient.mk (Ideal.span {((p : ℤ) : 𝓞 K)}) y := by
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  obtain ⟨c, rfl⟩ : ∃ c : ι → ℤ, y = ∑ i, c i • b i := ⟨_, (b.sum_repr y).symm⟩
  refine ⟨fun i => (c i % (p : ℤ)).toNat, ?_, ?_⟩
  · refine Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 ?_
    have h1 := Int.emod_nonneg (c i) hp'.ne'
    have h2 := Int.emod_lt_of_pos (c i) hp'
    omega
  · rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
    refine ⟨∑ i, (-(c i / (p : ℤ))) • b i, ?_⟩
    rw [gridElt, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := Int.emod_nonneg (c i) hp'.ne'
    have h3 : ((c i % (p : ℤ)).toNat : ℤ) = c i % (p : ℤ) := Int.toNat_of_nonneg h1
    rw [h3, ← sub_smul, mul_smul_comm, ← zsmul_eq_mul, smul_smul]
    congr 1
    have := Int.emod_def (c i) p
    push_cast
    linarith

open Classical in
/-- **Step (2b).** At most `n · p^{n−1}` residue vectors give non-units modulo `p 𝓞_K`. -/
theorem card_nonunit_grid_le (b : Basis ι ℤ (𝓞 K)) (p : ℕ) (hp : p.Prime) :
    ((grid ι p).filter fun r => ¬ IsUnit
        (Ideal.Quotient.mk (Ideal.span {((p : ℤ) : 𝓞 K)}) (gridElt b r))).card ≤
      Fintype.card ι * p ^ (Fintype.card ι - 1) := by
  set P : Ideal (𝓞 K) := Ideal.span {((p : ℤ) : 𝓞 K)}
  set g : (ι → ℕ) → 𝓞 K ⧸ P := fun r => Ideal.Quotient.mk P (gridElt b r)
  haveI : Finite (𝓞 K ⧸ P) := by
    refine Finite.of_surjective (fun r : grid ι p => g r) ?_
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨r, hr, h⟩ := gridElt_surjective b p hp.pos x
    exact ⟨⟨r, hr⟩, h⟩
  letI : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite _
  have hpR : ((p : ℕ) : 𝓞 K ⧸ P) = 0 := by
    have : ((p : ℕ) : 𝓞 K ⧸ P) = Ideal.Quotient.mk P ((p : ℤ) : 𝓞 K) := by simp
    rw [this, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  have hcard : Nat.card (𝓞 K ⧸ P) ≤ p ^ Fintype.card ι := by
    have hs : Function.Surjective (fun r : grid ι p => g r) := by
      intro y
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨r, hr, h⟩ := gridElt_surjective b p hp.pos x
      exact ⟨⟨r, hr⟩, h⟩
    calc Nat.card (𝓞 K ⧸ P) ≤ Nat.card (grid ι p) := Nat.card_le_card_of_surjective _ hs
      _ = p ^ Fintype.card ι := by
          rw [Nat.card_eq_fintype_card, Fintype.card_coe]
          simp [grid, Fintype.card_piFinset]
  have hnu := card_nonunits_le p hp hpR (Fintype.card ι) hcard
  have key : ((grid ι p).filter fun r => ¬ IsUnit (g r)).card ≤
      (univ.filter fun x : 𝓞 K ⧸ P => ¬ IsUnit x).card := by
    apply Finset.card_le_card_of_injOn g
    · intro r hr
      exact Finset.mem_filter.2 ⟨mem_univ _, (Finset.mem_filter.1 hr).2⟩
    · intro r hr s hs h
      exact gridElt_injective b p (Finset.mem_filter.1 hr).1 (Finset.mem_filter.1 hs).1 h
  convert key.trans hnu
  all_goals rfl

end Grid

end ManinKP.PrimeAP3
