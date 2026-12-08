module

public import Mathproof.Manin72Full.Kai.CramerDensityLattice
public import Mathproof.Manin72Full.Kai.CramerSieve

@[expose] public section

/-! # KaiCor92U2 campaign, lane F4 (step S3, part 2): local densities of the Cramér sieve

`cramPrimes K Q` is the set of prime ideals of `𝓞 K` dividing `P(Q)`; it is split into
`cramPrimesIn K Q q` (those containing `q`) and `cramPrimesOut K Q q` (those coprime to `q`).

* `sifted_iff`: `Sifted Q a (pt β v) ↔ ∀ 𝔭 ∈ cramPrimes K Q, pt β v ∉ 𝔭 a`.
* `sifted_iff_of_class`: on the class `v ≡ c (mod q)` the conditions at `cramPrimesIn` depend
  only on `c` (`ClassGood`), so only `cramPrimesOut` is sifted.
* `exists_coset_of_subset`, `siftLattice_index_prod`: for `U ⊆ cramPrimesOut`, the event
  "`v ≡ c (q)` and `pt β v ∈ 𝔭 a` for all `𝔭 ∈ U`" is a coset of a sublattice of index
  `q^n ∏_U N𝔭` (CRT).
* `classDensity_eq`: **the local densities multiply**:
  `classDensity Q β q c = goodW · q^{-n} · ∏_{𝔭 ∈ cramPrimesOut} (1 − 1/N𝔭)`.
* `mainTerm_eq_brun`: the Brun main term `X ∏ (1 − g)` with `X = vol(S) goodW q^{-n}`,
  `g 𝔭 = 1/N𝔭` is `mainTerm Q β S q c = vol(S) · classDensity`.
* `sum_boxPts_cram_eq`: the Cramér sum over `boxPts` is the sifted sum of the sieve.
* `exists_small_primes`, `classGood_iff`, `classDensity_eq_zero_of_not_coprime`: for
  `q ≤ (log N)^B`, `N ≥ N₀(B)`, every prime of `q` is `< Q`, hence `ClassGood` is
  "`c a⁻¹` coprime to `q`", and the other classes have density `0`.
-/

namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField Module Finset

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma primorial_pos (Q : ℝ) : 0 < primorialLt Q := by
  unfold primorialLt
  exact Finset.prod_pos fun p hp => (Finset.mem_filter.1 hp).2.1.pos

lemma primorial_cast_ne_zero (Q : ℝ) : ((primorialLt Q : ℕ) : 𝓞 K) ≠ 0 :=
  Nat.cast_ne_zero.2 (primorial_pos Q).ne'

open Classical in
/-- The prime ideals of `𝓞 K` dividing `P(Q)`. -/
noncomputable def cramPrimes (K : Type*) [Field K] [NumberField K] (Q : ℝ) :
    Finset (Ideal (𝓞 K)) :=
  (UniqueFactorizationMonoid.normalizedFactors
    (Ideal.span {((primorialLt Q : ℕ) : 𝓞 K)})).toFinset

lemma mem_cramPrimes {Q : ℝ} {𝔭 : Ideal (𝓞 K)} :
    𝔭 ∈ cramPrimes K Q ↔ 𝔭.IsMaximal ∧ ((primorialLt Q : ℕ) : 𝓞 K) ∈ 𝔭 := by
  classical
  have hne : Ideal.span {((primorialLt Q : ℕ) : 𝓞 K)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact primorial_cast_ne_zero Q
  unfold cramPrimes
  rw [Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff hne,
    Ideal.span_singleton_le_iff_mem]
  constructor
  · rintro ⟨hp, hm⟩
    refine ⟨hp.isMaximal ?_, hm⟩
    intro hbot
    rw [hbot, Ideal.mem_bot] at hm
    exact primorial_cast_ne_zero Q hm
  · rintro ⟨hm, h⟩; exact ⟨hm.isPrime, h⟩

lemma absNorm_pos_of_mem_cramPrimes {Q : ℝ} {𝔭 : Ideal (𝓞 K)} (h : 𝔭 ∈ cramPrimes K Q) :
    0 < Ideal.absNorm 𝔭 := by
  refine Nat.pos_of_ne_zero fun h0 => ?_
  have hbot := Ideal.absNorm_eq_zero_iff.1 h0
  have hm := (mem_cramPrimes.1 h).2
  rw [hbot, Ideal.mem_bot] at hm
  exact primorial_cast_ne_zero Q hm

/-- Every prime ideal of `P(Q)` lies over a rational prime `p < Q`, and `N𝔭 ∣ p^n`. -/
theorem exists_prime_of_mem_cramPrimes {Q : ℝ} {𝔭 : Ideal (𝓞 K)} (h : 𝔭 ∈ cramPrimes K Q) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) < Q ∧ (p : 𝓞 K) ∈ 𝔭 ∧
      Ideal.absNorm 𝔭 ∣ p ^ finrank ℤ (𝓞 K) := by
  obtain ⟨hm, hP⟩ := mem_cramPrimes.1 h
  unfold primorialLt at hP
  rw [Nat.cast_prod] at hP
  have := hm.isPrime
  obtain ⟨p, hp, hpm⟩ := Ideal.IsPrime.prod_mem_iff.1 hP
  obtain ⟨_, hpp, hpQ⟩ := mem_filter.1 hp
  refine ⟨p, hpp, hpQ, hpm, ?_⟩
  rw [← Ideal.absNorm_span_natCast]
  refine Ideal.absNorm_dvd_absNorm_of_le ?_
  rw [Ideal.span_singleton_le_iff_mem]; exact hpm

open Classical in
/-- The primes of `P(Q)` containing `q`. -/
noncomputable def cramPrimesIn (K : Type*) [Field K] [NumberField K] (Q : ℝ) (q : ℕ) :
    Finset (Ideal (𝓞 K)) :=
  (cramPrimes K Q).filter fun 𝔭 => (q : 𝓞 K) ∈ 𝔭

open Classical in
/-- The primes of `P(Q)` coprime to `q`: the sifting primes on a class mod `q`. -/
noncomputable def cramPrimesOut (K : Type*) [Field K] [NumberField K] (Q : ℝ) (q : ℕ) :
    Finset (Ideal (𝓞 K)) :=
  (cramPrimes K Q).filter fun 𝔭 => (q : 𝓞 K) ∉ 𝔭

lemma mem_cramPrimesIn {Q : ℝ} {q : ℕ} {𝔭 : Ideal (𝓞 K)} :
    𝔭 ∈ cramPrimesIn K Q q ↔ 𝔭 ∈ cramPrimes K Q ∧ (q : 𝓞 K) ∈ 𝔭 := by
  classical
  unfold cramPrimesIn
  rw [mem_filter]

lemma mem_cramPrimesOut {Q : ℝ} {q : ℕ} {𝔭 : Ideal (𝓞 K)} :
    𝔭 ∈ cramPrimesOut K Q q ↔ 𝔭 ∈ cramPrimes K Q ∧ (q : 𝓞 K) ∉ 𝔭 := by
  classical
  unfold cramPrimesOut
  rw [mem_filter]

/-- The class `c mod q` is admissible at the primes of `P(Q)` dividing `q`. When every prime of
`q` is `< Q` this says `c a⁻¹` is coprime to `q` (`classGood_iff`). -/
def ClassGood (Q : ℝ) {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) (c : ι → ℤ) : Prop :=
  ∀ 𝔭 ∈ cramPrimesIn K Q q, pt β c ∉ 𝔭 * a

open Classical in
/-- The constant weight on the class: `cramW` on admissible classes, `0` otherwise. -/
noncomputable def goodW (Q : ℝ) {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) (c : ι → ℤ) : ℝ :=
  if ClassGood Q β q c then cramW K Q else 0

lemma goodW_nonneg (Q : ℝ) {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) (c : ι → ℤ) :
    0 ≤ goodW Q β q c := by
  unfold goodW
  split_ifs
  · exact cramW_nonneg Q
  · exact le_rfl

/-! ## The sifting condition, prime by prime -/

/-- `Sifted` is the conjunction over the primes of `P(Q)` of `x ∉ 𝔭 a`. -/
theorem sifted_iff (Q : ℝ) {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) (v : ι → ℤ) :
    Sifted Q a (pt β v) ↔ ∀ 𝔭 ∈ cramPrimes K Q, pt β v ∉ 𝔭 * a := by
  unfold Sifted
  rw [sup_mul_eq_iff ha (pt_mem β v)]
  constructor
  · intro h 𝔭 h𝔭
    obtain ⟨hm, hP⟩ := mem_cramPrimes.1 h𝔭
    refine h 𝔭 hm ?_
    rw [Ideal.span_singleton_le_iff_mem]; exact hP
  · intro h 𝔭 hm hJ
    rw [Ideal.span_singleton_le_iff_mem] at hJ
    exact h 𝔭 (mem_cramPrimes.2 ⟨hm, hJ⟩)

/-- At a prime containing `q`, membership in `𝔭 a` depends only on the class mod `q`. -/
lemma mem_mul_iff_of_class {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) {q : ℕ} {𝔭 : Ideal (𝓞 K)}
    (hq : (q : 𝓞 K) ∈ 𝔭) {v c : ι → ℤ} (hv : ∀ i, (q : ℤ) ∣ v i - c i) :
    pt β v ∈ 𝔭 * a ↔ pt β c ∈ 𝔭 * a := by
  choose w hw using hv
  have hvc : v - c = (q : ℤ) • w := by
    funext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    exact hw i
  have hle : Ideal.span {(q : 𝓞 K)} ≤ 𝔭 := by
    rw [Ideal.span_singleton_le_iff_mem]; exact hq
  have hmem : pt β v - pt β c ∈ 𝔭 * a := by
    rw [← pt_sub, hvc]
    exact Ideal.mul_mono_left hle (pt_smul_mem_span_mul β q w)
  constructor
  · intro h
    have h1 := Ideal.sub_mem _ h hmem
    rwa [sub_sub_cancel] at h1
  · intro h
    have h1 := Ideal.add_mem _ hmem h
    rwa [sub_add_cancel] at h1

/-- On the class `v ≡ c (mod q)`: sifted iff the class is admissible and `v` avoids `𝔭 a` for
the primes of `P(Q)` coprime to `q`. -/
theorem sifted_iff_of_class (Q : ℝ) {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) {q : ℕ}
    {v c : ι → ℤ} (hv : ∀ i, (q : ℤ) ∣ v i - c i) :
    Sifted Q a (pt β v) ↔
      ClassGood Q β q c ∧ ∀ 𝔭 ∈ cramPrimesOut K Q q, pt β v ∉ 𝔭 * a := by
  rw [sifted_iff Q ha]
  unfold ClassGood
  constructor
  · intro h
    refine ⟨fun 𝔭 h𝔭 hc => ?_, fun 𝔭 h𝔭 => h 𝔭 (mem_cramPrimesOut.1 h𝔭).1⟩
    obtain ⟨h1, h2⟩ := mem_cramPrimesIn.1 h𝔭
    exact h 𝔭 h1 ((mem_mul_iff_of_class β h2 hv).2 hc)
  · rintro ⟨hg, ho⟩ 𝔭 h𝔭
    by_cases hq : (q : 𝓞 K) ∈ 𝔭
    · intro hx
      exact hg 𝔭 (mem_cramPrimesIn.2 ⟨h𝔭, hq⟩) ((mem_mul_iff_of_class β hq hv).1 hx)
    · exact ho 𝔭 (mem_cramPrimesOut.2 ⟨h𝔭, hq⟩)

open Classical in
/-- The Cramér weight on a class as a product of local indicator factors. -/
theorem cram_eq_of_class (Q : ℝ) {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) {q : ℕ}
    {v c : ι → ℤ} (hv : ∀ i, (q : ℤ) ∣ v i - c i) :
    cram Q β v = goodW Q β q c *
      ∏ 𝔭 ∈ cramPrimesOut K Q q, (1 - (if pt β v ∈ 𝔭 * a then (1 : ℝ) else 0)) := by
  rw [cram_eq]
  unfold goodW
  by_cases hg : ClassGood Q β q c
  · by_cases ho : ∀ 𝔭 ∈ cramPrimesOut K Q q, pt β v ∉ 𝔭 * a
    · rw [if_pos ((sifted_iff_of_class Q ha β hv).2 ⟨hg, ho⟩), if_pos hg, Finset.prod_eq_one,
        mul_one]
      intro 𝔭 h𝔭
      rw [if_neg (ho 𝔭 h𝔭), sub_zero]
    · rw [if_neg (fun h => ho ((sifted_iff_of_class Q ha β hv).1 h).2), if_pos hg]
      push_neg at ho
      obtain ⟨𝔭, h𝔭, hx⟩ := ho
      rw [Finset.prod_eq_zero h𝔭 (by rw [if_pos hx, sub_self]), mul_zero]
  · rw [if_neg (fun h => hg ((sifted_iff_of_class Q ha β hv).1 h).1), if_neg hg, zero_mul]

open Classical in
/-- **The Cramér sum over a class is the sifted sum of the sieve**, with the constant weight
`goodW`, sifting primes `cramPrimesOut K Q q` and events `E 𝔭 v := pt β v ∈ 𝔭 a`. This is the
right-hand side of `brun_pure_sieve_lower` / `brun_pure_sieve_upper`. -/
theorem sum_boxPts_cram_eq (Q : ℝ) {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) (N : ℝ)
    (S : Set (ι → ℝ)) (q : ℕ) (c : ι → ℤ) :
    ∑ v ∈ boxPts N S q c, cram Q β v =
      ∑ v ∈ (boxPts N S q c).filter
        (fun v => ∀ 𝔭 ∈ cramPrimesOut K Q q, ¬ pt β v ∈ 𝔭 * a), goodW Q β q c := by
  rw [Finset.sum_filter]
  refine sum_congr rfl fun v hv => ?_
  have hc : ∀ i, (q : ℤ) ∣ v i - c i := by
    unfold boxPts at hv
    exact (mem_filter.1 hv).2.2
  rw [cram_eq_of_class Q ha β hc]
  by_cases h : ∀ 𝔭 ∈ cramPrimesOut K Q q, ¬ pt β v ∈ 𝔭 * a
  · rw [if_pos h, Finset.prod_eq_one, mul_one]
    intro 𝔭 h𝔭
    rw [if_neg (h 𝔭 h𝔭), sub_zero]
  · rw [if_neg h]
    push_neg at h
    obtain ⟨𝔭, h𝔭, hx⟩ := h
    rw [Finset.prod_eq_zero h𝔭 (by rw [if_pos hx, sub_self]), mul_zero]

/-! ## CRT: the events are sublattice cosets -/

lemma span_sup_prod_eq_top {Q : ℝ} {q : ℕ} {U : Finset (Ideal (𝓞 K))}
    (hU : U ⊆ cramPrimesOut K Q q) : Ideal.span {(q : 𝓞 K)} ⊔ ∏ 𝔭 ∈ U, 𝔭 = ⊤ := by
  refine Ideal.sup_prod_eq_top fun 𝔭 h𝔭 => ?_
  obtain ⟨h1, h2⟩ := mem_cramPrimesOut.1 (hU h𝔭)
  have hm := (mem_cramPrimes.1 h1).1
  by_contra hne
  have heq : 𝔭 = Ideal.span {(q : 𝓞 K)} ⊔ 𝔭 := hm.eq_of_le hne le_sup_right
  apply h2
  rw [heq]
  exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)

lemma primorial_mem_prod {Q : ℝ} {U : Finset (Ideal (𝓞 K))} (hU : U ⊆ cramPrimes K Q) :
    ((primorialLt Q : ℕ) : 𝓞 K) ∈ ∏ 𝔭 ∈ U, 𝔭 := by
  have h := (mem_prod_mul_iff U (fun 𝔭 h => (mem_cramPrimes.1 (hU h)).1) ⊤
    ((primorialLt Q : ℕ) : 𝓞 K)).2
    ⟨Submodule.mem_top, fun 𝔭 h => by rw [Ideal.mul_top]; exact (mem_cramPrimes.1 (hU h)).2⟩
  rwa [Ideal.mul_top] at h

/-- **Coset form of the sieve events** (CRT across the distinct primes of `U` and `q`): for
`U ⊆ cramPrimesOut K Q q`, the set of `v ≡ c (mod q)` with `pt β v ∈ 𝔭 a` for all `𝔭 ∈ U` is a
coset of `siftLattice β q (∏ U)`. -/
theorem exists_coset_of_subset (Q : ℝ) {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ)
    {U : Finset (Ideal (𝓞 K))} (hU : U ⊆ cramPrimesOut K Q q) (c : ι → ℤ) :
    ∃ v₀ : ι → ℤ, ∀ v : ι → ℤ,
      ((∀ i, (q : ℤ) ∣ v i - c i) ∧ ∀ 𝔭 ∈ U, pt β v ∈ 𝔭 * a) ↔
        v - v₀ ∈ siftLattice β q (∏ 𝔭 ∈ U, 𝔭) := by
  obtain ⟨v₀, h⟩ := exists_coset β q (span_sup_prod_eq_top hU) c
  refine ⟨v₀, fun v => ?_⟩
  rw [← h v, mem_prod_mul_iff U
    (fun 𝔭 h𝔭 => (mem_cramPrimes.1 (mem_cramPrimesOut.1 (hU h𝔭)).1).1) a,
    and_iff_right (pt_mem β v)]

/-- Index of the lattice of `exists_coset_of_subset`: `q^n ∏_U N𝔭`. -/
theorem siftLattice_index_prod {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) (q : ℕ)
    (U : Finset (Ideal (𝓞 K))) :
    (siftLattice β q (∏ 𝔭 ∈ U, 𝔭)).index =
      q ^ Fintype.card ι * ∏ 𝔭 ∈ U, Ideal.absNorm 𝔭 := by
  rw [siftLattice_index ha, map_prod]

open Classical in
/-- Exact count of a sieve event in one period `{0,…,qP(Q)−1}^ι`. -/
theorem card_grid_class (Q : ℝ) {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) {q : ℕ}
    (hq : 1 ≤ q) {U : Finset (Ideal (𝓞 K))} (hU : U ⊆ cramPrimesOut K Q q) (c : ι → ℤ) :
    ((grid ι (q * primorialLt Q)).filter (fun u : ι → ℕ =>
        (∀ i, (q : ℤ) ∣ (u i : ℤ) - c i) ∧
          ∀ 𝔭 ∈ U, pt β (fun i => (u i : ℤ)) ∈ 𝔭 * a)).card *
      (q ^ Fintype.card ι * ∏ 𝔭 ∈ U, Ideal.absNorm 𝔭) =
      (q * primorialLt Q) ^ Fintype.card ι := by
  obtain ⟨v₀, h⟩ := exists_coset_of_subset Q β q hU c
  have hU' : U ⊆ cramPrimes K Q := fun 𝔭 h𝔭 => (mem_cramPrimesOut.1 (hU h𝔭)).1
  have key := card_grid_coset (siftLattice β q (∏ 𝔭 ∈ U, 𝔭)) (q * primorialLt Q)
    (Nat.mul_pos hq (primorial_pos Q))
    (fun w => smul_mem_siftLattice β q (primorial_mem_prod hU') w) v₀
  rw [siftLattice_index_prod ha] at key
  have e : (grid ι (q * primorialLt Q)).filter (fun u : ι → ℕ =>
        (∀ i, (q : ℤ) ∣ (u i : ℤ) - c i) ∧
          ∀ 𝔭 ∈ U, pt β (fun i => (u i : ℤ)) ∈ 𝔭 * a) =
      (grid ι (q * primorialLt Q)).filter
        (fun u : ι → ℕ => (fun i => (u i : ℤ)) - v₀ ∈ siftLattice β q (∏ 𝔭 ∈ U, 𝔭)) :=
    Finset.filter_congr fun u _ => h (fun i => (u i : ℤ))
  rw [e]
  exact key

/-! ## The local densities multiply -/

open Classical in
/-- **Multiplicativity of the local densities.** The Cramér density of the class `c mod q` is
`goodW · q^{-n} · ∏_{𝔭 ∣ P(Q), 𝔭 ∤ q} (1 − 1/N𝔭)`. -/
theorem classDensity_eq (Q : ℝ) {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) {q : ℕ}
    (hq : 1 ≤ q) (c : ι → ℤ) :
    classDensity Q β q c = goodW Q β q c * ((q : ℝ) ^ Fintype.card ι)⁻¹ *
      ∏ 𝔭 ∈ cramPrimesOut K Q q, (1 - ((Ideal.absNorm 𝔭 : ℝ))⁻¹) := by
  have hP : (0 : ℝ) < (primorialLt Q : ℝ) := by exact_mod_cast primorial_pos Q
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hPn : ((primorialLt Q : ℝ)) ^ Fintype.card ι ≠ 0 := (pow_pos hP _).ne'
  have hqn : ((q : ℝ)) ^ Fintype.card ι ≠ 0 := (pow_pos hq0 _).ne'
  -- the count of each event, in `ℝ`
  have hcount : ∀ U ∈ (cramPrimesOut K Q q).powerset,
      (((grid ι (q * primorialLt Q)).filter (fun u : ι → ℕ =>
        (∀ i, (q : ℤ) ∣ (u i : ℤ) - c i) ∧
          ∀ 𝔭 ∈ U, pt β (fun i => (u i : ℤ)) ∈ 𝔭 * a)).card : ℝ) =
        (primorialLt Q : ℝ) ^ Fintype.card ι * ∏ 𝔭 ∈ U, ((Ideal.absNorm 𝔭 : ℝ))⁻¹ := by
    intro U hU
    have hUO := mem_powerset.1 hU
    have h := card_grid_class Q ha β hq hUO c
    have hN : (0 : ℝ) < ∏ 𝔭 ∈ U, (Ideal.absNorm 𝔭 : ℝ) := prod_pos fun 𝔭 h𝔭 => by
      exact_mod_cast absNorm_pos_of_mem_cramPrimes (mem_cramPrimesOut.1 (hUO h𝔭)).1
    have h' : (((grid ι (q * primorialLt Q)).filter (fun u : ι → ℕ =>
        (∀ i, (q : ℤ) ∣ (u i : ℤ) - c i) ∧
          ∀ 𝔭 ∈ U, pt β (fun i => (u i : ℤ)) ∈ 𝔭 * a)).card : ℝ) *
        ((q : ℝ) ^ Fintype.card ι * ∏ 𝔭 ∈ U, (Ideal.absNorm 𝔭 : ℝ)) =
        (q : ℝ) ^ Fintype.card ι * (primorialLt Q : ℝ) ^ Fintype.card ι := by
      rw [← mul_pow]
      exact_mod_cast h
    rw [Finset.prod_inv_distrib, eq_mul_inv_iff_mul_eq₀ hN.ne']
    refine mul_left_cancel₀ hqn ?_
    linear_combination h'
  -- the local factors of one point
  have hterm : ∀ u ∈ grid ι (q * primorialLt Q),
      (if ∀ i, (q : ℤ) ∣ (u i : ℤ) - c i then cram Q β (fun i => (u i : ℤ)) else 0) =
        goodW Q β q c * ∑ U ∈ (cramPrimesOut K Q q).powerset, (-1 : ℝ) ^ U.card *
          (if (∀ i, (q : ℤ) ∣ (u i : ℤ) - c i) ∧
            ∀ 𝔭 ∈ U, pt β (fun i => (u i : ℤ)) ∈ 𝔭 * a then (1 : ℝ) else 0) := by
    intro u _
    by_cases hc : ∀ i, (q : ℤ) ∣ (u i : ℤ) - c i
    · have e : ∏ 𝔭 ∈ cramPrimesOut K Q q,
            (1 - (if pt β (fun i => (u i : ℤ)) ∈ 𝔭 * a then (1 : ℝ) else 0)) =
          ∑ U ∈ (cramPrimesOut K Q q).powerset, (-1 : ℝ) ^ U.card *
            ∏ 𝔭 ∈ U, (if pt β (fun i => (u i : ℤ)) ∈ 𝔭 * a then (1 : ℝ) else 0) :=
        (sum_powerset_neg_prod (cramPrimesOut K Q q) _).symm
      rw [if_pos hc, cram_eq_of_class Q ha β (v := fun i => (u i : ℤ)) hc, e]
      congr 1
      refine sum_congr rfl fun U _ => ?_
      rw [Finset.prod_boole]
      congr 1
      exact if_congr (and_iff_right hc).symm rfl rfl
    · rw [if_neg hc]
      symm
      rw [Finset.sum_eq_zero, mul_zero]
      intro U _
      rw [if_neg (fun h => hc h.1), mul_zero]
  have e2 : ∑ U ∈ (cramPrimesOut K Q q).powerset, (-1 : ℝ) ^ U.card *
        ∏ 𝔭 ∈ U, ((Ideal.absNorm 𝔭 : ℝ))⁻¹ =
      ∏ 𝔭 ∈ cramPrimesOut K Q q, (1 - ((Ideal.absNorm 𝔭 : ℝ))⁻¹) :=
    sum_powerset_neg_prod (cramPrimesOut K Q q) _
  have hsum : ∑ u ∈ grid ι (q * primorialLt Q),
      (if ∀ i, (q : ℤ) ∣ (u i : ℤ) - c i then cram Q β (fun i => (u i : ℤ)) else 0) =
      goodW Q β q c * ((primorialLt Q : ℝ) ^ Fintype.card ι *
        ∏ 𝔭 ∈ cramPrimesOut K Q q, (1 - ((Ideal.absNorm 𝔭 : ℝ))⁻¹)) := by
    rw [sum_congr rfl hterm, ← mul_sum, sum_comm]
    congr 1
    rw [← e2, mul_sum]
    refine sum_congr rfl fun U hU => ?_
    rw [← mul_sum, Finset.sum_boole, hcount U hU]
    ring
  unfold classDensity
  rw [hsum, Nat.cast_mul, mul_pow, mul_inv]
  calc ((q : ℝ) ^ Fintype.card ι)⁻¹ * ((primorialLt Q : ℝ) ^ Fintype.card ι)⁻¹ *
        (goodW Q β q c * ((primorialLt Q : ℝ) ^ Fintype.card ι *
          ∏ 𝔭 ∈ cramPrimesOut K Q q, (1 - ((Ideal.absNorm 𝔭 : ℝ))⁻¹))) =
      goodW Q β q c * ((q : ℝ) ^ Fintype.card ι)⁻¹ *
        (∏ 𝔭 ∈ cramPrimesOut K Q q, (1 - ((Ideal.absNorm 𝔭 : ℝ))⁻¹)) *
        (((primorialLt Q : ℝ) ^ Fintype.card ι)⁻¹ * (primorialLt Q : ℝ) ^ Fintype.card ι) := by
        ring
    _ = _ := by rw [inv_mul_cancel₀ hPn, mul_one]

/-- **The Brun main term is `vol(S) · classDensity`.** With `X = vol(S) · goodW · q^{-n}` and
`g 𝔭 = 1/N𝔭` on the sifting primes `cramPrimesOut K Q q`, the main term `X ∏ (1 − g)` of
`brun_pure_sieve_lower` / `brun_pure_sieve_upper` is `mainTerm Q β S q c`. -/
theorem mainTerm_eq_brun (Q : ℝ) {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) {q : ℕ}
    (hq : 1 ≤ q) (S : Set (ι → ℝ)) (c : ι → ℤ) :
    mainTerm Q β S q c =
      ((MeasureTheory.volume S).toReal * goodW Q β q c * ((q : ℝ) ^ Fintype.card ι)⁻¹) *
        ∏ 𝔭 ∈ cramPrimesOut K Q q, (1 - ((Ideal.absNorm 𝔭 : ℝ))⁻¹) := by
  unfold mainTerm
  rw [classDensity_eq Q ha β hq c]
  ring

/-! ## Primes of `q ≤ (log N)^B` are `< Q` -/

lemma dvd_primorialLt {p : ℕ} (hp : p.Prime) {Q : ℝ} (hpQ : (p : ℝ) < Q) :
    p ∣ primorialLt Q := by
  unfold primorialLt
  exact Finset.dvd_prod_of_mem (fun p : ℕ => p)
    (mem_filter.2 ⟨mem_range.2 (Nat.lt_ceil.2 hpQ), hp, hpQ⟩)

/-- A prime ideal containing `q ≥ 1` contains a rational prime factor of `q`. -/
lemma exists_prime_cast_mem {𝔭 : Ideal (𝓞 K)} (h𝔭 : 𝔭.IsPrime) :
    ∀ q : ℕ, 1 ≤ q → (q : 𝓞 K) ∈ 𝔭 → ∃ p : ℕ, p.Prime ∧ p ∣ q ∧ (p : 𝓞 K) ∈ 𝔭 := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro hq hmem
    have hq1 : q ≠ 1 := by
      intro h1
      rw [h1, Nat.cast_one] at hmem
      exact h𝔭.ne_top ((Ideal.eq_top_iff_one _).2 hmem)
    have hp := Nat.minFac_prime hq1
    obtain ⟨k, hk⟩ := Nat.minFac_dvd q
    have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · rw [h, mul_zero] at hk; omega
      · exact h
    have hcast : (q.minFac : 𝓞 K) * (k : 𝓞 K) ∈ 𝔭 := by
      have e : (q : 𝓞 K) = (q.minFac : 𝓞 K) * (k : 𝓞 K) := by
        rw [← Nat.cast_mul]; exact congrArg _ hk
      rw [← e]; exact hmem
    rcases h𝔭.mem_or_mem hcast with h | h
    · exact ⟨q.minFac, hp, Nat.minFac_dvd q, h⟩
    · have hlt : k < q := by
        calc k < 2 * k := by omega
          _ ≤ q.minFac * k := Nat.mul_le_mul_right k hp.two_le
          _ = q := hk.symm
      obtain ⟨p, hpp, hpk, hpm⟩ := ih k hlt hk0 h
      exact ⟨p, hpp, hpk.trans (Dvd.intro_left _ hk.symm), hpm⟩

/-- If every prime factor of `q` is `< Q`, then `cramPrimesIn` is the set of all primes of `q`. -/
theorem mem_cramPrimesIn_iff {Q : ℝ} {q : ℕ} (hq : 1 ≤ q)
    (hsmall : ∀ p : ℕ, p.Prime → p ∣ q → (p : ℝ) < Q) {𝔭 : Ideal (𝓞 K)} :
    𝔭 ∈ cramPrimesIn K Q q ↔ 𝔭.IsMaximal ∧ (q : 𝓞 K) ∈ 𝔭 := by
  rw [mem_cramPrimesIn, mem_cramPrimes]
  constructor
  · rintro ⟨⟨hm, _⟩, hq'⟩; exact ⟨hm, hq'⟩
  · rintro ⟨hm, hq'⟩
    refine ⟨⟨hm, ?_⟩, hq'⟩
    obtain ⟨p, hp, hpq, hpm⟩ := exists_prime_cast_mem hm.isPrime q hq hq'
    obtain ⟨k, hk⟩ := dvd_primorialLt hp (hsmall p hp hpq)
    rw [hk, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ hpm

/-- If every prime factor of `q` is `< Q`, the class is admissible iff `c a⁻¹` is coprime to
`q`, i.e. `(pt β c) + q a = a`. -/
theorem classGood_iff (Q : ℝ) {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) {q : ℕ}
    (hq : 1 ≤ q) (hsmall : ∀ p : ℕ, p.Prime → p ∣ q → (p : ℝ) < Q) (c : ι → ℤ) :
    ClassGood Q β q c ↔ Ideal.span {pt β c} ⊔ Ideal.span {(q : 𝓞 K)} * a = a := by
  rw [sup_mul_eq_iff ha (pt_mem β c)]
  unfold ClassGood
  constructor
  · intro h 𝔭 hm hJ
    rw [Ideal.span_singleton_le_iff_mem] at hJ
    exact h 𝔭 ((mem_cramPrimesIn_iff hq hsmall).2 ⟨hm, hJ⟩)
  · intro h 𝔭 h𝔭
    obtain ⟨hm, hq'⟩ := (mem_cramPrimesIn_iff hq hsmall).1 h𝔭
    refine h 𝔭 hm ?_
    rw [Ideal.span_singleton_le_iff_mem]; exact hq'

open Classical in
/-- The class density in closed form when every prime factor of `q` is `< Q`. -/
theorem classDensity_eq_of_small (Q : ℝ) {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a)
    {q : ℕ} (hq : 1 ≤ q) (hsmall : ∀ p : ℕ, p.Prime → p ∣ q → (p : ℝ) < Q) (c : ι → ℤ) :
    classDensity Q β q c =
      (if Ideal.span {pt β c} ⊔ Ideal.span {(q : 𝓞 K)} * a = a then cramW K Q else 0) *
        ((q : ℝ) ^ Fintype.card ι)⁻¹ *
        ∏ 𝔭 ∈ cramPrimesOut K Q q, (1 - ((Ideal.absNorm 𝔭 : ℝ))⁻¹) := by
  rw [classDensity_eq Q ha β hq c]
  unfold goodW
  rw [if_congr (classGood_iff Q ha β hq hsmall c) rfl rfl]

/-- Classes with `c a⁻¹` not coprime to `q` have density `0`. -/
theorem classDensity_eq_zero_of_not_coprime (Q : ℝ) {a : Ideal (𝓞 K)} (ha : a ≠ ⊥)
    (β : Basis ι ℤ a) {q : ℕ} (hq : 1 ≤ q)
    (hsmall : ∀ p : ℕ, p.Prime → p ∣ q → (p : ℝ) < Q) (c : ι → ℤ)
    (hbad : Ideal.span {pt β c} ⊔ Ideal.span {(q : 𝓞 K)} * a ≠ a) :
    classDensity Q β q c = 0 := by
  classical
  rw [classDensity_eq_of_small Q ha β hq hsmall c, if_neg hbad, zero_mul, zero_mul]

/-- Classes with `c a⁻¹` not coprime to `q` have main term `0`. -/
theorem mainTerm_eq_zero_of_not_coprime (Q : ℝ) {a : Ideal (𝓞 K)} (ha : a ≠ ⊥)
    (β : Basis ι ℤ a) {q : ℕ} (hq : 1 ≤ q)
    (hsmall : ∀ p : ℕ, p.Prime → p ∣ q → (p : ℝ) < Q) (S : Set (ι → ℝ)) (c : ι → ℤ)
    (hbad : Ideal.span {pt β c} ⊔ Ideal.span {(q : 𝓞 K)} * a ≠ a) :
    mainTerm Q β S q c = 0 := by
  unfold mainTerm
  rw [classDensity_eq_zero_of_not_coprime Q ha β hq hsmall c hbad, mul_zero]

/-- On a class with `c a⁻¹` not coprime to `q`, the Cramér weight vanishes identically. -/
theorem cram_eq_zero_of_not_coprime (Q : ℝ) {a : Ideal (𝓞 K)} (ha : a ≠ ⊥)
    (β : Basis ι ℤ a) {q : ℕ} (hq : 1 ≤ q)
    (hsmall : ∀ p : ℕ, p.Prime → p ∣ q → (p : ℝ) < Q) {v c : ι → ℤ}
    (hv : ∀ i, (q : ℤ) ∣ v i - c i)
    (hbad : Ideal.span {pt β c} ⊔ Ideal.span {(q : 𝓞 K)} * a ≠ a) :
    cram Q β v = 0 := by
  classical
  rw [cram_eq_of_class Q ha β hv]
  unfold goodW
  rw [if_neg (fun h => hbad ((classGood_iff Q ha β hq hsmall c).1 h)), zero_mul]

/-- `(log N)^B < exp((log N)^{1/100})` for `N ≥ N₀(B)`. -/
theorem exists_log_rpow_lt_exp (B : ℝ) : ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
    Real.log N ^ B < Real.exp (Real.log N ^ ((1 : ℝ) / 100)) := by
  have h1 : Filter.Tendsto (fun N : ℝ => Real.log N ^ ((1 : ℝ) / 100)) Filter.atTop
      Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).comp Real.tendsto_log_atTop
  have h2 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (100 * B) 1 one_pos).comp h1
  have h3 : ∀ᶠ N : ℝ in Filter.atTop, (Real.log N ^ ((1 : ℝ) / 100)) ^ (100 * B) *
      Real.exp (-1 * Real.log N ^ ((1 : ℝ) / 100)) < 1 :=
    (tendsto_order.1 h2).2 1 zero_lt_one
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 (h3.and (Filter.eventually_ge_atTop 1))
  refine ⟨N₁, fun N hN => ?_⟩
  obtain ⟨h, hN1⟩ := hN₁ N hN
  have hlog : 0 ≤ Real.log N := Real.log_nonneg hN1
  rw [← Real.rpow_mul hlog] at h
  have e : (1 : ℝ) / 100 * (100 * B) = B := by ring
  rw [e, neg_one_mul, Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)] at h
  exact h

/-- **Every prime of `q ≤ (log N)^B` is `< Q`** in the Kai range `Q > exp((log N)^{1/100})`,
for `N ≥ N₀(B)`. This is the hypothesis `hsmall` of the lemmas above. -/
theorem exists_small_primes (B : ℝ) : ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ Q : ℝ,
    Real.exp (Real.log N ^ ((1 : ℝ) / 100)) < Q → ∀ q : ℕ, 1 ≤ q →
    (q : ℝ) ≤ Real.log N ^ B → ∀ p : ℕ, p.Prime → p ∣ q → (p : ℝ) < Q := by
  obtain ⟨N₀, hN₀⟩ := exists_log_rpow_lt_exp B
  refine ⟨N₀, fun N hN Q hQ q hq hqB p _ hpq => ?_⟩
  have hple : (p : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.le_of_dvd hq hpq
  exact lt_of_le_of_lt (hple.trans hqB) ((hN₀ N hN).trans hQ)

end ManinKP.Kai
