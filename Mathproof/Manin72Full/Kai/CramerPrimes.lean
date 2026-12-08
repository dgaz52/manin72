module

public import Mathproof.Manin72Full.Kai.CramerDensity
public import Mathproof.Manin72Full.DischargePrimeAP3CramerBounds

@[expose] public section

/-! # P4f-6: the sieving primes of the Cramér model (size bounds)

`sievePrimes K Q` is F4's `cramPrimes K Q` (prime ideals `𝔭 ⊇ (P(Q))`); F4's `sifted_iff`
expresses `Sifted` prime by prime. Here:

* `mem_sievePrimes`: `𝔭 ∈ sievePrimes K Q ↔ 𝔭` maximal with `(P(Q)) ≤ 𝔭`;
* `exists_prime_mem`: each `𝔭 ∈ sievePrimes K Q` contains a rational prime `p < Q`;
* `le_absNorm_of_mem`: `p ∈ 𝔭`, `𝔭 ≠ ⊤` ⇒ `p ≤ N𝔭`;
* `card_primes_over_le`: at most `d = [K : ℚ]` sieving primes contain a given rational prime `p`;
* `sum_inv_absNorm_le`: `Σ_{𝔭 ∈ sievePrimes} 1/N𝔭 ≤ d · Σ_{p < Q} 1/p`;
* `absNorm_prod_le`, `prod_injOn`, `prod_ne_bot`.
No sorry, no new axioms.
-/

namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField Module Finset

variable {K : Type*} [Field K] [NumberField K]

/-- The prime ideals dividing `P(Q)` (F4's `cramPrimes`). -/
noncomputable abbrev sievePrimes (K : Type*) [Field K] [NumberField K] (Q : ℝ) :
    Finset (Ideal (𝓞 K)) :=
  cramPrimes K Q

lemma span_primorial_ne_bot (Q : ℝ) : Ideal.span {((primorialLt Q : ℕ) : 𝓞 K)} ≠ ⊥ := by
  rw [Ne, Ideal.span_singleton_eq_bot]
  exact primorial_cast_ne_zero Q

theorem mem_sievePrimes (Q : ℝ) (𝔭 : Ideal (𝓞 K)) :
    𝔭 ∈ sievePrimes K Q ↔ 𝔭.IsMaximal ∧ Ideal.span {((primorialLt Q : ℕ) : 𝓞 K)} ≤ 𝔭 := by
  rw [Ideal.span_singleton_le_iff_mem]
  exact mem_cramPrimes

/-- The primes below `Q`. -/
noncomputable def primesBelow' (Q : ℝ) : Finset ℕ :=
  (Finset.range ⌈Q⌉₊).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < Q)

theorem exists_prime_mem (Q : ℝ) {𝔭 : Ideal (𝓞 K)} (h𝔭 : 𝔭 ∈ sievePrimes K Q) :
    ∃ p ∈ primesBelow' Q, ((p : ℕ) : 𝓞 K) ∈ 𝔭 := by
  obtain ⟨hm, hle⟩ := (mem_sievePrimes Q 𝔭).1 h𝔭
  have hmem : ((primorialLt Q : ℕ) : 𝓞 K) ∈ 𝔭 := hle (Ideal.mem_span_singleton_self _)
  haveI := hm.isPrime
  unfold primorialLt at hmem
  rw [Nat.cast_prod] at hmem
  exact Ideal.IsPrime.prod_mem_iff.1 hmem

/-- `N𝔭 ≥ p` when the rational prime `p` lies in the proper ideal `𝔭`. -/
theorem le_absNorm_of_mem {p : ℕ} (hp : p.Prime) {𝔭 : Ideal (𝓞 K)} (h𝔭 : 𝔭 ≠ ⊤)
    (hmem : ((p : ℕ) : 𝓞 K) ∈ 𝔭) : p ≤ Ideal.absNorm 𝔭 := by
  have hdvd : Ideal.absNorm 𝔭 ∣ p ^ Module.finrank ℤ (𝓞 K) := by
    rw [← Ideal.absNorm_span_natCast]
    exact Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 hmem)
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp).1 hdvd
  have hne : Ideal.absNorm 𝔭 ≠ 1 := fun h => h𝔭 (Ideal.absNorm_eq_one_iff.1 h)
  rw [hk] at hne ⊢
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact hne (pow_zero p)
  calc p = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos (Nat.one_le_iff_ne_zero.2 hk0)

open Classical in
/-- At most `[K : ℚ]` sieving primes contain a given rational prime. -/
theorem card_primes_over_le (Q : ℝ) {p : ℕ} (hp : p.Prime) :
    ((sievePrimes K Q).filter (fun 𝔭 => ((p : ℕ) : 𝓞 K) ∈ 𝔭)).card ≤
      Module.finrank ℤ (𝓞 K) := by
  classical
  set U := (sievePrimes K Q).filter (fun 𝔭 => ((p : ℕ) : 𝓞 K) ∈ 𝔭)
  have hU : ∀ 𝔭 ∈ U, 𝔭.IsMaximal := fun 𝔭 h =>
    ((mem_sievePrimes Q 𝔭).1 (Finset.mem_filter.1 h).1).1
  have hmem : ((p : ℕ) : 𝓞 K) ∈ (∏ 𝔭 ∈ U, 𝔭) * ⊤ :=
    (mem_prod_mul_iff U hU ⊤ _).2 ⟨Submodule.mem_top, fun 𝔭 h => by
      rw [Ideal.mul_top]; exact (Finset.mem_filter.1 h).2⟩
  rw [Ideal.mul_top] at hmem
  have hdvd : Ideal.absNorm (∏ 𝔭 ∈ U, 𝔭) ∣ p ^ Module.finrank ℤ (𝓞 K) := by
    rw [← Ideal.absNorm_span_natCast]
    exact Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 hmem)
  have hge : p ^ U.card ≤ Ideal.absNorm (∏ 𝔭 ∈ U, 𝔭) := by
    rw [map_prod, ← Finset.prod_const]
    refine Finset.prod_le_prod' fun 𝔭 h => ?_
    exact le_absNorm_of_mem hp (hU 𝔭 h).ne_top (Finset.mem_filter.1 h).2
  have hpos : 0 < p ^ Module.finrank ℤ (𝓞 K) := pow_pos hp.pos _
  have hle := hge.trans (Nat.le_of_dvd hpos hdvd)
  exact (Nat.pow_le_pow_iff_right hp.one_lt).1 hle

/-- **Sum of `1/N𝔭` over the sieving primes.** -/
theorem sum_inv_absNorm_le (Q : ℝ) :
    ∑ 𝔭 ∈ sievePrimes K Q, (1 / (Ideal.absNorm 𝔭 : ℝ)) ≤
      (Module.finrank ℤ (𝓞 K) : ℝ) * ∑ p ∈ primesBelow' Q, (1 / (p : ℝ)) := by
  classical
  let g : Ideal (𝓞 K) → ℕ := fun 𝔭 =>
    if h : 𝔭 ∈ sievePrimes K Q then (exists_prime_mem Q h).choose else 0
  have hg : ∀ 𝔭 ∈ sievePrimes K Q, g 𝔭 ∈ primesBelow' Q ∧ ((g 𝔭 : ℕ) : 𝓞 K) ∈ 𝔭 := by
    intro 𝔭 h
    simp only [g, dif_pos h]
    exact (exists_prime_mem Q h).choose_spec
  have hprime : ∀ p ∈ primesBelow' Q, p.Prime := fun p hp => (Finset.mem_filter.1 hp).2.1
  rw [← Finset.sum_fiberwise_of_maps_to (g := g) (t := primesBelow' Q)
    (fun 𝔭 h => (hg 𝔭 h).1), Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  calc ∑ 𝔭 ∈ (sievePrimes K Q).filter (fun 𝔭 => g 𝔭 = p), (1 / (Ideal.absNorm 𝔭 : ℝ))
      ≤ ∑ 𝔭 ∈ (sievePrimes K Q).filter (fun 𝔭 => g 𝔭 = p), (1 / (p : ℝ)) := by
        refine Finset.sum_le_sum fun 𝔭 h => ?_
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
        have hm := ((mem_sievePrimes Q 𝔭).1 h1).1
        have hpm : ((p : ℕ) : 𝓞 K) ∈ 𝔭 := h2 ▸ (hg 𝔭 h1).2
        have hle := le_absNorm_of_mem (hprime p hp) hm.ne_top hpm
        have hp0 : (0 : ℝ) < p := by exact_mod_cast (hprime p hp).pos
        have hle' : (p : ℝ) ≤ Ideal.absNorm 𝔭 := by exact_mod_cast hle
        exact one_div_le_one_div_of_le hp0 hle'
    _ = ((sievePrimes K Q).filter (fun 𝔭 => g 𝔭 = p)).card * (1 / (p : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Module.finrank ℤ (𝓞 K) : ℝ) * (1 / (p : ℝ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hsub : (sievePrimes K Q).filter (fun 𝔭 => g 𝔭 = p) ⊆
            (sievePrimes K Q).filter (fun 𝔭 => ((p : ℕ) : 𝓞 K) ∈ 𝔭) := by
          intro 𝔭 h
          obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
          exact Finset.mem_filter.2 ⟨h1, h2 ▸ (hg 𝔭 h1).2⟩
        exact_mod_cast (Finset.card_le_card hsub).trans (card_primes_over_le Q (hprime p hp))


lemma ne_bot_of_mem_sievePrimes (Q : ℝ) {𝔭 : Ideal (𝓞 K)} (h𝔭 : 𝔭 ∈ sievePrimes K Q) :
    𝔭 ≠ ⊥ := by
  intro h
  have hle := ((mem_sievePrimes Q 𝔭).1 h𝔭).2
  rw [h] at hle
  exact span_primorial_ne_bot (K := K) Q (le_bot_iff.1 hle)

/-- `N𝔭 ≤ Q^d` for a sieving prime `𝔭`, `d = [K : ℚ]`. -/
theorem absNorm_le_of_mem_sievePrimes (Q : ℝ) {𝔭 : Ideal (𝓞 K)} (h𝔭 : 𝔭 ∈ sievePrimes K Q) :
    (Ideal.absNorm 𝔭 : ℝ) ≤ Q ^ Module.finrank ℤ (𝓞 K) := by
  obtain ⟨p, hp, hmem⟩ := exists_prime_mem Q h𝔭
  obtain ⟨-, hpQ⟩ := (Finset.mem_filter.1 hp).2
  have hdvd : Ideal.absNorm 𝔭 ∣ p ^ Module.finrank ℤ (𝓞 K) := by
    rw [← Ideal.absNorm_span_natCast]
    exact Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 hmem)
  have hp0 : 0 < p := (Finset.mem_filter.1 hp).2.1.pos
  have h1 : Ideal.absNorm 𝔭 ≤ p ^ Module.finrank ℤ (𝓞 K) := Nat.le_of_dvd (pow_pos hp0 _) hdvd
  calc (Ideal.absNorm 𝔭 : ℝ) ≤ ((p ^ Module.finrank ℤ (𝓞 K) : ℕ) : ℝ) := by exact_mod_cast h1
    _ = (p : ℝ) ^ Module.finrank ℤ (𝓞 K) := by push_cast; rfl
    _ ≤ Q ^ Module.finrank ℤ (𝓞 K) := pow_le_pow_left₀ (Nat.cast_nonneg _) hpQ.le _

/-- Products of distinct sieving primes determine their factors. -/
theorem prod_injOn (Q : ℝ) :
    Set.InjOn (fun U : Finset (Ideal (𝓞 K)) => ∏ 𝔭 ∈ U, 𝔭) ((sievePrimes K Q).powerset : Set _) := by
  have key : ∀ U U' : Finset (Ideal (𝓞 K)), U ⊆ sievePrimes K Q → U' ⊆ sievePrimes K Q →
      ∏ 𝔭 ∈ U, 𝔭 = ∏ 𝔭 ∈ U', 𝔭 → U ⊆ U' := by
    intro U U' hU hU' he 𝔭 h𝔭
    have hm : 𝔭.IsMaximal := ((mem_sievePrimes Q 𝔭).1 (hU h𝔭)).1
    have hle : ∏ 𝔮 ∈ U, 𝔮 ≤ 𝔭 := Ideal.prod_le_inf.trans (Finset.inf_le h𝔭)
    rw [he] at hle
    obtain ⟨𝔮, h𝔮, hq⟩ := (Ideal.IsPrime.prod_le hm.isPrime).1 hle
    have hqm : 𝔮.IsMaximal := ((mem_sievePrimes Q 𝔮).1 (hU' h𝔮)).1
    rw [← hqm.eq_of_le hm.ne_top hq]
    exact h𝔮
  intro U hU U' hU' he
  have hU1 : U ⊆ sievePrimes K Q := Finset.mem_powerset.1 (Finset.mem_coe.1 hU)
  have hU2 : U' ⊆ sievePrimes K Q := Finset.mem_powerset.1 (Finset.mem_coe.1 hU')
  exact Finset.Subset.antisymm (key U U' hU1 hU2 he) (key U' U hU2 hU1 he.symm)

theorem prod_ne_bot (Q : ℝ) {U : Finset (Ideal (𝓞 K))} (hU : U ⊆ sievePrimes K Q) :
    ∏ 𝔭 ∈ U, 𝔭 ≠ ⊥ := by
  rw [← Ideal.zero_eq_bot, Finset.prod_ne_zero_iff]
  intro 𝔭 h𝔭
  rw [Ideal.zero_eq_bot]
  exact ne_bot_of_mem_sievePrimes Q (hU h𝔭)

/-- `N(∏_U 𝔭) ≤ Q^{d |U|}`. -/
theorem absNorm_prod_le (Q : ℝ) {U : Finset (Ideal (𝓞 K))} (hU : U ⊆ sievePrimes K Q) :
    (Ideal.absNorm (∏ 𝔭 ∈ U, 𝔭) : ℝ) ≤ Q ^ (Module.finrank ℤ (𝓞 K) * U.card) := by
  rw [map_prod, Nat.cast_prod, pow_mul, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun 𝔭 _ => Nat.cast_nonneg _)
    fun 𝔭 h => absNorm_le_of_mem_sievePrimes Q (hU h)

end ManinKP.Kai
