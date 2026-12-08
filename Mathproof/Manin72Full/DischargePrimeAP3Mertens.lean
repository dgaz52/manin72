module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Harmonic.Bounds

@[expose] public section

/-! # Lane P4f: a Mertens-type polylog bound (elementary, from Chebyshev)

Kai's Cramér weight is `c_Q = (res ζ_K)⁻¹ P(Q)^n / φ_K(P(Q))`, and every route to
`PrimeAP3NumberField` (circle method or transference) needs `c_Q ≤ (log Q)^{O(1)}`. Mathlib has
Chebyshev's `θ(x) ≤ x log 4` but no Mertens theorem. A dyadic argument suffices for a polylog
bound:
* `card_primes_block_le`: `#{primes in [2^k, 2^{k+1})} · k log 2 ≤ 4 log 2 · 2^k`;
* `sum_inv_primes_block_le`: `Σ_{2^k ≤ p < 2^{k+1}} 1/p ≤ 4/k`;
* `sum_inv_primes_lt_two_pow`: `Σ_{p < 2^K} 1/p ≤ 4 (1 + log K)`;
* `prod_inv_one_sub_le`: `∏_{p < 2^K} (1 − 1/p)⁻¹ ≤ exp(8 (1 + log K)) = e^8 K^8`.

Brun's pure sieve (for the Cramér-model pattern count): `bonferroni_odd`, the odd Bonferroni
inequality `Σ_{U ⊆ T, |U| ≤ L} (−1)^{|U|} ≤ [T = ∅]` for odd `L`.
-/

namespace ManinKP.PrimeAP3

open Finset Real

lemma card_primes_block_le (k : ℕ) :
    (((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime).card : ℝ) * (k * Real.log 2) ≤
      4 * Real.log 2 * 2 ^ k := by
  set B := (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime with hB
  have h1 : (B.card : ℝ) * (k * Real.log 2) ≤ ∑ p ∈ B, Real.log p := by
    calc (B.card : ℝ) * (k * Real.log 2) = ∑ p ∈ B, ((k : ℝ) * Real.log 2) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ B, Real.log p := sum_le_sum fun p hp => by
          have hp' := (mem_filter.1 hp).1
          rw [mem_Ico] at hp'
          have : (2 : ℝ) ^ k ≤ p := by exact_mod_cast hp'.1
          calc (k : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ k) := by rw [Real.log_pow]
            _ ≤ Real.log p := Real.log_le_log (by positivity) this
  have h2 : ∑ p ∈ B, Real.log p ≤ Chebyshev.theta ((2 ^ (k + 1) : ℕ) : ℝ) := by
    unfold Chebyshev.theta
    rw [Nat.floor_natCast]
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
      rw [mem_Ico] at hp1
      exact mem_filter.2 ⟨mem_Ioc.2 ⟨hp2.pos, hp1.2.le⟩, hp2⟩
    · intro p hp _
      apply Real.log_nonneg
      have := (mem_filter.1 hp).2.two_le
      exact_mod_cast (by omega : 1 ≤ p)
  have h3 := Chebyshev.theta_le_log4_mul_x (x := ((2 ^ (k + 1) : ℕ) : ℝ)) (by positivity)
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  calc _ ≤ _ := h1
    _ ≤ _ := h2
    _ ≤ _ := h3
    _ = _ := by rw [h4]; push_cast; rw [pow_succ]; ring

lemma sum_inv_primes_block_le (k : ℕ) (hk : 1 ≤ k) :
    ∑ p ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, (1 / (p : ℝ)) ≤ 4 / k := by
  set B := (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime with hB
  have hc := card_primes_block_le k
  rw [← hB] at hc
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have hcard : (B.card : ℝ) * k ≤ 4 * 2 ^ k := by
    have h' : ((B.card : ℝ) * k) * Real.log 2 ≤ (4 * 2 ^ k) * Real.log 2 := by
      have := hc; ring_nf at this ⊢; linarith
    exact le_of_mul_le_mul_right h' hl
  calc ∑ p ∈ B, (1 / (p : ℝ)) ≤ ∑ p ∈ B, (1 / (2 : ℝ) ^ k) := sum_le_sum fun p hp => by
        have hp' := (mem_filter.1 hp).1
        rw [mem_Ico] at hp'
        have : (2 : ℝ) ^ k ≤ p := by exact_mod_cast hp'.1
        exact one_div_le_one_div_of_le h2k this
    _ = B.card / 2 ^ k := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ 4 / k := by
        rw [div_le_div_iff₀ h2k hkpos]
        linarith

/-- **Dyadic Mertens bound**: `Σ_{p < 2^K} 1/p ≤ 4 (1 + log K)`. -/
theorem sum_inv_primes_lt_two_pow (K : ℕ) :
    ∑ p ∈ (Finset.range (2 ^ K)).filter Nat.Prime, (1 / (p : ℝ)) ≤ 4 * (1 + Real.log K) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := Nat.log 2) (t := Finset.Ico 1 K)]
  · calc _ ≤ ∑ k ∈ Ico 1 K, (4 / k : ℝ) := sum_le_sum fun k hk => by
          have hk1 := (mem_Ico.1 hk).1
          refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity))
            (sum_inv_primes_block_le k hk1)
          intro p hp
          obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
          obtain ⟨_, hp4⟩ := mem_filter.1 hp1
          refine mem_filter.2 ⟨mem_Ico.2 ⟨?_, ?_⟩, hp4⟩
          · rw [← hp2]; exact Nat.pow_log_le_self 2 hp4.ne_zero
          · rw [← hp2]; exact Nat.lt_pow_succ_log_self (by norm_num) p
      _ ≤ ∑ k ∈ Icc 1 K, (4 / k : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (fun k hk => by
            rw [mem_Ico] at hk; rw [mem_Icc]; omega) (fun _ _ _ => by positivity)
      _ = 4 * (harmonic K : ℝ) := by
          rw [harmonic_eq_sum_Icc]; push_cast; rw [mul_sum]
          refine sum_congr rfl fun k _ => by ring
      _ ≤ 4 * (1 + Real.log K) := by
          have := harmonic_le_one_add_log K
          linarith
  · intro p hp
    obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
    rw [mem_range] at hp1
    refine mem_Ico.2 ⟨Nat.log_pos (by norm_num) hp2.two_le, ?_⟩
    exact Nat.log_lt_of_lt_pow hp2.ne_zero hp1

lemma inv_one_sub_le_exp (t : ℝ) (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) : (1 - t)⁻¹ ≤ Real.exp (2 * t) := by
  have h1 : 0 < 1 - t := by linarith
  have hl := Real.one_sub_inv_le_log_of_pos h1
  have h2 : -(2 * t) ≤ 1 - (1 - t)⁻¹ := by
    rw [show 1 - (1 - t)⁻¹ = -(t / (1 - t)) by field_simp; ring]
    rw [neg_le_neg_iff, div_le_iff₀ h1]
    nlinarith
  have h3 : Real.exp (-(2 * t)) ≤ 1 - t := by
    rw [← Real.exp_log h1]; exact Real.exp_le_exp.2 (h2.trans hl)
  rw [Real.exp_neg] at h3
  rw [inv_le_comm₀ h1 (Real.exp_pos _)]
  exact h3

/-- **Mertens-type product bound**: `∏_{p < 2^K} (1 − 1/p)⁻¹ ≤ exp(8 (1 + log K))`. -/
theorem prod_inv_one_sub_le (K : ℕ) :
    ∏ p ∈ (Finset.range (2 ^ K)).filter Nat.Prime, (1 - 1 / (p : ℝ))⁻¹ ≤
      Real.exp (8 * (1 + Real.log K)) := by
  calc _ ≤ ∏ p ∈ (Finset.range (2 ^ K)).filter Nat.Prime, Real.exp (2 * (1 / (p : ℝ))) := by
        apply Finset.prod_le_prod₀
        · intro p hp
          have := (mem_filter.1 hp).2.two_le
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast this
          have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
          have : 0 < 1 - 1 / (p : ℝ) := by linarith
          positivity
        · intro p hp
          have := (mem_filter.1 hp).2.two_le
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast this
          exact inv_one_sub_le_exp _ (by positivity) (one_div_le_one_div_of_le (by norm_num) hp2)
    _ = Real.exp (2 * ∑ p ∈ (Finset.range (2 ^ K)).filter Nat.Prime, (1 / (p : ℝ))) := by
        rw [← Real.exp_sum, mul_sum]
    _ ≤ _ := by
        apply Real.exp_le_exp.2
        have := sum_inv_primes_lt_two_pow K
        linarith

/-! ## Brun's pure sieve: the odd Bonferroni inequality -/

/-- Truncated alternating sum over subsets: `Σ_{U ⊆ T, |U| ≤ L} (−1)^{|U|} = Σ_{m ≤ L} (−1)^m C(|T|, m)`. -/
lemma sum_powerset_trunc {α : Type*} (T : Finset α) (L : ℕ) :
    (∑ U ∈ T.powerset, if U.card ≤ L then (-1 : ℤ) ^ U.card else 0) =
      ∑ m ∈ range (T.card + 1), (T.card.choose m : ℤ) * (if m ≤ L then (-1 : ℤ) ^ m else 0) := by
  rw [Finset.sum_powerset_apply_card (fun m => if m ≤ L then (-1 : ℤ) ^ m else 0)]
  refine sum_congr rfl fun m _ => ?_
  rw [nsmul_eq_mul]

/-- **Odd Bonferroni inequality.** For odd `L`, `Σ_{U ⊆ T, |U| ≤ L} (−1)^{|U|} ≤ [T = ∅]`. -/
theorem bonferroni_odd {α : Type*} (T : Finset α) (L : ℕ) (hL : Odd L) :
    (∑ U ∈ T.powerset, if U.card ≤ L then (-1 : ℤ) ^ U.card else 0) ≤
      if T.card = 0 then 1 else 0 := by
  rw [sum_powerset_trunc]
  rcases Nat.eq_zero_or_pos T.card with h0 | hpos
  · rw [h0]; simp
  obtain ⟨s, hs⟩ : ∃ s, T.card = s + 1 := ⟨T.card - 1, by omega⟩
  rw [if_neg (by omega), hs]
  rcases le_or_gt (s + 1) L with hLs | hLs
  · -- full alternating sum vanishes
    have : ∑ m ∈ range (s + 1 + 1), ((s + 1).choose m : ℤ) * (if m ≤ L then (-1 : ℤ) ^ m else 0) =
        ∑ m ∈ range (s + 1 + 1), ((-1) ^ m * ((s + 1).choose m : ℤ)) := by
      refine sum_congr rfl fun m hm => ?_
      rw [mem_range] at hm
      rw [if_pos (by omega)]; ring
    rw [this, Int.alternating_sum_range_choose_of_ne (by omega)]
  · -- truncated sum: `(−1)^L C(s, L) ≤ 0`
    have hsplit : ∑ m ∈ range (s + 1 + 1), ((s + 1).choose m : ℤ) *
        (if m ≤ L then (-1 : ℤ) ^ m else 0) = ∑ m ∈ range (L + 1), ((-1) ^ m * ((s + 1).choose m : ℤ)) := by
      have hsub : range (L + 1) ⊆ range (s + 1 + 1) := range_subset_range.2 (by omega)
      rw [← sum_subset hsub]
      · refine sum_congr rfl fun m hm => ?_
        rw [mem_range] at hm
        rw [if_pos (by omega)]; ring
      · intro m _ hm
        rw [mem_range] at hm
        rw [if_neg (by omega), mul_zero]
    rw [hsplit, Int.alternating_sum_range_choose_eq_choose]
    obtain ⟨j, rfl⟩ := hL
    rw [pow_succ, pow_mul]
    norm_num

end ManinKP.PrimeAP3
