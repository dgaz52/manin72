module

public import Mathproof.Manin72Full.Kai.CramerSieve

@[expose] public section

/-! # P4f-5: the even-Bonferroni (upper-bound) half of Brun's pure sieve

Companion of `sieve_lower_weighted` / `brun_pure_sieve_lower` (P6's toolkit, ported in
`Kai.CramerSieve`):

* `bonferroni_even`: for even `L`, `Σ_{U ⊆ T, |U| ≤ L} (−1)^{|U|} ≥ [T = ∅]`;
* `sieve_upper_weighted`: the sifted weight is at most the truncated inclusion–exclusion sum;
* `brun_pure_sieve_upper`: if every `U ⊆ P`, `|U| ≤ L`, has `|A_U − X ∏_U g| ≤ R`, then the
  sifted weight is `≤ X ∏_P (1 − g) + X · tail + #{U : |U| ≤ L} · R`.

Together with the lower bound this is the two-sided pure sieve needed for `CramerBoxCount`.
No sorry, no new axioms.
-/

namespace ManinKP.Kai

open ManinKP.PrimeAP3 Finset

section SieveUpper

variable {α β : Type*} [DecidableEq β]

/-- **Even Bonferroni inequality.** For even `L`, `Σ_{U ⊆ T, |U| ≤ L} (−1)^{|U|} ≥ [T = ∅]`. -/
theorem bonferroni_even {γ : Type*} (T : Finset γ) (L : ℕ) (hL : Even L) :
    (if T.card = 0 then 1 else 0) ≤
      (∑ U ∈ T.powerset, if U.card ≤ L then (-1 : ℤ) ^ U.card else 0) := by
  rw [sum_powerset_trunc]
  rcases Nat.eq_zero_or_pos T.card with h0 | hpos
  · rw [h0]; simp
  obtain ⟨s, hs⟩ : ∃ s, T.card = s + 1 := ⟨T.card - 1, by omega⟩
  rw [if_neg (by omega), hs]
  rcases le_or_gt (s + 1) L with hLs | hLs
  · have : ∑ m ∈ range (s + 1 + 1), ((s + 1).choose m : ℤ) * (if m ≤ L then (-1 : ℤ) ^ m else 0) =
        ∑ m ∈ range (s + 1 + 1), ((-1) ^ m * ((s + 1).choose m : ℤ)) := by
      refine sum_congr rfl fun m hm => ?_
      rw [mem_range] at hm
      rw [if_pos (by omega)]; ring
    rw [this, Int.alternating_sum_range_choose_of_ne (by omega)]
  · have hsplit : ∑ m ∈ range (s + 1 + 1), ((s + 1).choose m : ℤ) *
        (if m ≤ L then (-1 : ℤ) ^ m else 0) =
          ∑ m ∈ range (L + 1), ((-1) ^ m * ((s + 1).choose m : ℤ)) := by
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
    rw [← two_mul, pow_mul]
    norm_num

/-- **The even-Bonferroni upper-bound sieve** with nonnegative weights. -/
theorem sieve_upper_weighted (S : Finset α) (w : α → ℝ) (hw : ∀ s ∈ S, 0 ≤ w s)
    (P : Finset β) (E : β → α → Prop) [∀ p s, Decidable (E p s)] (L : ℕ) (hL : Even L) :
    ∑ s ∈ S.filter (fun s => ∀ p ∈ P, ¬ E p s), w s ≤
      ∑ U ∈ P.powerset, if U.card ≤ L then
        (-1 : ℝ) ^ U.card * ∑ s ∈ S.filter (fun s => ∀ p ∈ U, E p s), w s else 0 := by
  have h1' : (∑ U ∈ P.powerset, if U.card ≤ L then
        (-1 : ℝ) ^ U.card * ∑ s ∈ S.filter (fun s => ∀ p ∈ U, E p s), w s else 0) =
      ∑ s ∈ S, w s * ∑ U ∈ P.powerset,
        (if (∀ p ∈ U, E p s) then (if U.card ≤ L then (-1 : ℝ) ^ U.card else 0) else 0) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun U _ => ?_
    split_ifs with hU
    · rw [Finset.sum_filter]
      refine sum_congr rfl fun s _ => ?_
      split_ifs <;> ring
    · simp
  rw [h1', Finset.sum_filter]
  refine sum_le_sum fun s hs => ?_
  have hin : (∑ U ∈ P.powerset,
      (if (∀ p ∈ U, E p s) then (if U.card ≤ L then (-1 : ℝ) ^ U.card else 0) else 0)) =
      ∑ U ∈ (P.filter (fun p => E p s)).powerset,
        (if U.card ≤ L then (-1 : ℝ) ^ U.card else 0) := by
    rw [← Finset.sum_filter, powerset_filter_forall]
  have hb : ((if (P.filter (fun p => E p s)).card = 0 then 1 else 0 : ℤ) : ℝ) ≤
      ((∑ U ∈ (P.filter (fun p => E p s)).powerset,
        (if U.card ≤ L then (-1 : ℤ) ^ U.card else 0) : ℤ) : ℝ) := by
    exact_mod_cast bonferroni_even (P.filter (fun p => E p s)) L hL
  push_cast [apply_ite] at hb
  rw [hin]
  have hw0 := hw s hs
  by_cases hsift : ∀ p ∈ P, ¬ E p s
  · rw [if_pos hsift]
    have h0 : (P.filter (fun p => E p s)).card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      exact hsift
    rw [if_pos h0] at hb
    nlinarith
  · rw [if_neg hsift]
    have h0 : (P.filter (fun p => E p s)).card ≠ 0 := by
      intro h
      rw [card_eq_zero, filter_eq_empty_iff] at h
      exact hsift h
    rw [if_neg h0] at hb
    nlinarith

/-- **Brun's pure sieve (upper bound).** If every `U ⊆ P` with `|U| ≤ L` (even `L`) has
`|A_U − X ∏_U g| ≤ R`, then the sifted weight is at most
`X ∏_P (1 − g) + X · tail + #{U : |U| ≤ L} · R`. -/
theorem brun_pure_sieve_upper (S : Finset α) (w : α → ℝ) (hw : ∀ s ∈ S, 0 ≤ w s)
    (P : Finset β) (E : β → α → Prop) [∀ p s, Decidable (E p s)] (L : ℕ) (hL : Even L)
    (X R : ℝ) (hX : 0 ≤ X) (g : β → ℝ) (hg : ∀ p ∈ P, 0 ≤ g p)
    (hR : ∀ U ∈ P.powerset, U.card ≤ L →
      |∑ s ∈ S.filter (fun s => ∀ p ∈ U, E p s), w s - X * ∏ p ∈ U, g p| ≤ R) :
    ∑ s ∈ S.filter (fun s => ∀ p ∈ P, ¬ E p s), w s ≤
      X * ∏ p ∈ P, (1 - g p) +
        X * (∑ U ∈ P.powerset, if L < U.card then ∏ p ∈ U, g p else 0) +
        ((P.powerset.filter (fun U => U.card ≤ L)).card : ℝ) * R := by
  refine le_trans (sieve_upper_weighted S w hw P E L hL) ?_
  have hterm : ∀ U ∈ P.powerset,
      (if U.card ≤ L then
        (-1 : ℝ) ^ U.card * ∑ s ∈ S.filter (fun s => ∀ p ∈ U, E p s), w s else 0) ≤
      (if U.card ≤ L then (-1 : ℝ) ^ U.card * (X * ∏ p ∈ U, g p) + R else 0) := by
    intro U hU
    split_ifs with hc
    · have h := hR U hU hc
      have habs : |(-1 : ℝ) ^ U.card *
          (∑ s ∈ S.filter (fun s => ∀ p ∈ U, E p s), w s - X * ∏ p ∈ U, g p)| ≤ R := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact h
      have := le_abs_self ((-1 : ℝ) ^ U.card *
          (∑ s ∈ S.filter (fun s => ∀ p ∈ U, E p s), w s - X * ∏ p ∈ U, g p))
      nlinarith
    · exact le_rfl
  refine le_trans (sum_le_sum hterm) ?_
  have hsum : (∑ U ∈ P.powerset,
      if U.card ≤ L then (-1 : ℝ) ^ U.card * (X * ∏ p ∈ U, g p) + R else 0) =
      X * (∑ U ∈ P.powerset, (-1 : ℝ) ^ U.card * ∏ p ∈ U, g p) -
        X * (∑ U ∈ P.powerset, if L < U.card then (-1 : ℝ) ^ U.card * ∏ p ∈ U, g p else 0) +
        ((P.powerset.filter (fun U => U.card ≤ L)).card : ℝ) * R := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, Finset.sum_mul,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine sum_congr rfl fun U _ => ?_
    by_cases hc : U.card ≤ L
    · rw [if_pos hc, if_neg (by omega), if_pos hc]
      push_cast
      ring
    · rw [if_neg hc, if_pos (by omega), if_neg hc]
      push_cast
      ring
  rw [hsum, sum_powerset_neg_prod]
  have htail : -(∑ U ∈ P.powerset, if L < U.card then ∏ p ∈ U, g p else 0) ≤
      (∑ U ∈ P.powerset, if L < U.card then (-1 : ℝ) ^ U.card * ∏ p ∈ U, g p else 0) := by
    rw [← Finset.sum_neg_distrib]
    refine sum_le_sum fun U hU => ?_
    split_ifs
    · have h0 : 0 ≤ ∏ p ∈ U, g p := prod_nonneg fun p hp => hg p (mem_powerset.1 hU hp)
      have : -1 ≤ (-1 : ℝ) ^ U.card := by
        rcases neg_one_pow_eq_or ℝ U.card with h | h <;> rw [h] <;> norm_num
      nlinarith
    · simp
  nlinarith [mul_le_mul_of_nonneg_left htail hX]

end SieveUpper

end ManinKP.Kai
