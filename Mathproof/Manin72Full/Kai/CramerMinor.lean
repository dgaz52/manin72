module

public import Mathproof.Manin72Full.Kai.CramerSieveUpper

@[expose] public section

/-! # P4f-6: Brun's pure sieve with complex weights (remainder form)

For the Cramér minor arc the sifted sum carries a phase `e(⟨θ, v⟩)`, so the one-sided Bonferroni
sandwich does not apply. Instead:

* `bonferroni_abs`: `|[T = ∅] − Σ_{U ⊆ T, |U| ≤ L} (−1)^{|U|}| ≤ #{U ⊆ T : |U| = L + 1}`;
* `sieve_complex_remainder`: for any `f : α → ℂ`,
  `‖Σ_{sifted} f − Σ_{U ⊆ P, |U| ≤ L} (−1)^{|U|} Σ_{s : ∀ p ∈ U, E p s} f s‖
     ≤ Σ_{U ⊆ P, |U| = L + 1} Σ_{s : ∀ p ∈ U, E p s} ‖f s‖`.

The main terms are Type I sums over the sublattices `∏_U 𝔭 · a`; the remainder is a
nonnegative count handled by the lattice count (`Kai.LatticeCount`) and `tail_le`.
No sorry, no new axioms.
-/

namespace ManinKP.Kai

open ManinKP.PrimeAP3 Finset

section ComplexSieve

variable {α β : Type*} [DecidableEq β]

/-- Consecutive truncations differ by the `(L+1)`-st layer. -/
lemma trunc_succ_sub {γ : Type*} (T : Finset γ) (L : ℕ) :
    (∑ U ∈ T.powerset, if U.card ≤ L + 1 then (-1 : ℤ) ^ U.card else 0) -
      (∑ U ∈ T.powerset, if U.card ≤ L then (-1 : ℤ) ^ U.card else 0) =
      (-1 : ℤ) ^ (L + 1) * ((T.powerset.filter fun U => U.card = L + 1).card : ℤ) := by
  rw [← sum_sub_distrib, Finset.card_filter]
  push_cast
  rw [Finset.mul_sum]
  refine sum_congr rfl fun U _ => ?_
  by_cases h1 : U.card = L + 1
  · rw [if_pos (by omega), if_neg (by omega), if_pos h1, h1]; ring
  · by_cases h2 : U.card ≤ L
    · rw [if_pos (by omega), if_pos h2, if_neg h1]; ring
    · rw [if_neg (by omega), if_neg h2, if_neg h1]; ring

/-- **Two-sided Bonferroni remainder.** -/
theorem bonferroni_abs {γ : Type*} (T : Finset γ) (L : ℕ) :
    |(if T.card = 0 then (1 : ℤ) else 0) -
        ∑ U ∈ T.powerset, if U.card ≤ L then (-1 : ℤ) ^ U.card else 0| ≤
      ((T.powerset.filter fun U => U.card = L + 1).card : ℤ) := by
  have hstep := trunc_succ_sub T L
  rcases Nat.even_or_odd L with hL | hL
  · have h1 := bonferroni_even T L hL
    have h2 := bonferroni_odd T (L + 1) hL.add_one
    rw [hL.add_one.neg_one_pow, neg_one_mul] at hstep
    rw [abs_le]
    constructor <;> linarith
  · have h1 := bonferroni_odd T L hL
    have h2 := bonferroni_even T (L + 1) hL.add_one
    rw [hL.add_one.neg_one_pow, one_mul] at hstep
    rw [abs_le]
    constructor <;> linarith

/-- Exchange of the sieve sums. -/
lemma sieve_swap {R : Type*} [CommRing R] (S : Finset α) (f : α → R) (P : Finset β)
    (E : β → α → Prop) [∀ p s, Decidable (E p s)] (c : Finset β → R) :
    ∑ U ∈ P.powerset, c U * ∑ s ∈ S.filter (fun s => ∀ p ∈ U, E p s), f s =
      ∑ s ∈ S, f s * ∑ U ∈ (P.filter fun p => E p s).powerset, c U := by
  simp_rw [Finset.sum_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [← powerset_filter_forall, Finset.sum_filter]
  refine sum_congr rfl fun U _ => ?_
  split_ifs <;> ring

/-- **Pure sieve with complex weights, remainder form.** -/
theorem sieve_complex_remainder (S : Finset α) (f : α → ℂ) (P : Finset β)
    (E : β → α → Prop) [∀ p s, Decidable (E p s)] (L : ℕ) :
    ‖∑ s ∈ S.filter (fun s => ∀ p ∈ P, ¬ E p s), f s -
        ∑ U ∈ P.powerset, (if U.card ≤ L then (-1 : ℂ) ^ U.card else 0) *
          ∑ s ∈ S.filter (fun s => ∀ p ∈ U, E p s), f s‖ ≤
      ∑ U ∈ P.powerset, (if U.card = L + 1 then (1 : ℝ) else 0) *
          ∑ s ∈ S.filter (fun s => ∀ p ∈ U, E p s), ‖f s‖ := by
  rw [sieve_swap S f P E, sieve_swap S (fun s => ‖f s‖) P E]
  have hsift : ∑ s ∈ S.filter (fun s => ∀ p ∈ P, ¬ E p s), f s =
      ∑ s ∈ S, f s * (if (P.filter fun p => E p s).card = 0 then (1 : ℂ) else 0) := by
    rw [Finset.sum_filter]
    refine sum_congr rfl fun s _ => ?_
    have : (∀ p ∈ P, ¬ E p s) ↔ (P.filter fun p => E p s).card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
    by_cases h : ∀ p ∈ P, ¬ E p s
    · rw [if_pos h, if_pos (this.1 h), mul_one]
    · rw [if_neg h, if_neg (fun h' => h (this.2 h')), mul_zero]
  rw [hsift, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun s _ => ?_)
  rw [← mul_sub, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  set T := P.filter fun p => E p s
  have hb := bonferroni_abs T L
  have hc : ((if T.card = 0 then (1 : ℂ) else 0) -
      ∑ U ∈ T.powerset, if U.card ≤ L then (-1 : ℂ) ^ U.card else 0) =
      (((if T.card = 0 then (1 : ℤ) else 0) -
        ∑ U ∈ T.powerset, if U.card ≤ L then (-1 : ℤ) ^ U.card else 0 : ℤ) : ℂ) := by
    push_cast [apply_ite]
    rfl
  rw [hc, Complex.norm_intCast, Finset.sum_boole]
  exact_mod_cast hb

end ComplexSieve

end ManinKP.Kai
