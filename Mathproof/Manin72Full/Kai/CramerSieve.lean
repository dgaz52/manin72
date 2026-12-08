module

public import Mathproof.Manin72Full.DischargePrimeAP3Mertens
public import Mathlib.Data.Int.CardIntervalMod

@[expose] public section

/-! # P4f-5: v4.36 port of P6's sieve toolkit (DischargePrimeAP3Sieve.lean, v4.33, lane P6), for `CramerBoxCount`

Generic, reusable statements for the Cramér 3-pattern lower bound (`CramerTripleLower`):

* `sieve_lower_weighted`: the odd-Bonferroni lower-bound sieve for nonnegative weights,
  `Σ_{U ⊆ P, |U| ≤ L} (−1)^{|U|} Σ_{s ∈ S, s ∈ E_p ∀ p ∈ U} w s ≤ Σ_{s ∈ S sifted by P} w s`;
* `sum_powerset_neg_prod`: `Σ_{U ⊆ P} (−1)^{|U|} ∏_U g = ∏_P (1 − g)`;
* `factorial_mul_esymm_le`: `k! · e_k(g) ≤ (Σ_P g)^k` for `g ≥ 0` (tail control);
* `brun_pure_sieve_lower`: **Brun's pure sieve**: if every `U ⊆ P` with `|U| ≤ L` has
  `|A_U − X ∏_U g| ≤ R`, then the sifted weight is
  `≥ X ∏_P (1 − g) − X Σ_{|U| > L} ∏_U g − #{U : |U| ≤ L} · R`;
* `card_pattern_bad`: the local density of `x, y, x + 2y` over a finite field with `2 ≠ 0`:
  exactly `3q − 2` of the `q²` pairs have `x = 0 ∨ y = 0 ∨ x + 2y = 0` (so `ω/q² ≤ 3/q`).

Mathlib + `DischargePrimeAP3Mertens` (`bonferroni_odd`) only. No sorry, no new axioms.
-/

namespace ManinKP.Kai

open ManinKP.PrimeAP3 Finset

section Sieve

variable {α β : Type*} [DecidableEq β]

/-- Subsets of `P` all of whose elements satisfy `q` are the subsets of `P.filter q`. -/
lemma powerset_filter_forall (P : Finset β) (q : β → Prop) [DecidablePred q] :
    P.powerset.filter (fun U => ∀ p ∈ U, q p) = (P.filter q).powerset := by
  ext U
  simp only [mem_filter, mem_powerset, subset_iff]
  constructor
  · rintro ⟨h1, h2⟩ x hx
    exact ⟨h1 hx, h2 x hx⟩
  · intro h
    exact ⟨fun x hx => (h hx).1, fun x hx => (h hx).2⟩

/-- **The odd-Bonferroni lower-bound sieve** with nonnegative weights. -/
theorem sieve_lower_weighted (S : Finset α) (w : α → ℝ) (hw : ∀ s ∈ S, 0 ≤ w s)
    (P : Finset β) (E : β → α → Prop) [∀ p s, Decidable (E p s)] (L : ℕ) (hL : Odd L) :
    (∑ U ∈ P.powerset, if U.card ≤ L then
        (-1 : ℝ) ^ U.card * ∑ s ∈ S.filter (fun s => ∀ p ∈ U, E p s), w s else 0) ≤
      ∑ s ∈ S.filter (fun s => ∀ p ∈ P, ¬ E p s), w s := by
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
  have hb : ((∑ U ∈ (P.filter (fun p => E p s)).powerset,
      (if U.card ≤ L then (-1 : ℤ) ^ U.card else 0) : ℤ) : ℝ) ≤
      ((if (P.filter (fun p => E p s)).card = 0 then 1 else 0 : ℤ) : ℝ) := by
    exact_mod_cast bonferroni_odd (P.filter (fun p => E p s)) L hL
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

/-- `Σ_{U ⊆ P} (−1)^{|U|} ∏_U g = ∏_P (1 − g)`. -/
theorem sum_powerset_neg_prod (P : Finset β) (g : β → ℝ) :
    ∑ U ∈ P.powerset, (-1 : ℝ) ^ U.card * ∏ p ∈ U, g p = ∏ p ∈ P, (1 - g p) := by
  have : ∏ p ∈ P, (1 - g p) = ∏ p ∈ P, (-g p + 1) := by
    refine prod_congr rfl fun p _ => ?_
    ring
  rw [this, prod_add]
  refine sum_congr rfl fun U _ => ?_
  rw [prod_const_one, mul_one, prod_neg]

/-- `(x + y)^(k+1) ≥ x^(k+1) + (k+1) x^k y` for `x, y ≥ 0`. -/
lemma pow_succ_add_ge (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (k : ℕ) :
    x ^ (k + 1) + (k + 1) * x ^ k * y ≤ (x + y) ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hxk : 0 ≤ x ^ k := pow_nonneg hx k
    have hxk1 : 0 ≤ x ^ (k + 1) := pow_nonneg hx _
    have hxy : 0 ≤ x + y := add_nonneg hx hy
    calc x ^ (k + 1 + 1) + ((k + 1 : ℕ) + 1 : ℝ) * x ^ (k + 1) * y
        ≤ (x + y) * (x ^ (k + 1) + (k + 1) * x ^ k * y) := by
          have : 0 ≤ (k + 1 : ℝ) * x ^ k * y * y := by positivity
          have e : (x + y) * (x ^ (k + 1) + (k + 1) * x ^ k * y) =
              x ^ (k + 1 + 1) + ((k + 1 : ℕ) + 1 : ℝ) * x ^ (k + 1) * y +
                (k + 1) * x ^ k * y * y := by
            push_cast; ring
          linarith
      _ ≤ (x + y) * (x + y) ^ (k + 1) := mul_le_mul_of_nonneg_left ih hxy
      _ = (x + y) ^ (k + 1 + 1) := by ring

/-- The elementary symmetric sum of degree `k`, as a powerset sum. -/
noncomputable def esymmP (P : Finset β) (g : β → ℝ) (k : ℕ) : ℝ :=
  ∑ U ∈ P.powerset, if U.card = k then ∏ p ∈ U, g p else 0

lemma esymmP_insert {P : Finset β} {a : β} (ha : a ∉ P) (g : β → ℝ) (k : ℕ) :
    esymmP (insert a P) g (k + 1) = esymmP P g (k + 1) + g a * esymmP P g k := by
  unfold esymmP
  rw [sum_powerset_insert ha, Finset.mul_sum]
  congr 1
  refine sum_congr rfl fun U hU => ?_
  have haU : a ∉ U := fun h => ha (mem_powerset.1 hU h)
  rw [card_insert_of_notMem haU, prod_insert haU]
  by_cases h : U.card = k
  · rw [if_pos (by omega), if_pos h]
  · rw [if_neg (by omega), if_neg h, mul_zero]

lemma esymmP_zero (P : Finset β) (g : β → ℝ) : esymmP P g 0 = 1 := by
  unfold esymmP
  rw [sum_eq_single (∅ : Finset β)]
  · simp
  · intro U _ hU
    rw [if_neg (fun h => hU (card_eq_zero.1 h))]
  · intro h
    exact absurd (empty_mem_powerset P) h

lemma esymmP_nonneg (P : Finset β) (g : β → ℝ) (hg : ∀ p ∈ P, 0 ≤ g p) (k : ℕ) :
    0 ≤ esymmP P g k := by
  unfold esymmP
  refine sum_nonneg fun U hU => ?_
  split_ifs
  · exact prod_nonneg fun p hp => hg p (mem_powerset.1 hU hp)
  · exact le_rfl

/-- **Maclaurin-type tail bound**: `k! · e_k(g) ≤ (Σ_P g)^k` for `g ≥ 0`. -/
theorem factorial_mul_esymm_le (g : β → ℝ) (P : Finset β) (hg : ∀ p ∈ P, 0 ≤ g p) (k : ℕ) :
    (k.factorial : ℝ) * esymmP P g k ≤ (∑ p ∈ P, g p) ^ k := by
  induction P using Finset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp [esymmP_zero]
    | succ k =>
      unfold esymmP
      simp
  | insert a P ha ih =>
    have hgP : ∀ p ∈ P, 0 ≤ g p := fun p hp => hg p (mem_insert_of_mem hp)
    have hga : 0 ≤ g a := hg a (mem_insert_self a P)
    cases k with
    | zero => simp [esymmP_zero]
    | succ k =>
      rw [esymmP_insert ha, sum_insert ha]
      have hG : 0 ≤ ∑ p ∈ P, g p := sum_nonneg hgP
      have h1 := ih hgP (k + 1)
      have h2 := ih hgP k
      have hb := pow_succ_add_ge (∑ p ∈ P, g p) (g a) hG hga k
      have hfac : ((k + 1).factorial : ℝ) = (k + 1) * (k.factorial : ℝ) := by
        push_cast [Nat.factorial_succ]
        ring
      have he : 0 ≤ esymmP P g k := esymmP_nonneg P g hgP k
      calc ((k + 1).factorial : ℝ) * (esymmP P g (k + 1) + g a * esymmP P g k)
          = ((k + 1).factorial : ℝ) * esymmP P g (k + 1) +
              (k + 1) * g a * ((k.factorial : ℝ) * esymmP P g k) := by
            rw [hfac]; ring
        _ ≤ (∑ p ∈ P, g p) ^ (k + 1) + (k + 1) * g a * (∑ p ∈ P, g p) ^ k := by
            have : 0 ≤ (k + 1 : ℝ) * g a := by positivity
            nlinarith [mul_le_mul_of_nonneg_left h2 this]
        _ ≤ (g a + ∑ p ∈ P, g p) ^ (k + 1) := by
            rw [add_comm (g a)]
            linarith [hb]

/-- The powerset tail `Σ_{|U| > L} ∏_U g` regrouped by size, each size bounded by Maclaurin. -/
theorem tail_le (g : β → ℝ) (P : Finset β) (hg : ∀ p ∈ P, 0 ≤ g p) (L : ℕ) :
    (∑ U ∈ P.powerset, if L < U.card then ∏ p ∈ U, g p else 0) ≤
      ∑ k ∈ Finset.Ioc L P.card, (∑ p ∈ P, g p) ^ k / (k.factorial : ℝ) := by
  have hsplit : (∑ U ∈ P.powerset, if L < U.card then ∏ p ∈ U, g p else 0) =
      ∑ k ∈ Finset.Ioc L P.card, esymmP P g k := by
    unfold esymmP
    rw [Finset.sum_comm]
    refine sum_congr rfl fun U hU => ?_
    have hcard : U.card ≤ P.card := card_le_card (mem_powerset.1 hU)
    rw [Finset.sum_ite_eq]
    by_cases h : L < U.card
    · rw [if_pos h, if_pos (mem_Ioc.2 ⟨h, hcard⟩)]
    · rw [if_neg h, if_neg (fun hm => h (mem_Ioc.1 hm).1)]
  rw [hsplit]
  refine sum_le_sum fun k _ => ?_
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  rw [le_div_iff₀ hf, mul_comm]
  exact factorial_mul_esymm_le g P hg k

/-- **Brun's pure sieve (lower bound).** If every `U ⊆ P` with `|U| ≤ L` (odd `L`) has
`|A_U − X ∏_U g| ≤ R`, where `A_U` is the weight of `{s ∈ S : s ∈ E_p ∀ p ∈ U}`, then the sifted
weight is at least `X ∏_P (1 − g) − X · tail − #{U : |U| ≤ L} · R`. -/
theorem brun_pure_sieve_lower (S : Finset α) (w : α → ℝ) (hw : ∀ s ∈ S, 0 ≤ w s)
    (P : Finset β) (E : β → α → Prop) [∀ p s, Decidable (E p s)] (L : ℕ) (hL : Odd L)
    (X R : ℝ) (hX : 0 ≤ X) (g : β → ℝ) (hg : ∀ p ∈ P, 0 ≤ g p)
    (hR : ∀ U ∈ P.powerset, U.card ≤ L →
      |∑ s ∈ S.filter (fun s => ∀ p ∈ U, E p s), w s - X * ∏ p ∈ U, g p| ≤ R) :
    X * ∏ p ∈ P, (1 - g p) -
        X * (∑ U ∈ P.powerset, if L < U.card then ∏ p ∈ U, g p else 0) -
        ((P.powerset.filter (fun U => U.card ≤ L)).card : ℝ) * R ≤
      ∑ s ∈ S.filter (fun s => ∀ p ∈ P, ¬ E p s), w s := by
  refine le_trans ?_ (sieve_lower_weighted S w hw P E L hL)
  -- termwise: `(−1)^k A_U ≥ (−1)^k X ∏ g − R`
  have hterm : ∀ U ∈ P.powerset,
      (if U.card ≤ L then (-1 : ℝ) ^ U.card * (X * ∏ p ∈ U, g p) - R else 0) ≤
      (if U.card ≤ L then
        (-1 : ℝ) ^ U.card * ∑ s ∈ S.filter (fun s => ∀ p ∈ U, E p s), w s else 0) := by
    intro U hU
    split_ifs with hc
    · have h := hR U hU hc
      have habs : |(-1 : ℝ) ^ U.card *
          (∑ s ∈ S.filter (fun s => ∀ p ∈ U, E p s), w s - X * ∏ p ∈ U, g p)| ≤ R := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact h
      have := neg_abs_le ((-1 : ℝ) ^ U.card *
          (∑ s ∈ S.filter (fun s => ∀ p ∈ U, E p s), w s - X * ∏ p ∈ U, g p))
      nlinarith
    · exact le_rfl
  refine le_trans ?_ (sum_le_sum hterm)
  -- evaluate the left side
  have hsum : (∑ U ∈ P.powerset,
      if U.card ≤ L then (-1 : ℝ) ^ U.card * (X * ∏ p ∈ U, g p) - R else 0) =
      X * (∑ U ∈ P.powerset, (-1 : ℝ) ^ U.card * ∏ p ∈ U, g p) -
        X * (∑ U ∈ P.powerset, if L < U.card then (-1 : ℝ) ^ U.card * ∏ p ∈ U, g p else 0) -
        ((P.powerset.filter (fun U => U.card ≤ L)).card : ℝ) * R := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, Finset.sum_mul,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine sum_congr rfl fun U _ => ?_
    by_cases hc : U.card ≤ L
    · rw [if_pos hc, if_neg (by omega), if_pos hc]
      push_cast
      ring
    · rw [if_neg hc, if_pos (by omega), if_neg hc]
      push_cast
      ring
  rw [hsum, sum_powerset_neg_prod]
  have htail : (∑ U ∈ P.powerset, if L < U.card then (-1 : ℝ) ^ U.card * ∏ p ∈ U, g p else 0) ≤
      ∑ U ∈ P.powerset, if L < U.card then ∏ p ∈ U, g p else 0 := by
    refine sum_le_sum fun U hU => ?_
    split_ifs
    · have h0 : 0 ≤ ∏ p ∈ U, g p := prod_nonneg fun p hp => hg p (mem_powerset.1 hU hp)
      have : (-1 : ℝ) ^ U.card ≤ 1 := by
        rcases neg_one_pow_eq_or ℝ U.card with h | h <;> rw [h] <;> norm_num
      nlinarith
    · exact le_rfl
  nlinarith [mul_le_mul_of_nonneg_left htail hX]

end Sieve

section LocalDensity

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Over a finite field with `2 ≠ 0`, the pairs avoiding `x = 0`, `y = 0`, `x + 2y = 0` number
`(q − 1)(q − 2)`. -/
theorem card_pattern_good (h2 : (2 : F) ≠ 0) :
    (univ.filter (fun xy : F × F => xy.1 ≠ 0 ∧ xy.2 ≠ 0 ∧ xy.1 + 2 * xy.2 ≠ 0)).card =
      (Fintype.card F - 1) * (Fintype.card F - 2) := by
  have hrow : ∀ x : F,
      (univ.filter (fun y : F => x ≠ 0 ∧ y ≠ 0 ∧ x + 2 * y ≠ 0)).card =
        if x = 0 then 0 else Fintype.card F - 2 := by
    intro x
    split_ifs with hx
    · simp [hx]
    · have hne : (0 : F) ≠ -x / 2 := by
        intro h
        rcases div_eq_zero_iff.mp h.symm with h' | h'
        · exact hx (neg_eq_zero.mp h')
        · exact h2 h'
      have h2x : (2 : F) * (-x / 2) = -x := by field_simp
      have hset : univ.filter (fun y : F => x ≠ 0 ∧ y ≠ 0 ∧ x + 2 * y ≠ 0) =
          univ \ {0, -x / 2} := by
        ext y
        simp only [mem_filter, mem_univ, true_and, mem_sdiff, mem_insert, mem_singleton, not_or]
        constructor
        · rintro ⟨-, hy, hxy⟩
          refine ⟨hy, fun h => hxy ?_⟩
          rw [h, h2x, add_neg_cancel]
        · rintro ⟨hy, hxy⟩
          refine ⟨hx, hy, fun h => hxy ?_⟩
          exact (eq_div_iff h2).mpr (by linear_combination h)
      rw [hset, card_univ_diff, card_pair hne]
  rw [card_filter, Fintype.sum_prod_type]
  have hinner : ∀ x : F, (∑ y : F, if x ≠ 0 ∧ y ≠ 0 ∧ x + 2 * y ≠ 0 then 1 else 0) =
      if x = 0 then 0 else Fintype.card F - 2 := by
    intro x
    rw [← hrow x, card_filter]
  simp only [hinner]
  rw [← add_sum_erase _ _ (mem_univ (0 : F)), if_pos rfl, zero_add]
  rw [sum_congr rfl fun x hx => if_neg (ne_of_mem_erase hx), sum_const,
    card_erase_of_mem (mem_univ _), card_univ, smul_eq_mul]

/-- The bad pairs number `3q − 2`: `x = 0 ∨ y = 0 ∨ x + 2y = 0`. -/
theorem card_pattern_bad (h2 : (2 : F) ≠ 0) :
    (univ.filter (fun xy : F × F => xy.1 = 0 ∨ xy.2 = 0 ∨ xy.1 + 2 * xy.2 = 0)).card + 2 =
      3 * Fintype.card F := by
  have hq : 2 ≤ Fintype.card F := by
    have : ({0, 1} : Finset F).card = 2 := card_pair zero_ne_one
    rw [← this]
    exact card_le_univ _
  have htot := card_filter_add_card_filter_not
    (s := (univ : Finset (F × F)))
    (fun xy : F × F => xy.1 = 0 ∨ xy.2 = 0 ∨ xy.1 + 2 * xy.2 = 0)
  have hgood : (univ.filter (fun xy : F × F =>
      ¬ (xy.1 = 0 ∨ xy.2 = 0 ∨ xy.1 + 2 * xy.2 = 0))).card =
      (Fintype.card F - 1) * (Fintype.card F - 2) := by
    rw [← card_pattern_good h2]
    congr 1
    ext xy
    simp only [mem_filter, mem_univ, true_and, not_or]
  rw [hgood, card_univ, Fintype.card_prod] at htot
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card F = m + 2 := ⟨Fintype.card F - 2, by omega⟩
  rw [hm] at htot ⊢
  have : (m + 2 - 1) * (m + 2 - 2) = (m + 1) * m := by
    rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
  rw [this] at htot
  nlinarith [htot]

end LocalDensity

section Periodic

/-! ### Lattice-point counts: sets periodic modulo `m` in boxes

Every congruence condition used by the sieve (`x ∈ I 𝔭`, `x ∈ c + I 𝔮`, … read in `b`-coordinates)
is periodic modulo `m = [𝓞 : J]` for the relevant ideal `J`, since `m ∈ J`. For such sets the
count in a box aligned to `m` is exact (`card_alBox_filter`), and any box is bracketed between two
aligned boxes (`card_box_filter_ge`, `card_box_filter_le`): the error is a boundary term. -/

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The residue box `[0, m)^κ`. -/
noncomputable def resBox (m : ℕ) : Finset (κ → ℤ) := Fintype.piFinset fun _ => Finset.Ico (0 : ℤ) m

/-- The aligned box `∏ [l_i, l_i + m k_i)`. -/
noncomputable def alBox (m : ℕ) (l : κ → ℤ) (k : κ → ℕ) : Finset (κ → ℤ) :=
  Fintype.piFinset fun i => Finset.Ico (l i) (l i + m * k i)

/-- `A` depends only on the residues of the coordinates modulo `m`. -/
def PeriodicMod (m : ℕ) (A : (κ → ℤ) → Prop) : Prop :=
  ∀ x y : κ → ℤ, (∀ i, x i ≡ y i [ZMOD m]) → (A x ↔ A y)

lemma card_Ico_filter_emod (m : ℕ) (hm : 0 < m) (a : ℤ) (k : ℕ) (v : ℤ) (hv0 : 0 ≤ v)
    (hvm : v < m) : ((Finset.Ico a (a + m * k)).filter (fun t => t % m = v)).card = k := by
  have hmz : (0 : ℤ) < m := by exact_mod_cast hm
  have hset : (Finset.Ico a (a + m * k)).filter (fun t => t % m = v) =
      (Finset.Ico a (a + m * k)).filter (fun t => t ≡ v [ZMOD m]) := by
    refine filter_congr fun t _ => ?_
    rw [Int.ModEq, Int.emod_eq_of_lt hv0 hvm]
  rw [hset]
  have h := Int.Ico_filter_modEq_card (a := a) (b := a + m * k) (hr := hmz) v
  have hmq : ((m : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hmz.ne'
  have key : ⌈(((a + m * k : ℤ) : ℚ) - v) / ((m : ℤ) : ℚ)⌉ =
      ⌈((a : ℚ) - v) / ((m : ℤ) : ℚ)⌉ + (k : ℤ) := by
    rw [show (((a + m * k : ℤ) : ℚ) - v) / ((m : ℤ) : ℚ) =
        ((a : ℚ) - v) / ((m : ℤ) : ℚ) + ((k : ℤ) : ℚ) by
      push_cast; field_simp; ring]
    exact Int.ceil_add_intCast _ _
  rw [key, add_sub_cancel_left, max_eq_left (by positivity)] at h
  exact_mod_cast h

/-- **Exact count in an aligned box** for a set periodic modulo `m`:
`#{x ∈ ∏[l_i, l_i + m k_i) : A x} = #{r ∈ [0, m)^κ : A r} · ∏ k_i`. -/
theorem card_alBox_filter (m : ℕ) (hm : 0 < m) (A : (κ → ℤ) → Prop) [DecidablePred A]
    (hA : PeriodicMod m A) (l : κ → ℤ) (k : κ → ℕ) :
    ((alBox m l k).filter A).card = ((resBox m).filter A).card * ∏ i, k i := by
  have hmz : (0 : ℤ) < m := by exact_mod_cast hm
  let f : (κ → ℤ) → (κ → ℤ) := fun x i => x i % m
  have hfx : ∀ x ∈ (alBox m l k).filter A, f x ∈ (resBox m).filter A := by
    intro x hx
    rw [mem_filter] at hx ⊢
    refine ⟨?_, (hA x (f x) fun i => (Int.mod_modEq (x i) m).symm).1 hx.2⟩
    rw [resBox, Fintype.mem_piFinset]
    intro i
    exact mem_Ico.2 ⟨Int.emod_nonneg _ hmz.ne', Int.emod_lt_of_pos _ hmz⟩
  have hfib : ∀ r ∈ (resBox m).filter A,
      (((alBox m l k).filter A).filter (fun x => f x = r)).card = ∏ i, k i := by
    intro r hr
    rw [mem_filter] at hr
    obtain ⟨hrbox, hAr⟩ := hr
    have hr' : ∀ i, 0 ≤ r i ∧ r i < m := by
      intro i
      have := Fintype.mem_piFinset.1 hrbox i
      exact mem_Ico.1 this
    have hset : ((alBox m l k).filter A).filter (fun x => f x = r) =
        Fintype.piFinset fun i =>
          (Finset.Ico (l i) (l i + m * k i)).filter (fun t => t % m = r i) := by
      ext x
      simp only [mem_filter, alBox, Fintype.mem_piFinset, f, funext_iff]
      constructor
      · rintro ⟨⟨hx, -⟩, hxr⟩ i
        exact ⟨hx i, hxr i⟩
      · intro h
        refine ⟨⟨fun i => (h i).1, (hA x r fun i => ?_).2 hAr⟩, fun i => (h i).2⟩
        show x i % m = r i % m
        rw [(h i).2, Int.emod_eq_of_lt (hr' i).1 (hr' i).2]
    rw [hset, Fintype.card_piFinset]
    exact prod_congr rfl fun i _ => card_Ico_filter_emod m hm (l i) (k i) (r i) (hr' i).1 (hr' i).2
  rw [card_eq_sum_card_fiberwise (f := f) (t := (resBox m).filter A)
    (fun x hx => mem_coe.2 (hfx x (mem_coe.1 hx))), sum_congr rfl hfib, sum_const, smul_eq_mul]

/-- **Lower bracket**: a box `∏ [a_i, b_i)` contains the aligned box with `⌊(b_i − a_i)/m⌋` cells. -/
theorem card_box_filter_ge (m : ℕ) (hm : 0 < m) (A : (κ → ℤ) → Prop) [DecidablePred A]
    (hA : PeriodicMod m A) (a b : κ → ℤ) (hab : ∀ i, a i ≤ b i) :
    ((resBox m).filter A).card * ∏ i, ((b i - a i) / m).toNat ≤
      ((Fintype.piFinset fun i => Finset.Ico (a i) (b i)).filter A).card := by
  have hmz : (0 : ℤ) < m := by exact_mod_cast hm
  rw [← card_alBox_filter m hm A hA a]
  refine card_le_card (filter_subset_filter _ ?_)
  intro x hx
  rw [alBox, Fintype.mem_piFinset] at hx
  rw [Fintype.mem_piFinset]
  intro i
  obtain ⟨h1, h2⟩ := mem_Ico.1 (hx i)
  refine mem_Ico.2 ⟨h1, lt_of_lt_of_le h2 ?_⟩
  have hq : 0 ≤ (b i - a i) / m := Int.ediv_nonneg (by linarith [hab i]) hmz.le
  rw [Int.toNat_of_nonneg hq]
  have := Int.ediv_mul_le (b i - a i) hmz.ne'
  linarith

/-- **Upper bracket**: a box `∏ [a_i, b_i)` lies in the aligned box with `⌊(b_i − a_i)/m⌋ + 1`
cells. -/
theorem card_box_filter_le (m : ℕ) (hm : 0 < m) (A : (κ → ℤ) → Prop) [DecidablePred A]
    (hA : PeriodicMod m A) (a b : κ → ℤ) (hab : ∀ i, a i ≤ b i) :
    ((Fintype.piFinset fun i => Finset.Ico (a i) (b i)).filter A).card ≤
      ((resBox m).filter A).card * ∏ i, ((b i - a i) / m + 1).toNat := by
  have hmz : (0 : ℤ) < m := by exact_mod_cast hm
  rw [← card_alBox_filter m hm A hA a]
  refine card_le_card (filter_subset_filter _ ?_)
  intro x hx
  rw [Fintype.mem_piFinset] at hx
  rw [alBox, Fintype.mem_piFinset]
  intro i
  obtain ⟨h1, h2⟩ := mem_Ico.1 (hx i)
  refine mem_Ico.2 ⟨h1, lt_of_lt_of_le h2 ?_⟩
  have hq : 0 ≤ (b i - a i) / m + 1 :=
    add_nonneg (Int.ediv_nonneg (by linarith [hab i]) hmz.le) zero_le_one
  rw [Int.toNat_of_nonneg hq]
  have := Int.lt_ediv_add_one_mul_self (b i - a i) hmz
  linarith

end Periodic

end ManinKP.Kai

