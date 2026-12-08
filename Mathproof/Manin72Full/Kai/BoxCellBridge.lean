module

public import Mathlib
public import Mathproof.Manin72Full.Kai.BoxCellMain
public import Mathproof.Manin72Full.Kai.BoxAssemblyDefs

@[expose] public section

/-! # F17: `HeckePrimeSumError → CellSumError`

The parameter choice in `cell_sum_polarCell`. With `ℓ = log (Y₁ / N a)`, `P = ℓ^⌈A⌉`,
`E = unitExp_box K q`: `η = 1/P`, `δ = 1/(P M E)`, `N_F = ⌈8 E^r P (P M E)²⌉`, and the Hecke input is
used with exponents `A' = ⌈A⌉ + n_e r + n_F d + 2`, `B' = n_B + n_F + 1` (naturals depending on
`K, A, B` only). All three error terms are then `≤ const / P ≤ const · (log Y₁)^{-A}`.
-/

namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField NumberField.Units NumberField.InfinitePlace Finset Module
open MeasureTheory
open scoped Classical

lemma mulpow {l x y : ℝ} {a b : ℕ} (hy : 0 ≤ y) (hl : 0 ≤ l) (hx : x ≤ l ^ a)
    (hy' : y ≤ l ^ b) : x * y ≤ l ^ (a + b) := by
  rw [pow_add]
  exact mul_le_mul hx hy' hy (pow_nonneg hl a)

lemma powle {l x : ℝ} {a : ℕ} (k : ℕ) (hx0 : 0 ≤ x) (hx : x ≤ l ^ a) :
    x ^ k ≤ l ^ (a * k) := by
  rw [pow_mul]
  exact pow_le_pow_left₀ hx0 hx k

lemma genDensity_eq_ite {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) (c : ι → ℤ) :
    genDensity β q c =
      if Ideal.span {pt β c} ⊔ Ideal.span {(q : 𝓞 K)} * a = a then
        (dedekindZeta_residue K)⁻¹ / ((genGrid β q).card : ℝ) else 0 := by
  unfold genDensity
  split_ifs <;> rfl

set_option maxHeartbeats 1600000 in
/-- **Step A in the form consumed by the assembly (F18).** -/
theorem cellSumError_of_hecke (hH : HeckePrimeSumError) : CellSumError := by
  intro K _ _ ι _ _ a ha β A B hA hB
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = nrComplexPlaces K + rank K := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = Module.finrank ℤ (𝓞 K) := ⟨_, rfl⟩
  obtain ⟨nA, hnA⟩ : ∃ nA : ℕ, nA = ⌈A⌉₊ := ⟨_, rfl⟩
  obtain ⟨nB, hnB⟩ : ∃ nB : ℕ, nB = ⌈2 * B⌉₊ := ⟨_, rfl⟩
  obtain ⟨ne, hne⟩ : ∃ ne : ℕ, ne = nB * n + 1 := ⟨_, rfl⟩
  obtain ⟨nF, hnF⟩ : ∃ nF : ℕ, nF = 1 + ne * rank K + nA + (nA + nB + ne) * 2 := ⟨_, rfl⟩
  obtain ⟨C, X₀, hC, h⟩ := cell_sum_polarCell hH K a ha β
    ((nA + ne * rank K + nF * d + 2 : ℕ) : ℝ) ((nB + nF + 1 : ℕ) : ℝ)
    (by exact_mod_cast (by omega : 1 < nA + ne * rank K + nF * d + 2))
    (by exact_mod_cast (by omega : 0 < nB + nF + 1))
  have hN0 : (0 : ℝ) < Ideal.absNorm a := by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 ha)
  have hN1 : (1 : ℝ) ≤ Ideal.absNorm a := by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 ha)
  have hlogN : 0 ≤ Real.log (Ideal.absNorm a : ℝ) := Real.log_nonneg hN1
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 9 + |unitCharBound K| + (nrRealPlaces K : ℝ) +
      Real.log (Ideal.absNorm a : ℝ) := ⟨_, rfl⟩
  have hK0 : (0 : ℝ) ≤ 2 * 3 ^ (d + 1) * (d : ℝ) + 2 ^ d + 3 * 2 ^ d * C :=
    add_nonneg (add_nonneg (by positivity) (by positivity)) (mul_nonneg (by positivity) hC)
  refine ⟨(torsionOrder K : ℝ) * 2 *
      (2 * 3 ^ (d + 1) * (d : ℝ) + 2 ^ d + 3 * 2 ^ d * C) * 2 ^ nA,
    max (X₀ * (Ideal.absNorm a : ℝ)) ((Ideal.absNorm a : ℝ) * Real.exp T),
    fun Y₁ hY₁ q hq hqB M hM hMB Y₂ hY12 hY2 c sg κ m s hs => ?_⟩
  have hYa : X₀ * (Ideal.absNorm a : ℝ) ≤ Y₁ := (le_max_left _ _).trans hY₁
  have hYb : (Ideal.absNorm a : ℝ) * Real.exp T ≤ Y₁ := (le_max_right _ _).trans hY₁
  have hY0 : 0 < Y₁ := lt_of_lt_of_le (mul_pos hN0 (Real.exp_pos _)) hYb
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = Real.log (Y₁ / (Ideal.absNorm a : ℝ)) := ⟨_, rfl⟩
  have hlT : T ≤ l := by
    rw [hl]
    exact (Real.le_log_iff_exp_le (div_pos hY0 hN0)).2
      ((le_div_iff₀ hN0).2 (by rw [mul_comm]; exact hYb))
  have habs : 0 ≤ |unitCharBound K| := abs_nonneg _
  have hr1 : (0 : ℝ) ≤ nrRealPlaces K := Nat.cast_nonneg _
  have hl9 : 9 ≤ l := by rw [hT] at hlT; linarith
  have hlu : |unitCharBound K| + (nrRealPlaces K : ℝ) ≤ l := by rw [hT] at hlT; linarith
  have hlN : Real.log (Ideal.absNorm a : ℝ) ≤ l := by rw [hT] at hlT; linarith
  have hl0 : 0 < l := by linarith
  have hl1 : 1 ≤ l := by linarith
  have hLeq : Real.log Y₁ = l + Real.log (Ideal.absNorm a : ℝ) := by
    rw [hl, Real.log_div hY0.ne' hN0.ne']; ring
  have hL0 : 0 < Real.log Y₁ := by rw [hLeq]; linarith
  have hL2 : Real.log Y₁ ≤ 2 * l := by rw [hLeq]; linarith
  have hLB : Real.log Y₁ ^ B ≤ l ^ nB := by
    calc Real.log Y₁ ^ B ≤ (l ^ (2 : ℝ)) ^ B :=
          Real.rpow_le_rpow hL0.le (by
            rw [Real.rpow_two]
            nlinarith [mul_nonneg (sub_nonneg.2 hl9) hl0.le]) hB.le
      _ = l ^ (2 * B) := (Real.rpow_mul hl0.le 2 B).symm
      _ ≤ l ^ ((nB : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hl1 (by rw [hnB]; exact Nat.le_ceil _)
      _ = l ^ nB := Real.rpow_natCast l nB
  have hq' : (q : ℝ) ≤ l ^ nB := hqB.trans hLB
  have hM' : (M : ℝ) ≤ l ^ nB := hMB.trans hLB
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := by linarith
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = ((unitExp_box K q : ℕ) : ℝ) := ⟨_, rfl⟩
  have hE1 : 1 ≤ E := by rw [hE]; exact_mod_cast unitExp_pos K hq
  have hE0 : 0 < E := by linarith
  have hEl : E ≤ l ^ ne := by
    calc E ≤ 2 * (q : ℝ) ^ n := by rw [hE, hn]; exact_mod_cast unitExp_le K hq
      _ ≤ l * (l ^ nB) ^ n :=
          mul_le_mul (by linarith) (pow_le_pow_left₀ (Nat.cast_nonneg q) hq' n)
            (by positivity) hl0.le
      _ = l ^ ne := by rw [hne, pow_succ, pow_mul, mul_comm]
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = l ^ nA := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := by rw [hP]; exact one_le_pow₀ hl1
  have hP0 : 0 < P := by linarith
  have hQ0 : 0 < P * M * E := mul_pos (mul_pos hP0 hM0) hE0
  have hQ1 : 1 ≤ P * M * E :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hP1 hM1) hE1
  have hEr1 : 1 ≤ E ^ rank K := one_le_pow₀ hE1
  have hEr0 : 0 < E ^ rank K := by linarith
  have hErP1 : 1 ≤ E ^ rank K * P := one_le_mul_of_one_le_of_one_le hEr1 hP1
  have hX1 : 1 ≤ E ^ rank K * P * (P * M * E) ^ 2 :=
    one_le_mul_of_one_le_of_one_le hErP1 (one_le_pow₀ hQ1)
  have e8 : 8 * E ^ rank K * P * (P * M * E) ^ 2 = 8 * (E ^ rank K * P * (P * M * E) ^ 2) := by
    ring
  have e9 : 9 * E ^ rank K * P * (P * M * E) ^ 2 = 9 * (E ^ rank K * P * (P * M * E) ^ 2) := by
    ring
  obtain ⟨NF, hNF⟩ : ∃ NF : ℕ, NF = ⌈8 * E ^ rank K * P * (P * M * E) ^ 2⌉₊ := ⟨_, rfl⟩
  have hNFpos : 0 < NF := by
    rw [hNF, e8]; exact Nat.ceil_pos.2 (by linarith)
  have hNFge : 8 * E ^ rank K * P * (P * M * E) ^ 2 ≤ (NF : ℝ) := by
    rw [hNF]; exact Nat.le_ceil _
  have hNFle : (NF : ℝ) ≤ 9 * E ^ rank K * P * (P * M * E) ^ 2 := by
    have h1 := (Nat.ceil_lt_add_one
      (by rw [e8]; linarith : (0 : ℝ) ≤ 8 * E ^ rank K * P * (P * M * E) ^ 2)).le
    rw [← hNF, e8] at h1
    rw [e9]; linarith
  have h9 : (9 : ℝ) ≤ l ^ 1 := by rw [pow_one]; exact hl9
  have hEr : E ^ rank K ≤ l ^ (ne * rank K) := powle _ hE0.le hEl
  have hQ : P * M * E ≤ l ^ (nA + nB + ne) :=
    mulpow hE0.le hl0.le (mulpow hM0.le hl0.le hP.le hM') hEl
  have hNFl : (NF : ℝ) ≤ l ^ nF := hNFle.trans (by
    rw [hnF]
    exact mulpow (sq_nonneg _) hl0.le
      (mulpow hP0.le hl0.le (mulpow hEr0.le hl0.le h9 hEr) hP.le) (powle _ hQ0.le hQ))
  have hNd : 8 * E ^ rank K * P ≤ (NF : ℝ) * (1 / (P * M * E)) ^ 2 := by
    rw [one_div_pow, mul_one_div, le_div_iff₀ (pow_pos hQ0 2)]
    exact hNFge
  have hNd0 : 0 < (NF : ℝ) * (1 / (P * M * E)) ^ 2 :=
    lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) hEr0) hP0) hNd
  have h8 : (8 : ℝ) ≤ 8 * E ^ rank K * P := by rw [mul_assoc]; linarith
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 4 / ((NF : ℝ) * (1 / (P * M * E)) ^ 2) := ⟨_, rfl⟩
  have hε0 : 0 ≤ ε := by rw [hε]; exact div_nonneg (by norm_num) hNd0.le
  have hε1 : ε ≤ 1 / (2 * E ^ rank K * P) := by
    rw [hε, div_le_div_iff₀ hNd0 (mul_pos (mul_pos (by norm_num) hEr0) hP0)]
    have e2 : 4 * (2 * E ^ rank K * P) = 8 * E ^ rank K * P := by ring
    rw [e2, one_mul]; exact hNd
  have hεP : ε ≤ 1 / P := hε1.trans (one_div_le_one_div_of_le hP0 (by
    have : 2 * E ^ rank K * P = 2 * (E ^ rank K * P) := by ring
    rw [this]
    have h2 : P ≤ E ^ rank K * P := le_mul_of_one_le_left hP0.le hEr1
    linarith))
  have hεE : ε * E ^ rank K ≤ 1 / P := by
    calc ε * E ^ rank K ≤ 1 / (2 * E ^ rank K * P) * E ^ rank K :=
          mul_le_mul_of_nonneg_right hε1 hEr0.le
      _ = 1 / (2 * P) := by
          rw [div_mul_eq_mul_div, one_mul, div_eq_div_iff (by positivity) (by positivity)]
          ring
      _ ≤ 1 / P := one_div_le_one_div_of_le hP0 (by linarith)
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ,
      Z = l ^ (-((nA + ne * rank K + nF * d + 2 : ℕ) : ℝ)) := ⟨_, rfl⟩
  have hZ1 : E ^ rank K * (NF : ℝ) ^ d * Z ≤ 1 / P := by
    rw [hZ, Real.rpow_neg hl0.le, Real.rpow_natCast, ← div_eq_mul_inv,
      div_le_div_iff₀ (pow_pos hl0 _) hP0, one_mul]
    exact (mulpow hP0.le hl0.le
      (mulpow (pow_nonneg (Nat.cast_nonneg NF) d) hl0.le hEr (powle d (Nat.cast_nonneg NF) hNFl))
      hP.le).trans (pow_le_pow_right₀ hl1 (by omega))
  have hLA : Real.log Y₁ ^ A ≤ 2 ^ nA * P := by
    calc Real.log Y₁ ^ A ≤ (2 * l) ^ A := Real.rpow_le_rpow hL0.le hL2 (by linarith)
      _ ≤ (2 * l) ^ ((nA : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by rw [hnA]; exact Nat.le_ceil _)
      _ = 2 ^ nA * P := by rw [Real.rpow_natCast, mul_pow, hP]
  have hLA0 : 0 < Real.log Y₁ ^ A := Real.rpow_pos_of_pos hL0 A
  have hPL : 1 / P ≤ 2 ^ nA * Real.log Y₁ ^ (-A) := by
    rw [Real.rpow_neg hL0.le, ← div_eq_mul_inv, div_le_div_iff₀ hP0 hLA0, one_mul]
    exact hLA
  have hMd : (1 : ℝ) ≤ (M : ℝ) ^ d := one_le_pow₀ hM1
  have hY20 : 0 ≤ Y₂ := hY0.le.trans hY12
  have hw0 : (0 : ℝ) ≤ torsionOrder K := Nat.cast_nonneg _
  rw [genDensity_eq_ite]
  refine (h q hq M (by omega) NF hNFpos (1 / (P * M * E)) (1 / P) (one_div_pos.2 hQ0)
    ((div_le_one hNd0).2 (h8.trans hNd)) ?_ ((div_le_one hP0).2 hP1) Y₁ Y₂ hYa hY12 ?_ ?_
    c sg κ m s hs).trans ?_
  · rw [← hE]
    apply le_of_eq
    rw [div_mul_eq_mul_div, one_mul, div_eq_div_iff hQ0.ne' hP0.ne']
    ring
  · rw [← hl, Real.rpow_natCast]
    exact hq'.trans (pow_le_pow_right₀ hl1 (by omega))
  · rw [← hl, Real.rpow_natCast]
    have h1 : (NF : ℝ) * unitCharBound K ≤ l ^ nF * |unitCharBound K| :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_right hNFl habs)
    have h2 : (nrRealPlaces K : ℝ) ≤ l ^ nF * (nrRealPlaces K : ℝ) :=
      le_mul_of_one_le_left hr1 (one_le_pow₀ hl1)
    calc (nrRealPlaces K : ℝ) + (NF : ℝ) * unitCharBound K
        ≤ l ^ nF * (|unitCharBound K| + (nrRealPlaces K : ℝ)) := by rw [mul_add]; linarith
      _ ≤ l ^ nF * l := mul_le_mul_of_nonneg_left hlu (pow_nonneg hl0.le _)
      _ = l ^ (nF + 1) := (pow_succ _ _).symm
      _ ≤ l ^ (nB + nF + 1) := pow_le_pow_right₀ hl1 (by omega)
  · rw [← hd, ← hl, ← hε, ← hZ]
    have hE' : ((unitExp_box K q : ℕ) : ℝ) = E := hE.symm
    rw [hE']
    have hT1 : (3 : ℝ) ^ (d + 1) * (d : ℝ) * (1 / P + ε) / (M : ℝ) ^ d ≤
        3 ^ (d + 1) * (d : ℝ) * (2 / P) :=
      (div_le_self (mul_nonneg (by positivity) (add_nonneg (one_div_pos.2 hP0).le hε0)) hMd).trans
        (mul_le_mul_of_nonneg_left (by
          have : (2 : ℝ) / P = 1 / P + 1 / P := by ring
          rw [this]; linarith) (by positivity))
    have hT2 : (2 : ℝ) ^ d * ε * E ^ rank K ≤ 2 ^ d * (1 / P) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hεE (by positivity)
    have hT3 : 3 * (2 : ℝ) ^ d * C * E ^ rank K * (NF : ℝ) ^ d * Z ≤ 3 * 2 ^ d * C * (1 / P) := by
      have : 3 * (2 : ℝ) ^ d * C * E ^ rank K * (NF : ℝ) ^ d * Z =
          3 * 2 ^ d * C * (E ^ rank K * (NF : ℝ) ^ d * Z) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hZ1 (mul_nonneg (by positivity) hC)
    have hS : (3 : ℝ) ^ (d + 1) * (d : ℝ) * (1 / P + ε) / (M : ℝ) ^ d +
          2 ^ d * ε * E ^ rank K + 3 * 2 ^ d * C * E ^ rank K * (NF : ℝ) ^ d * Z ≤
        (2 * 3 ^ (d + 1) * (d : ℝ) + 2 ^ d + 3 * 2 ^ d * C) *
          (2 ^ nA * Real.log Y₁ ^ (-A)) := by
      have e : (3 : ℝ) ^ (d + 1) * (d : ℝ) * (2 / P) + 2 ^ d * (1 / P) + 3 * 2 ^ d * C * (1 / P) =
          (2 * 3 ^ (d + 1) * (d : ℝ) + 2 ^ d + 3 * 2 ^ d * C) * (1 / P) := by ring
      exact (add_le_add (add_le_add hT1 hT2) hT3).trans
        (e.le.trans (mul_le_mul_of_nonneg_left hPL hK0))
    have hW : (torsionOrder K : ℝ) * (Y₂ / (Ideal.absNorm a : ℝ)) ≤
        (torsionOrder K : ℝ) * (2 * Y₁) :=
      mul_le_mul_of_nonneg_left ((div_le_self hY20 hN1).trans hY2) hw0
    have hR0 : (0 : ℝ) ≤ (2 * 3 ^ (d + 1) * (d : ℝ) + 2 ^ d + 3 * 2 ^ d * C) *
        (2 ^ nA * Real.log Y₁ ^ (-A)) :=
      mul_nonneg hK0 (mul_nonneg (by positivity) (Real.rpow_nonneg hL0.le _))
    refine ((mul_le_mul_of_nonneg_left hS
      (mul_nonneg hw0 (div_nonneg hY20 hN0.le))).trans
      (mul_le_mul_of_nonneg_right hW hR0)).trans (le_of_eq ?_)
    ring

end ManinKP.Kai
