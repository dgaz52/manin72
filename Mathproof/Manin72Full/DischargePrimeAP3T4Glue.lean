module

public import Mathproof.Manin72Full.DischargePrimeAP3Assembly

@[expose] public section

/-! # Lane P4f-2: T4 from the unweighted sieve count

`cramerTripleLower_of_count`: the P4f-2 T4 INTERFACE count (`SieveTripleLower`, stated inline)
implies `CramerTripleLower`, since `cramerA ≥ (res ζ_K)⁻¹` on its support. No sorry, no new axioms.
-/

namespace ManinKP.PrimeAP3

open NumberField Module Finset

section Glue

open Classical in
/-- **T4 from the unweighted sieve count.** The hypothesis is `SieveTripleLower` of the
P4f-2 T4 INTERFACE (with `SieveAdm` inlined): on its support `cramerA` is at least
`(res ζ_K)⁻¹`, so the Cramér-weighted count dominates `(res ζ_K)⁻³` times the number of
admissible pairs. -/
theorem cramerTripleLower_of_count
    (hS : ∀ (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
      (b : Basis ι ℤ (𝓞 K)) (D 𝔪 : Ideal (𝓞 K)) (k : ℕ) (I 𝔪c : Fin 3 → Ideal (𝓞 K))
      (c : Fin 3 → 𝓞 K), D ≠ ⊥ → 𝔪 ≠ ⊥ →
      (∀ j, I j ≠ ⊥ ∧ D * 𝔪 ^ k ≤ I j ∧ 𝔪 ^ k * I j ≤ D) →
      (∀ j, 𝔪c j ≤ 𝔪 ∧ 𝔪 ^ k ≤ 𝔪c j) →
      (∀ j, c j ∈ I j ∧ IsGenerator (I j) (𝔪c j) (c j)) →
      (∀ x y : 𝓞 K, InClass (I 0) (𝔪c 0) (c 0) x → InClass (I 1) (𝔪c 1) (c 1) y →
        InClass (I 2) (𝔪c 2) (c 2) (x + 2 * y)) →
      ∀ (u v : ι → ℝ) (δ : ℝ), 0 < δ → ∃ c₀ C N₀ : ℝ, 0 < c₀ ∧ ∀ N : ℝ, N₀ ≤ N →
        ∀ Q : ℝ, 2 ≤ Q → Q ≤ Real.exp (Real.log N ^ ((1 : ℝ) / 2)) →
        c₀ * N ^ (2 * Fintype.card ι) * Real.log N ^ (-C) ≤
          (((ibox (N • u) (δ * N) ×ˢ ibox (N • v) (δ * N)).filter fun p : (ι → ℤ) × (ι → ℤ) =>
            (InClass (I 0) (𝔪c 0) (c 0) (el b p.1) ∧ Ideal.span {el b p.1} ⊔
              Ideal.span {((primorialLt Q : ℕ) : 𝓞 K)} * I 0 = I 0) ∧
            (InClass (I 1) (𝔪c 1) (c 1) (el b p.2) ∧ Ideal.span {el b p.2} ⊔
              Ideal.span {((primorialLt Q : ℕ) : 𝓞 K)} * I 1 = I 1) ∧
            (InClass (I 2) (𝔪c 2) (c 2) (el b p.1 + 2 * el b p.2) ∧
              Ideal.span {el b p.1 + 2 * el b p.2} ⊔
              Ideal.span {((primorialLt Q : ℕ) : 𝓞 K)} * I 2 = I 2)).card : ℝ)) :
    CramerTripleLower := by
  classical
  intro K _ _ ι _ _ b D 𝔪 k I 𝔪c c hD h𝔪 hI h𝔪c hc hcls u v δ hδ
  obtain ⟨c₀, C, N₀, hc₀, h⟩ := hS K b D 𝔪 k I 𝔪c c hD h𝔪 hI h𝔪c hc hcls u v δ hδ
  set r := (dedekindZeta_residue K)⁻¹ with hrdef
  have hr : 0 < r := inv_pos.2 (dedekindZeta_residue_pos K)
  refine ⟨r ^ 3 * c₀, C, N₀, by positivity, fun N hN Q hQ2 hQ => ?_⟩
  have hcnt := h N hN Q hQ2 hQ
  have hlow : ∀ (j : Fin 3) (w : ι → ℤ),
      0 ≤ clsW b (I j) (𝔪c j) (c j) (cramerA Q (I j)) w ∧
      (InClass (I j) (𝔪c j) (c j) (el b w) ∧ Ideal.span {el b w} ⊔
          Ideal.span {((primorialLt Q : ℕ) : 𝓞 K)} * I j = I j →
        r ≤ clsW b (I j) (𝔪c j) (c j) (cramerA Q (I j)) w) := by
    intro j w
    unfold clsW
    split_ifs with h1
    · exact ⟨cramerA_nonneg _ _ _, fun h2 => res_inv_le_cramerA b Q _ _ h2.2⟩
    · exact ⟨le_rfl, fun h2 => absurd h2.1 h1⟩
  rw [tcount_eq_double _ _ _ _ _ _ (fun x hx y hy => add_two_mem_ibox N δ u v x y hx hy)]
  calc r ^ 3 * c₀ * N ^ (2 * Fintype.card ι) * Real.log N ^ (-C)
      = r ^ 3 * (c₀ * N ^ (2 * Fintype.card ι) * Real.log N ^ (-C)) := by ring
    _ ≤ ∑ _p ∈ ((ibox (N • u) (δ * N) ×ˢ ibox (N • v) (δ * N)).filter fun p : (ι → ℤ) × (ι → ℤ) =>
            (InClass (I 0) (𝔪c 0) (c 0) (el b p.1) ∧ Ideal.span {el b p.1} ⊔
              Ideal.span {((primorialLt Q : ℕ) : 𝓞 K)} * I 0 = I 0) ∧
            (InClass (I 1) (𝔪c 1) (c 1) (el b p.2) ∧ Ideal.span {el b p.2} ⊔
              Ideal.span {((primorialLt Q : ℕ) : 𝓞 K)} * I 1 = I 1) ∧
            (InClass (I 2) (𝔪c 2) (c 2) (el b p.1 + 2 * el b p.2) ∧
              Ideal.span {el b p.1 + 2 * el b p.2} ⊔
              Ideal.span {((primorialLt Q : ℕ) : 𝓞 K)} * I 2 = I 2)), r ^ 3 := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have := mul_le_mul_of_nonneg_left hcnt (le_of_lt (pow_pos hr 3)); linarith
    _ ≤ ∑ p ∈ ibox (N • u) (δ * N) ×ˢ ibox (N • v) (δ * N),
          clsW b (I 0) (𝔪c 0) (c 0) (cramerA Q (I 0)) p.1 *
            clsW b (I 1) (𝔪c 1) (c 1) (cramerA Q (I 1)) p.2 *
            clsW b (I 2) (𝔪c 2) (c 2) (cramerA Q (I 2)) (p.1 + (2 : ℤ) • p.2) := by
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun p _ => ?_
        split_ifs with hadm
        · obtain ⟨a0, a1, a2⟩ := hadm
          have e0 := (hlow 0 p.1).2 a0
          have e1 := (hlow 1 p.2).2 a1
          have e2 := (hlow 2 (p.1 + (2 : ℤ) • p.2)).2 (by rw [el_add_two]; exact a2)
          calc r ^ 3 = r * r * r := by ring
            _ ≤ _ := mul_le_mul (mul_le_mul e0 e1 hr.le (le_trans hr.le e0)) e2 hr.le
                (mul_nonneg (le_trans hr.le e0) (le_trans hr.le e1))
        · exact mul_nonneg (mul_nonneg (hlow 0 _).1 (hlow 1 _).1) (hlow 2 _).1
    _ = _ := by rw [Finset.sum_product]

end Glue

end ManinKP.PrimeAP3
