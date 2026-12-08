module

public import Mathproof.Manin72Full.DischargePrimeAP3CramerConst
public import Mathproof.Manin72Full.DischargePrimeAP3Kai

@[expose] public section

/-! # Lane P4f: two-sided bounds on Kai's Cramér weight

On its support, `cramerA Q a x = (res ζ_K)⁻¹ · P(Q)^n / φ_K(P(Q))` satisfies
* `res_inv_le_cramerA`: `(res ζ_K)⁻¹ ≤ cramerA Q a x` (since `φ_K(P) ≤ #(𝓞_K/P) = P^n`);
* `cramerA_le`: `cramerA Q a x ≤ (res ζ_K)⁻¹ · ((2n)^n)^{2n} · exp(8n(1 + log K₀))`
  whenever `Q ≤ 2^K₀` (dyadic Chebyshev–Mertens, `pow_div_phiK_prod_le`).
Off the support it is `0`. These are the `L^∞` inputs of the transference step.
-/

namespace ManinKP.PrimeAP3

open NumberField Module Finset

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma primorialLt_pos (Q : ℝ) : 0 < primorialLt Q := by
  unfold primorialLt
  exact Finset.prod_pos fun p hp => (Finset.mem_filter.1 hp).2.1.pos

lemma phiK_span_nat_le (b : Basis ι ℤ (𝓞 K)) (m : ℕ) (hm : 0 < m) :
    phiK (Ideal.span {((m : ℤ) : 𝓞 K)}) ≤ m ^ Fintype.card ι := by
  rw [← card_quot_span_nat b m hm]
  haveI hfin : Finite (𝓞 K ⧸ Ideal.span {((m : ℤ) : 𝓞 K)}) := by
    apply Nat.finite_of_card_ne_zero
    rw [card_quot_span_nat b m hm]; positivity
  unfold phiK
  exact Nat.card_le_card_of_injective _ Units.val_injective

lemma finrank_eq_card (b : Basis ι ℤ (𝓞 K)) : finrank ℚ K = Fintype.card ι := by
  rw [← RingOfIntegers.rank, Module.finrank_eq_card_basis b]

lemma cramerA_nonneg (Q : ℝ) (a : Ideal (𝓞 K)) (x : 𝓞 K) : 0 ≤ cramerA Q a x := by
  unfold cramerA
  split_ifs
  · have := dedekindZeta_residue_pos K
    positivity
  · exact le_rfl

/-- On its support the Cramér weight is at least `(res ζ_K)⁻¹`. -/
theorem res_inv_le_cramerA (b : Basis ι ℤ (𝓞 K)) (Q : ℝ) (a : Ideal (𝓞 K)) (x : 𝓞 K)
    (hx : Ideal.span {x} ⊔ Ideal.span {((primorialLt Q : ℕ) : 𝓞 K)} * a = a) :
    (dedekindZeta_residue K)⁻¹ ≤ cramerA Q a x := by
  unfold cramerA
  rw [if_pos hx]
  have hres := dedekindZeta_residue_pos K
  have hP := primorialLt_pos Q
  have hphi := phiK_span_nat_le b (primorialLt Q) hP (K := K)
  simp only [Int.cast_natCast] at hphi
  have hphipos : 0 < phiK (Ideal.span {((primorialLt Q : ℕ) : 𝓞 K)}) := by
    have := phiK_span_pos b (primorialLt Q) hP (K := K)
    simpa only [Int.cast_natCast] using this
  rw [finrank_eq_card b]
  have h1 : (1 : ℝ) ≤ (primorialLt Q : ℝ) ^ Fintype.card ι /
      (phiK (Ideal.span {((primorialLt Q : ℕ) : 𝓞 K)}) : ℝ) := by
    rw [one_le_div (by exact_mod_cast hphipos)]
    exact_mod_cast hphi
  have h0 : 0 ≤ (dedekindZeta_residue K)⁻¹ := inv_nonneg.2 hres.le
  exact le_mul_of_one_le_right h0 h1

/-- The Cramér weight is polylogarithmic in `Q`: if `Q ≤ 2^K₀` then
`cramerA Q a x ≤ (res ζ_K)⁻¹ · ((2n)^n)^{2n} · exp(n · 8(1 + log K₀))`. -/
theorem cramerA_le (b : Basis ι ℤ (𝓞 K)) (hn : 1 ≤ Fintype.card ι) (K₀ : ℕ) (Q : ℝ)
    (hQ : Q ≤ 2 ^ K₀) (a : Ideal (𝓞 K)) (x : 𝓞 K) :
    cramerA Q a x ≤ (dedekindZeta_residue K)⁻¹ *
      (((2 * Fintype.card ι : ℝ) ^ Fintype.card ι) ^ (2 * Fintype.card ι) *
        Real.exp (Fintype.card ι * (8 * (1 + Real.log K₀)))) := by
  have hres := dedekindZeta_residue_pos K
  have hC : 0 ≤ (dedekindZeta_residue K)⁻¹ *
      (((2 * Fintype.card ι : ℝ) ^ Fintype.card ι) ^ (2 * Fintype.card ι) *
        Real.exp (Fintype.card ι * (8 * (1 + Real.log K₀)))) := by positivity
  unfold cramerA
  split_ifs with hx
  · rw [finrank_eq_card b]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 hres.le)
    set S := (Finset.range ⌈Q⌉₊).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < Q) with hS
    have hprim : primorialLt Q = ∏ p ∈ S, p := rfl
    have hSb : ∀ p ∈ S, p.Prime ∧ p < 2 ^ K₀ := by
      intro p hp
      obtain ⟨_, hp1, hp2⟩ := Finset.mem_filter.1 hp
      refine ⟨hp1, ?_⟩
      have : (p : ℝ) < 2 ^ K₀ := lt_of_lt_of_le hp2 hQ
      exact_mod_cast this
    have h := pow_div_phiK_prod_le b hn K₀ S hSb (K := K)
    rw [← hprim] at h
    simpa only [Int.cast_natCast] using h
  · exact hC

end ManinKP.PrimeAP3
