module

public import Mathproof.Manin72Full.DischargePrimeAP3Units
public import Mathproof.Manin72Full.DischargePrimeAP3Mertens

@[expose] public section

/-! # Lane P4f: Kai's Cramér constant is polylogarithmic

`cramerA Q a x = (res ζ_K)⁻¹ · P^n / φ_K(P)` on its support, `P = P(Q) = ∏_{p<Q} p`. Bounds:
* `card_quot_span_nat`: `#(𝓞_K / p) = p^n`;
* `phiK_span_prime_ge`: `φ_K(p) ≥ p^n − n p^{n−1}` (P4e's `card_nonunit_grid_le`);
* `phiK_span_mul`: `φ_K(ab) = φ_K(a) φ_K(b)` for coprime naturals (CRT);
* `phiK_span_prod`: `φ_K(∏ S) = ∏_{p ∈ S} φ_K(p)` for a set `S` of primes;
* `pow_div_phiK_prod_le`: `P^n / φ_K(P) ≤ ((2n)^n)^{2n} · exp(8 n (1 + log K))` when
  `P = ∏ S` with all `p ∈ S` prime and `< 2^K`.
So `c_Q ≤ (log Q)^{O(1)}`, which is what the transference L²-norms need.
-/

namespace ManinKP.PrimeAP3

open NumberField Module Finset

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma card_units_eq_filter (R : Type*) [CommRing R] [Fintype R] [DecidableEq R]
    [DecidablePred (IsUnit : R → Prop)] :
    Nat.card Rˣ = (univ.filter fun x : R => IsUnit x).card := by
  classical
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ,
    ← Finset.card_image_of_injective (univ : Finset Rˣ) Units.val_injective]
  congr 1
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
  exact ⟨fun ⟨u, hu⟩ => ⟨u, hu⟩, fun ⟨u, hu⟩ => ⟨u, hu⟩⟩

lemma gridElt_bijective (b : Basis ι ℤ (𝓞 K)) (p : ℕ) (hp : 0 < p) :
    Function.Bijective (fun r : grid ι p =>
      Ideal.Quotient.mk (Ideal.span {((p : ℤ) : 𝓞 K)}) (gridElt b r)) := by
  constructor
  · intro r s h
    exact Subtype.ext (gridElt_injective b p r.2 s.2 h)
  · intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨r, hr, h⟩ := gridElt_surjective b p hp x
    exact ⟨⟨r, hr⟩, h⟩

lemma card_quot_span_nat (b : Basis ι ℤ (𝓞 K)) (p : ℕ) (hp : 0 < p) :
    Nat.card (𝓞 K ⧸ Ideal.span {((p : ℤ) : 𝓞 K)}) = p ^ Fintype.card ι := by
  rw [← Nat.card_congr (Equiv.ofBijective _ (gridElt_bijective b p hp)),
    Nat.card_eq_fintype_card, Fintype.card_coe]
  simp [grid, Fintype.card_piFinset]

set_option maxHeartbeats 800000 in
/-- `φ_K(p) + n p^{n−1} ≥ p^n` for a rational prime `p`. -/
theorem phiK_span_prime_ge (b : Basis ι ℤ (𝓞 K)) (p : ℕ) (hp : p.Prime) :
    p ^ Fintype.card ι ≤ phiK (Ideal.span {((p : ℤ) : 𝓞 K)}) +
      Fintype.card ι * p ^ (Fintype.card ι - 1) := by
  classical
  have hbij := gridElt_bijective b p hp.pos (K := K)
  letI : Fintype (𝓞 K ⧸ Ideal.span {((p : ℤ) : 𝓞 K)}) := Fintype.ofBijective _ hbij
  have hcard : Fintype.card (𝓞 K ⧸ Ideal.span {((p : ℤ) : 𝓞 K)}) = p ^ Fintype.card ι := by
    rw [← Nat.card_eq_fintype_card]; exact card_quot_span_nat b p hp.pos
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (𝓞 K ⧸ Ideal.span {((p : ℤ) : 𝓞 K)}))) (fun x => IsUnit x)
  rw [Finset.card_univ, hcard] at hsplit
  have hunits : phiK (Ideal.span {((p : ℤ) : 𝓞 K)}) = (univ.filter fun x : 𝓞 K ⧸ Ideal.span {((p : ℤ) : 𝓞 K)} => IsUnit x).card := by
    unfold phiK; exact card_units_eq_filter _
  have hnon : (univ.filter fun x : 𝓞 K ⧸ Ideal.span {((p : ℤ) : 𝓞 K)} => ¬ IsUnit x).card ≤
      Fintype.card ι * p ^ (Fintype.card ι - 1) := by
    have hgrid : ((grid ι p).filter fun r => ¬ IsUnit
        (Ideal.Quotient.mk (Ideal.span {((p : ℤ) : 𝓞 K)}) (gridElt b r))).card ≤
        Fintype.card ι * p ^ (Fintype.card ι - 1) := by
      convert card_nonunit_grid_le b p hp
    refine le_trans ?_ hgrid
    refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le
      (f := fun r => Ideal.Quotient.mk (Ideal.span {((p : ℤ) : 𝓞 K)}) (gridElt b r)))
    intro x hx
    obtain ⟨⟨r, hr⟩, rfl⟩ := hbij.2 x
    refine Finset.mem_image.2 ⟨r, ?_, rfl⟩
    exact Finset.mem_filter.2 ⟨hr, by simpa using hx⟩
  omega

/-- CRT: `φ_K` is multiplicative on coprime naturals. -/
theorem phiK_span_mul (a c : ℕ) (h : Nat.Coprime a c) :
    phiK (Ideal.span {(((a * c : ℕ) : ℤ) : 𝓞 K)}) =
      phiK (Ideal.span {((a : ℤ) : 𝓞 K)}) * phiK (Ideal.span {((c : ℤ) : 𝓞 K)}) := by
  have hcop : IsCoprime (Ideal.span {((a : ℤ) : 𝓞 K)}) (Ideal.span {((c : ℤ) : 𝓞 K)}) := by
    rw [Ideal.isCoprime_span_singleton_iff]
    have hz : IsCoprime (a : ℤ) (c : ℤ) := Nat.isCoprime_iff_coprime.2 h
    simpa using hz.map (Int.castRingHom (𝓞 K))
  have hmul : Ideal.span {(((a * c : ℕ) : ℤ) : 𝓞 K)} =
      Ideal.span {((a : ℤ) : 𝓞 K)} * Ideal.span {((c : ℤ) : 𝓞 K)} := by
    rw [Ideal.span_singleton_mul_span_singleton]; push_cast; rfl
  unfold phiK
  rw [hmul, Nat.card_congr ((Units.mapEquiv (Ideal.quotientMulEquivQuotientProd _ _ hcop).toMulEquiv)
    |>.toEquiv), Nat.card_congr (MulEquiv.prodUnits.toEquiv), Nat.card_prod]

lemma phiK_span_one : phiK (Ideal.span {(((1 : ℕ) : ℤ) : 𝓞 K)}) = 1 := by
  unfold phiK
  have h : Ideal.span {(((1 : ℕ) : ℤ) : 𝓞 K)} = ⊤ := by simp
  rw [h]
  haveI : Subsingleton (𝓞 K ⧸ (⊤ : Ideal (𝓞 K))) := Ideal.Quotient.subsingleton_iff.2 rfl
  exact Nat.card_unique

/-- `φ_K` of a product of distinct primes is the product. -/
theorem phiK_span_prod (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    phiK (Ideal.span {(((∏ p ∈ S, p : ℕ) : ℤ) : 𝓞 K)}) =
      ∏ p ∈ S, phiK (Ideal.span {((p : ℤ) : 𝓞 K)}) := by
  induction S using Finset.induction with
  | empty => simpa using phiK_span_one (K := K)
  | insert q S hq ih =>
    rw [Finset.prod_insert hq, Finset.prod_insert hq]
    have hcop : Nat.Coprime q (∏ p ∈ S, p) := by
      apply Nat.Coprime.prod_right
      intro p hp
      exact (Nat.coprime_primes (hS q (Finset.mem_insert_self _ _))
        (hS p (Finset.mem_insert_of_mem hp))).2 (fun h => hq (h ▸ hp))
    rw [phiK_span_mul q _ hcop, ih fun p hp => hS p (Finset.mem_insert_of_mem hp)]

lemma phiK_span_pos (b : Basis ι ℤ (𝓞 K)) (p : ℕ) (hp : 0 < p) :
    0 < phiK (Ideal.span {((p : ℤ) : 𝓞 K)}) := by
  unfold phiK
  haveI : Finite (𝓞 K ⧸ Ideal.span {((p : ℤ) : 𝓞 K)}) :=
    Finite.of_surjective _ (gridElt_bijective b p hp).2
  haveI : Finite (𝓞 K ⧸ Ideal.span {((p : ℤ) : 𝓞 K)})ˣ := Finite.of_injective _ Units.val_injective
  exact Nat.card_pos

/-- Local factor: `p^n / φ_K(p) ≤ exp(2n/p)` for `p ≥ 2n`, and `≤ p^n` always. -/
lemma pow_div_phiK_prime_le (b : Basis ι ℤ (𝓞 K)) (p : ℕ) (hp : p.Prime) :
    ((p : ℝ) ^ Fintype.card ι / phiK (Ideal.span {((p : ℤ) : 𝓞 K)}) ≤
      if 2 * Fintype.card ι ≤ p then Real.exp (2 * (Fintype.card ι / (p : ℝ)))
      else (p : ℝ) ^ Fintype.card ι) := by
  set n := Fintype.card ι
  have hφ := phiK_span_pos b p hp.pos (K := K)
  have hφr : (0 : ℝ) < phiK (Ideal.span {((p : ℤ) : 𝓞 K)}) := by exact_mod_cast hφ
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp.pos
  split_ifs with h2n
  · have hge := phiK_span_prime_ge b p hp (K := K)
    have hge' : (p : ℝ) ^ n * (1 - n / (p : ℝ)) ≤ phiK (Ideal.span {((p : ℤ) : 𝓞 K)}) := by
      rcases Nat.eq_zero_or_pos n with hn | hn
      · rw [hn]; simp; exact_mod_cast hφ
      have : ((p ^ n : ℕ) : ℝ) ≤ (phiK (Ideal.span {((p : ℤ) : 𝓞 K)}) : ℝ) + n * (p : ℝ) ^ (n - 1) := by
        exact_mod_cast hge
      have hpow : (p : ℝ) ^ n = (p : ℝ) * (p : ℝ) ^ (n - 1) := by
        rw [← pow_succ']; congr 1; omega
      have : (p : ℝ) ^ n * (1 - n / (p : ℝ)) = (p : ℝ) ^ n - n * (p : ℝ) ^ (n - 1) := by
        rw [mul_sub, mul_one, hpow]; field_simp
      push_cast at *
      linarith
    have ht : (n : ℝ) / p ≤ 1 / 2 := by
      rw [div_le_iff₀ hpr]
      have : (2 * n : ℝ) ≤ p := by exact_mod_cast h2n
      linarith
    have ht0 : (0 : ℝ) ≤ n / p := by positivity
    have h1 : 0 < 1 - (n : ℝ) / p := by linarith
    calc (p : ℝ) ^ n / phiK (Ideal.span {((p : ℤ) : 𝓞 K)})
        ≤ (p : ℝ) ^ n / ((p : ℝ) ^ n * (1 - n / (p : ℝ))) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hge'
      _ = (1 - n / (p : ℝ))⁻¹ := by field_simp
      _ ≤ _ := inv_one_sub_le_exp _ ht0 ht
  · rw [div_le_iff₀ hφr]
    have : (1 : ℝ) ≤ phiK (Ideal.span {((p : ℤ) : 𝓞 K)}) := by exact_mod_cast hφ
    nlinarith [pow_pos hpr n]

/-- **The Cramér constant is polylogarithmic**: for a set `S` of primes below `2^K`,
`(∏ S)^n / φ_K(∏ S) ≤ ((2n)^n)^{2n} · exp(8 n (1 + log K))`. -/
theorem pow_div_phiK_prod_le (b : Basis ι ℤ (𝓞 K)) (hn : 1 ≤ Fintype.card ι) (K₀ : ℕ)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p < 2 ^ K₀) :
    (((∏ p ∈ S, p : ℕ) : ℝ) ^ Fintype.card ι /
        phiK (Ideal.span {(((∏ p ∈ S, p : ℕ) : ℤ) : 𝓞 K)})) ≤
      ((2 * Fintype.card ι : ℝ) ^ Fintype.card ι) ^ (2 * Fintype.card ι) *
        Real.exp (Fintype.card ι * (8 * (1 + Real.log K₀))) := by
  classical
  set n := Fintype.card ι
  rw [phiK_span_prod S fun p hp => (hS p hp).1]
  push_cast
  rw [← Finset.prod_pow, ← Finset.prod_div_distrib]
  have hloc : ∀ p ∈ S, (p : ℝ) ^ n / (phiK (Ideal.span {((p : ℤ) : 𝓞 K)}) : ℝ) ≤
      if 2 * n ≤ p then Real.exp (2 * (n / (p : ℝ))) else (2 * n : ℝ) ^ n := by
    intro p hp
    have h := pow_div_phiK_prime_le b p (hS p hp).1 (K := K)
    split_ifs at h ⊢ with h2
    · exact h
    · refine h.trans (pow_le_pow_left₀ (by positivity) ?_ n)
      have : (p : ℝ) < 2 * n := by exact_mod_cast (not_le.1 h2)
      linarith
  have hnn : ∀ p ∈ S, 0 ≤ (p : ℝ) ^ n / (phiK (Ideal.span {((p : ℤ) : 𝓞 K)}) : ℝ) :=
    fun p _ => by positivity
  simp only [Int.cast_natCast] at hloc hnn ⊢
  calc ∏ p ∈ S, (p : ℝ) ^ n / (phiK (Ideal.span {(p : 𝓞 K)}) : ℝ)
      ≤ ∏ p ∈ S, (if 2 * n ≤ p then Real.exp (2 * (n / (p : ℝ))) else (2 * n : ℝ) ^ n) :=
        Finset.prod_le_prod₀ hnn hloc
    _ = (∏ p ∈ S.filter (fun p => 2 * n ≤ p), Real.exp (2 * (n / (p : ℝ)))) *
          ∏ p ∈ S.filter (fun p => ¬ 2 * n ≤ p), (2 * n : ℝ) ^ n := Finset.prod_ite _ _
    _ ≤ Real.exp (n * (8 * (1 + Real.log K₀))) * ((2 * n : ℝ) ^ n) ^ (2 * n) := by
        apply mul_le_mul _ _ (by positivity) (by positivity)
        · rw [← Real.exp_sum]
          apply Real.exp_le_exp.2
          have hsum := sum_inv_primes_lt_two_pow K₀
          have hsub : ∑ p ∈ S.filter (fun p => 2 * n ≤ p), (1 / (p : ℝ)) ≤
              ∑ p ∈ (Finset.range (2 ^ K₀)).filter Nat.Prime, (1 / (p : ℝ)) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro p hp
              have hp' := (Finset.mem_filter.1 hp).1
              exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (hS p hp').2, (hS p hp').1⟩
            · intro _ _ _; positivity
          have e : ∑ p ∈ S.filter (fun p => 2 * n ≤ p), 2 * ((n : ℝ) / p) =
              2 * n * ∑ p ∈ S.filter (fun p => 2 * n ≤ p), (1 / (p : ℝ)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
          rw [e]
          have hn0 : (0 : ℝ) ≤ n := by positivity
          nlinarith [mul_le_mul_of_nonneg_left (hsub.trans hsum) hn0]
        · rw [Finset.prod_const]
          apply pow_le_pow_right₀
          · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
            exact one_le_pow₀ (by linarith)
          · have : (S.filter (fun p => ¬ 2 * n ≤ p)) ⊆ Finset.range (2 * n) := by
              intro p hp
              exact Finset.mem_range.2 (not_le.1 (Finset.mem_filter.1 hp).2)
            exact (Finset.card_le_card this).trans (by rw [Finset.card_range])
    _ = _ := by ring

end ManinKP.PrimeAP3
