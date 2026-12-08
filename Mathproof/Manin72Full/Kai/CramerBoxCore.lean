module

public import Mathproof.Manin72Full.Kai.CramerMinorCore
public import Mathproof.Manin72Full.Kai.CramerDensity
public import Mathproof.Manin72Full.Kai.CramerSieveUpper

@[expose] public section

/-! # P4f-6: deterministic core of `CramerBoxCount`

Two-sided Brun pure sieve (P6's `brun_pure_sieve_lower`, P4f's `brun_pure_sieve_upper`) over
F4's sifting primes `cramPrimesOut K Q q` with F4's constant weight `goodW`, main term
`mainTerm_eq_brun`, and the per-`U` remainder from the shared lattice count
(`abs_card_coset_sublattice_sub_le`) on F4's cosets (`exists_coset_of_subset`,
`siftLattice_index_prod`). Result (`abs_sum_cram_sub_mainTerm_le`): for odd `L`,
`q Q^{d(L+1)} ≤ N`, `Q ≤ 2^K₀`,
`|Σ_{boxPts N S q c} Λ_Cramér − mainTerm| ≤ X e^{2G}/2^{L+1} + (dQ·2+1)^{L+1} · goodW · 2n(2n+3)(8N)^{n−1}`
with `X = vol(S) goodW q^{−n}`, `G = 4d(1 + log K₀)`.
No sorry, no new axioms.
-/

namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField Module Finset

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `Σ_{k ≤ L} m^k ≤ (m+1)^L`. -/
lemma sum_pow_le_succ_pow (m : ℝ) (hm : 0 ≤ m) (L : ℕ) :
    ∑ k ∈ range (L + 1), m ^ k ≤ (m + 1) ^ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ', pow_zero]
    have e : ∑ k ∈ range (L + 1), m ^ (k + 1) = m * ∑ k ∈ range (L + 1), m ^ k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => pow_succ' m k
    rw [e, pow_succ]
    have h1 : 1 ≤ (m + 1) ^ L := one_le_pow₀ (by linarith)
    nlinarith

/-- Number of subsets of size `≤ L`: at most `(m+1)^L`. -/
lemma card_powerset_le_card_le {β : Type*} [DecidableEq β] (P : Finset β) (L : ℕ) :
    ((P.powerset.filter (fun U => U.card ≤ L)).card : ℝ) ≤ ((P.card : ℝ) + 1) ^ L := by
  have hsub : P.powerset.filter (fun U => U.card ≤ L) ⊆
      (range (L + 1)).biUnion (fun k => P.powersetCard k) := by
    intro U hU
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hU
    exact Finset.mem_biUnion.2 ⟨U.card, Finset.mem_range.2 (Nat.lt_succ_of_le h2),
      Finset.mem_powersetCard.2 ⟨Finset.mem_powerset.1 h1, rfl⟩⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_biUnion_le (s := range (L + 1)) (t := fun k => P.powersetCard k)
  have h3 : ∑ k ∈ range (L + 1), (P.powersetCard k).card ≤ ∑ k ∈ range (L + 1), P.card ^ k :=
    Finset.sum_le_sum fun k _ => by
      rw [Finset.card_powersetCard]; exact Nat.choose_le_pow _ _
  have h4 : ((P.powerset.filter (fun U => U.card ≤ L)).card : ℝ) ≤
      ∑ k ∈ range (L + 1), (P.card : ℝ) ^ k := by
    exact_mod_cast h1.trans (h2.trans h3)
  exact h4.trans (sum_pow_le_succ_pow _ (Nat.cast_nonneg _) L)

/-- The Brun tail: `Σ_{U ⊆ P, |U| > L} ∏_U g ≤ e^{2G} / 2^{L+1}` when `Σ_P g ≤ G`. -/
lemma tail_le_exp {β : Type*} [DecidableEq β] (g : β → ℝ) (P : Finset β)
    (hg : ∀ p ∈ P, 0 ≤ g p) (L : ℕ) (G : ℝ) (hG : ∑ p ∈ P, g p ≤ G) :
    (∑ U ∈ P.powerset, if L < U.card then ∏ p ∈ U, g p else 0) ≤
      Real.exp (2 * G) / 2 ^ (L + 1) := by
  have hs0 : 0 ≤ ∑ p ∈ P, g p := Finset.sum_nonneg hg
  have hG0 : 0 ≤ G := hs0.trans hG
  refine (tail_le g P hg L).trans ?_
  have h2 : (0 : ℝ) < 2 ^ (L + 1) := by positivity
  calc ∑ k ∈ Finset.Ioc L P.card, (∑ p ∈ P, g p) ^ k / (k.factorial : ℝ)
      ≤ ∑ k ∈ Finset.Ioc L P.card, (2 * G) ^ k / (k.factorial : ℝ) / 2 ^ (L + 1) := by
        refine Finset.sum_le_sum fun k hk => ?_
        obtain ⟨hk1, -⟩ := Finset.mem_Ioc.1 hk
        have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
        have hpow : (2 : ℝ) ^ (L + 1) ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk1
        have hGk : (∑ p ∈ P, g p) ^ k ≤ G ^ k := pow_le_pow_left₀ hs0 hG k
        rw [div_div, div_le_div_iff₀ hf (by positivity), mul_pow]
        calc (∑ p ∈ P, g p) ^ k * (k.factorial * 2 ^ (L + 1))
            ≤ G ^ k * (k.factorial * 2 ^ k) := by
              apply mul_le_mul hGk _ (by positivity) (pow_nonneg hG0 _)
              exact mul_le_mul_of_nonneg_left hpow hf.le
          _ = 2 ^ k * G ^ k * k.factorial := by ring
    _ = (∑ k ∈ Finset.Ioc L P.card, (2 * G) ^ k / (k.factorial : ℝ)) / 2 ^ (L + 1) := by
        rw [Finset.sum_div]
    _ ≤ Real.exp (2 * G) / 2 ^ (L + 1) := by
        apply div_le_div_of_nonneg_right _ h2.le
        refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by linarith) (P.card + 1))
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
        intro k hk
        rw [Finset.mem_range]
        exact Nat.lt_succ_of_le (Finset.mem_Ioc.1 hk).2

open Classical in
/-- **Per-`U` remainder of the Cramér box sieve.** -/
theorem abs_goodW_card_sub_le (Q : ℝ) {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a)
    {q : ℕ} (hq : 1 ≤ q) {N : ℝ} (S : Set (ι → ℝ)) (hS : Convex ℝ S)
    (hSN : S ⊆ {v | ∀ i, |v i| ≤ N}) (c : ι → ℤ) {U : Finset (Ideal (𝓞 K))}
    (hU : U ⊆ cramPrimesOut K Q q)
    (hMN : ((q * Ideal.absNorm (∏ 𝔭 ∈ U, 𝔭) : ℕ) : ℝ) ≤ N) :
    |∑ v ∈ (boxPts N S q c).filter (fun v => ∀ 𝔭 ∈ U, pt β v ∈ 𝔭 * a), goodW Q β q c -
        ((MeasureTheory.volume S).toReal * goodW Q β q c * ((q : ℝ) ^ Fintype.card ι)⁻¹) *
          ∏ 𝔭 ∈ U, ((Ideal.absNorm 𝔭 : ℝ))⁻¹| ≤
      goodW Q β q c * ((2 * Fintype.card ι * (2 * Fintype.card ι + 3) : ℝ) *
        (8 * N) ^ (Fintype.card ι - 1)) := by
  set n := Fintype.card ι
  set w := goodW Q β q c
  have hw : 0 ≤ w := goodW_nonneg Q β q c
  set D : ℕ := Ideal.absNorm (∏ 𝔭 ∈ U, 𝔭) with hD
  have hUP : U ⊆ cramPrimes K Q := fun 𝔭 h => (mem_cramPrimesOut.1 (hU h)).1
  have hD1 : 1 ≤ D := Nat.one_le_iff_ne_zero.2 fun h => by
    have hbot := Ideal.absNorm_eq_zero_iff.1 h
    exact prod_ne_bot (K := K) Q hUP hbot
  set M : ℕ := q * D with hM
  have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  set Λ := siftLattice β q (∏ 𝔭 ∈ U, 𝔭)
  have hΛ : ∀ w : ι → ℤ, (M : ℤ) • w ∈ Λ := fun w => absNorm_smul_mem_siftLattice β q _ w
  have hidx : (Λ.index : ℝ) = (q : ℝ) ^ n * D := by
    rw [siftLattice_index ha β q]; push_cast; rfl
  obtain ⟨v₀, hv₀⟩ := exists_coset_of_subset Q β q hU c
  have hN0 : 0 ≤ N := by
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM1
    linarith
  have hcnt := abs_card_coset_sublattice_sub_le Λ M (by omega) hΛ v₀ hS
    (N := N) (fun x hx => hSN hx)
  -- the filtered box points are the coset points
  have hset : (boxPts N S q c).filter (fun v => ∀ 𝔭 ∈ U, pt β v ∈ 𝔭 * a) =
      (Fintype.piFinset fun _ : ι => Icc (-⌊N⌋) ⌊N⌋).filter
        (fun v => (fun i => (v i : ℝ)) ∈ S ∧ v - v₀ ∈ Λ) := by
    ext v
    unfold boxPts
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hvB, hvS, hvc⟩, hvU⟩
      exact ⟨hvB, hvS, (hv₀ v).1 ⟨hvc, hvU⟩⟩
    · rintro ⟨hvB, hvS, hvΛ⟩
      have := (hv₀ v).2 hvΛ
      exact ⟨⟨hvB, hvS, this.1⟩, this.2⟩
  rw [Finset.sum_const, nsmul_eq_mul, hset]
  have hvol : ((MeasureTheory.volume S).toReal * w * ((q : ℝ) ^ n)⁻¹) *
      ∏ 𝔭 ∈ U, ((Ideal.absNorm 𝔭 : ℝ))⁻¹ =
      w * (MeasureTheory.volume.real S / (Λ.index : ℝ)) := by
    rw [hidx, MeasureTheory.measureReal_def, Finset.prod_inv_distrib, hD, map_prod,
      Nat.cast_prod]
    field_simp
  rw [hvol, mul_comm _ w, ← mul_sub, abs_mul, abs_of_nonneg hw]
  refine mul_le_mul_of_nonneg_left (hcnt.trans ?_) hw
  -- `(M^n / I) E ≤ (M^n / M) E ≤ 2n(2n+3)(8N)^{n−1}`
  have hMN' : (M : ℝ) ≤ N := by rw [hM]; exact hMN
  have herr := err_le n M N hM1 hMN'
  refine le_trans ?_ herr
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM1
  have hIpos : (0 : ℝ) < (Λ.index : ℝ) := by
    rw [hidx]
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have : (1 : ℝ) ≤ D := by exact_mod_cast hD1
    positivity
  apply div_le_div_of_nonneg_left (by positivity) hMpos
  rw [hidx, hM]
  push_cast
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hD1' : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  have : (q : ℝ) ≤ (q : ℝ) ^ n := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · exfalso
      have hrank : finrank ℤ (𝓞 K) = Fintype.card ι :=
        (Ideal.finrank_eq_finrank (Module.Free.chooseBasis ℤ (𝓞 K)) a ha).symm.trans
          (Module.finrank_eq_card_basis β)
      have hpos : 0 < finrank ℤ (𝓞 K) := by
        rw [RingOfIntegers.rank]; exact Module.finrank_pos
      have h0' : Fintype.card ι = 0 := h0
      omega
    · exact le_self_pow₀ hq1 (by omega)
  nlinarith


open Classical in
/-- **Deterministic Cramér box count.** -/
theorem abs_sum_cram_sub_mainTerm_le (Q : ℝ) (hQ : 1 ≤ Q) {a : Ideal (𝓞 K)} (ha : a ≠ ⊥)
    (β : Basis ι ℤ a) {q : ℕ} (hq : 1 ≤ q) {N : ℝ} (S : Set (ι → ℝ)) (hS : Convex ℝ S)
    (hSN : S ⊆ {v | ∀ i, |v i| ≤ N}) (c : ι → ℤ) (L : ℕ) (hL : Odd L) (K₀ : ℕ)
    (hK₀ : Q ≤ 2 ^ K₀) (hMN : (q : ℝ) * Q ^ (finrank ℤ (𝓞 K) * (L + 1)) ≤ N) :
    |∑ v ∈ boxPts N S q c, cram Q β v - mainTerm Q β S q c| ≤
      ((MeasureTheory.volume S).toReal * goodW Q β q c * ((q : ℝ) ^ Fintype.card ι)⁻¹) *
          (Real.exp (2 * (finrank ℤ (𝓞 K) * (4 * (1 + Real.log K₀)))) / 2 ^ (L + 1)) +
        (2 * finrank ℤ (𝓞 K) * Q + 1) ^ (L + 1) *
          (goodW Q β q c * ((2 * Fintype.card ι * (2 * Fintype.card ι + 3) : ℝ) *
            (8 * N) ^ (Fintype.card ι - 1))) := by
  rw [sum_boxPts_cram_eq Q ha β N S q c, mainTerm_eq_brun Q ha β hq S c]
  set P := cramPrimesOut K Q q
  set d := finrank ℤ (𝓞 K)
  set w := goodW Q β q c
  set X := (MeasureTheory.volume S).toReal * w * ((q : ℝ) ^ Fintype.card ι)⁻¹
  set R := w * ((2 * Fintype.card ι * (2 * Fintype.card ι + 3) : ℝ) *
    (8 * N) ^ (Fintype.card ι - 1))
  set g : Ideal (𝓞 K) → ℝ := fun 𝔭 => ((Ideal.absNorm 𝔭 : ℝ))⁻¹
  set G : ℝ := (d : ℝ) * (4 * (1 + Real.log K₀))
  have hw : 0 ≤ w := goodW_nonneg Q β q c
  have hX : 0 ≤ X := by positivity
  have hPsub : P ⊆ cramPrimes K Q := fun 𝔭 h => (mem_cramPrimesOut.1 h).1
  have hg : ∀ 𝔭 ∈ P, 0 ≤ g 𝔭 := fun 𝔭 _ => by positivity
  have hR : ∀ U ∈ P.powerset, U.card ≤ L + 1 →
      |∑ v ∈ (boxPts N S q c).filter (fun v => ∀ 𝔭 ∈ U, pt β v ∈ 𝔭 * a), w -
        X * ∏ 𝔭 ∈ U, g 𝔭| ≤ R := by
    intro U hU hUc
    have hUP := Finset.mem_powerset.1 hU
    refine abs_goodW_card_sub_le Q ha β hq S hS hSN c hUP ?_
    have h1 := absNorm_prod_le (K := K) Q (hUP.trans hPsub)
    have h2 : Q ^ (d * U.card) ≤ Q ^ (d * (L + 1)) :=
      pow_le_pow_right₀ hQ (Nat.mul_le_mul_left _ hUc)
    push_cast
    have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
    calc (q : ℝ) * (Ideal.absNorm (∏ 𝔭 ∈ U, 𝔭) : ℝ) ≤ q * Q ^ (d * (L + 1)) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) hq0
      _ ≤ N := hMN
  have hRL : ∀ U ∈ P.powerset, U.card ≤ L →
      |∑ v ∈ (boxPts N S q c).filter (fun v => ∀ 𝔭 ∈ U, pt β v ∈ 𝔭 * a), w -
        X * ∏ 𝔭 ∈ U, g 𝔭| ≤ R := fun U hU hUc => hR U hU (by omega)
  have hlow := brun_pure_sieve_lower (boxPts N S q c) (fun _ => w) (fun _ _ => hw) P
    (fun 𝔭 v => pt β v ∈ 𝔭 * a) L hL X R hX g hg hRL
  have hup := brun_pure_sieve_upper (boxPts N S q c) (fun _ => w) (fun _ _ => hw) P
    (fun 𝔭 v => pt β v ∈ 𝔭 * a) (L + 1) hL.add_one X R hX g hg hR
  -- `Σ_P g ≤ G`
  have hG : ∑ 𝔭 ∈ P, g 𝔭 ≤ G := by
    have h1 : ∑ 𝔭 ∈ P, g 𝔭 ≤ ∑ 𝔭 ∈ sievePrimes K Q, (1 / (Ideal.absNorm 𝔭 : ℝ)) := by
      simp only [g, ← one_div]
      exact Finset.sum_le_sum_of_subset_of_nonneg hPsub fun _ _ _ => by positivity
    refine h1.trans ((sum_inv_absNorm_le Q).trans ?_)
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    refine le_trans ?_ (sum_inv_primes_lt_two_pow K₀)
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
    intro p hp
    obtain ⟨hpr, hpQ⟩ := (Finset.mem_filter.1 hp).2
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, hpr⟩
    have : (p : ℝ) < 2 ^ K₀ := lt_of_lt_of_le hpQ hK₀
    exact_mod_cast this
  have ht1 := tail_le_exp g P hg L G hG
  have ht2 := tail_le_exp g P hg (L + 1) G hG
  have ht2' : Real.exp (2 * G) / 2 ^ (L + 1 + 1) ≤ Real.exp (2 * G) / 2 ^ (L + 1) := by
    apply div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity)
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  -- counts of subsets
  have hPc : ((P.card : ℝ) + 1) ≤ 2 * d * Q + 1 := by
    have h1 : P.card ≤ (sievePrimes K Q).card := Finset.card_le_card hPsub
    have h2 := card_sievePrimes_le (K := K) Q
    have h3 := card_primesBelow'_le Q hQ
    have h4 : (P.card : ℝ) ≤ d * (primesBelow' Q).card := by exact_mod_cast h1.trans h2
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have hc1 := card_powerset_le_card_le P (L + 1)
  have hc0 : ((P.powerset.filter (fun U => U.card ≤ L)).card : ℝ) ≤
      ((P.powerset.filter (fun U => U.card ≤ L + 1)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.monotone_filter_right _ fun U _ h => by omega)
  have hcP : ((P.card : ℝ) + 1) ^ (L + 1) ≤ (2 * d * Q + 1) ^ (L + 1) :=
    pow_le_pow_left₀ (by positivity) hPc _
  have hN0 : 0 ≤ N := by
    have : (0 : ℝ) ≤ q * Q ^ (d * (L + 1)) :=
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)
    linarith
  have hR0 : 0 ≤ R := mul_nonneg hw (mul_nonneg (by positivity) (pow_nonneg (by linarith) _))
  have hT1 : 0 ≤ (∑ U ∈ P.powerset, if L < U.card then ∏ p ∈ U, g p else 0) :=
    Finset.sum_nonneg fun U _ => by
      split_ifs
      · exact Finset.prod_nonneg fun p hp => hg p (Finset.mem_powerset.1 ‹_› hp)
      · exact le_rfl
  have hT2 : 0 ≤ (∑ U ∈ P.powerset, if L + 1 < U.card then ∏ p ∈ U, g p else 0) :=
    Finset.sum_nonneg fun U _ => by
      split_ifs
      · exact Finset.prod_nonneg fun p hp => hg p (Finset.mem_powerset.1 ‹_› hp)
      · exact le_rfl
  have e1 := mul_le_mul_of_nonneg_left ht1 hX
  have e2 := mul_le_mul_of_nonneg_left (ht2.trans ht2') hX
  have e3 := mul_le_mul_of_nonneg_right (hc0.trans (hc1.trans hcP)) hR0
  have e4 := mul_le_mul_of_nonneg_right (hc1.trans hcP) hR0
  have hprod : ∏ 𝔭 ∈ P, (1 - g 𝔭) = ∏ 𝔭 ∈ P, (1 - ((Ideal.absNorm 𝔭 : ℝ))⁻¹) := rfl
  rw [hprod] at hlow hup
  rw [abs_le]
  constructor <;> linarith

end ManinKP.Kai
