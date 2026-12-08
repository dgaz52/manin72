module

public import Mathproof.Manin72Full.Kai.CramerMinorCore
public import Mathproof.Manin72Full.Kai.CramerAsymp

@[expose] public section

/-! # P4f-6: `CramerMinorArc` from K3's `TypeICount`

`cramerMinorArc_of_typeICount : TypeICount → CramerMinorArc`.

Proof: Brun's pure sieve with complex weights (`norm_sum_cram_eC_le`) at level
`L = ⌊(log N)^{1/2}⌋`. The main terms are Type I sums over the ideals `∏_U 𝔭` of norm
`≤ Q^{nL} ≤ N^{2n/3}` (K3's range); the remainder (`sieve_remainder_le`) is
`≤ (2N)^n e^{2G} 2^{−L−1} + (2nQ)^{L+1} · O(N^{n−1})` with `G ≪ log log N`, which is
`≤ N^n (log N)^{−A−8n}`; and `cramW ≪ (log N)^{8n}` (`cramerA_le`).
`TypeICount` is K3's statement (a hypothesis here, not an axiom).
No sorry, no new axioms.
-/

namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField Module Finset Filter

/-- `cramW K Q ≤ res⁻¹ ((2n)^n)^{2n} exp(n · 8(1 + log K₀))` for `Q ≤ 2^K₀`. -/
lemma cramW_le {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℤ (𝓞 K)) (hn : 1 ≤ Fintype.card ι) (K₀ : ℕ) (Q : ℝ) (hQ : Q ≤ 2 ^ K₀) :
    cramW K Q ≤ (dedekindZeta_residue K)⁻¹ *
      (((2 * Fintype.card ι : ℝ) ^ Fintype.card ι) ^ (2 * Fintype.card ι) *
        Real.exp (Fintype.card ι * (8 * (1 + Real.log K₀)))) := by
  have h := cramerA_le b hn K₀ Q hQ ⊤ 1
  rw [cramerA_eq, if_pos] at h
  · exact h
  · unfold Sifted
    rw [Ideal.span_singleton_one, top_sup_eq]

/-- `exp(n · 8 (1 + log K₀)) ≤ e^{8n} 2^{8n} ℓ^{8n}` when `0 < K₀ ≤ 2ℓ`. -/
lemma exp_log_le (n : ℕ) (K₀ : ℕ) (ℓ : ℝ) (hK0 : 0 < K₀) (hK : (K₀ : ℝ) ≤ 2 * ℓ) :
    Real.exp (n * (8 * (1 + Real.log K₀))) ≤
      Real.exp (8 * n) * (2 : ℝ) ^ ((8 * n : ℕ) : ℝ) * ℓ ^ ((8 * n : ℕ) : ℝ) := by
  have hK0' : (0 : ℝ) < K₀ := by exact_mod_cast hK0
  have hℓ : 0 < ℓ := by linarith
  have hlog : Real.log K₀ ≤ Real.log (2 * ℓ) := Real.log_le_log hK0' hK
  have e1 : Real.exp (n * (8 * (1 + Real.log (2 * ℓ)))) =
      Real.exp (8 * n) * (2 * ℓ) ^ ((8 * n : ℕ) : ℝ) := by
    rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_add]
    congr 1
    push_cast
    ring
  calc Real.exp (n * (8 * (1 + Real.log K₀)))
      ≤ Real.exp (n * (8 * (1 + Real.log (2 * ℓ)))) := by
        apply Real.exp_le_exp.2
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
        nlinarith
    _ = _ := by
        rw [e1, Real.mul_rpow (by norm_num) hℓ.le]
        ring

set_option maxHeartbeats 4000000 in
theorem cramerMinorArc_of_typeICount (hT : TypeICount) : CramerMinorArc := by
  intro K _ _ ι _ _ CK hCK a ha β hβ A hA
  classical
  set n := Fintype.card ι with hn_def
  have hrank : finrank ℤ (𝓞 K) = n :=
    (Ideal.finrank_eq_finrank (Module.Free.chooseBasis ℤ (𝓞 K)) a ha).symm.trans
      (Module.finrank_eq_card_basis β)
  have hn1 : 1 ≤ n := by
    rw [← hrank, RingOfIntegers.rank]
    exact Module.finrank_pos
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) = n := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, hrank]
  let b : Basis ι ℤ (𝓞 K) :=
    (Module.Free.chooseBasis ℤ (𝓞 K)).reindex (Fintype.equivOfCardEq hcard)
  have hres := dedekindZeta_residue_pos K
  set W₀ : ℝ := (dedekindZeta_residue K)⁻¹ * (((2 * n : ℝ) ^ n) ^ (2 * n)) with hW₀def
  have hW₀ : 0 < W₀ := by
    rw [hW₀def]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    exact mul_pos (inv_pos.2 hres) (by positivity)
  set V : ℝ := Real.exp (8 * n) * (2 : ℝ) ^ ((8 * n : ℕ) : ℝ) with hVdef
  have hV : 0 < V := by rw [hVdef]; positivity
  obtain ⟨B, C₁, N₁, hB, hTy⟩ := hT K CK hCK a ha β hβ (A + 8 * n) (by positivity)
  set e : ℝ := A + 8 * n with he_def
  set cn : ℝ := (2 * n * (2 * n + 3) : ℝ) with hcn_def
  have hcn : 0 ≤ cn := by rw [hcn_def]; positivity
  set E₁ : ℝ := 2 * cn * 8 ^ n with hE₁
  set E₂ : ℝ := 2 * 2 ^ n * V with hE₂
  -- eventual conditions on `ℓ = log N`
  have ev : ∀ᶠ ℓ : ℝ in atTop,
      1 ≤ ℓ ∧ (3 / 2) * ℓ ^ ((5 : ℝ) / 6) ≤ ℓ ∧ (2 * n) * ℓ ^ ((5 : ℝ) / 6) ≤ ℓ ∧
      (2 * n) * ℓ ^ ((1 : ℝ) / 3) ≤ ℓ ∧ (1 / Real.log 2) * ℓ ^ ((1 : ℝ) / 3) ≤ ℓ ∧
      8 * ℓ ^ ((5 : ℝ) / 6) ≤ ℓ ∧ (8 * Real.log (2 * n)) * ℓ ^ ((1 : ℝ) / 2) ≤ ℓ ∧
      8 * ℓ ^ ((1 : ℝ) / 3) ≤ ℓ ∧ 8 * Real.log (2 * n) ≤ ℓ ∧
      E₁ * ℓ ^ e ≤ Real.exp (1 / 2 * ℓ) ∧
      E₂ * ℓ ^ (((8 * n : ℕ) : ℝ) + e) ≤ (2 : ℝ) ^ (ℓ ^ ((1 : ℝ) / 2)) := by
    filter_upwards [eventually_ge_atTop 1, ev_le_of_rpow_lt (3 / 2) (5 / 6) (by norm_num),
      ev_le_of_rpow_lt (2 * n) (5 / 6) (by norm_num),
      ev_le_of_rpow_lt (2 * n) (1 / 3) (by norm_num),
      ev_le_of_rpow_lt (1 / Real.log 2) (1 / 3) (by norm_num),
      ev_le_of_rpow_lt 8 (5 / 6) (by norm_num),
      ev_le_of_rpow_lt (8 * Real.log (2 * n)) (1 / 2) (by norm_num),
      ev_le_of_rpow_lt 8 (1 / 3) (by norm_num), eventually_ge_atTop (8 * Real.log (2 * n)),
      ev_mul_rpow_le_exp e (1 / 2) E₁ (by norm_num),
      ev_mul_rpow_le_two_rpow_sqrt (((8 * n : ℕ) : ℝ) + e) E₂] with ℓ h0 h1 h2 h3 h4 h5 h6 h7 h8
        h9 h10
    exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  have evN : ∀ᶠ N : ℝ in atTop, (0 < N ∧ N₁ ≤ N) ∧
      (1 ≤ Real.log N ∧ (3 / 2) * Real.log N ^ ((5 : ℝ) / 6) ≤ Real.log N ∧
      (2 * n) * Real.log N ^ ((5 : ℝ) / 6) ≤ Real.log N ∧
      (2 * n) * Real.log N ^ ((1 : ℝ) / 3) ≤ Real.log N ∧
      (1 / Real.log 2) * Real.log N ^ ((1 : ℝ) / 3) ≤ Real.log N ∧
      8 * Real.log N ^ ((5 : ℝ) / 6) ≤ Real.log N ∧
      (8 * Real.log (2 * n)) * Real.log N ^ ((1 : ℝ) / 2) ≤ Real.log N ∧
      8 * Real.log N ^ ((1 : ℝ) / 3) ≤ Real.log N ∧ 8 * Real.log (2 * n) ≤ Real.log N ∧
      E₁ * Real.log N ^ e ≤ Real.exp (1 / 2 * Real.log N) ∧
      E₂ * Real.log N ^ (((8 * n : ℕ) : ℝ) + e) ≤ (2 : ℝ) ^ (Real.log N ^ ((1 : ℝ) / 2))) :=
    ((eventually_gt_atTop 0).and (eventually_ge_atTop N₁)).and
      (Real.tendsto_log_atTop.eventually ev)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 evN
  refine ⟨B, W₀ * V * (C₁ + 1), N₀, hB, ?_⟩
  intro N hN Q hQlo hQhi S hS hSN θ hθ
  obtain ⟨⟨hNpos, hN₁⟩, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hN₀ N hN
  set ℓ := Real.log N with hℓ_def
  have hℓ0 : 0 < ℓ := by linarith
  have hNexp : N = Real.exp ℓ := (Real.exp_log hNpos).symm
  have hN0 : 0 ≤ N := hNpos.le
  -- the range of `Q`
  have hQ1 : 1 < Q := lt_trans (Real.one_lt_exp_iff.2 (by positivity)) hQlo
  have hQpos : 0 < Q := by linarith
  have hlogQ : Real.log Q < ℓ ^ ((1 : ℝ) / 3) := (Real.log_lt_iff_lt_exp hQpos).2 hQhi
  have hlogQ0 : 0 ≤ Real.log Q := Real.log_nonneg hQ1.le
  -- `K₀ = ⌈ℓ⌉`
  set K₀ : ℕ := ⌈ℓ⌉₊ with hK₀_def
  have hK₀pos : 0 < K₀ := Nat.ceil_pos.2 hℓ0
  have hK₀le : (K₀ : ℝ) ≤ 2 * ℓ := by
    have := (Nat.ceil_lt_add_one hℓ0.le).le
    linarith
  have hK₀ge : ℓ ≤ (K₀ : ℝ) := Nat.le_ceil ℓ
  have hQK : Q ≤ 2 ^ K₀ := by
    have h2 : ℓ ^ ((1 : ℝ) / 3) ≤ ℓ * Real.log 2 := by
      have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
      have := h4
      rw [one_div, ← div_eq_inv_mul, div_le_iff₀ hl2] at this
      exact this
    calc Q ≤ Real.exp (ℓ ^ ((1 : ℝ) / 3)) := hQhi.le
      _ ≤ Real.exp (ℓ * Real.log 2) := Real.exp_le_exp.2 h2
      _ = (2 : ℝ) ^ ℓ := by rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
      _ ≤ (2 : ℝ) ^ (K₀ : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hK₀ge
      _ = 2 ^ K₀ := Real.rpow_natCast 2 K₀
  -- the sieve level
  set L : ℕ := ⌊ℓ ^ ((1 : ℝ) / 2)⌋₊ with hL_def
  have hs0 : 0 ≤ ℓ ^ ((1 : ℝ) / 2) := Real.rpow_nonneg hℓ0.le _
  have hLle : (L : ℝ) ≤ ℓ ^ ((1 : ℝ) / 2) := Nat.floor_le hs0
  have hLlt : ℓ ^ ((1 : ℝ) / 2) < (L : ℝ) + 1 := Nat.lt_floor_add_one _
  have h56 : ℓ ^ ((1 : ℝ) / 2) * ℓ ^ ((1 : ℝ) / 3) = ℓ ^ ((5 : ℝ) / 6) := by
    rw [← Real.rpow_add hℓ0]; norm_num
  have hr0 : 0 ≤ ℓ ^ ((1 : ℝ) / 3) := Real.rpow_nonneg hℓ0.le _
  -- `Q^{nk} = exp(nk log Q)`
  have hQpow : ∀ k : ℕ, Q ^ k = Real.exp (k * Real.log Q) := fun k => by
    rw [← Real.exp_log hQpos, ← Real.exp_nat_mul, Real.log_exp]
  -- (X) the Type I range
  set X : ℝ := Q ^ (finrank ℤ (𝓞 K) * L) with hX_def
  have hXN : X ≤ N ^ (2 * (n : ℝ) / 3) := by
    rw [hX_def, hrank, hQpow, Real.rpow_def_of_pos hNpos]
    apply Real.exp_le_exp.2
    rw [← hℓ_def]
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have : ((n * L : ℕ) : ℝ) * Real.log Q ≤ n * ℓ ^ ((5 : ℝ) / 6) := by
      push_cast
      rw [← h56, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hn0
      exact mul_le_mul hLle hlogQ.le hlogQ0 hs0
    have h1n := mul_le_mul_of_nonneg_left h1 hn0
    refine this.trans ?_
    linarith
  -- (M) every modulus is at most `N`
  have hMN : Q ^ (finrank ℤ (𝓞 K) * (L + 1)) ≤ N := by
    rw [hrank, hQpow, hNexp]
    apply Real.exp_le_exp.2
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    push_cast
    have hb : ((L : ℝ) + 1) * Real.log Q ≤ (ℓ ^ ((1 : ℝ) / 2) + 1) * ℓ ^ ((1 : ℝ) / 3) :=
      mul_le_mul (by linarith) hlogQ.le hlogQ0 (by positivity)
    have : (n : ℝ) * ((ℓ ^ ((1 : ℝ) / 2) + 1) * ℓ ^ ((1 : ℝ) / 3)) ≤ ℓ := by
      have e : (n : ℝ) * ((ℓ ^ ((1 : ℝ) / 2) + 1) * ℓ ^ ((1 : ℝ) / 3)) =
          (n : ℝ) * ℓ ^ ((5 : ℝ) / 6) + (n : ℝ) * ℓ ^ ((1 : ℝ) / 3) := by
        rw [← h56]; ring
      rw [e]
      have h5' : (0 : ℝ) ≤ ℓ ^ ((5 : ℝ) / 6) := Real.rpow_nonneg hℓ0.le _
      linarith
    calc (n : ℝ) * ((L : ℝ) + 1) * Real.log Q = n * (((L : ℝ) + 1) * Real.log Q) := by ring
      _ ≤ n * ((ℓ ^ ((1 : ℝ) / 2) + 1) * ℓ ^ ((1 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left hb hn0
      _ ≤ ℓ := this
  -- the deterministic bound
  have hcore := norm_sum_cram_eC_le Q hQ1.le ha β N S θ L X le_rfl
  have hrem := sieve_remainder_le ha β hN0 S hSN Q hQ1.le K₀ hQK L hMN
  have htyp := hTy N hN₁ X hXN S hS hSN θ hθ
  -- `cramW ≪ ℓ^{8n}`
  have hcw : cramW K Q ≤ W₀ * (V * ℓ ^ ((8 * n : ℕ) : ℝ)) := by
    have h := cramW_le b (by rw [← hn_def]; exact hn1) K₀ Q hQK
    have h' := exp_log_le n K₀ ℓ hK₀pos hK₀le
    rw [← hn_def] at h
    calc cramW K Q ≤ _ := h
      _ ≤ W₀ * (V * ℓ ^ ((8 * n : ℕ) : ℝ)) := by
          rw [hW₀def, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hres.le)
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [hVdef]
          exact h'
  -- the remainder is `≤ N^n ℓ^{−e}`
  have hlpe : 0 < ℓ ^ (-e) := Real.rpow_pos_of_pos hℓ0 _
  have hRem : (2 * N) ^ n *
        (Real.exp (2 * (finrank ℤ (𝓞 K) * (4 * (1 + Real.log K₀)))) / 2 ^ (L + 1)) +
      (2 * finrank ℤ (𝓞 K) * Q) ^ (L + 1) *
        ((2 * n * (2 * n + 3) : ℝ) * (8 * N) ^ (n - 1)) ≤ N ^ n * ℓ ^ (-e) := by
    rw [hrank]
    -- first part
    have hG : Real.exp (2 * ((n : ℝ) * (4 * (1 + Real.log K₀)))) ≤
        V * ℓ ^ ((8 * n : ℕ) : ℝ) := by
      have := exp_log_le n K₀ ℓ hK₀pos hK₀le
      rw [hVdef, mul_assoc] at *
      calc _ = Real.exp (n * (8 * (1 + Real.log K₀))) := by congr 1; ring
        _ ≤ _ := this
    have h2L : (2 : ℝ) ^ (ℓ ^ ((1 : ℝ) / 2)) ≤ 2 ^ (L + 1) := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      exact hLlt.le
    have hpow_split : ℓ ^ (((8 * n : ℕ) : ℝ) + e) = ℓ ^ ((8 * n : ℕ) : ℝ) * ℓ ^ e :=
      Real.rpow_add hℓ0 _ _
    have hee : ℓ ^ e * ℓ ^ (-e) = 1 := by
      rw [← Real.rpow_add hℓ0, add_neg_cancel, Real.rpow_zero]
    have hfirst : (2 * N) ^ n *
        (Real.exp (2 * ((n : ℝ) * (4 * (1 + Real.log K₀)))) / 2 ^ (L + 1)) ≤
        N ^ n * ℓ ^ (-e) / 2 := by
      have h2pos : (0 : ℝ) < 2 ^ (L + 1) := by positivity
      rw [mul_pow, mul_div_assoc', div_le_div_iff₀ h2pos (by norm_num)]
      have hNn : 0 ≤ N ^ n := pow_nonneg hN0 _
      have key : 2 * 2 ^ n * (V * ℓ ^ ((8 * n : ℕ) : ℝ)) ≤ 2 ^ (L + 1) * ℓ ^ (-e) := by
        have := h10
        rw [hE₂, hpow_split] at this
        have h' : 2 * 2 ^ n * V * (ℓ ^ ((8 * n : ℕ) : ℝ) * ℓ ^ e) * ℓ ^ (-e) ≤
            2 ^ (L + 1) * ℓ ^ (-e) :=
          mul_le_mul_of_nonneg_right (this.trans h2L) hlpe.le
        calc 2 * 2 ^ n * (V * ℓ ^ ((8 * n : ℕ) : ℝ))
            = 2 * 2 ^ n * V * (ℓ ^ ((8 * n : ℕ) : ℝ) * (ℓ ^ e * ℓ ^ (-e))) := by
              rw [hee]; ring
          _ = 2 * 2 ^ n * V * (ℓ ^ ((8 * n : ℕ) : ℝ) * ℓ ^ e) * ℓ ^ (-e) := by ring
          _ ≤ _ := h'
      have hGe := mul_le_mul_of_nonneg_left hG (by positivity : (0 : ℝ) ≤ 2 * 2 ^ n * N ^ n)
      have hk := mul_le_mul_of_nonneg_left key hNn
      linarith
    -- second part
    have hsecond : (2 * (n : ℝ) * Q) ^ (L + 1) *
        ((2 * n * (2 * n + 3) : ℝ) * (8 * N) ^ (n - 1)) ≤ N ^ n * ℓ ^ (-e) / 2 := by
      have hlog2n : 0 ≤ Real.log (2 * n) := Real.log_nonneg (by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
        linarith)
      have hP : (2 * (n : ℝ) * Q) ^ (L + 1) ≤ Real.exp (1 / 2 * ℓ) := by
        have h2nQ : 0 < 2 * (n : ℝ) * Q := by
          have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
          positivity
        rw [← Real.exp_log h2nQ, ← Real.exp_nat_mul]
        apply Real.exp_le_exp.2
        rw [Real.log_mul (by positivity) hQpos.ne']
        have hb : ((L + 1 : ℕ) : ℝ) * (Real.log (2 * n) + Real.log Q) ≤
            (ℓ ^ ((1 : ℝ) / 2) + 1) * (Real.log (2 * n) + ℓ ^ ((1 : ℝ) / 3)) := by
          push_cast
          exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
        have e : (ℓ ^ ((1 : ℝ) / 2) + 1) * (Real.log (2 * n) + ℓ ^ ((1 : ℝ) / 3)) =
            Real.log (2 * n) * ℓ ^ ((1 : ℝ) / 2) + ℓ ^ ((5 : ℝ) / 6) + Real.log (2 * n) +
              ℓ ^ ((1 : ℝ) / 3) := by
          rw [← h56]; ring
        rw [e] at hb
        linarith
      have hE : E₁ * ℓ ^ e ≤ Real.exp (1 / 2 * ℓ) := h9
      have hprod : (2 * (n : ℝ) * Q) ^ (L + 1) * (E₁ * ℓ ^ e) ≤ N := by
        rw [hNexp]
        calc _ ≤ Real.exp (1 / 2 * ℓ) * Real.exp (1 / 2 * ℓ) :=
              mul_le_mul hP hE (by positivity) (Real.exp_pos _).le
          _ = Real.exp ℓ := by rw [← Real.exp_add]; ring_nf
      have h8N : (8 * N) ^ (n - 1) ≤ 8 ^ n * N ^ (n - 1) := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) (Nat.sub_le n 1)) (pow_nonneg hN0 _)
      have hNn : N ^ n = N * N ^ (n - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hn1]
      have hPpos : 0 ≤ (2 * (n : ℝ) * Q) ^ (L + 1) := by positivity
      have hNn1 : 0 ≤ N ^ (n - 1) := pow_nonneg hN0 _
      -- multiply `hprod` by `N^{n−1} ℓ^{−e} / 2`
      have hfin := mul_le_mul_of_nonneg_right hprod
        (by positivity : (0 : ℝ) ≤ N ^ (n - 1) * ℓ ^ (-e) / 2)
      rw [hE₁] at hfin
      calc (2 * (n : ℝ) * Q) ^ (L + 1) * ((2 * n * (2 * n + 3) : ℝ) * (8 * N) ^ (n - 1))
          ≤ (2 * (n : ℝ) * Q) ^ (L + 1) * (cn * (8 ^ n * N ^ (n - 1))) := by
            refine mul_le_mul_of_nonneg_left ?_ hPpos
            exact mul_le_mul_of_nonneg_left h8N hcn
        _ = (2 * (n : ℝ) * Q) ^ (L + 1) * (2 * cn * 8 ^ n * ℓ ^ e) *
              (N ^ (n - 1) * ℓ ^ (-e) / 2) := by
            linear_combination (-((2 * (n : ℝ) * Q) ^ (L + 1) * cn * 8 ^ n * N ^ (n - 1))) * hee
        _ ≤ N * (N ^ (n - 1) * ℓ ^ (-e) / 2) := hfin
        _ = N ^ n * ℓ ^ (-e) / 2 := by rw [hNn]; ring
    linarith
  -- assemble
  have hcw0 : 0 ≤ cramW K Q := cramW_nonneg Q
  have hsum : (∑ 𝔡 ∈ idealsNormLe K X,
        ‖∑ v ∈ (boxPts N S 1 0).filter (fun v => pt β v ∈ 𝔡 * a), eC (dot θ v)‖) +
      ∑ U ∈ (sievePrimes K Q).powerset, (if U.card = L + 1 then (1 : ℝ) else 0) *
        (((boxPts N S 1 0).filter (fun v => ∀ 𝔭 ∈ U, pt β v ∈ 𝔭 * a)).card : ℝ) ≤
      (C₁ + 1) * (N ^ n * ℓ ^ (-e)) := by
    clear hcore
    have h1 : _ ≤ C₁ * N ^ n * ℓ ^ (-e) := htyp
    have := add_le_add h1 (hrem.trans hRem)
    linarith
  have hsum0 : 0 ≤ (∑ 𝔡 ∈ idealsNormLe K X,
        ‖∑ v ∈ (boxPts N S 1 0).filter (fun v => pt β v ∈ 𝔡 * a), eC (dot θ v)‖) +
      ∑ U ∈ (sievePrimes K Q).powerset, (if U.card = L + 1 then (1 : ℝ) else 0) *
        (((boxPts N S 1 0).filter (fun v => ∀ 𝔭 ∈ U, pt β v ∈ 𝔭 * a)).card : ℝ) := by
    refine add_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (Finset.sum_nonneg fun U _ => ?_)
    exact mul_nonneg (by split_ifs <;> norm_num) (Nat.cast_nonneg _)
  have h8e : ℓ ^ ((8 * n : ℕ) : ℝ) * ℓ ^ (-e) = ℓ ^ (-A) := by
    rw [← Real.rpow_add hℓ0, he_def]
    congr 1
    push_cast
    ring
  calc ‖∑ v ∈ boxPts N S 1 0, (cram Q β v : ℂ) * eC (dot θ v)‖
      ≤ cramW K Q * _ := hcore
    _ ≤ (W₀ * (V * ℓ ^ ((8 * n : ℕ) : ℝ))) * ((C₁ + 1) * (N ^ n * ℓ ^ (-e))) :=
        mul_le_mul hcw hsum hsum0 (by positivity)
    _ = W₀ * V * (C₁ + 1) * N ^ n * (ℓ ^ ((8 * n : ℕ) : ℝ) * ℓ ^ (-e)) := by ring
    _ = W₀ * V * (C₁ + 1) * N ^ n * Real.log N ^ (-A) := by rw [h8e]

end ManinKP.Kai
