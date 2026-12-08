module

public import Mathproof.Manin72Full.Kai.CramerBoxCore
public import Mathproof.Manin72Full.Kai.CramerMinorArc

@[expose] public section

/-! # P4f-6: `CramerBoxCount` PROVED

`cramerBoxCount : CramerBoxCount`, unconditionally: the fundamental lemma of the sieve for the
Cramér model in boxes and residue classes, uniform in convex `S ⊆ [−N, N]^n`, `q ≤ (log N)^B`,
`c` and `Q` in Kai's range.

Proof: `abs_sum_cram_sub_mainTerm_le` (two-sided Brun sieve over F4's `cramPrimesOut`, F4's
main term `mainTerm_eq_brun`, per-`U` remainder from the shared `LatticeCount`) at the odd level
`L = 2⌊(log N)^{1/2}⌋ + 1`, with `goodW ≤ cramW ≪ (log N)^{8n}` and the same eventual
inequalities as `cramerMinorArc_of_typeICount`.
No sorry, no new axioms.
-/

namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField Module Finset Filter

lemma goodW_le_cramW {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (Q : ℝ) {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) (c : ι → ℤ) :
    goodW Q β q c ≤ cramW K Q := by
  unfold goodW
  split_ifs
  · exact le_rfl
  · exact cramW_nonneg Q

set_option maxHeartbeats 4000000 in
theorem cramerBoxCount : CramerBoxCount := by
  intro K _ _ ι _ _ CK hCK a ha β hβ A B hA hB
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
  set e : ℝ := A + 8 * n with he_def
  set cn : ℝ := (2 * n * (2 * n + 3) : ℝ) with hcn_def
  have hcn : 0 ≤ cn := by rw [hcn_def]; positivity
  set E₁ : ℝ := 2 * cn * 8 ^ n with hE₁
  set E₂ : ℝ := 2 * 2 ^ n * V with hE₂
  have ev : ∀ᶠ ℓ : ℝ in atTop,
      1 ≤ ℓ ∧ (8 * n) * ℓ ^ ((5 : ℝ) / 6) ≤ ℓ ∧ (8 * n) * ℓ ^ ((1 : ℝ) / 3) ≤ ℓ ∧
      (1 / Real.log 2) * ℓ ^ ((1 : ℝ) / 3) ≤ ℓ ∧
      16 * ℓ ^ ((5 : ℝ) / 6) ≤ ℓ ∧ (16 * Real.log (4 * n)) * ℓ ^ ((1 : ℝ) / 2) ≤ ℓ ∧
      16 * ℓ ^ ((1 : ℝ) / 3) ≤ ℓ ∧ 16 * Real.log (4 * n) ≤ ℓ ∧
      E₁ * ℓ ^ e ≤ Real.exp (1 / 2 * ℓ) ∧ 1 * ℓ ^ B ≤ Real.exp (1 / 2 * ℓ) ∧
      E₂ * ℓ ^ (((8 * n : ℕ) : ℝ) + e) ≤ (2 : ℝ) ^ (ℓ ^ ((1 : ℝ) / 2)) := by
    filter_upwards [eventually_ge_atTop 1,
      ev_le_of_rpow_lt (8 * n) (5 / 6) (by norm_num),
      ev_le_of_rpow_lt (8 * n) (1 / 3) (by norm_num),
      ev_le_of_rpow_lt (1 / Real.log 2) (1 / 3) (by norm_num),
      ev_le_of_rpow_lt 16 (5 / 6) (by norm_num),
      ev_le_of_rpow_lt (16 * Real.log (4 * n)) (1 / 2) (by norm_num),
      ev_le_of_rpow_lt 16 (1 / 3) (by norm_num), eventually_ge_atTop (16 * Real.log (4 * n)),
      ev_mul_rpow_le_exp e (1 / 2) E₁ (by norm_num),
      ev_mul_rpow_le_exp B (1 / 2) 1 (by norm_num),
      ev_mul_rpow_le_two_rpow_sqrt (((8 * n : ℕ) : ℝ) + e) E₂] with ℓ h0 h1 h2 h3 h4 h5 h6 h7
        h8 h9 h10
    exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    ((eventually_gt_atTop 0).and (Real.tendsto_log_atTop.eventually ev))
  refine ⟨W₀ * V, N₀, ?_⟩
  intro N hN Q hQlo hQhi S hS hSN q hq hqB c
  obtain ⟨hNpos, h0, h1, h2, h3, h4, h5, h6, h7, h8, h8B, h10⟩ := hN₀ N hN
  set ℓ := Real.log N with hℓ_def
  have hℓ0 : 0 < ℓ := by linarith
  have hNexp : N = Real.exp ℓ := (Real.exp_log hNpos).symm
  have hN0 : 0 ≤ N := hNpos.le
  have hQ1 : 1 < Q := lt_trans (Real.one_lt_exp_iff.2 (by positivity)) hQlo
  have hQpos : 0 < Q := by linarith
  have hlogQ : Real.log Q < ℓ ^ ((1 : ℝ) / 3) := (Real.log_lt_iff_lt_exp hQpos).2 hQhi
  have hlogQ0 : 0 ≤ Real.log Q := Real.log_nonneg hQ1.le
  set K₀ : ℕ := ⌈ℓ⌉₊ with hK₀_def
  have hK₀pos : 0 < K₀ := Nat.ceil_pos.2 hℓ0
  have hK₀le : (K₀ : ℝ) ≤ 2 * ℓ := by
    have := (Nat.ceil_lt_add_one hℓ0.le).le
    linarith
  have hK₀ge : ℓ ≤ (K₀ : ℝ) := Nat.le_ceil ℓ
  have hQK : Q ≤ 2 ^ K₀ := by
    have h2 : ℓ ^ ((1 : ℝ) / 3) ≤ ℓ * Real.log 2 := by
      have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
      have := h3
      rw [one_div, ← div_eq_inv_mul, div_le_iff₀ hl2] at this
      exact this
    calc Q ≤ Real.exp (ℓ ^ ((1 : ℝ) / 3)) := hQhi.le
      _ ≤ Real.exp (ℓ * Real.log 2) := Real.exp_le_exp.2 h2
      _ = (2 : ℝ) ^ ℓ := by rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
      _ ≤ (2 : ℝ) ^ (K₀ : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hK₀ge
      _ = 2 ^ K₀ := Real.rpow_natCast 2 K₀
  -- the odd sieve level `L = 2⌊ℓ^{1/2}⌋ + 1`
  set s : ℝ := ℓ ^ ((1 : ℝ) / 2) with hs_def
  set L : ℕ := 2 * ⌊s⌋₊ + 1 with hL_def
  have hLodd : Odd L := ⟨⌊s⌋₊, rfl⟩
  have hs0 : 0 ≤ s := Real.rpow_nonneg hℓ0.le _
  have hfl : (⌊s⌋₊ : ℝ) ≤ s := Nat.floor_le hs0
  have hfl2 : s < (⌊s⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hL1le : ((L + 1 : ℕ) : ℝ) ≤ 2 * s + 2 := by
    rw [hL_def]; push_cast; linarith
  have hL1ge : s ≤ ((L + 1 : ℕ) : ℝ) := by
    rw [hL_def]; push_cast; linarith
  have h56 : s * ℓ ^ ((1 : ℝ) / 3) = ℓ ^ ((5 : ℝ) / 6) := by
    rw [hs_def, ← Real.rpow_add hℓ0]; norm_num
  have hr0 : 0 ≤ ℓ ^ ((1 : ℝ) / 3) := Real.rpow_nonneg hℓ0.le _
  have h5' : (0 : ℝ) ≤ ℓ ^ ((5 : ℝ) / 6) := Real.rpow_nonneg hℓ0.le _
  have hQpow : ∀ k : ℕ, Q ^ k = Real.exp (k * Real.log Q) := fun k => by
    rw [← Real.exp_log hQpos, ← Real.exp_nat_mul, Real.log_exp]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  -- (M) `q Q^{n(L+1)} ≤ N`
  have hMN : (q : ℝ) * Q ^ (finrank ℤ (𝓞 K) * (L + 1)) ≤ N := by
    rw [hrank, hQpow, hNexp]
    have hqe : (q : ℝ) ≤ Real.exp (1 / 2 * ℓ) := by
      have : (q : ℝ) ≤ ℓ ^ B := hqB
      linarith
    have hexp : ((n * (L + 1) : ℕ) : ℝ) * Real.log Q ≤ 1 / 2 * ℓ := by
      have hb : ((L + 1 : ℕ) : ℝ) * Real.log Q ≤ (2 * s + 2) * ℓ ^ ((1 : ℝ) / 3) :=
        mul_le_mul hL1le hlogQ.le hlogQ0 (by positivity)
      have e : (n : ℝ) * ((2 * s + 2) * ℓ ^ ((1 : ℝ) / 3)) =
          2 * ((n : ℝ) * ℓ ^ ((5 : ℝ) / 6)) + 2 * ((n : ℝ) * ℓ ^ ((1 : ℝ) / 3)) := by
        rw [← h56]; ring
      have hb' := mul_le_mul_of_nonneg_left hb hn0
      rw [e] at hb'
      push_cast at hb' ⊢
      linarith
    calc (q : ℝ) * Real.exp (((n * (L + 1) : ℕ) : ℝ) * Real.log Q)
        ≤ Real.exp (1 / 2 * ℓ) * Real.exp (1 / 2 * ℓ) :=
          mul_le_mul hqe (Real.exp_le_exp.2 hexp) (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp ℓ := by rw [← Real.exp_add]; ring_nf
  have hcore := abs_sum_cram_sub_mainTerm_le Q hQ1.le ha β hq S hS hSN c L hLodd K₀ hQK hMN
  -- weights
  have hw0 : 0 ≤ goodW Q β q c := goodW_nonneg Q β q c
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
  have hw : goodW Q β q c ≤ W₀ * (V * ℓ ^ ((8 * n : ℕ) : ℝ)) :=
    (goodW_le_cramW Q β q c).trans hcw
  -- `vol(S) q^{-n} ≤ (2N)^n`
  have hvolS : (MeasureTheory.volume S).toReal * ((q : ℝ) ^ n)⁻¹ ≤ (2 * N) ^ n := by
    have hbox : MeasureTheory.volume {x : ι → ℝ | ∀ i, |x i| ≤ N} ≠ ⊤ := by
      have : {x : ι → ℝ | ∀ i, |x i| ≤ N} = Set.Icc (fun _ => -N) (fun _ => N) := by
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_Icc, Pi.le_def, abs_le]
        exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩, fun h i => ⟨h.1 i, h.2 i⟩⟩
      rw [this]
      exact measure_Icc_lt_top.ne
    have h1 : (MeasureTheory.volume S).toReal ≤ (2 * N) ^ n := by
      rw [← volume_real_box N hN0, MeasureTheory.measureReal_def]
      exact ENNReal.toReal_mono hbox (MeasureTheory.measure_mono hSN)
    have hq1 : (1 : ℝ) ≤ (q : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast hq)
    have hinv : ((q : ℝ) ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq1
    have h0' : 0 ≤ (MeasureTheory.volume S).toReal := ENNReal.toReal_nonneg
    calc (MeasureTheory.volume S).toReal * ((q : ℝ) ^ n)⁻¹
        ≤ (MeasureTheory.volume S).toReal * 1 :=
          mul_le_mul_of_nonneg_left hinv h0'
      _ ≤ (2 * N) ^ n := by rw [mul_one]; exact h1
  -- the bracket is `≤ N^n ℓ^{-e}`
  have hlpe : 0 < ℓ ^ (-e) := Real.rpow_pos_of_pos hℓ0 _
  have hee : ℓ ^ e * ℓ ^ (-e) = 1 := by
    rw [← Real.rpow_add hℓ0, add_neg_cancel, Real.rpow_zero]
  have hpow_split : ℓ ^ (((8 * n : ℕ) : ℝ) + e) = ℓ ^ ((8 * n : ℕ) : ℝ) * ℓ ^ e :=
    Real.rpow_add hℓ0 _ _
  have hG : Real.exp (2 * ((n : ℝ) * (4 * (1 + Real.log K₀)))) ≤
      V * ℓ ^ ((8 * n : ℕ) : ℝ) := by
    have := exp_log_le n K₀ ℓ hK₀pos hK₀le
    rw [hVdef, mul_assoc] at *
    calc _ = Real.exp (n * (8 * (1 + Real.log K₀))) := by congr 1; ring
      _ ≤ _ := this
  have h2L : (2 : ℝ) ^ s ≤ 2 ^ (L + 1) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hL1ge
  have hfirst : (2 * N) ^ n *
      (Real.exp (2 * ((n : ℝ) * (4 * (1 + Real.log K₀)))) / 2 ^ (L + 1)) ≤
      N ^ n * ℓ ^ (-e) / 2 := by
    have h2pos : (0 : ℝ) < 2 ^ (L + 1) := by positivity
    rw [mul_pow, mul_div_assoc', div_le_div_iff₀ h2pos (by norm_num)]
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
    have hNn : 0 ≤ N ^ n := pow_nonneg hN0 _
    have hGe := mul_le_mul_of_nonneg_left hG (by positivity : (0 : ℝ) ≤ 2 * 2 ^ n * N ^ n)
    have hk := mul_le_mul_of_nonneg_left key hNn
    linarith
  have hsecond : (2 * (n : ℝ) * Q + 1) ^ (L + 1) * (cn * (8 * N) ^ (n - 1)) ≤
      N ^ n * ℓ ^ (-e) / 2 := by
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hlog4n : 0 ≤ Real.log (4 * n) := Real.log_nonneg (by linarith)
    have h4nQ : 2 * (n : ℝ) * Q + 1 ≤ 4 * n * Q := by
      have := one_le_mul_of_one_le_of_one_le hn1' hQ1.le
      linarith
    have hP : (2 * (n : ℝ) * Q + 1) ^ (L + 1) ≤ Real.exp (1 / 2 * ℓ) := by
      have hpos : 0 < 4 * (n : ℝ) * Q := by positivity
      calc (2 * (n : ℝ) * Q + 1) ^ (L + 1) ≤ (4 * (n : ℝ) * Q) ^ (L + 1) :=
            pow_le_pow_left₀ (by positivity) h4nQ _
        _ ≤ Real.exp (1 / 2 * ℓ) := by
          rw [← Real.exp_log hpos, ← Real.exp_nat_mul]
          apply Real.exp_le_exp.2
          rw [Real.log_mul (by positivity) hQpos.ne']
          have hb : ((L + 1 : ℕ) : ℝ) * (Real.log (4 * n) + Real.log Q) ≤
              (2 * s + 2) * (Real.log (4 * n) + ℓ ^ ((1 : ℝ) / 3)) :=
            mul_le_mul hL1le (by linarith) (by positivity) (by positivity)
          have e : (2 * s + 2) * (Real.log (4 * n) + ℓ ^ ((1 : ℝ) / 3)) =
              2 * (Real.log (4 * n) * s) + 2 * ℓ ^ ((5 : ℝ) / 6) + 2 * Real.log (4 * n) +
                2 * ℓ ^ ((1 : ℝ) / 3) := by
            rw [← h56]; ring
          rw [e] at hb
          have : Real.log (4 * n) * s = Real.log (4 * n) * ℓ ^ ((1 : ℝ) / 2) := rfl
          linarith
    have hprod : (2 * (n : ℝ) * Q + 1) ^ (L + 1) * (E₁ * ℓ ^ e) ≤ N := by
      rw [hNexp]
      calc _ ≤ Real.exp (1 / 2 * ℓ) * Real.exp (1 / 2 * ℓ) :=
            mul_le_mul hP h8 (by positivity) (Real.exp_pos _).le
        _ = Real.exp ℓ := by rw [← Real.exp_add]; ring_nf
    have h8N : (8 * N) ^ (n - 1) ≤ 8 ^ n * N ^ (n - 1) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (Nat.sub_le n 1)) (pow_nonneg hN0 _)
    have hNn : N ^ n = N * N ^ (n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hn1]
    have hPpos : 0 ≤ (2 * (n : ℝ) * Q + 1) ^ (L + 1) := by positivity
    have hfin := mul_le_mul_of_nonneg_right hprod
      (by positivity : (0 : ℝ) ≤ N ^ (n - 1) * ℓ ^ (-e) / 2)
    rw [hE₁] at hfin
    calc (2 * (n : ℝ) * Q + 1) ^ (L + 1) * (cn * (8 * N) ^ (n - 1))
        ≤ (2 * (n : ℝ) * Q + 1) ^ (L + 1) * (cn * (8 ^ n * N ^ (n - 1))) := by
          refine mul_le_mul_of_nonneg_left ?_ hPpos
          exact mul_le_mul_of_nonneg_left h8N hcn
      _ = (2 * (n : ℝ) * Q + 1) ^ (L + 1) * (2 * cn * 8 ^ n * ℓ ^ e) *
            (N ^ (n - 1) * ℓ ^ (-e) / 2) := by
          linear_combination (-((2 * (n : ℝ) * Q + 1) ^ (L + 1) * cn * 8 ^ n * N ^ (n - 1))) * hee
      _ ≤ N * (N ^ (n - 1) * ℓ ^ (-e) / 2) := hfin
      _ = N ^ n * ℓ ^ (-e) / 2 := by rw [hNn]; ring
  -- assemble
  set w := goodW Q β q c
  set Wl := W₀ * (V * ℓ ^ ((8 * n : ℕ) : ℝ))
  have hWl : 0 ≤ Wl := mul_nonneg hW₀.le (mul_nonneg hV.le (Real.rpow_nonneg hℓ0.le _))
  have hX : (MeasureTheory.volume S).toReal * w * ((q : ℝ) ^ n)⁻¹ ≤ (2 * N) ^ n * Wl := by
    calc (MeasureTheory.volume S).toReal * w * ((q : ℝ) ^ n)⁻¹
        = ((MeasureTheory.volume S).toReal * ((q : ℝ) ^ n)⁻¹) * w := by ring
      _ ≤ (2 * N) ^ n * Wl := mul_le_mul hvolS hw hw0 (by positivity)
  have hexpq : 0 ≤ Real.exp (2 * ((n : ℝ) * (4 * (1 + Real.log K₀)))) / 2 ^ (L + 1) := by
    positivity
  have t1 := mul_le_mul_of_nonneg_right hX hexpq
  have t2 : (2 * (n : ℝ) * Q + 1) ^ (L + 1) * (w * (cn * (8 * N) ^ (n - 1))) ≤
      Wl * ((2 * (n : ℝ) * Q + 1) ^ (L + 1) * (cn * (8 * N) ^ (n - 1))) := by
    have : 0 ≤ (2 * (n : ℝ) * Q + 1) ^ (L + 1) * (cn * (8 * N) ^ (n - 1)) := by positivity
    calc _ = w * ((2 * (n : ℝ) * Q + 1) ^ (L + 1) * (cn * (8 * N) ^ (n - 1))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hw this
  have hfinal : Wl * (N ^ n * ℓ ^ (-e)) = W₀ * V * N ^ n * ℓ ^ (-A) := by
    have h8e : ℓ ^ ((8 * n : ℕ) : ℝ) * ℓ ^ (-e) = ℓ ^ (-A) := by
      rw [← Real.rpow_add hℓ0, he_def]
      congr 1
      push_cast
      ring
    show W₀ * (V * ℓ ^ ((8 * n : ℕ) : ℝ)) * (N ^ n * ℓ ^ (-e)) = _
    rw [← h8e]; ring
  have hWf := mul_le_mul_of_nonneg_left hfirst hWl
  have hWs := mul_le_mul_of_nonneg_left hsecond hWl
  have hcore' : |∑ v ∈ boxPts N S q c, cram Q β v - mainTerm Q β S q c| ≤
      ((MeasureTheory.volume S).toReal * w * ((q : ℝ) ^ n)⁻¹) *
        (Real.exp (2 * ((n : ℝ) * (4 * (1 + Real.log K₀)))) / 2 ^ (L + 1)) +
      (2 * (n : ℝ) * Q + 1) ^ (L + 1) * (w * (cn * (8 * N) ^ (n - 1))) := by
    rw [hrank] at hcore; exact hcore
  calc |∑ v ∈ boxPts N S q c, cram Q β v - mainTerm Q β S q c| ≤ _ := hcore'
    _ ≤ W₀ * V * N ^ n * ℓ ^ (-A) := by
        rw [← hfinal]
        linarith

end ManinKP.Kai
