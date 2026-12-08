module

public import Mathproof.Manin72Full.Kai.U2Fourier
public import Mathproof.Manin72Full.DischargePrimeAP3CramerBounds

@[expose] public section

/-! # K4: pointwise polylog bound `|Λ^a − Λ^a_{Cramér,Q}| ≪ (log N)^D` on Kai's cube

`Λ^a(x) ≤ log N(x) ≤ n log(C_K N(a)^{1/n} N)` by norm-length compatibility, and
`Λ^a_{Cramér,Q} ≪ (log Q)^{8n}`-type bound (`cramerA_le`, P4f) with `Q < exp((log N)^{1/3})`. -/

namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField Module Finset NumberField.InfinitePlace

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma vonMangoldtK_nonneg (c : Ideal (𝓞 K)) : 0 ≤ vonMangoldtK c := by
  unfold vonMangoldtK; split_ifs
  · exact Real.log_natCast_nonneg _
  · exact le_refl _

lemma vonMangoldtA_nonneg (a : Ideal (𝓞 K)) (x : 𝓞 K) : 0 ≤ vonMangoldtA a x := by
  unfold vonMangoldtA; split_ifs
  · exact vonMangoldtK_nonneg _
  · exact le_refl _

lemma vonMangoldtA_le_log {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (x : 𝓞 K) :
    vonMangoldtA a x ≤ Real.log (Ideal.absNorm (Ideal.span {x}) : ℝ) := by
  unfold vonMangoldtA
  split_ifs with h
  · have hJ : Ideal.span {x} = a * h.choose := h.choose_spec
    unfold vonMangoldtK
    split_ifs with h'
    · obtain ⟨_, hp0, m, hm, hJm⟩ := h'.choose_spec
      have hn0 : Ideal.absNorm h'.choose ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
      have ha0 : Ideal.absNorm a ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
      have hle : Ideal.absNorm h'.choose ≤ Ideal.absNorm (Ideal.span {x}) := by
        have e1 := congrArg Ideal.absNorm hJ
        have e2 := congrArg Ideal.absNorm hJm
        rw [map_mul] at e1
        rw [map_pow] at e2
        rw [e1, e2]
        calc Ideal.absNorm h'.choose ≤ Ideal.absNorm h'.choose ^ m :=
              Nat.le_self_pow (by omega) _
          _ ≤ Ideal.absNorm a * Ideal.absNorm h'.choose ^ m :=
              Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero ha0)
      exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hn0) (by exact_mod_cast hle)
    · exact Real.log_natCast_nonneg _
  · exact Real.log_natCast_nonneg _

lemma place_le_canNorm' (w : InfinitePlace K) (x : K) : w x ≤ canNorm x := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact le_ciSup (f := fun σ : K →+* ℂ => ‖σ x‖) (Set.finite_range _).bddAbove w.embedding

/-- `N(x) ≤ R^n` when `‖x‖_can ≤ R` (as in P4e `absNorm_span_le`). -/
lemma absNorm_span_le' (x : 𝓞 K) (R : ℝ) (hx : canNorm (x : K) ≤ R) :
    (Ideal.absNorm (Ideal.span {x}) : ℝ) ≤ R ^ finrank ℚ K := by
  rw [Ideal.absNorm_span_singleton]
  have h1 : ((Algebra.norm ℤ x).natAbs : ℝ) = |Algebra.norm ℚ (x : K)| := by
    rw [Nat.cast_natAbs, ← Algebra.coe_norm_int]
    simp only [Rat.cast_abs, Int.cast_abs, Rat.cast_intCast]
  rw [h1, ← prod_eq_abs_norm, ← sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun w _ => by positivity) fun w _ =>
    pow_le_pow_left₀ (apply_nonneg _ _) ((place_le_canNorm' w _).trans hx) _

lemma canNorm_pt_le {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (CK : ℝ)
    (hβ : NormLengthCompatible CK β) (hCK : 1 < CK) (N : ℝ) (hN : 0 ≤ N) (v : ι → ℤ)
    (hv : v ∈ boxZ N) :
    canNorm ((pt β v : 𝓞 K) : K) ≤
      CK * (Ideal.absNorm a : ℝ) ^ ((1 : ℝ) / finrank ℚ K) * N := by
  have h := (hβ ⟨pt β v, pt_mem β v⟩).2
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  unfold basisSupNorm
  have hb : ∀ i, |(β.repr ⟨pt β v, pt_mem β v⟩ i : ℝ)| ≤ N := by
    intro i
    rw [repr_pt]
    have := mem_boxZ.1 hv i
    have h2 : (|v i| : ℝ) ≤ ⌊N⌋ := by exact_mod_cast this
    rw [← Int.cast_abs] at h2 ⊢
    exact h2.trans (Int.floor_le N)
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [Real.iSup_of_isEmpty]; exact hN
  · exact ciSup_le hb

set_option maxHeartbeats 800000 in
/-- **Pointwise polylog bound** on the cube, for `N ≥ e`, `Q < exp((log N)^{1/3})`. -/
theorem pointwise_bound {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) (CK : ℝ)
    (hCK : 1 < CK) (hβ : NormLengthCompatible CK β) :
    ∃ CM D : ℝ, 0 ≤ CM ∧ 1 ≤ D ∧ ∀ N : ℝ, Real.exp 1 ≤ N → ∀ Q : ℝ,
      Q < Real.exp (Real.log N ^ ((1 : ℝ) / 3)) →
      ∀ v ∈ boxZ N, |lam β v - cram Q β v| ≤ CM * Real.log N ^ D := by
  set nK := finrank ℚ K with hnK
  set b := RingOfIntegers.basis K
  have hn : 1 ≤ Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 K)) := by
    rw [← finrank_eq_card b]; exact Module.finrank_pos
  set n' := Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 K))
  set c1 := CK * (Ideal.absNorm a : ℝ) ^ ((1 : ℝ) / nK) with hc1
  have ha1 : (1 : ℝ) ≤ Ideal.absNorm a := by
    have : Ideal.absNorm a ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
    exact_mod_cast Nat.one_le_iff_ne_zero.2 this
  have hc1 : 1 ≤ c1 := by
    have : (1 : ℝ) ≤ (Ideal.absNorm a : ℝ) ^ ((1 : ℝ) / nK) :=
      Real.one_le_rpow ha1 (by positivity)
    nlinarith
  set W := (dedekindZeta_residue K)⁻¹ * (((2 * n' : ℝ) ^ n') ^ (2 * n')) *
    Real.exp (n' * (8 * (1 + Real.log 3))) with hW
  have hres := dedekindZeta_residue_pos K
  have hW0 : 0 ≤ W := by positivity
  set D : ℝ := 8 * n' + 1
  refine ⟨nK * (Real.log c1 + 1) + W, D, by
    have := Real.log_nonneg hc1; positivity, by have : (0 : ℝ) ≤ 8 * n' := by positivity
                                                linarith, ?_⟩
  intro N hN Q hQ v hv
  have hN1 : 1 ≤ N := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hN
  set ℓ := Real.log N with hℓ
  have hℓ1 : 1 ≤ ℓ := by
    rw [hℓ, ← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hN
  have hℓD : ℓ ≤ ℓ ^ D := by
    conv_lhs => rw [← Real.rpow_one ℓ]
    exact Real.rpow_le_rpow_of_exponent_le hℓ1 (by
      have : (0 : ℝ) ≤ 8 * n' := by positivity
      linarith)
  -- Λ side
  have hlam0 : 0 ≤ lam β v := vonMangoldtA_nonneg _ _
  have hlam : lam β v ≤ nK * (Real.log c1 + 1) * ℓ := by
    have hR : canNorm ((pt β v : 𝓞 K) : K) ≤ c1 * N :=
      canNorm_pt_le β CK hβ hCK N (by linarith) v hv
    have hA := absNorm_span_le' (pt β v) (c1 * N) hR
    have hpos : 0 < c1 * N := by positivity
    have h1 : lam β v ≤ Real.log ((c1 * N) ^ nK) := by
      refine (vonMangoldtA_le_log ha (pt β v)).trans ?_
      rcases (Nat.eq_zero_or_pos (Ideal.absNorm (Ideal.span {pt β v}))) with h0 | h0
      · rw [h0, Nat.cast_zero, Real.log_zero]
        exact Real.log_nonneg (one_le_pow₀ (by nlinarith))
      · exact Real.log_le_log (by exact_mod_cast h0) hA
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity)] at h1
    have hc0 := Real.log_nonneg hc1
    have : Real.log c1 + ℓ ≤ (Real.log c1 + 1) * ℓ := by nlinarith
    calc lam β v ≤ nK * (Real.log c1 + ℓ) := h1
      _ ≤ nK * ((Real.log c1 + 1) * ℓ) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  -- Cramér side
  have hcr0 : 0 ≤ cram Q β v := cramerA_nonneg _ _ _
  set K₀ := ⌈2 * ℓ⌉₊
  have hK₀ : (2 * ℓ : ℝ) ≤ K₀ := Nat.le_ceil _
  have hQK : Q ≤ 2 ^ K₀ := by
    have h1 : ℓ ^ ((1 : ℝ) / 3) ≤ ℓ := by
      conv_rhs => rw [← Real.rpow_one ℓ]
      exact Real.rpow_le_rpow_of_exponent_le hℓ1 (by norm_num)
    have h2 : Real.exp ℓ ≤ (2 : ℝ) ^ K₀ := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      apply Real.exp_le_exp.2
      have hl2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
        have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
        norm_num at this ⊢; linarith
      nlinarith
    exact hQ.le.trans ((Real.exp_le_exp.2 h1).trans h2)
  have hcr := cramerA_le b hn K₀ Q hQK a (pt β v)
  have hK₀pos : (0 : ℝ) < K₀ := by linarith
  have hlogK : Real.log K₀ ≤ Real.log 3 + Real.log ℓ := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    apply Real.log_le_log hK₀pos
    have := Nat.ceil_lt_add_one (show 0 ≤ 2 * ℓ by linarith)
    linarith
  have hexp : Real.exp (n' * (8 * (1 + Real.log K₀))) ≤
      Real.exp (n' * (8 * (1 + Real.log 3))) * ℓ ^ (8 * (n' : ℝ)) := by
    rw [Real.rpow_def_of_pos (by linarith), ← Real.exp_add]
    apply Real.exp_le_exp.2
    have : (0 : ℝ) ≤ n' := by positivity
    nlinarith
  have hcram : cram Q β v ≤ W * ℓ ^ D := by
    have hle : ℓ ^ (8 * (n' : ℝ)) ≤ ℓ ^ D :=
      Real.rpow_le_rpow_of_exponent_le hℓ1 (by linarith)
    calc cram Q β v ≤ (dedekindZeta_residue K)⁻¹ * (((2 * n' : ℝ) ^ n') ^ (2 * n') *
          Real.exp (n' * (8 * (1 + Real.log K₀)))) := hcr
      _ ≤ (dedekindZeta_residue K)⁻¹ * (((2 * n' : ℝ) ^ n') ^ (2 * n') *
          (Real.exp (n' * (8 * (1 + Real.log 3))) * ℓ ^ (8 * (n' : ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (by positivity))
              (inv_nonneg.2 hres.le)
      _ = W * ℓ ^ (8 * (n' : ℝ)) := by rw [hW]; ring
      _ ≤ W * ℓ ^ D := mul_le_mul_of_nonneg_left hle hW0
  have hlamD : lam β v ≤ nK * (Real.log c1 + 1) * ℓ ^ D := by
    refine hlam.trans (mul_le_mul_of_nonneg_left hℓD ?_)
    have := Real.log_nonneg hc1; positivity
  have habs : |lam β v - cram Q β v| ≤ lam β v + cram Q β v :=
    abs_le.2 ⟨by linarith, by linarith⟩
  calc |lam β v - cram Q β v| ≤ lam β v + cram Q β v := habs
    _ ≤ nK * (Real.log c1 + 1) * ℓ ^ D + W * ℓ ^ D := add_le_add hlamD hcram
    _ = _ := by ring

end ManinKP.Kai
