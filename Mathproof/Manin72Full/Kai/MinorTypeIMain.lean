module

public import Mathproof.Manin72Full.Kai.MinorTypeIProof

@[expose] public section

/-! # K3: `typeICountHalf : TypeICountHalf` (the Type I count, proved) -/

namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField Module Finset

section Aux2

variable {K : Type*} [Field K] [NumberField K]

lemma mem_idealsNormLe' {U : ℝ} {d : Ideal (𝓞 K)} (hd : d ∈ idealsNormLe K U) :
    d ≠ ⊥ ∧ (Ideal.absNorm d : ℝ) ≤ U ∧ 1 ≤ U := by
  unfold idealsNormLe at hd
  rw [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hd
  have h1 : 1 ≤ Ideal.absNorm d := by
    rw [Nat.one_le_iff_ne_zero, Ne, Ideal.absNorm_eq_zero_iff]; exact hd.2
  have hU1 : 1 ≤ ⌊U⌋₊ := h1.trans hd.1
  have hU : 1 ≤ U := by
    have := Nat.floor_pos.mp hU1
    exact this
  exact ⟨hd.2, (Nat.le_floor_iff (by linarith)).mp hd.1, hU⟩

lemma rpow_succ_mul_neg {ℓ : ℝ} (hℓ : 0 < ℓ) (A : ℝ) :
    ℓ ^ (A + 1) * ℓ ^ (-(A + 2)) = ℓ⁻¹ := by
  rw [← Real.rpow_add hℓ, show A + 1 + -(A + 2) = -1 by ring, Real.rpow_neg_one]

lemma mul_rpow_neg_succ {ℓ : ℝ} (hℓ : 0 < ℓ) (A : ℝ) :
    ℓ * ℓ ^ (-(A + 1)) = ℓ ^ (-A) := by
  rw [show ℓ ^ (-A) = ℓ ^ ((1 : ℝ) + -(A + 1)) by congr 1; ring, Real.rpow_add hℓ, Real.rpow_one]

end Aux2

set_option maxHeartbeats 4000000 in
theorem typeICountHalf : TypeICountHalf := by
  intro K _ _ ι _ _ CK hCK a ha β hβ A hA
  classical
  set n := Fintype.card ι with hn_def
  have hnK : n = finrank ℚ K := card_eq_finrank_Q β ha
  have hn1 : 1 ≤ n := by rw [hnK]; exact Module.finrank_pos
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  obtain ⟨CK', hCK'1, hunif⟩ := exists_uniform_normLengthCompatible (K := K)
  obtain ⟨CH, hCH, hharm⟩ := exists_harmonic_idealsNormLe_le (K := K)
  set κ := CK * CK' with hκ
  have hκ1 : 1 ≤ κ := by nlinarith
  set sc := ∑ i, tvecConst β ha i with hsc_def
  have hsc : 0 ≤ sc := sum_nonneg fun i _ => canNorm_nonneg _
  set ND : ℝ := (Ideal.absNorm (differentIdeal ℤ (𝓞 K)) : ℝ) with hND_def
  set NA : ℝ := (Ideal.absNorm a : ℝ) with hNA_def
  have hNA : 0 < NA := by rw [hNA_def]; exact_mod_cast absNorm_pos ha
  have hND : 0 < ND := by
    have : differentIdeal ℤ (𝓞 K) ≠ ⊥ := differentIdeal_ne_bot
    rw [hND_def]; exact_mod_cast absNorm_pos this
  set C0 : ℝ := ND * NA * (4 * n * sc) ^ n with hC0_def
  have hC0 : 0 ≤ C0 := by positivity
  set Cfin : ℝ := 2 * (5 * κ) ^ n * CH * (1 + n)
  refine ⟨A + 2, Cfin, Real.exp (2 * n + C0 + 1) + 3, by linarith, ?_⟩
  intro N hN U hU θ hθ
  have hN3 : 3 ≤ N := by have := Real.exp_pos (2 * n + C0 + 1); linarith
  have hNpos : 0 < N := by linarith
  set ℓ := Real.log N with hℓ
  have hℓbig : 2 * n + C0 + 1 ≤ ℓ := by
    rw [hℓ, Real.le_log_iff_exp_le hNpos]; linarith
  have hℓ1 : 1 ≤ ℓ := by linarith
  have hℓpos : 0 < ℓ := by linarith
  set L' := ℓ ^ (A + 1) with hL'
  have hL'pos : 0 < L' := Real.rpow_pos_of_pos hℓpos _
  set F : ℝ := (⌊N⌋ : ℝ) with hF
  have hFlo : N / 2 ≤ F := by have := Int.sub_one_lt_floor N; linarith
  have hFhi : F ≤ N := Int.floor_le N
  have hFpos : 0 < F := by linarith
  have hlB : ℓ ^ (-(A + 2)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hℓ1 (by linarith)
  have hlB0 : 0 ≤ ℓ ^ (-(A + 2)) := (Real.rpow_pos_of_pos hℓpos _).le
  set I := idealsNormLe K U with hI_def
  -- empty case
  by_cases hIe : I = ∅
  · refine ⟨fun _ => 0, fun d hd => by rw [hIe] at hd; simp at hd, ?_⟩
    rw [sum_const_zero]
    have : 0 ≤ Real.log N ^ (-A) := (Real.rpow_pos_of_pos hℓpos _).le
    have : 0 ≤ Cfin := by positivity
    positivity
  obtain ⟨d00, hd00⟩ := nonempty_iff_ne_empty.mpr hIe
  have hU1 : 1 ≤ U := (mem_idealsNormLe' hd00).2.2
  have hU0 : 0 ≤ U := by linarith
  -- `U ≤ F^n` and `U² ≤ N^n (log N)^{-Bn}`
  have hUN : U ^ 2 ≤ N ^ n * (ℓ ^ (-(A + 2))) ^ n := by rw [← mul_pow]; exact hU
  have hF1 : N - 1 ≤ F := by have := Int.sub_one_lt_floor N; linarith
  have hFN : N ≤ F ^ 2 := by nlinarith [mul_le_mul hF1 hF1 (by linarith) (by linarith)]
  have hUF : U ≤ F ^ n := by
    have h1 : U ^ 2 ≤ (F ^ n) ^ 2 := by
      calc U ^ 2 ≤ N ^ n * (ℓ ^ (-(A + 2))) ^ n := hUN
        _ ≤ N ^ n * 1 := by gcongr; exact pow_le_one₀ hlB0 hlB
        _ = N ^ n := mul_one _
        _ ≤ (F ^ 2) ^ n := by gcongr
        _ = (F ^ n) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
    exact (pow_le_pow_iff_left₀ hU0 (by positivity) two_ne_zero).mp h1
  -- per-ideal data
  set nK := finrank ℚ K
  let ρ : Ideal (𝓞 K) → ℝ := fun d => (Ideal.absNorm a : ℝ) ^ ((1 : ℝ) / nK) /
    (Ideal.absNorm (d * a) : ℝ) ^ ((1 : ℝ) / nK)
  let x : Ideal (𝓞 K) → ℝ := fun d => CK * CK' * F * ρ d
  let R : Ideal (𝓞 K) → ℤ := fun d => ⌈x d⌉
  have hρpos : ∀ d, d ≠ ⊥ → 0 < ρ d := by
    intro d hd
    have h1 : (0 : ℝ) < Ideal.absNorm (d * a) := by exact_mod_cast absNorm_pos (mul_ne_zero hd ha)
    exact div_pos (Real.rpow_pos_of_pos hNA _) (Real.rpow_pos_of_pos h1 _)
  have hxpow : ∀ d, d ≠ ⊥ → x d ^ n = κ ^ n * F ^ n / Ideal.absNorm d := by
    intro d hd
    rw [hnK]; exact xd_pow ha hd (CK * CK') F
  have hx1 : ∀ d ∈ I, 1 ≤ x d := by
    intro d hd
    obtain ⟨hd0, hdU, -⟩ := mem_idealsNormLe' hd
    have hNd : (0 : ℝ) < Ideal.absNorm d := by exact_mod_cast absNorm_pos hd0
    have hx0 : 0 ≤ x d := by
      have := hρpos d hd0; positivity
    by_contra hlt; push_neg at hlt
    have h1 : x d ^ n < 1 := pow_lt_one₀ hx0 hlt (by omega)
    rw [hxpow d hd0, div_lt_one hNd] at h1
    have h2 : F ^ n ≤ κ ^ n * F ^ n := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hκ1)
    linarith
  set M : ℝ := (5 * κ) ^ n * N ^ n with hM
  have hTbound : ∀ d ∈ I, (2 * (R d : ℝ) + 1) ^ n ≤ M / Ideal.absNorm d := by
    intro d hd
    obtain ⟨hd0, -, -⟩ := mem_idealsNormLe' hd
    have hNd : (0 : ℝ) < Ideal.absNorm d := by exact_mod_cast absNorm_pos hd0
    have h5 := two_ceil_add_one_le (hx1 d hd)
    have h0 : 0 ≤ 2 * (R d : ℝ) + 1 := by
      have : (0 : ℝ) ≤ R d := by exact_mod_cast Int.ceil_nonneg (by linarith [hx1 d hd])
      linarith
    calc (2 * (R d : ℝ) + 1) ^ n ≤ (5 * x d) ^ n := pow_le_pow_left₀ h0 h5 n
      _ = 5 ^ n * (κ ^ n * F ^ n / Ideal.absNorm d) := by rw [mul_pow, hxpow d hd0]
      _ ≤ 5 ^ n * (κ ^ n * N ^ n / Ideal.absNorm d) := by gcongr
      _ = M / Ideal.absNorm d := by rw [hM, mul_pow]; ring
  -- bad ideals
  let P : Ideal (𝓞 K) → Prop := fun d => ∃ hd : d ≠ ⊥,
    ∃ γ : Basis (Free.ChooseBasisIndex ℤ (𝓞 K)) ℤ (d * a : Ideal (𝓞 K)),
      NormLengthCompatible CK' γ ∧ ∀ j, distZ (dualPhase (Ideal.mul_le_right (I := d) (J := a))
        β γ θ j) * (2 * R d + 1) ≤ L'
  let T : Ideal (𝓞 K) → ℝ := fun d =>
    if P d then (2 * (R d : ℝ) + 1) ^ n else (2 * (R d : ℝ) + 1) ^ n / L'
  have hcard0 : ∀ d : Ideal (𝓞 K), d ≠ ⊥ → Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 K)) = n := by
    intro d hd
    obtain ⟨γ, -⟩ := hunif (d * a) (mul_ne_zero hd ha)
    rw [card_eq_finrank_Q γ (mul_ne_zero hd ha), hnK]
  -- Claim A: the per-ideal bound, uniform in `S`
  have hA_ : ∀ d ∈ I, ∀ S : Set (ι → ℝ), Convex ℝ S →
      ‖∑ v ∈ (boxPts N S 1 0).filter (fun v => pt β v ∈ d * a), eC (dot θ v)‖ ≤ T d := by
    intro d hd S hS
    obtain ⟨hd0, -, -⟩ := mem_idealsNormLe' hd
    obtain ⟨γ, hγ⟩ := hunif (d * a) (mul_ne_zero hd0 ha)
    have hc := hcard0 d hd0
    haveI : Nonempty (Free.ChooseBasisIndex ℤ (𝓞 K)) :=
      Fintype.card_pos_iff.mp (by rw [hc]; omega)
    have hR0 : 0 ≤ R d := Int.ceil_nonneg (by linarith [hx1 d hd])
    have hRb : ∀ v ∈ boxPts N S 1 0, ∀ h : pt β v ∈ d * a, ∀ j,
        |γ.equivFun ⟨pt β v, h⟩ j| ≤ R d := by
      intro v hv h j
      have h1 := abs_coord_le_of_nlc β γ (by linarith) (by linarith) hβ hγ
        (mul_ne_zero hd0 ha) N hNpos.le v (abs_le_floor_of_mem_boxPts hv) h j
      have h2 : |((γ.equivFun ⟨pt β v, h⟩ j : ℤ) : ℝ)| ≤ (R d : ℝ) := h1.trans (Int.le_ceil _)
      exact_mod_cast h2
    by_cases hP : P d
    · have := sublattice_le_trivial (Ideal.mul_le_right (I := d) (J := a)) β γ hS N (R d) hR0
        hRb θ
      simp only [T, if_pos hP]
      rwa [hc] at this
    · simp only [T, if_neg hP]
      have hex : ∃ j, L' < distZ (dualPhase (Ideal.mul_le_right (I := d) (J := a)) β γ θ j) *
          (2 * R d + 1) := by
        by_contra hno; push_neg at hno
        exact hP ⟨hd0, γ, hγ, hno⟩
      obtain ⟨j, hj⟩ := hex
      have := sublattice_le_good (Ideal.mul_le_right (I := d) (J := a)) β γ hS N (R d) hR0
        hRb θ L' hL'pos j hj
      rwa [hc] at this
  refine ⟨T, hA_, ?_⟩
  -- Claim B: approximants of bad ideals
  set E : ℝ := n * L' / F with hE
  have happrox : ∀ d ∈ I, P d → ∃ x' : ι → ℚ,
      (∀ v : ι → ℤ, pt β v ∈ d * a → ∃ z : ℤ, ∑ i, x' i * (v i : ℚ) = z) ∧
      ∀ i, |θ i - (x' i : ℝ)| ≤ E := by
    intro d hd hP
    obtain ⟨hd0, γ, hγ, hsmall⟩ := hP
    have hTpos : 0 < 2 * (R d : ℝ) + 1 := by
      have : (0 : ℝ) ≤ R d := by exact_mod_cast Int.ceil_nonneg (by linarith [hx1 d hd])
      linarith
    obtain ⟨x', hx'int, hx'⟩ := bad_approx ha hd0 β γ (by linarith) (by linarith) hβ hγ θ
      (L' / (2 * R d + 1)) (fun j => by rw [le_div_iff₀ hTpos]; exact hsmall j)
    refine ⟨x', hx'int, fun i => (hx' i).trans ?_⟩
    have hNd : (0 : ℝ) < Ideal.absNorm d := by exact_mod_cast absNorm_pos hd0
    have hρ := hρpos d hd0
    have hxle : x d ≤ 2 * (R d : ℝ) + 1 := le_two_ceil_add_one (by linarith [hx1 d hd])
    rw [hcard0 d hd0]
    have hκρ : 0 < CK * CK' * ρ d := by positivity
    calc (n : ℝ) * (CK * CK' * (Ideal.absNorm d : ℝ) * ρ d) * (L' / (2 * R d + 1)) /
          Ideal.absNorm d
        = n * (CK * CK' * ρ d) * (L' / (2 * R d + 1)) := by field_simp
      _ ≤ n * (CK * CK' * ρ d) * (L' / x d) := by
          gcongr
      _ = E := by
          simp only [hE, x]; field_simp
  -- separation
  have hsep : (∑ i, 2 * E * tvecConst β ha i) ^ finrank ℚ K <
      (ND * (U * U * NA))⁻¹ := by
    rw [← mul_sum, ← hsc_def, show finrank ℚ K = n from (card_eq_finrank_Q β ha).symm]
    have hEle : 2 * E ≤ 4 * n * L' / N := by
      have hnL : (0 : ℝ) ≤ n * L' := by positivity
      rw [hE, mul_div_assoc', div_le_div_iff₀ hFpos hNpos]
      nlinarith [mul_le_mul_of_nonneg_left hFlo hnL]
    have h1 : (2 * E * sc) ^ n ≤ (4 * n * L' * sc / N) ^ n := by
      apply pow_le_pow_left₀ (by positivity)
      calc 2 * E * sc ≤ 4 * n * L' / N * sc := by gcongr
        _ = 4 * n * L' * sc / N := by ring
    have h2 : (4 * n * L' * sc / N) ^ n * (ND * (U * U * NA)) ≤ C0 * ℓ⁻¹ := by
      have hUU : U * U ≤ N ^ n * (ℓ ^ (-(A + 2))) ^ n := by rw [← sq]; exact hUN
      calc (4 * n * L' * sc / N) ^ n * (ND * (U * U * NA))
          ≤ (4 * n * L' * sc / N) ^ n * (ND * (N ^ n * (ℓ ^ (-(A + 2))) ^ n * NA)) := by
            gcongr
        _ = C0 * (L' * ℓ ^ (-(A + 2))) ^ n := by
            rw [hC0_def, div_pow, mul_pow, mul_pow]
            field_simp
            ring
        _ = C0 * (ℓ⁻¹) ^ n := by rw [hL', rpow_succ_mul_neg hℓpos]
        _ ≤ C0 * ℓ⁻¹ := by
            gcongr
            exact pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ hℓ1) (by omega)
    have h3 : C0 * ℓ⁻¹ < 1 := by
      rw [← div_eq_mul_inv, div_lt_one hℓpos]; linarith
    have hpos : 0 < ND * (U * U * NA) := by positivity
    rw [← one_div, lt_div_iff₀ hpos]
    calc (2 * E * sc) ^ n * (ND * (U * U * NA))
        ≤ (4 * n * L' * sc / N) ^ n * (ND * (U * U * NA)) := by gcongr
      _ ≤ C0 * ℓ⁻¹ := h2
      _ < 1 := h3
  -- harmonic sum
  have hH : ∑ d ∈ I, ((Ideal.absNorm d : ℝ))⁻¹ ≤ CH * (1 + n) * ℓ := by
    refine (hharm U hU1).trans ?_
    have hlogU : 2 * Real.log U ≤ n * ℓ := by
      have h1 : U ^ 2 ≤ N ^ n := by
        calc U ^ 2 ≤ N ^ n * (ℓ ^ (-(A + 2))) ^ n := hUN
          _ ≤ N ^ n * 1 := by gcongr; exact pow_le_one₀ hlB0 hlB
          _ = N ^ n := mul_one _
      have h2 := Real.log_le_log (by positivity) h1
      rwa [Real.log_pow, Real.log_pow] at h2
    have hlogU0 : 0 ≤ Real.log U := Real.log_nonneg hU1
    have : 1 + Real.log U ≤ (1 + n) * ℓ := by
      have h3 : Real.log U ≤ n * ℓ := by linarith
      linarith [show (1 + (n : ℝ)) * ℓ = ℓ + n * ℓ by ring]
    calc CH * (1 + Real.log U) ≤ CH * ((1 + n) * ℓ) := by gcongr
      _ = CH * (1 + n) * ℓ := by ring
  have hHnn : 0 ≤ ∑ d ∈ I, ((Ideal.absNorm d : ℝ))⁻¹ := sum_nonneg fun _ _ => by positivity
  have hMnn : 0 ≤ M := by positivity
  have hfin : M * (CH * (1 + n) * ℓ) * (2 * L'⁻¹) ≤ Cfin * N ^ n * Real.log N ^ (-A) := by
    have h1 : ℓ * L'⁻¹ = ℓ ^ (-A) := by
      rw [hL', ← Real.rpow_neg hℓpos.le, mul_rpow_neg_succ hℓpos]
    calc M * (CH * (1 + n) * ℓ) * (2 * L'⁻¹) = 2 * (5 * κ) ^ n * CH * (1 + n) * N ^ n *
          (ℓ * L'⁻¹) := by rw [hM]; ring
      _ ≤ Cfin * N ^ n * Real.log N ^ (-A) := by rw [h1]
  -- Claim C: the sum
  have hgood : ∀ d ∈ I, ¬ P d → T d ≤ M / Ideal.absNorm d * L'⁻¹ := by
    intro d hd hP
    simp only [T, if_neg hP]
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hTbound d hd) (by positivity)
  rcases common_denominator ha β I (fun d hd => (mem_idealsNormLe' hd).1) U
      (fun d hd => (mem_idealsNormLe' hd).2.1) θ E P happrox hsep with hnone | ⟨q, hq0, hqmem, r, hr⟩
  · calc ∑ d ∈ I, T d ≤ ∑ d ∈ I, M / Ideal.absNorm d * L'⁻¹ :=
          sum_le_sum fun d hd => hgood d hd (hnone d hd)
      _ = M * (∑ d ∈ I, ((Ideal.absNorm d : ℝ))⁻¹) * L'⁻¹ := by
          simp only [div_eq_mul_inv, mul_sum, sum_mul]
      _ ≤ M * (CH * (1 + n) * ℓ) * L'⁻¹ := by gcongr
      _ ≤ M * (CH * (1 + n) * ℓ) * (2 * L'⁻¹) := by
          have : 0 ≤ M * (CH * (1 + n) * ℓ) :=
            mul_nonneg hMnn (mul_nonneg (mul_nonneg hCH.le (by linarith)) hℓpos.le)
          exact mul_le_mul_of_nonneg_left (by linarith [inv_pos.mpr hL'pos]) this
      _ ≤ _ := hfin
  · -- `N𝔮 > (log N)^B`
    have hq : ℓ ^ (A + 2) < Ideal.absNorm q := by
      by_contra hle; push_neg at hle
      apply hθ
      refine ⟨Ideal.absNorm q, ?_, hle, r, fun i => (hr i).trans ?_⟩
      · rw [Nat.one_le_iff_ne_zero, Ne, Ideal.absNorm_eq_zero_iff]; exact hq0
      · rw [hE, div_le_div_iff₀ hFpos hNpos]
        have h1 : ℓ ^ (A + 2) = ℓ * L' := by
          rw [hL', show A + 2 = 1 + (A + 1) by ring, Real.rpow_add hℓpos, Real.rpow_one]
        rw [h1]
        have : (n : ℝ) * N ≤ ℓ * (N / 2) := by nlinarith
        nlinarith
    have hqpos : (0 : ℝ) < Ideal.absNorm q := lt_trans (Real.rpow_pos_of_pos hℓpos _) hq
    have hqinv : ((Ideal.absNorm q : ℝ))⁻¹ ≤ L'⁻¹ := by
      apply inv_anti₀ hL'pos
      refine le_trans ?_ hq.le
      exact Real.rpow_le_rpow_of_exponent_le hℓ1 (by linarith)
    have hterm : ∀ d ∈ I, T d ≤ (if d ≤ q then M / Ideal.absNorm d else 0) +
        M / Ideal.absNorm d * L'⁻¹ := by
      intro d hd
      have hnn : 0 ≤ M / Ideal.absNorm d := by positivity
      by_cases hP : P d
      · have := hqmem d hd hP
        simp only [T, if_pos hP, if_pos this]
        have := hTbound d hd
        have : 0 ≤ M / Ideal.absNorm d * L'⁻¹ := by positivity
        linarith
      · have := hgood d hd hP
        split_ifs <;> linarith
    calc ∑ d ∈ I, T d ≤ ∑ d ∈ I, ((if d ≤ q then M / Ideal.absNorm d else 0) +
          M / Ideal.absNorm d * L'⁻¹) := sum_le_sum hterm
      _ = M * ∑ d ∈ I.filter (fun d => d ≤ q), ((Ideal.absNorm d : ℝ))⁻¹ +
          M * (∑ d ∈ I, ((Ideal.absNorm d : ℝ))⁻¹) * L'⁻¹ := by
          rw [sum_add_distrib, ← sum_filter]
          simp only [div_eq_mul_inv, mul_sum, sum_mul]
      _ ≤ M * (((Ideal.absNorm q : ℝ))⁻¹ * ∑ d ∈ I, ((Ideal.absNorm d : ℝ))⁻¹) +
          M * (∑ d ∈ I, ((Ideal.absNorm d : ℝ))⁻¹) * L'⁻¹ := by
          gcongr
          exact sum_multiples_le hq0 hU0
      _ ≤ M * (L'⁻¹ * ∑ d ∈ I, ((Ideal.absNorm d : ℝ))⁻¹) +
          M * (∑ d ∈ I, ((Ideal.absNorm d : ℝ))⁻¹) * L'⁻¹ := by gcongr
      _ = M * (∑ d ∈ I, ((Ideal.absNorm d : ℝ))⁻¹) * (2 * L'⁻¹) := by ring
      _ ≤ M * (CH * (1 + n) * ℓ) * (2 * L'⁻¹) := by gcongr
      _ ≤ _ := hfin

end ManinKP.Kai
