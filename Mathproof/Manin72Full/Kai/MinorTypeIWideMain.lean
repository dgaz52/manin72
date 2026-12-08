module

public import Mathproof.Manin72Full.Kai.MinorTypeIWide

@[expose] public section

/-! # F12: `typeICountWide : TypeICountWide` (Type I count, range `U² ≤ N^n (log N)^c`)

Same per-ideal majorant `T` as K3's `typeICountHalf`. The only change is the sum over bad ideals:
`bad_harmonic_le` (several approximants, each with its own denominator ideal) replaces
`common_denominator` (one approximant).

Constants: `m = ⌈c⌉₊`, `G = A + 1 + m`, `B = G n + A + 1`, separation `s = 1/(N (log N)^m C₁)`,
`E = n (log N)^{A+1}/⌊N⌋`, so `(2E/s+1)^n ≤ (5 n C₁)^n (log N)^{G n}`.
-/

namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField Module Finset

set_option maxHeartbeats 4000000 in
theorem typeICountWide : TypeICountWide := by
  intro K _ _ ι _ _ CK hCK a ha β hβ A hA c hc
  classical
  set n := Fintype.card ι with hn_def
  have hnK : n = finrank ℚ K := card_eq_finrank_Q β ha
  have hn1 : 1 ≤ n := by rw [hnK]; exact Module.finrank_pos
  have hn0 : n ≠ 0 := by omega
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
  -- constants
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈c⌉₊ := ⟨_, rfl⟩
  have hcm : c ≤ (m : ℝ) := by rw [hm]; exact Nat.le_ceil c
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = A + 1 + m := ⟨_, rfl⟩
  have hG1 : 1 ≤ G := by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = G * n + A + 1 := ⟨_, rfl⟩
  have hGn : 1 ≤ G * n := by nlinarith
  have hBA : A + 2 ≤ B := by linarith
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = ND * NA + 1 := ⟨_, rfl⟩
  have hD1 : 1 ≤ D := by
    have : 0 ≤ ND * NA := by positivity
    linarith
  obtain ⟨C1, hC1⟩ : ∃ C1 : ℝ, C1 = (sc + 1) * D := ⟨_, rfl⟩
  have hC11 : 1 ≤ C1 := by rw [hC1]; nlinarith
  have hC1pos : 0 < C1 := by linarith
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℝ, K0 = (((m + 1 : ℕ) : ℝ)) ^ (m + 1) := ⟨_, rfl⟩
  have hK0pos : 0 < K0 := by rw [hK0]; positivity
  obtain ⟨C2, hC2⟩ : ∃ C2 : ℝ, C2 = (5 * n * C1) ^ n := ⟨_, rfl⟩
  have hC2nn : 0 ≤ C2 := by rw [hC2]; positivity
  obtain ⟨Cfin, hCfin⟩ : ∃ Cfin : ℝ, Cfin = (5 * κ) ^ n * (CH * (2 + n)) * (C2 + 1) :=
    ⟨_, rfl⟩
  have hCfin0 : 0 ≤ Cfin := by rw [hCfin]; positivity
  refine ⟨B, Cfin, Real.exp (2 * n + 4 * K0 + 1) + 3, by linarith, ?_⟩
  intro N hN U hU θ hθ
  have hN3 : 3 ≤ N := by have := Real.exp_pos (2 * n + 4 * K0 + 1); linarith
  have hNpos : 0 < N := by linarith
  set ℓ := Real.log N with hℓ
  have hℓbig : 2 * n + 4 * K0 + 1 ≤ ℓ := by
    rw [hℓ, Real.le_log_iff_exp_le hNpos]; linarith
  have hℓ1 : 1 ≤ ℓ := by linarith
  have hℓpos : 0 < ℓ := by linarith
  set L' := ℓ ^ (A + 1) with hL'
  have hL'pos : 0 < L' := Real.rpow_pos_of_pos hℓpos _
  set F : ℝ := (⌊N⌋ : ℝ) with hF
  have hFlo : N / 2 ≤ F := by have := Int.sub_one_lt_floor N; linarith
  have hFhi : F ≤ N := Int.floor_le N
  have hFpos : 0 < F := by linarith
  have hℓm1 : 1 ≤ ℓ ^ m := one_le_pow₀ hℓ1
  have hℓmpos : 0 < ℓ ^ m := by linarith
  -- `(log N)^m ≤ N/4`
  have hℓmN : 4 * ℓ ^ m ≤ N := by
    have hlog := log_pow_le_mul (m + 1) (Nat.succ_pos m) hNpos hℓpos.le
    rw [← hℓ, ← hK0, pow_succ] at hlog
    have h1 : ℓ ^ m * (4 * K0) ≤ ℓ ^ m * ℓ :=
      mul_le_mul_of_nonneg_left (by linarith) hℓmpos.le
    have h2 : K0 * (4 * ℓ ^ m) ≤ K0 * N := by linarith
    exact le_of_mul_le_mul_left h2 hK0pos
  set I := idealsNormLe K U with hI_def
  -- empty case
  by_cases hIe : I = ∅
  · refine ⟨fun _ => 0, fun d hd => by rw [hIe] at hd; simp at hd, ?_⟩
    rw [sum_const_zero]
    have : 0 ≤ Real.log N ^ (-A) := (Real.rpow_pos_of_pos hℓpos _).le
    positivity
  obtain ⟨d00, hd00⟩ := nonempty_iff_ne_empty.mpr hIe
  have hU1 : 1 ≤ U := (mem_idealsNormLe' hd00).2.2
  have hU0 : 0 ≤ U := by linarith
  -- the range, with a natural-number log power
  have hUN : U ^ 2 ≤ N ^ n * ℓ ^ m := by
    refine hU.trans ?_
    have : ℓ ^ c ≤ ℓ ^ m := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hℓ1 hcm
    gcongr
  have hNlF : N * ℓ ^ m ≤ F ^ 2 := by
    have h1 : (N / 2) * (N / 2) ≤ F * F := mul_le_mul hFlo hFlo (by linarith) hFpos.le
    have h2 : N * ℓ ^ m ≤ N * (N / 4) := mul_le_mul_of_nonneg_left (by linarith) hNpos.le
    nlinarith
  have hUF : U ≤ F ^ n := by
    have h1 : U ^ 2 ≤ (F ^ n) ^ 2 := by
      calc U ^ 2 ≤ N ^ n * ℓ ^ m := hUN
        _ ≤ N ^ n * (ℓ ^ m) ^ n := by gcongr; exact le_self_pow₀ hℓm1 hn0
        _ = (N * ℓ ^ m) ^ n := by rw [mul_pow]
        _ ≤ (F ^ 2) ^ n := by gcongr
        _ = (F ^ n) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
    exact (pow_le_pow_iff_left₀ hU0 (by positivity) two_ne_zero).mp h1
  -- per-ideal data
  let ρ : Ideal (𝓞 K) → ℝ := fun d => (Ideal.absNorm a : ℝ) ^ ((1 : ℝ) / finrank ℚ K) /
    (Ideal.absNorm (d * a) : ℝ) ^ ((1 : ℝ) / finrank ℚ K)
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
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  have happrox : ∀ d ∈ I.filter P, ∃ x' : ι → ℚ,
      (∀ v : ι → ℤ, pt β v ∈ d * a → ∃ z : ℤ, ∑ i, x' i * (v i : ℚ) = z) ∧
      ∀ i, |θ i - (x' i : ℝ)| ≤ E := by
    intro d hdP
    obtain ⟨hd, hP⟩ := mem_filter.mp hdP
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
  -- separation scale
  obtain ⟨s, hs_def⟩ : ∃ s : ℝ, s = 1 / (N * ℓ ^ m * C1) := ⟨_, rfl⟩
  have hspos : 0 < s := by rw [hs_def]; positivity
  have hsep : (∑ i, s * tvecConst β ha i) ^ finrank ℚ K < (ND * (U * U * NA))⁻¹ := by
    rw [← mul_sum, ← hsc_def, ← hnK]
    have hW : 0 < N * ℓ ^ m * D := by positivity
    have hssc : s * sc ≤ 1 / (N * ℓ ^ m * D) := by
      rw [hs_def, hC1, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) hW]
      nlinarith
    have h1 : (s * sc) ^ n ≤ 1 / (N ^ n * ℓ ^ m * D) := by
      calc (s * sc) ^ n ≤ (1 / (N * ℓ ^ m * D)) ^ n :=
            pow_le_pow_left₀ (by positivity) hssc n
        _ = (N ^ n * (ℓ ^ m) ^ n * D ^ n)⁻¹ := by rw [one_div, inv_pow, mul_pow, mul_pow]
        _ ≤ (N ^ n * ℓ ^ m * D)⁻¹ := by
            apply inv_anti₀ (by positivity)
            have h2 : ℓ ^ m ≤ (ℓ ^ m) ^ n := le_self_pow₀ hℓm1 hn0
            have h3 : D ≤ D ^ n := le_self_pow₀ hD1 hn0
            gcongr
        _ = 1 / (N ^ n * ℓ ^ m * D) := by rw [one_div]
    have hpos : 0 < ND * (U * U * NA) := by positivity
    have h4 : ND * (U * U * NA) < N ^ n * ℓ ^ m * D := by
      have hUU : U * U ≤ N ^ n * ℓ ^ m := by rw [← sq]; exact hUN
      have hP0 : 0 < N ^ n * ℓ ^ m := by positivity
      calc ND * (U * U * NA) ≤ ND * (N ^ n * ℓ ^ m * NA) := by gcongr
        _ = N ^ n * ℓ ^ m * (ND * NA) := by ring
        _ < N ^ n * ℓ ^ m * D := by
            apply mul_lt_mul_of_pos_left _ hP0
            rw [hD]; linarith
    refine lt_of_le_of_lt h1 ?_
    rw [← one_div]
    exact one_div_lt_one_div_of_lt hpos h4
  -- every rational point within `E` of `θ` has denominator ideal of norm `≥ (log N)^B`
  have hℓL : ℓ * L' ≤ ℓ ^ B := by
    have h1 : ℓ * L' = ℓ ^ (A + 2) := by
      rw [hL', show A + 2 = 1 + (A + 1) by ring, Real.rpow_add hℓpos 1 (A + 1), Real.rpow_one]
    rw [h1]
    exact Real.rpow_le_rpow_of_exponent_le hℓ1 hBA
  have hQpos : 0 < ℓ ^ B := Real.rpow_pos_of_pos hℓpos _
  have hQle : ∀ q : Ideal (𝓞 K), q ≠ ⊥ →
      (∃ r : ι → ℤ, ∀ i, |θ i - (r i : ℝ) / Ideal.absNorm q| ≤ E) →
      ℓ ^ B ≤ Ideal.absNorm q := by
    intro q hq0 hr
    obtain ⟨r, hr⟩ := hr
    by_contra hlt
    push_neg at hlt
    apply hθ
    refine ⟨Ideal.absNorm q, ?_, hlt.le, r, fun i => (hr i).trans ?_⟩
    · rw [Nat.one_le_iff_ne_zero, Ne, Ideal.absNorm_eq_zero_iff]; exact hq0
    · rw [hE, div_le_div_iff₀ hFpos hNpos]
      have h2 : (n : ℝ) * N ≤ ℓ * (N / 2) := by nlinarith
      calc (n : ℝ) * L' * N = L' * (n * N) := by ring
        _ ≤ L' * (ℓ * (N / 2)) := mul_le_mul_of_nonneg_left h2 hL'pos.le
        _ = ℓ * L' * (N / 2) := by ring
        _ ≤ ℓ ^ B * F := mul_le_mul hℓL hFlo (by linarith) hQpos.le
  -- the harmonic sum over bad ideals
  have hbad := bad_harmonic_le ha β hU0 θ hE0 hspos hQpos (I.filter P) (filter_subset _ _)
    happrox hsep hQle
  -- the number of approximants
  have hLG : L' * ℓ ^ m = ℓ ^ G := by
    rw [hL', hG, Real.rpow_add hℓpos (A + 1) (m : ℝ), Real.rpow_natCast]
  have hℓG1 : 1 ≤ ℓ ^ G := Real.one_le_rpow hℓ1 (by linarith)
  have hcnt : (2 * E / s + 1) ^ n ≤ C2 * ℓ ^ (G * n) := by
    have h1 : 2 * E / s = (2 * n * L' * ℓ ^ m * C1) * (N / F) := by
      rw [hs_def, hE]; field_simp
    have h2 : N / F ≤ 2 := by rw [div_le_iff₀ hFpos]; linarith
    have h3 : 2 * E / s ≤ 4 * n * C1 * ℓ ^ G := by
      rw [h1]
      calc (2 * n * L' * ℓ ^ m * C1) * (N / F) ≤ (2 * n * L' * ℓ ^ m * C1) * 2 :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 4 * n * C1 * (L' * ℓ ^ m) := by ring
        _ = 4 * n * C1 * ℓ ^ G := by rw [hLG]
    have h4 : 1 ≤ n * C1 * ℓ ^ G := by
      have : 1 ≤ (n : ℝ) * C1 := by nlinarith
      nlinarith
    have h5 : 2 * E / s + 1 ≤ 5 * n * C1 * ℓ ^ G := by linarith
    have h6 : 0 ≤ 2 * E / s + 1 := by
      have : 0 ≤ 2 * E / s := by positivity
      linarith
    calc (2 * E / s + 1) ^ n ≤ (5 * n * C1 * ℓ ^ G) ^ n := pow_le_pow_left₀ h6 h5 n
      _ = C2 * ℓ ^ (G * n) := by
          rw [mul_pow, hC2, Real.rpow_mul_natCast hℓpos.le]
  -- harmonic sum
  have hH : ∑ d ∈ I, ((Ideal.absNorm d : ℝ))⁻¹ ≤ CH * (2 + n) * ℓ := by
    refine (hharm U hU1).trans ?_
    have hlogU : 2 * Real.log U ≤ (n + 1 : ℕ) * ℓ := by
      have h1 : U ^ 2 ≤ N ^ (n + 1) := by
        calc U ^ 2 ≤ N ^ n * ℓ ^ m := hUN
          _ ≤ N ^ n * N := by gcongr; linarith
          _ = N ^ (n + 1) := (pow_succ N n).symm
      have h2 := Real.log_le_log (by positivity) h1
      rwa [Real.log_pow, Real.log_pow] at h2
    have hlogU0 : 0 ≤ Real.log U := Real.log_nonneg hU1
    have : 1 + Real.log U ≤ (2 + n) * ℓ := by
      push_cast at hlogU
      have h3 : Real.log U ≤ (n + 1) * ℓ := by linarith
      linarith [show (2 + (n : ℝ)) * ℓ = ℓ + (n + 1) * ℓ by ring]
    calc CH * (1 + Real.log U) ≤ CH * ((2 + n) * ℓ) := by gcongr
      _ = CH * (2 + n) * ℓ := by ring
  set Hs : ℝ := ∑ d ∈ I, ((Ideal.absNorm d : ℝ))⁻¹ with hHs
  have hHnn : 0 ≤ Hs := sum_nonneg fun _ _ => by positivity
  have hMnn : 0 ≤ M := by positivity
  have hQinv : 0 ≤ (ℓ ^ B)⁻¹ := (inv_pos.mpr hQpos).le
  -- exponents
  have hexp1 : ℓ * ℓ ^ (G * n) * (ℓ ^ B)⁻¹ = ℓ ^ (-A) := by
    calc ℓ * ℓ ^ (G * n) * (ℓ ^ B)⁻¹ = ℓ ^ (1 : ℝ) * ℓ ^ (G * n) * ℓ ^ (-B) := by
          rw [Real.rpow_one, Real.rpow_neg hℓpos.le]
      _ = ℓ ^ ((1 : ℝ) + G * n + -B) := by rw [Real.rpow_add hℓpos, Real.rpow_add hℓpos]
      _ = ℓ ^ (-A) := by congr 1; rw [hB]; ring
  have hexp2 : ℓ * L'⁻¹ = ℓ ^ (-A) := by
    rw [hL', ← Real.rpow_neg hℓpos.le, mul_rpow_neg_succ hℓpos]
  -- Claim C: the sum
  have hterm : ∀ d ∈ I, T d ≤ (if P d then M * ((Ideal.absNorm d : ℝ))⁻¹ else 0) +
      M * ((Ideal.absNorm d : ℝ))⁻¹ * L'⁻¹ := by
    intro d hd
    have hnn : 0 ≤ M * ((Ideal.absNorm d : ℝ))⁻¹ := by positivity
    have hb := hTbound d hd
    rw [div_eq_mul_inv] at hb
    by_cases hP : P d
    · simp only [T, if_pos hP]
      have : 0 ≤ M * ((Ideal.absNorm d : ℝ))⁻¹ * L'⁻¹ := by positivity
      linarith
    · simp only [T, if_neg hP]
      rw [div_eq_mul_inv]
      have := mul_le_mul_of_nonneg_right hb (inv_pos.mpr hL'pos).le
      linarith
  calc ∑ d ∈ I, T d ≤ ∑ d ∈ I, ((if P d then M * ((Ideal.absNorm d : ℝ))⁻¹ else 0) +
        M * ((Ideal.absNorm d : ℝ))⁻¹ * L'⁻¹) := sum_le_sum hterm
    _ = M * ∑ d ∈ I.filter P, ((Ideal.absNorm d : ℝ))⁻¹ + M * Hs * L'⁻¹ := by
        rw [sum_add_distrib, ← sum_filter, hHs]
        simp only [mul_sum, sum_mul]
    _ ≤ M * ((2 * E / s + 1) ^ n * ((ℓ ^ B)⁻¹ * Hs)) + M * Hs * L'⁻¹ := by
        gcongr
    _ ≤ M * (C2 * ℓ ^ (G * n) * ((ℓ ^ B)⁻¹ * Hs)) + M * Hs * L'⁻¹ := by
        have : 0 ≤ (ℓ ^ B)⁻¹ * Hs := mul_nonneg hQinv hHnn
        gcongr
    _ = M * Hs * (C2 * (ℓ ^ (G * n) * (ℓ ^ B)⁻¹) + L'⁻¹) := by ring
    _ ≤ M * (CH * (2 + n) * ℓ) * (C2 * (ℓ ^ (G * n) * (ℓ ^ B)⁻¹) + L'⁻¹) := by
        have h1 : 0 ≤ ℓ ^ (G * n) := (Real.rpow_pos_of_pos hℓpos _).le
        have h2 : 0 ≤ L'⁻¹ := (inv_pos.mpr hL'pos).le
        have h3 : 0 ≤ C2 * (ℓ ^ (G * n) * (ℓ ^ B)⁻¹) + L'⁻¹ := by positivity
        gcongr
    _ = M * (CH * (2 + n)) * (C2 * (ℓ * ℓ ^ (G * n) * (ℓ ^ B)⁻¹) + ℓ * L'⁻¹) := by ring
    _ = M * (CH * (2 + n)) * (C2 * ℓ ^ (-A) + ℓ ^ (-A)) := by rw [hexp1, hexp2]
    _ = Cfin * N ^ n * Real.log N ^ (-A) := by rw [hM, hCfin]; ring

end ManinKP.Kai
