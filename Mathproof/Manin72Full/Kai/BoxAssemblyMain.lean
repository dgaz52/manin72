module

public import Mathlib
public import Mathproof.Manin72Full.Kai.BoxAssemblyCore
public import Mathproof.Manin72Full.Kai.BoxMainGen

@[expose] public section

/-! # F18 (box PNT, Step B): `CellSumError → BoxPNTError`

Parameters, for `ℓ = log N`: `M = ⌈ℓ^(A+1)⌉`, `t = N / ℓ^(A+1)`, windows from `Y₀ = t^n`,
cell estimate used with exponent `A₁ = A + (A+1)(d+1)` (`d = r₂ + r`) and range exponent
`B₁ = B + A + 2`.

* `rpow_bound_aux`, `term1_arith`, `term2_arith`: the real-variable inequalities.
* `lam_le_log_box`: `Λ^a ≤ C log N` on the box (from `NormLengthCompatible`).
* `boxPNTError_of_cellSum : CellSumError → BoxPNTError`.
-/

namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField NumberField.Units NumberField.InfinitePlace
  NumberField.mixedEmbedding Finset MeasureTheory Module Filter Asymptotics

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `c x^a ≤ L₁^(a+b)` when `x ≤ 2 L₁`, `b ≥ 1`, `c 2^a ≤ L₁`. -/
lemma rpow_bound_aux {x L₁ a b c : ℝ} (ha : 0 ≤ a) (hb : 1 ≤ b) (hc : 0 ≤ c) (hx : 0 ≤ x)
    (hL : x ≤ 2 * L₁) (hL1 : 1 ≤ L₁) (hbig : c * 2 ^ a ≤ L₁) : c * x ^ a ≤ L₁ ^ (a + b) := by
  have hL0 : 0 < L₁ := by linarith
  have h1 : x ^ a ≤ 2 ^ a * L₁ ^ a := by
    rw [← Real.mul_rpow (by norm_num) hL0.le]
    exact Real.rpow_le_rpow hx hL ha
  have h2 : L₁ ≤ L₁ ^ b := Real.self_le_rpow_of_one_le hL1 hb
  have hLa : 0 ≤ L₁ ^ a := Real.rpow_nonneg hL0.le a
  calc c * x ^ a ≤ c * (2 ^ a * L₁ ^ a) := mul_le_mul_of_nonneg_left h1 hc
    _ = (c * 2 ^ a) * L₁ ^ a := by ring
    _ ≤ L₁ ^ b * L₁ ^ a := mul_le_mul_of_nonneg_right (hbig.trans h2) hLa
    _ = L₁ ^ (a + b) := by rw [Real.rpow_add hL0]; ring

/-- The cell-error term. -/
lemma term1_arith {x A : ℝ} (d : ℕ) {Mr : ℝ} (hx : 1 ≤ x) (hM0 : 0 ≤ Mr)
    (hM : Mr ≤ 2 * x ^ (A + 1)) :
    (x / 2) ^ (-(A + (A + 1) * ((d : ℝ) + 1))) * Mr ^ (d + 1) ≤
      2 ^ (A + (A + 1) * ((d : ℝ) + 1)) * 2 ^ (d + 1) * x ^ (-A) := by
  have hx0 : 0 < x := by linarith
  have h1 : Mr ^ (d + 1) ≤ 2 ^ (d + 1) * x ^ ((A + 1) * ((d : ℝ) + 1)) := by
    calc Mr ^ (d + 1) ≤ (2 * x ^ (A + 1)) ^ (d + 1) := pow_le_pow_left₀ hM0 hM _
      _ = 2 ^ (d + 1) * (x ^ (A + 1)) ^ (d + 1) := mul_pow _ _ _
      _ = 2 ^ (d + 1) * x ^ ((A + 1) * ((d : ℝ) + 1)) := by
          rw [Real.rpow_mul hx0.le, ← Real.rpow_natCast (x ^ (A + 1)) (d + 1)]
          push_cast
          rfl
  have h2 : (x / 2) ^ (-(A + (A + 1) * ((d : ℝ) + 1))) =
      2 ^ (A + (A + 1) * ((d : ℝ) + 1)) * x ^ (-(A + (A + 1) * ((d : ℝ) + 1))) := by
    rw [Real.div_rpow hx0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      div_inv_eq_mul, mul_comm]
  have h3 : x ^ (-(A + (A + 1) * ((d : ℝ) + 1))) * x ^ ((A + 1) * ((d : ℝ) + 1)) = x ^ (-A) := by
    rw [← Real.rpow_add hx0]
    congr 1
    ring
  have h4 : 0 ≤ 2 ^ (A + (A + 1) * ((d : ℝ) + 1)) * x ^ (-(A + (A + 1) * ((d : ℝ) + 1))) :=
    mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hx0.le _)
  calc (x / 2) ^ (-(A + (A + 1) * ((d : ℝ) + 1))) * Mr ^ (d + 1)
      ≤ (2 ^ (A + (A + 1) * ((d : ℝ) + 1)) * x ^ (-(A + (A + 1) * ((d : ℝ) + 1)))) *
          (2 ^ (d + 1) * x ^ ((A + 1) * ((d : ℝ) + 1))) := by
        rw [h2]
        exact mul_le_mul_of_nonneg_left h1 h4
    _ = 2 ^ (A + (A + 1) * ((d : ℝ) + 1)) * 2 ^ (d + 1) *
          (x ^ (-(A + (A + 1) * ((d : ℝ) + 1))) * x ^ ((A + 1) * ((d : ℝ) + 1))) := by ring
    _ = 2 ^ (A + (A + 1) * ((d : ℝ) + 1)) * 2 ^ (d + 1) * x ^ (-A) := by rw [h3]

/-- The exceptional terms. -/
lemma term2_arith {x A N t Mr CL : ℝ} (n : ℕ) (hn : 1 ≤ n) (hx : 1 ≤ x)
    (hN : 0 < N) (ht : t = N / x ^ (A + 1)) (ht1 : 1 ≤ t) (hM : x ^ (A + 1) ≤ Mr)
    (hCL : 0 ≤ CL) :
    (CL * x + 1) * ((t + 1) * N ^ (n - 1) + N ^ n / Mr) ≤ 3 * (CL + 1) * N ^ n * x ^ (-A) := by
  have hx0 : 0 < x := by linarith
  have hxA : 0 < x ^ (A + 1) := Real.rpow_pos_of_pos hx0 _
  have hNn : N * N ^ (n - 1) = N ^ n := by
    rw [← pow_succ']
    congr 1
    omega
  have hP0 : 0 ≤ N ^ (n - 1) := by positivity
  have hNn0 : 0 ≤ N ^ n := by positivity
  have htP : t * N ^ (n - 1) = N ^ n / x ^ (A + 1) := by
    rw [ht, div_mul_eq_mul_div, hNn]
  have h1 : (t + 1) * N ^ (n - 1) ≤ 2 * (N ^ n / x ^ (A + 1)) := by
    have hP : N ^ (n - 1) ≤ t * N ^ (n - 1) := le_mul_of_one_le_left hP0 ht1
    have e : (t + 1) * N ^ (n - 1) = t * N ^ (n - 1) + N ^ (n - 1) := by ring
    rw [e]
    linarith
  have h2 : N ^ n / Mr ≤ N ^ n / x ^ (A + 1) := div_le_div_of_nonneg_left hNn0 hxA hM
  have h3 : (t + 1) * N ^ (n - 1) + N ^ n / Mr ≤ 3 * (N ^ n / x ^ (A + 1)) := by linarith
  have h4 : CL * x + 1 ≤ (CL + 1) * x := by nlinarith
  have h5 : x / x ^ (A + 1) = x ^ (-A) := by
    rw [Real.rpow_add hx0, Real.rpow_one, Real.rpow_neg hx0.le]
    have : x ^ A ≠ 0 := (Real.rpow_pos_of_pos hx0 _).ne'
    field_simp
  have h6 : 0 ≤ N ^ n / x ^ (A + 1) := by positivity
  calc (CL * x + 1) * ((t + 1) * N ^ (n - 1) + N ^ n / Mr)
      ≤ ((CL + 1) * x) * (3 * (N ^ n / x ^ (A + 1))) :=
        mul_le_mul h4 h3 (by
          have hMr0 : 0 < Mr := lt_of_lt_of_le hxA hM
          have ht0 : 0 ≤ t := by linarith
          positivity) (by positivity)
    _ = 3 * (CL + 1) * N ^ n * (x / x ^ (A + 1)) := by ring
    _ = 3 * (CL + 1) * N ^ n * x ^ (-A) := by rw [h5]

/-- `Λ^a ≤ C log N` on the box `[-N, N]^ι`. -/
theorem lam_le_log_box {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) (CK : ℝ) (hCK : 1 < CK)
    (hβ : NormLengthCompatible CK β) :
    ∃ CL : ℝ, 0 ≤ CL ∧ ∀ N : ℝ, Real.exp 1 ≤ N → ∀ v ∈ (boxZ N : Finset (ι → ℤ)),
      lam β v ≤ CL * Real.log N := by
  set nK := finrank ℚ K with hnK
  set c1 := CK * (Ideal.absNorm a : ℝ) ^ ((1 : ℝ) / nK) with hc1def
  have ha1 : (1 : ℝ) ≤ Ideal.absNorm a := by
    have : Ideal.absNorm a ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
    exact_mod_cast Nat.one_le_iff_ne_zero.2 this
  have hc1 : 1 ≤ c1 := by
    have : (1 : ℝ) ≤ (Ideal.absNorm a : ℝ) ^ ((1 : ℝ) / nK) :=
      Real.one_le_rpow ha1 (by positivity)
    nlinarith
  have hc10 : 0 < c1 := lt_of_lt_of_le one_pos hc1
  have hlc : 0 ≤ Real.log c1 := Real.log_nonneg hc1
  refine ⟨nK * (Real.log c1 + 1), by positivity, fun N hN v hv => ?_⟩
  have hN1 : 1 ≤ N := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hN
  have hN0 : 0 < N := by linarith
  have hℓ1 : 1 ≤ Real.log N := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hN
  have hR : canNorm ((pt β v : 𝓞 K) : K) ≤ c1 * N :=
    canNorm_pt_le β CK hβ hCK N (by linarith) v hv
  have hA := absNorm_span_le' (pt β v) (c1 * N) hR
  have hpos : 0 < c1 * N := mul_pos hc10 hN0
  have h1 : lam β v ≤ Real.log ((c1 * N) ^ nK) := by
    refine (vonMangoldtA_le_log ha (pt β v)).trans ?_
    rcases (Nat.eq_zero_or_pos (Ideal.absNorm (Ideal.span {pt β v}))) with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact Real.log_nonneg (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hc1 hN1))
    · exact Real.log_le_log (by exact_mod_cast h0) hA
  rw [Real.log_pow, Real.log_mul hc10.ne' hN0.ne'] at h1
  have h2 : Real.log c1 + Real.log N ≤ (Real.log c1 + 1) * Real.log N := by nlinarith
  calc lam β v ≤ nK * (Real.log c1 + Real.log N) := h1
    _ ≤ nK * ((Real.log c1 + 1) * Real.log N) :=
        mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    _ = nK * (Real.log c1 + 1) * Real.log N := by ring

set_option maxHeartbeats 1600000 in
/-- **Step B: the box prime number theorem from the per-cell estimate.** -/
theorem boxPNTError_of_cellSum (hC : CellSumError) : BoxPNTError := by
  intro K _ _ ι _ _ CK hCK a ha β hβ A B hA hB
  classical
  set d : ℕ := nrComplexPlaces K + rank K with hd
  set A₁ : ℝ := A + (A + 1) * ((d : ℝ) + 1) with hA₁
  set B₁ : ℝ := B + (A + 2) with hB₁
  have hA₁1 : 1 < A₁ := by
    rw [hA₁]
    have : 0 ≤ (A + 1) * ((d : ℝ) + 1) := by positivity
    linarith
  have hB₁0 : 0 < B₁ := by rw [hB₁]; linarith
  obtain ⟨Cc, Xc, hcellE⟩ := hC K a ha β A₁ B₁ hA₁1 hB₁0
  obtain ⟨c₀, C₃, Cg, hc₀, hC₃, hCg, hcore⟩ := box_sum_cells_bound ha β
  obtain ⟨CL, hCL, hlam⟩ := lam_le_log_box ha β CK hCK hβ
  have hn1 : 1 ≤ Fintype.card ι := by
    rw [BoxAsm.card_eq_finrank ha β]
    exact Module.finrank_pos
  -- eventual conditions
  have hE2 : ∀ᶠ N : ℝ in atTop, Real.log N ^ (A + 1) ≤ N ^ ((1 : ℝ) / 2) := by
    have h := (isLittleO_log_rpow_rpow_atTop (A + 1) (by norm_num : (0 : ℝ) < 1 / 2)).bound
      one_pos
    filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with N hN hN0
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hN0.le _)] at hN
    exact (le_abs_self _).trans hN
  have hE6 : ∀ᶠ N : ℝ in atTop,
      Real.log N ^ B ≤ Real.exp (Real.log N ^ ((1 : ℝ) / 100)) := by
    have h0 := (isLittleO_rpow_exp_atTop (100 * B)).bound one_pos
    have htend : Tendsto (fun N : ℝ => Real.log N ^ ((1 : ℝ) / 100)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).comp Real.tendsto_log_atTop
    filter_upwards [htend.eventually h0, eventually_ge_atTop (1 : ℝ)] with N hN hN1
    have hℓ0 : 0 ≤ Real.log N := Real.log_nonneg hN1
    have e : (Real.log N ^ ((1 : ℝ) / 100)) ^ (100 * B) = Real.log N ^ B := by
      rw [← Real.rpow_mul hℓ0]
      congr 1
      ring
    rw [e, one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hN
    exact (le_abs_self _).trans hN
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 (hE2.and hE6)
  set ℓ₀ : ℝ := max (max 2 (polarConst K)) (max (2 * 2 ^ B) (2 * (2 * 2 ^ (A + 1)))) with hℓ₀
  set w₀ : ℝ := max (max Xc 1) (2 / C₃) with hw₀
  refine ⟨c₀ * |Cc| * 2 ^ A₁ * 2 ^ (d + 1) + Cg * (3 * (CL + 1)),
    max N₁ (max (Real.exp ℓ₀) (w₀ ^ 2)), ?_⟩
  intro N hN Q hQ1 hQ2 S hS hSN q hq hqB c
  have hN1' : N₁ ≤ N := (le_max_left _ _).trans hN
  have hNexp : Real.exp ℓ₀ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hNw : w₀ ^ 2 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  obtain ⟨hlogs, hexp⟩ := hN₁ N hN1'
  have hNpos : 0 < N := lt_of_lt_of_le (Real.exp_pos _) hNexp
  have hℓ₀2 : 2 ≤ ℓ₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hℓ₀le : ℓ₀ ≤ Real.log N := (Real.le_log_iff_exp_le hNpos).2 hNexp
  have hℓ2 : 2 ≤ Real.log N := hℓ₀2.trans hℓ₀le
  have hℓpc : polarConst K ≤ Real.log N :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans hℓ₀le
  have hℓB : 2 * 2 ^ B ≤ Real.log N :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hℓ₀le
  have hℓA : 2 * (2 * 2 ^ (A + 1)) ≤ Real.log N :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hℓ₀le
  have hℓ1 : 1 ≤ Real.log N := by linarith
  have hℓ0 : 0 < Real.log N := by linarith
  have hw0 : 1 ≤ w₀ := (le_max_right _ _).trans (le_max_left _ _)
  -- the square root of `N`
  have hrNsq : N ^ ((1 : ℝ) / 2) * N ^ ((1 : ℝ) / 2) = N := by
    rw [← Real.rpow_add hNpos]
    norm_num
  have hrN0 : 0 < N ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hNpos _
  have hw_le : w₀ ≤ N ^ ((1 : ℝ) / 2) := by
    by_contra h
    have h' : N ^ ((1 : ℝ) / 2) < w₀ := not_le.1 h
    have h3 := mul_lt_mul'' h' h' hrN0.le hrN0.le
    rw [hrNsq] at h3
    have h4 : w₀ ^ 2 = w₀ * w₀ := sq w₀
    linarith
  have hXc : Xc ≤ N ^ ((1 : ℝ) / 2) := ((le_max_left _ _).trans (le_max_left _ _)).trans hw_le
  have hrN1 : 1 ≤ N ^ ((1 : ℝ) / 2) := hw0.trans hw_le
  have hC₃r : 2 / C₃ ≤ N ^ ((1 : ℝ) / 2) := (le_max_right _ _).trans hw_le
  have hN1 : 1 ≤ N := by
    calc (1 : ℝ) ≤ N ^ ((1 : ℝ) / 2) * N ^ ((1 : ℝ) / 2) :=
          one_le_mul_of_one_le_of_one_le hrN1 hrN1
      _ = N := hrNsq
  -- `M`
  have hΛℓ : Real.log N ≤ Real.log N ^ (A + 1) :=
    Real.self_le_rpow_of_one_le hℓ1 (by linarith)
  have hΛ1 : 1 ≤ Real.log N ^ (A + 1) := hℓ1.trans hΛℓ
  have hΛ0 : 0 < Real.log N ^ (A + 1) := by linarith
  set M : ℕ := ⌈Real.log N ^ (A + 1)⌉₊ with hM
  have hMge : Real.log N ^ (A + 1) ≤ (M : ℝ) := Nat.le_ceil _
  have hMle : (M : ℝ) ≤ 2 * Real.log N ^ (A + 1) := by
    have := (Nat.ceil_lt_add_one hΛ0.le).le
    linarith
  have hMpc : polarConst K ≤ (M : ℝ) := hℓpc.trans (hΛℓ.trans hMge)
  have hMr1 : (1 : ℝ) ≤ (M : ℝ) := hΛ1.trans hMge
  have hM1 : 1 ≤ M := by exact_mod_cast hMr1
  have hMr0 : (0 : ℝ) < (M : ℝ) := by linarith
  have hMC : (M : ℝ) ≤ C₃ * N := by
    have h1 : 2 ≤ C₃ * N ^ ((1 : ℝ) / 2) := by
      rw [div_le_iff₀ hC₃] at hC₃r
      linarith
    calc (M : ℝ) ≤ 2 * N ^ ((1 : ℝ) / 2) := by linarith
      _ ≤ C₃ * N ^ ((1 : ℝ) / 2) * N ^ ((1 : ℝ) / 2) := mul_le_mul_of_nonneg_right h1 hrN0.le
      _ = C₃ * N := by rw [mul_assoc, hrNsq]
  -- `t`
  set t : ℝ := N / Real.log N ^ (A + 1) with ht
  have htN : t ≤ N := div_le_self hNpos.le hΛ1
  have htr : N ^ ((1 : ℝ) / 2) ≤ t := by
    rw [ht, le_div_iff₀ hΛ0]
    calc N ^ ((1 : ℝ) / 2) * Real.log N ^ (A + 1) ≤ N ^ ((1 : ℝ) / 2) * N ^ ((1 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hlogs hrN0.le
      _ = N := hrNsq
  have ht1 : 1 ≤ t := hrN1.trans htr
  have hnK : finrank ℚ K ≠ 0 := (Module.finrank_pos).ne'
  have hY₀t : t ≤ t ^ finrank ℚ K := le_self_pow₀ ht1 hnK
  have hY₀r : N ^ ((1 : ℝ) / 2) ≤ t ^ finrank ℚ K := htr.trans hY₀t
  have hY₀pos : 0 < t ^ finrank ℚ K := by linarith
  -- `L` and `E`
  have hE0 : 0 ≤ |Cc| * (Real.log N / 2) ^ (-A₁) :=
    mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by linarith) _)
  have hLam : ∀ v ∈ boxPts N S q c, lam β v ≤ CL * Real.log N := by
    intro v hv
    have hv' : v ∈ (boxZ N : Finset (ι → ℤ)) := by
      unfold boxPts at hv
      exact (Finset.mem_filter.1 hv).1
    exact hlam N (le_trans (Real.exp_le_exp.2 (by linarith)) hNexp) v hv'
  -- the cells
  have hcells : ∀ (j : ℕ) (sg : {w : InfinitePlace K // IsReal w} → ℤˣ)
      (κ : {w : InfinitePlace K // IsComplex w} → ℤ) (m : Fin (rank K) → ℤ)
      (s : Finset (ι → ℤ)),
      (∀ v : ι → ℤ, v ∈ s ↔
        coordMap β (fun i => (v i : ℝ)) ∈ polarCell K M (winY (t ^ finrank ℚ K) M j)
            (winY (t ^ finrank ℚ K) M (j + 1)) sg κ m ∧ ∀ i, (q : ℤ) ∣ v i - c i) →
      |∑ v ∈ s, lam β v - genDensity β q c * volume.real (coordMap β ⁻¹'
          polarCell K M (winY (t ^ finrank ℚ K) M j) (winY (t ^ finrank ℚ K) M (j + 1))
            sg κ m)| ≤ |Cc| * (Real.log N / 2) ^ (-A₁) * winY (t ^ finrank ℚ K) M j := by
    intro j sg κ m s hs
    have hY₁0 : t ^ finrank ℚ K ≤ winY (t ^ finrank ℚ K) M j := le_winY hY₀pos M j
    have hY₁pos : 0 < winY (t ^ finrank ℚ K) M j := by linarith
    have hlogY : Real.log N / 2 ≤ Real.log (winY (t ^ finrank ℚ K) M j) := by
      have h1 : Real.log (N ^ ((1 : ℝ) / 2)) = (1 / 2) * Real.log N := Real.log_rpow hNpos _
      have h2 : Real.log (N ^ ((1 : ℝ) / 2)) ≤ Real.log (winY (t ^ finrank ℚ K) M j) :=
        Real.log_le_log hrN0 (hY₀r.trans hY₁0)
      linarith
    have hL₁1 : 1 ≤ Real.log (winY (t ^ finrank ℚ K) M j) := by linarith
    have hq' : (q : ℝ) ≤ Real.log (winY (t ^ finrank ℚ K) M j) ^ B₁ := by
      have h := rpow_bound_aux (x := Real.log N)
        (L₁ := Real.log (winY (t ^ finrank ℚ K) M j)) (a := B) (b := A + 2) (c := 1) hB.le
        (by linarith) zero_le_one hℓ0.le (by linarith) hL₁1 (by rw [one_mul]; linarith)
      rw [one_mul] at h
      exact hqB.trans h
    have hM' : (M : ℝ) ≤ Real.log (winY (t ^ finrank ℚ K) M j) ^ B₁ := by
      have h := rpow_bound_aux (x := Real.log N)
        (L₁ := Real.log (winY (t ^ finrank ℚ K) M j)) (a := A + 1) (b := B + 1) (c := 2)
        (by linarith) (by linarith) (by norm_num) hℓ0.le (by linarith) hL₁1 (by linarith)
      have e : A + 1 + (B + 1) = B₁ := by rw [hB₁]; ring
      rw [e] at h
      exact hMle.trans h
    have hY₂ : winY (t ^ finrank ℚ K) M (j + 1) =
        (1 + 1 / (M : ℝ)) * winY (t ^ finrank ℚ K) M j := winY_succ _ M j
    have hMinv : 1 / (M : ℝ) ≤ 1 := by
      rw [div_le_one hMr0]; exact hMr1
    have hMinv0 : 0 ≤ 1 / (M : ℝ) := by positivity
    have h12 : winY (t ^ finrank ℚ K) M j ≤ winY (t ^ finrank ℚ K) M (j + 1) := by
      rw [hY₂]; linarith [mul_nonneg hMinv0 hY₁pos.le]
    have h22 : winY (t ^ finrank ℚ K) M (j + 1) ≤ 2 * winY (t ^ finrank ℚ K) M j := by
      rw [hY₂]; linarith [mul_le_mul_of_nonneg_right hMinv hY₁pos.le]
    have hmain := hcellE (winY (t ^ finrank ℚ K) M j) (hXc.trans (hY₀r.trans hY₁0)) q hq hq' M
      hM1 hM' (winY (t ^ finrank ℚ K) M (j + 1)) h12 h22 c sg κ m s hs
    refine hmain.trans ?_
    have hpow : Real.log (winY (t ^ finrank ℚ K) M j) ^ (-A₁) ≤ (Real.log N / 2) ^ (-A₁) := by
      rw [Real.rpow_neg (by linarith), Real.rpow_neg (by linarith)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _)
        (Real.rpow_le_rpow (by linarith) hlogY (by linarith))
    have hpow0 : 0 ≤ Real.log (winY (t ^ finrank ℚ K) M j) ^ (-A₁) :=
      Real.rpow_nonneg (by linarith) _
    calc Cc * winY (t ^ finrank ℚ K) M j * Real.log (winY (t ^ finrank ℚ K) M j) ^ (-A₁)
        ≤ |Cc| * winY (t ^ finrank ℚ K) M j *
            Real.log (winY (t ^ finrank ℚ K) M j) ^ (-A₁) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_abs_self Cc) hY₁pos.le) hpow0
      _ ≤ |Cc| * winY (t ^ finrank ℚ K) M j * (Real.log N / 2) ^ (-A₁) :=
          mul_le_mul_of_nonneg_left hpow (mul_nonneg (abs_nonneg _) hY₁pos.le)
      _ = |Cc| * (Real.log N / 2) ^ (-A₁) * winY (t ^ finrank ℚ K) M j := by ring
  have hcoreN := hcore N hN1 M hMpc hMC t ht1 htN S hS hSN q hq c
    (|Cc| * (Real.log N / 2) ^ (-A₁)) (CL * Real.log N) hE0 (mul_nonneg hCL hℓ0.le) hLam hcells
  -- the main term
  have hsmall : ∀ p : ℕ, p.Prime → p ∣ q → (p : ℝ) < Q := by
    intro p hp hpq
    have h1 : (p : ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd (by omega) hpq
    exact lt_of_le_of_lt (h1.trans (hqB.trans hexp)) hQ1
  have hmt : mainTerm Q β S q c = genDensity β q c * volume.real S := by
    rw [mainTerm_eq_genGrid Q ha β hq hsmall S c, mul_comm]
    rfl
  rw [hmt]
  refine hcoreN.trans ?_
  -- final arithmetic
  have hT1 := term1_arith (x := Real.log N) (A := A) d (Mr := (M : ℝ)) hℓ1 (Nat.cast_nonneg M)
    hMle
  have hT2 := term2_arith (x := Real.log N) (A := A) (N := N) (t := t) (Mr := (M : ℝ))
    (CL := CL) (Fintype.card ι) hn1 hℓ1 hNpos ht ht1 hMge hCL
  have hNn0 : 0 ≤ N ^ Fintype.card ι := by positivity
  have hcC : 0 ≤ c₀ * |Cc| := mul_nonneg hc₀.le (abs_nonneg _)
  calc c₀ * (|Cc| * (Real.log N / 2) ^ (-A₁)) * (M : ℝ) ^ (d + 1) * N ^ Fintype.card ι +
        Cg * (CL * Real.log N + 1) *
          ((t + 1) * N ^ (Fintype.card ι - 1) + N ^ Fintype.card ι / M)
      ≤ c₀ * |Cc| * (2 ^ A₁ * 2 ^ (d + 1) * Real.log N ^ (-A)) * N ^ Fintype.card ι +
          Cg * (3 * (CL + 1) * N ^ Fintype.card ι * Real.log N ^ (-A)) := by
        refine add_le_add ?_ ?_
        · have e : c₀ * (|Cc| * (Real.log N / 2) ^ (-A₁)) * (M : ℝ) ^ (d + 1) *
              N ^ Fintype.card ι =
              c₀ * |Cc| * ((Real.log N / 2) ^ (-A₁) * (M : ℝ) ^ (d + 1)) *
                N ^ Fintype.card ι := by ring
          rw [e]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT1 hcC) hNn0
        · rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hT2 hCg
    _ = (c₀ * |Cc| * 2 ^ A₁ * 2 ^ (d + 1) + Cg * (3 * (CL + 1))) * N ^ Fintype.card ι *
          Real.log N ^ (-A) := by ring

end ManinKP.Kai
