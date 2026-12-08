module

public import Mathproof.Manin72Full.Kai.ExplicitFormulaKernel
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section

/-!
# A concrete `SmoothWeight`: smooth windows

* `smoothWeight_of_derivs` : a `C^4` function supported in `[1/2, b]` (given with its chain of
  four derivatives) is a `SmoothWeight`, with the explicit constant
  `64 (b+1)^2 sup|f| + 16 (b+1)^6 sup|f''''|` (four integrations by parts in the Mellin integral).
* `window a b δ` : the smooth window `φ((y-a)/δ) - φ((y-b)/δ + 1)` (`φ = Real.smoothTransition`),
  which is `0` outside `[a, b]`, `1` on `[a+δ, b-δ]` and takes values in `[0, 1]`
  (`winD_eq_zero`, `winD_zero_eq_one`, `winD_zero_mem`).
* `smoothWeight_window` : there is an absolute `C` with
  `SmoothWeight (window a b δ) b (64 (b+1)^2 + C (b+1)^6 δ^(-4))` whenever
  `1/2 ≤ a`, `0 < δ`, `a + 2δ ≤ b`.
-/

open Complex MeasureTheory Set Filter Topology

namespace ManinKP.Kai

/-! ### Mellin transform of a compactly supported function as an interval integral -/

theorem mellin_eq_intervalIntegral {f : ℝ → ℂ} {a b a' b' : ℝ} (ha' : 0 < a') (haa : a' < a)
    (hbb : b ≤ b') (hab' : a' ≤ b') (hz : ∀ y, y ∉ Icc a b → f y = 0) (s : ℂ) :
    mellin f s = ∫ y in a'..b', (y : ℂ) ^ (s - 1) * f y := by
  unfold mellin
  rw [intervalIntegral.integral_of_le hab']
  simp only [smul_eq_mul]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (fun y hy ↦ lt_trans ha' hy.1) fun y hy ↦ ?_
  have hn : y ∉ Icc a b := fun h ↦ hy.2 ⟨lt_of_lt_of_le haa h.1, h.2.trans hbb⟩
  rw [hz y hn, mul_zero]

theorem ibp_cpow {f f' : ℝ → ℂ} {a' b' : ℝ} (ha' : 0 < a') (hab' : a' ≤ b')
    (hd : ∀ y, HasDerivAt f (f' y) y) (hc : Continuous f') (hfa : f a' = 0) (hfb : f b' = 0)
    {r : ℂ} (hr : r ≠ -1) :
    ∫ y in a'..b', (y : ℂ) ^ r * f y = -(r + 1)⁻¹ * ∫ y in a'..b', (y : ℂ) ^ (r + 1) * f' y := by
  have hpos : ∀ y ∈ uIcc a' b', 0 < y := fun y hy ↦ by
    rw [uIcc_of_le hab'] at hy; exact lt_of_lt_of_le ha' hy.1
  have hv : ∀ y ∈ uIcc a' b',
      HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ (r + 1) / (r + 1)) ((y : ℂ) ^ r) y :=
    fun y hy ↦ hasDerivAt_ofReal_cpow_const' (hpos y hy).ne' hr
  have hcont : ContinuousOn (fun y : ℝ ↦ (y : ℂ) ^ r) (uIcc a' b') := fun y hy ↦
    (Complex.continuousAt_ofReal_cpow_const y r (Or.inr (hpos y hy).ne')).continuousWithinAt
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun y _ ↦ hd y) hv
    (hc.intervalIntegrable _ _) hcont.intervalIntegrable
  beta_reduce at h
  rw [hfa, hfb, zero_mul, zero_mul, sub_zero, zero_sub] at h
  have e1 : ∫ y in a'..b', (y : ℂ) ^ r * f y = ∫ y in a'..b', f y * (y : ℂ) ^ r :=
    intervalIntegral.integral_congr fun y _ ↦ mul_comm _ _
  have e2 : ∫ y in a'..b', f' y * ((y : ℂ) ^ (r + 1) / (r + 1)) =
      (r + 1)⁻¹ * ∫ y in a'..b', (y : ℂ) ^ (r + 1) * f' y := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun y _ ↦ by beta_reduce; ring
  rw [e1, h, e2, neg_mul]

theorem ibp_cpow' {f f' : ℝ → ℂ} {a' b' : ℝ} (ha' : 0 < a') (hab' : a' ≤ b')
    (hd : ∀ y, HasDerivAt f (f' y) y) (hc : Continuous f') (hfa : f a' = 0) (hfb : f b' = 0)
    {q : ℂ} (hq : q ≠ 0) :
    ∫ y in a'..b', (y : ℂ) ^ (q - 1) * f y = -q⁻¹ * ∫ y in a'..b', (y : ℂ) ^ q * f' y := by
  have h := ibp_cpow ha' hab' hd hc hfa hfb (r := q - 1)
    (fun h ↦ hq (by linear_combination h))
  rwa [sub_add_cancel] at h

theorem rpow_le_four_mul {y b' e : ℝ} (hy : 1 / 4 < y) (hyb : y ≤ b') (hb' : 1 ≤ b')
    (he1 : -1 ≤ e) (he2 : e ≤ 1) : y ^ e ≤ 4 * b' := by
  have hy0 : 0 < y := by linarith
  rcases le_total 1 y with h | h
  · calc y ^ e ≤ y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h he2
      _ = y := Real.rpow_one y
      _ ≤ 4 * b' := by linarith
  · have h4 : y⁻¹ ≤ 4 := by
      refine inv_le_of_inv_le₀ (by norm_num : (0 : ℝ) < 4) ?_
      have e4 : (4 : ℝ)⁻¹ = 1 / 4 := by norm_num
      rw [e4]; exact hy.le
    calc y ^ e ≤ y ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hy0 h he1
      _ = y⁻¹ := Real.rpow_neg_one y
      _ ≤ 4 := h4
      _ ≤ 4 * b' := by linarith

theorem rpow_le_pow_five {y b' e : ℝ} (hy : 0 < y) (hyb : y ≤ b') (hb' : 1 ≤ b')
    (he0 : 0 ≤ e) (he5 : e ≤ 5) : y ^ e ≤ b' ^ 5 := by
  calc y ^ e ≤ b' ^ e := Real.rpow_le_rpow hy.le hyb he0
    _ ≤ b' ^ (5 : ℝ) := Real.rpow_le_rpow_of_exponent_le hb' he5
    _ = b' ^ 5 := by rw [← Real.rpow_natCast]; norm_num

/-- **A `C^4` function supported in `[1/2, b]` is a `SmoothWeight`**, with an explicit constant
(four integrations by parts in the Mellin integral). -/
theorem smoothWeight_of_derivs {f0 f1 f2 f3 f4 : ℝ → ℂ} {b A0 A4 : ℝ} (hb : 1 / 2 ≤ b)
    (h01 : ∀ y, HasDerivAt f0 (f1 y) y) (h12 : ∀ y, HasDerivAt f1 (f2 y) y)
    (h23 : ∀ y, HasDerivAt f2 (f3 y) y) (h34 : ∀ y, HasDerivAt f3 (f4 y) y)
    (hc4 : Continuous f4)
    (hz0 : ∀ y, y ∉ Icc (1 / 2) b → f0 y = 0) (hz1 : ∀ y, y ∉ Icc (1 / 2) b → f1 y = 0)
    (hz2 : ∀ y, y ∉ Icc (1 / 2) b → f2 y = 0) (hz3 : ∀ y, y ∉ Icc (1 / 2) b → f3 y = 0)
    (hA0 : ∀ y, ‖f0 y‖ ≤ A0) (hA4 : ∀ y, ‖f4 y‖ ≤ A4) :
    SmoothWeight f0 b (64 * (b + 1) ^ 2 * A0 + 16 * (b + 1) ^ 6 * A4) := by
  refine ⟨continuous_iff_continuousAt.2 fun y ↦ (h01 y).continuousAt, hz0, fun s hs0 hs2 ↦ ?_⟩
  have hb0 : 0 ≤ b := by linarith
  have hb1 : (1 : ℝ) ≤ b + 1 := by linarith
  have hA0n : 0 ≤ A0 := (norm_nonneg _).trans (hA0 0)
  have hA4n : 0 ≤ A4 := (norm_nonneg _).trans (hA4 0)
  have hout1 : (1 / 4 : ℝ) ∉ Icc (1 / 2) b := fun h ↦ by
    have h1 := h.1
    norm_num at h1
  have hout2 : b + 1 ∉ Icc (1 / 2) b := fun h ↦ by
    have h2 := h.2
    linarith
  have hq : (0 : ℝ) < 1 / 4 := by norm_num
  have hab' : (1 / 4 : ℝ) ≤ b + 1 := by linarith
  have hm : mellin f0 s = ∫ y in (1 / 4 : ℝ)..(b + 1), (y : ℂ) ^ (s - 1) * f0 y :=
    mellin_eq_intervalIntegral hq (by norm_num) (by linarith) hab' hz0 s
  have hlen : |b + 1 - 1 / 4| ≤ b + 1 := by
    rw [abs_of_nonneg (by linarith)]; linarith
  have hT0 : 0 ≤ |s.im| := abs_nonneg _
  have hpos : 0 < (1 + |s.im|) ^ 4 := by positivity
  have hX4 : 0 ≤ 16 * (b + 1) ^ 6 * A4 := by positivity
  have hX0 : 0 ≤ 64 * (b + 1) ^ 2 * A0 := by positivity
  rw [le_div_iff₀ hpos]
  rcases le_or_gt |s.im| 1 with hT | hT
  · have hI : ‖∫ y in (1 / 4 : ℝ)..(b + 1), (y : ℂ) ^ (s - 1) * f0 y‖ ≤
        (4 * (b + 1) * A0) * |b + 1 - 1 / 4| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ ?_
      rw [uIoc_of_le hab'] at hy
      have hy0 : 0 < y := lt_trans hq hy.1
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy0]
      have he : (s - 1).re = s.re - 1 := by simp
      rw [he]
      exact mul_le_mul (rpow_le_four_mul hy.1 hy.2 hb1 (by linarith) (by linarith)) (hA0 y)
        (norm_nonneg _) (by linarith)
    have h16 : (1 + |s.im|) ^ 4 ≤ 16 := by
      calc (1 + |s.im|) ^ 4 ≤ (2 : ℝ) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
        _ = 16 := by norm_num
    have hX : ‖mellin f0 s‖ ≤ 4 * (b + 1) ^ 2 * A0 := by
      rw [hm]
      calc ‖∫ y in (1 / 4 : ℝ)..(b + 1), (y : ℂ) ^ (s - 1) * f0 y‖
          ≤ (4 * (b + 1) * A0) * |b + 1 - 1 / 4| := hI
        _ ≤ (4 * (b + 1) * A0) * (b + 1) := mul_le_mul_of_nonneg_left hlen (by positivity)
        _ = 4 * (b + 1) ^ 2 * A0 := by ring
    calc ‖mellin f0 s‖ * (1 + |s.im|) ^ 4 ≤ (4 * (b + 1) ^ 2 * A0) * 16 :=
          mul_le_mul hX h16 hpos.le (by positivity)
      _ ≤ 64 * (b + 1) ^ 2 * A0 + 16 * (b + 1) ^ 6 * A4 := by linarith
  · have hTpos : 0 < |s.im| := by linarith
    have him0 : s.im ≠ 0 := fun h ↦ by rw [h, abs_zero] at hTpos; exact lt_irrefl _ hTpos
    have hne : s ≠ 0 := fun h0 ↦ him0 (by rw [h0, Complex.zero_im])
    have hne1 : ∀ z : ℂ, z.im = s.im → z ≠ -1 := fun z hz h0 ↦
      him0 (by rw [← hz, h0]; simp)
    have i1 : (s + 1).im = s.im := by simp
    have i2 : (s + 1 + 1).im = s.im := by simp
    have i3 : (s + 1 + 1 + 1).im = s.im := by simp
    have c1 : Continuous f1 := continuous_iff_continuousAt.2 fun y ↦ (h12 y).continuousAt
    have c2 : Continuous f2 := continuous_iff_continuousAt.2 fun y ↦ (h23 y).continuousAt
    have c3 : Continuous f3 := continuous_iff_continuousAt.2 fun y ↦ (h34 y).continuousAt
    have e0 := ibp_cpow' hq hab' h01 c1 (hz0 _ hout1) (hz0 _ hout2) hne
    have e1 := ibp_cpow hq hab' h12 c2 (hz1 _ hout1) (hz1 _ hout2) (hne1 s rfl)
    have e2 := ibp_cpow hq hab' h23 c3 (hz2 _ hout1) (hz2 _ hout2) (hne1 (s + 1) i1)
    have e3 := ibp_cpow hq hab' h34 hc4 (hz3 _ hout1) (hz3 _ hout2) (hne1 (s + 1 + 1) i2)
    rw [e1, e2, e3] at e0
    have hI4 : ‖∫ y in (1 / 4 : ℝ)..(b + 1), (y : ℂ) ^ (s + 1 + 1 + 1) * f4 y‖ ≤
        (b + 1) ^ 6 * A4 := by
      have h : ‖∫ y in (1 / 4 : ℝ)..(b + 1), (y : ℂ) ^ (s + 1 + 1 + 1) * f4 y‖ ≤
          ((b + 1) ^ 5 * A4) * |b + 1 - 1 / 4| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ ?_
        rw [uIoc_of_le hab'] at hy
        have hy0 : 0 < y := lt_trans hq hy.1
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy0]
        have he : (s + 1 + 1 + 1).re = s.re + 1 + 1 + 1 := by simp
        rw [he]
        exact mul_le_mul (rpow_le_pow_five hy0 hy.2 hb1 (by linarith) (by linarith)) (hA4 y)
          (norm_nonneg _) (by positivity)
      calc ‖∫ y in (1 / 4 : ℝ)..(b + 1), (y : ℂ) ^ (s + 1 + 1 + 1) * f4 y‖
          ≤ ((b + 1) ^ 5 * A4) * |b + 1 - 1 / 4| := h
        _ ≤ ((b + 1) ^ 5 * A4) * (b + 1) := mul_le_mul_of_nonneg_left hlen (by positivity)
        _ = (b + 1) ^ 6 * A4 := by ring
    have hk : ∀ z : ℂ, z.im = s.im → ‖z‖⁻¹ ≤ |s.im|⁻¹ := fun z hz ↦
      inv_anti₀ hTpos (hz ▸ Complex.abs_im_le_norm z)
    have hTi : 0 ≤ |s.im|⁻¹ := (inv_pos.2 hTpos).le
    have step : ∀ (z : ℂ) (u v : ℝ), z.im = s.im → 0 ≤ u → u ≤ v →
        ‖z‖⁻¹ * u ≤ |s.im|⁻¹ * v := fun z u v hz hu huv ↦ mul_le_mul (hk z hz) huv hu hTi
    have hX : ‖mellin f0 s‖ ≤
        |s.im|⁻¹ * (|s.im|⁻¹ * (|s.im|⁻¹ * (|s.im|⁻¹ * ((b + 1) ^ 6 * A4)))) := by
      rw [hm, e0]
      simp only [norm_mul, norm_neg, norm_inv]
      exact step s _ _ rfl (by positivity) (step (s + 1) _ _ i1 (by positivity)
        (step (s + 1 + 1) _ _ i2 (by positivity) (step (s + 1 + 1 + 1) _ _ i3 (norm_nonneg _) hI4)))
    have h2T : (1 + |s.im|) ^ 4 ≤ (2 * |s.im|) ^ 4 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 4
    have hT1 : |s.im|⁻¹ * |s.im| = 1 := inv_mul_cancel₀ hTpos.ne'
    have hR : 0 ≤ |s.im|⁻¹ * (|s.im|⁻¹ * (|s.im|⁻¹ * (|s.im|⁻¹ * ((b + 1) ^ 6 * A4)))) := by
      positivity
    calc ‖mellin f0 s‖ * (1 + |s.im|) ^ 4
        ≤ (|s.im|⁻¹ * (|s.im|⁻¹ * (|s.im|⁻¹ * (|s.im|⁻¹ * ((b + 1) ^ 6 * A4))))) *
            (2 * |s.im|) ^ 4 := mul_le_mul hX h2T hpos.le hR
      _ = 16 * ((b + 1) ^ 6 * A4) * (|s.im|⁻¹ * |s.im|) ^ 4 := by ring
      _ = 16 * (b + 1) ^ 6 * A4 := by rw [hT1]; ring
      _ ≤ 64 * (b + 1) ^ 2 * A0 + 16 * (b + 1) ^ 6 * A4 := by linarith

/-! ### The smooth transition function and its derivatives -/

theorem st_hasDerivAt (i : ℕ) (x : ℝ) :
    HasDerivAt (iteratedDeriv i Real.smoothTransition)
      (iteratedDeriv (i + 1) Real.smoothTransition x) x := by
  have h : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Real.smoothTransition :=
    Real.smoothTransition.contDiff
  have hd := h.differentiable_iteratedDeriv i (by exact_mod_cast ENat.coe_lt_top i)
  rw [iteratedDeriv_succ]
  exact (hd x).hasDerivAt

theorem st_iter_of_neg (i : ℕ) {x : ℝ} (hx : x < 0) :
    iteratedDeriv i Real.smoothTransition x = 0 := by
  have h : Real.smoothTransition =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
  rw [h.iteratedDeriv_eq i, iteratedDeriv_const]
  split_ifs <;> rfl

theorem st_iter_of_one_lt (i : ℕ) {x : ℝ} (hx : 1 < x) :
    iteratedDeriv i Real.smoothTransition x = if i = 0 then 1 else 0 := by
  have h : Real.smoothTransition =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
  rw [h.iteratedDeriv_eq i, iteratedDeriv_const]

theorem st_iter_bound (i : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |iteratedDeriv i Real.smoothTransition x| ≤ C := by
  have hc : Continuous (iteratedDeriv i Real.smoothTransition) :=
    continuous_iff_continuousAt.2 fun x ↦ (st_hasDerivAt i x).continuousAt
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.continuousOn (s := Icc (0 : ℝ) 1))
  refine ⟨max C 1, le_max_of_le_right zero_le_one, fun x ↦ ?_⟩
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · exact (hC x hx).trans (le_max_left _ _)
  · rw [mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with hx | hx
    · rw [st_iter_of_neg i hx, abs_zero]; exact le_max_of_le_right zero_le_one
    · rw [st_iter_of_one_lt i hx]
      split_ifs
      · rw [abs_one]; exact le_max_right _ _
      · rw [abs_zero]; exact le_max_of_le_right zero_le_one

/-! ### The window -/

/-- The `i`-th derivative of the window (for `i = 0`, the window itself):
`δ^(-i) (φ^(i)((y-a)/δ) - φ^(i)((y-b)/δ + 1))`. -/
noncomputable def winD (i : ℕ) (a b δ : ℝ) (y : ℝ) : ℝ :=
  (δ⁻¹) ^ i * (iteratedDeriv i Real.smoothTransition ((y - a) / δ)
    - iteratedDeriv i Real.smoothTransition ((y - b) / δ + 1))

/-- The smooth window: `0` outside `[a, b]`, `1` on `[a+δ, b-δ]`, values in `[0, 1]`. -/
noncomputable def window (a b δ : ℝ) (y : ℝ) : ℂ := ((winD 0 a b δ y : ℝ) : ℂ)

theorem winD_zero (a b δ y : ℝ) :
    winD 0 a b δ y =
      Real.smoothTransition ((y - a) / δ) - Real.smoothTransition ((y - b) / δ + 1) := by
  unfold winD
  rw [pow_zero, one_mul, iteratedDeriv_zero]

theorem scaled_hasDerivAt (g g' : ℝ → ℝ) (hg : ∀ x, HasDerivAt g (g' x) x) (c a b δ y : ℝ) :
    HasDerivAt (fun y : ℝ ↦ c * (g ((y - a) / δ) - g ((y - b) / δ + 1)))
      (c * δ⁻¹ * (g' ((y - a) / δ) - g' ((y - b) / δ + 1))) y := by
  have h1 : HasDerivAt (fun y : ℝ ↦ (y - a) / δ) (1 / δ) y :=
    ((hasDerivAt_id' y).sub_const a).div_const δ
  have h2 : HasDerivAt (fun y : ℝ ↦ (y - b) / δ + 1) (1 / δ) y :=
    (((hasDerivAt_id' y).sub_const b).div_const δ).add_const 1
  have g1 : HasDerivAt (fun y : ℝ ↦ g ((y - a) / δ)) (g' ((y - a) / δ) * (1 / δ)) y :=
    HasDerivAt.comp y (hg ((y - a) / δ)) h1
  have g2 : HasDerivAt (fun y : ℝ ↦ g ((y - b) / δ + 1)) (g' ((y - b) / δ + 1) * (1 / δ)) y :=
    HasDerivAt.comp y (hg ((y - b) / δ + 1)) h2
  exact ((g1.sub g2).const_mul c).congr_deriv (by ring)

theorem winD_hasDerivAt (i : ℕ) (a b δ y : ℝ) :
    HasDerivAt (winD i a b δ) (winD (i + 1) a b δ y) y := by
  have h := scaled_hasDerivAt (iteratedDeriv i Real.smoothTransition)
    (iteratedDeriv (i + 1) Real.smoothTransition) (st_hasDerivAt i) ((δ⁻¹) ^ i) a b δ y
  rw [← pow_succ] at h
  have hf : winD i a b δ = fun y : ℝ ↦ (δ⁻¹) ^ i *
      (iteratedDeriv i Real.smoothTransition ((y - a) / δ)
        - iteratedDeriv i Real.smoothTransition ((y - b) / δ + 1)) := by
    funext y; unfold winD; rfl
  have hv : winD (i + 1) a b δ y = (δ⁻¹) ^ (i + 1) *
      (iteratedDeriv (i + 1) Real.smoothTransition ((y - a) / δ)
        - iteratedDeriv (i + 1) Real.smoothTransition ((y - b) / δ + 1)) := by
    unfold winD; rfl
  rw [hf, hv]
  exact h

theorem winD_eq_zero (i : ℕ) {a b δ y : ℝ} (hδ : 0 < δ) (hab : a + 2 * δ ≤ b)
    (hy : y < a ∨ b < y) : winD i a b δ y = 0 := by
  unfold winD
  rcases hy with hy | hy
  · have h1 : (y - a) / δ < 0 := div_neg_of_neg_of_pos (by linarith) hδ
    have h2 : (y - b) / δ + 1 < 0 := by
      have : (y - b) / δ < -1 := by rw [div_lt_iff₀ hδ]; linarith
      linarith
    rw [st_iter_of_neg i h1, st_iter_of_neg i h2, sub_zero, mul_zero]
  · have h1 : 1 < (y - a) / δ := by rw [lt_div_iff₀ hδ]; linarith
    have h2 : 1 < (y - b) / δ + 1 := by
      have : 0 < (y - b) / δ := div_pos (by linarith) hδ
      linarith
    rw [st_iter_of_one_lt i h1, st_iter_of_one_lt i h2, sub_self, mul_zero]

theorem winD_zero_eq_one {a b δ y : ℝ} (hδ : 0 < δ) (hy1 : a + δ ≤ y) (hy2 : y ≤ b - δ) :
    winD 0 a b δ y = 1 := by
  have h1 : 1 ≤ (y - a) / δ := by rw [le_div_iff₀ hδ]; linarith
  have h2 : (y - b) / δ + 1 ≤ 0 := by
    have : (y - b) / δ ≤ -1 := by rw [div_le_iff₀ hδ]; linarith
    linarith
  rw [winD_zero, Real.smoothTransition.one_of_one_le h1,
    Real.smoothTransition.zero_of_nonpos h2, sub_zero]

theorem winD_zero_mem {a b δ : ℝ} (hδ : 0 < δ) (hab : a + 2 * δ ≤ b) (y : ℝ) :
    0 ≤ winD 0 a b δ y ∧ winD 0 a b δ y ≤ 1 := by
  rw [winD_zero]
  have n1 := Real.smoothTransition.nonneg ((y - a) / δ)
  have n2 := Real.smoothTransition.nonneg ((y - b) / δ + 1)
  have l1 := Real.smoothTransition.le_one ((y - a) / δ)
  have l2 := Real.smoothTransition.le_one ((y - b) / δ + 1)
  refine ⟨?_, by linarith⟩
  by_cases h : y ≤ b - δ
  · have h2 : (y - b) / δ + 1 ≤ 0 := by
      have : (y - b) / δ ≤ -1 := by rw [div_le_iff₀ hδ]; linarith
      linarith
    rw [Real.smoothTransition.zero_of_nonpos h2, sub_zero]
    exact n1
  · have h1 : 1 ≤ (y - a) / δ := by rw [le_div_iff₀ hδ]; linarith
    rw [Real.smoothTransition.one_of_one_le h1]
    linarith

theorem window_apply (a b δ y : ℝ) : window a b δ y = ((winD 0 a b δ y : ℝ) : ℂ) := rfl

/-- **The smooth windows are `SmoothWeight`s**, with constant polynomial in `b` and `δ⁻¹`:
there is an absolute `C` with `SmoothWeight (window a b δ) b (64 (b+1)^2 + C (b+1)^6 δ^(-4))`
for all `1/2 ≤ a`, `0 < δ`, `a + 2δ ≤ b`. -/
theorem smoothWeight_window :
    ∃ C : ℝ, 0 < C ∧ ∀ a b δ : ℝ, 1 / 2 ≤ a → 0 < δ → a + 2 * δ ≤ b →
      SmoothWeight (window a b δ) b (64 * (b + 1) ^ 2 + C * (b + 1) ^ 6 * (δ⁻¹) ^ 4) := by
  obtain ⟨C4, hC40, hC4⟩ := st_iter_bound 4
  refine ⟨32 * C4 + 1, by positivity, fun a b δ ha hδ hab ↦ ?_⟩
  have hb : 1 / 2 ≤ b := by linarith
  have hz : ∀ i y, y ∉ Icc (1 / 2) b → ((winD i a b δ y : ℝ) : ℂ) = 0 := fun i y hy ↦ by
    rw [mem_Icc, not_and_or, not_le, not_le] at hy
    rw [winD_eq_zero i hδ hab (hy.imp (fun h ↦ by linarith) id), Complex.ofReal_zero]
  have hd : ∀ i y, HasDerivAt (fun y ↦ ((winD i a b δ y : ℝ) : ℂ))
      ((winD (i + 1) a b δ y : ℝ) : ℂ) y :=
    fun i y ↦ (winD_hasDerivAt i a b δ y).ofReal_comp
  have hc4 : Continuous fun y ↦ ((winD 4 a b δ y : ℝ) : ℂ) :=
    continuous_iff_continuousAt.2 fun y ↦ (hd 4 y).continuousAt
  have hA0 : ∀ y, ‖((winD 0 a b δ y : ℝ) : ℂ)‖ ≤ 1 := fun y ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    obtain ⟨h0, h1⟩ := winD_zero_mem hδ hab y
    exact ⟨by linarith, h1⟩
  have hA4 : ∀ y, ‖((winD 4 a b δ y : ℝ) : ℂ)‖ ≤ (δ⁻¹) ^ 4 * (2 * C4) := fun y ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs]
    unfold winD
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (δ⁻¹) ^ 4)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have e1 := abs_le.1 (hC4 ((y - a) / δ))
    have e2 := abs_le.1 (hC4 ((y - b) / δ + 1))
    exact abs_le.2 ⟨by linarith [e1.1, e1.2, e2.1, e2.2], by linarith [e1.1, e1.2, e2.1, e2.2]⟩
  have h := smoothWeight_of_derivs hb (hd 0) (hd 1) (hd 2) (hd 3) hc4 (hz 0) (hz 1) (hz 2)
    (hz 3) hA0 hA4
  refine ⟨h.cont, h.supp, fun s hs0 hs2 ↦ (h.decay s hs0 hs2).trans ?_⟩
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hp : 0 ≤ (b + 1) ^ 6 * (δ⁻¹) ^ 4 := by positivity
  linarith

end ManinKP.Kai
