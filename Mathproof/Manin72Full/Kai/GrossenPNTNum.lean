module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-!
# F14: real-variable estimates for the parameter choice in `GrossenPNT`

* `exists_log_le_sqrt` : `a + b log L ≤ √L / 2` for `L ≥ L₀(a, b)`;
* `exists_exp_sqrt_le` : `(√L/2 + m) · L · exp(-κ √L) ≤ L^{-A}` for `L ≥ L₀(κ, m, A)`.
-/

namespace ManinKP.Kai

theorem exists_log_le_sqrt (a b : ℝ) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → a + b * Real.log L ≤ Real.sqrt L / 2 := by
  set T : ℝ := 2 * |a| + 8 * |b| + 1 with hT
  have hT1 : 1 ≤ T := by
    have := abs_nonneg a; have := abs_nonneg b; linarith
  refine ⟨T ^ 4, one_le_pow₀ hT1, fun L hL => ?_⟩
  have hL1 : 1 ≤ L := (one_le_pow₀ hT1).trans hL
  have hL0 : 0 < L := by linarith
  set u : ℝ := L ^ (1 / 4 : ℝ) with hu
  have hu0 : 0 ≤ u := Real.rpow_nonneg hL0.le _
  have hu4 : u ^ 4 = L := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    norm_num
  have huT : T ≤ u := by
    by_contra h
    push Not at h
    have h4 : u ^ 4 < T ^ 4 := pow_lt_pow_left₀ h hu0 (by norm_num)
    linarith
  have hsq : Real.sqrt L = u * u := by
    rw [Real.sqrt_eq_rpow, hu, ← Real.rpow_add hL0]
    norm_num
  have hlog : Real.log L ≤ 4 * u := by
    have h := Real.log_le_rpow_div hL0.le (show (0 : ℝ) < 1 / 4 by norm_num)
    have h' : L ^ (1 / 4 : ℝ) / (1 / 4) = 4 * u := by rw [hu]; ring
    linarith
  have hlog0 : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hb : b * Real.log L ≤ |b| * (4 * u) :=
    (mul_le_mul_of_nonneg_right (le_abs_self b) hlog0).trans
      (mul_le_mul_of_nonneg_left hlog (abs_nonneg b))
  have ha : a ≤ |a| := le_abs_self a
  have hu1 : 1 ≤ u := hT1.trans huT
  have h1 : T * u ≤ u * u := mul_le_mul_of_nonneg_right huT hu0
  have h2 : 2 * |a| ≤ 2 * |a| * u := by
    have := mul_le_mul_of_nonneg_left hu1 (by positivity : (0 : ℝ) ≤ 2 * |a|)
    linarith
  rw [hsq]
  have h3 : T * u = 2 * |a| * u + 8 * |b| * u + u := by rw [hT]; ring
  nlinarith

theorem exists_exp_sqrt_le (κ m A : ℝ) (hκ : 0 < κ) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
      (Real.sqrt L / 2 + m) * L * Real.exp (-κ * Real.sqrt L) ≤ L ^ (-A) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 * A + 3) κ hκ).comp
    Real.tendsto_sqrt_atTop
  have hm : (0 : ℝ) < 1 / (1 + |m|) := by positivity
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds hm))
  refine ⟨max a 1, le_max_right _ _, fun L hL => ?_⟩
  have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
  have hL0 : 0 < L := by linarith
  have hP := ha L ((le_max_left _ _).trans hL)
  simp only [Function.comp_apply] at hP
  set y : ℝ := Real.sqrt L with hy
  have hy1 : 1 ≤ y := by
    rw [hy]; exact Real.one_le_sqrt.mpr hL1
  have hpow : y ^ (2 * A + 3) = L ^ A * (L * y) := by
    rw [hy, Real.sqrt_eq_rpow, ← Real.rpow_mul hL0.le,
      show (1 / 2 : ℝ) * (2 * A + 3) = A + (1 + 1 / 2) by ring,
      Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_one]
  rw [hpow] at hP
  have hLA : 0 < L ^ A := Real.rpow_pos_of_pos hL0 A
  have hE : 0 < Real.exp (-κ * y) := Real.exp_pos _
  rw [Real.rpow_neg hL0.le, ← one_div, le_div_iff₀ hLA]
  have hP' : L ^ A * (L * y) * Real.exp (-κ * y) * (1 + |m|) < 1 := by
    rwa [lt_div_iff₀ (by positivity)] at hP
  have h1 : y / 2 + m ≤ (1 + |m|) * y := by
    have := le_abs_self m
    have := abs_nonneg m
    nlinarith
  have h2 : 0 ≤ L * Real.exp (-κ * y) * L ^ A := by positivity
  calc (y / 2 + m) * L * Real.exp (-κ * y) * L ^ A
      = (y / 2 + m) * (L * Real.exp (-κ * y) * L ^ A) := by ring
    _ ≤ (1 + |m|) * y * (L * Real.exp (-κ * y) * L ^ A) :=
        mul_le_mul_of_nonneg_right h1 h2
    _ = L ^ A * (L * y) * Real.exp (-κ * y) * (1 + |m|) := by ring
    _ ≤ 1 := hP'.le

end ManinKP.Kai
