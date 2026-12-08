module

public import Mathlib

@[expose] public section

/-! # P4f-6: elementary eventual inequalities for the Cramér minor arc

All in the variable `ℓ = log N → ∞`:
* `ev_mul_rpow_le_exp`: `K ℓ^c ≤ exp(b ℓ)` eventually (`b > 0`);
* `ev_mul_rpow_le_two_rpow_sqrt`: `K ℓ^c ≤ 2^{ℓ^{1/2}}` eventually;
* `ev_le_of_rpow_lt`: `C ℓ^s ≤ ℓ` eventually for `s < 1`.
No sorry, no new axioms.
-/

namespace ManinKP.Kai

open Filter Real

theorem ev_mul_rpow_le_exp (c b K : ℝ) (hb : 0 < b) :
    ∀ᶠ x : ℝ in atTop, K * x ^ c ≤ Real.exp (b * x) := by
  have h := (isLittleO_rpow_exp_pos_mul_atTop c hb).bound
    (c := 1 / (|K| + 1)) (by positivity)
  filter_upwards [h, eventually_gt_atTop 0] with x hx hx0
  have hxc : 0 ≤ x ^ c := Real.rpow_nonneg hx0.le _
  rw [Real.norm_of_nonneg hxc, Real.norm_of_nonneg (Real.exp_pos _).le] at hx
  have hK : 0 < |K| + 1 := by positivity
  calc K * x ^ c ≤ |K| * x ^ c := mul_le_mul_of_nonneg_right (le_abs_self K) hxc
    _ ≤ (|K| + 1) * x ^ c := by nlinarith
    _ ≤ (|K| + 1) * (1 / (|K| + 1) * Real.exp (b * x)) := mul_le_mul_of_nonneg_left hx hK.le
    _ = Real.exp (b * x) := by field_simp

theorem ev_mul_rpow_le_two_rpow_sqrt (c K : ℝ) :
    ∀ᶠ x : ℝ in atTop, K * x ^ c ≤ (2 : ℝ) ^ (x ^ ((1 : ℝ) / 2)) := by
  have h1 := ev_mul_rpow_le_exp (2 * c) (Real.log 2) K (Real.log_pos (by norm_num))
  have hs : Tendsto (fun x : ℝ => x ^ ((1 : ℝ) / 2)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  filter_upwards [hs.eventually h1, eventually_gt_atTop 0] with x hx hx0
  have e1 : (x ^ ((1 : ℝ) / 2)) ^ (2 * c) = x ^ c := by
    rw [← Real.rpow_mul hx0.le]
    congr 1
    ring
  have e2 : Real.exp (Real.log 2 * x ^ ((1 : ℝ) / 2)) = (2 : ℝ) ^ (x ^ ((1 : ℝ) / 2)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [e1, e2] at hx
  exact hx

theorem ev_le_of_rpow_lt (C s : ℝ) (hs : s < 1) :
    ∀ᶠ x : ℝ in atTop, C * x ^ s ≤ x := by
  have ht : Tendsto (fun x : ℝ => x ^ (1 - s)) atTop atTop := tendsto_rpow_atTop (by linarith)
  filter_upwards [ht.eventually (eventually_ge_atTop |C|), eventually_gt_atTop 0] with x hx hx0
  have hxs : 0 ≤ x ^ s := Real.rpow_nonneg hx0.le _
  have e : x ^ (1 - s) * x ^ s = x := by
    rw [← Real.rpow_add hx0, sub_add_cancel, Real.rpow_one]
  calc C * x ^ s ≤ |C| * x ^ s := mul_le_mul_of_nonneg_right (le_abs_self C) hxs
    _ ≤ x ^ (1 - s) * x ^ s := mul_le_mul_of_nonneg_right hx hxs
    _ = x := e

end ManinKP.Kai
