module

public import Mathproof.Manin72Full.Kai.GrossenPNTBase
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

/-!
# F14 (neutral layer): partial summation against `n^{it}`

* `norm_twisted_sub_le` : Abel summation bound for `∑ c(𝔭^k) (N𝔭^k)^{it}`;
* `norm_sum_twF_sub_le` : `∑_{n ≤ X} n^{it} = X^{1+it}/(1+it) + O(1 + |t| √X)`.
-/

open Complex
open TauCeti TauCeti.LFunctions IsDedekindDomain
open scoped NumberField

namespace ManinKP.Kai

/-- `n^{it}`. -/
noncomputable def twF (t : ℝ) (n : ℕ) : ℂ := (n : ℂ) ^ ((t : ℂ) * Complex.I)

theorem norm_twF (t : ℝ) {n : ℕ} (hn : 0 < n) : ‖twF t n‖ = 1 := by
  unfold twF
  rw [Complex.norm_natCast_cpow_of_pos hn]
  simp

theorem twF_one (t : ℝ) : twF t 1 = 1 := by
  unfold twF
  simp

/-- `y^{1+it}/(1+it)`. -/
noncomputable def twG (t : ℝ) (y : ℝ) : ℂ :=
  (y : ℂ) ^ ((t : ℂ) * Complex.I + 1) / ((t : ℂ) * Complex.I + 1)

theorem twG_ne (t : ℝ) : (t : ℂ) * Complex.I ≠ -1 := by
  intro h
  have := congrArg Complex.re h
  simp at this

theorem hasDerivAt_twG (t : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (twG t) ((y : ℂ) ^ ((t : ℂ) * Complex.I)) y :=
  hasDerivAt_ofReal_cpow_const' hy.ne' (twG_ne t)

theorem norm_ofReal_cpow_mul_I (t : ℝ) {y : ℝ} (hy : 0 < y) :
    ‖(y : ℂ) ^ ((t : ℂ) * Complex.I)‖ = 1 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]
  simp

theorem norm_ofReal_cpow_sub_le (t : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ‖(b : ℂ) ^ ((t : ℂ) * Complex.I) - (a : ℂ) ^ ((t : ℂ) * Complex.I)‖ ≤
      |t| * (b - a) / a := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  have hr : (t : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) Complex.I_ne_zero
  have hd : ∀ y ∈ Set.Icc a b, HasDerivWithinAt (fun y : ℝ => (y : ℂ) ^ ((t : ℂ) * Complex.I))
      ((t : ℂ) * Complex.I * (y : ℂ) ^ ((t : ℂ) * Complex.I - 1)) (Set.Icc a b) y :=
    fun y hy => (hasDerivAt_ofReal_cpow_const (ne_of_gt (lt_of_lt_of_le ha hy.1))
      hr).hasDerivWithinAt
  have hb : ∀ y ∈ Set.Icc a b,
      ‖(t : ℂ) * Complex.I * (y : ℂ) ^ ((t : ℂ) * Complex.I - 1)‖ ≤ |t| / a := by
    intro y hy
    have hy0 : 0 < y := lt_of_lt_of_le ha hy.1
    have hre : ((t : ℂ) * Complex.I - 1).re = -1 := by simp
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Complex.norm_cpow_eq_rpow_re_of_pos hy0, Real.norm_eq_abs, hre, Real.rpow_neg_one,
      div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ ha hy.1) (abs_nonneg t)
  have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
  rw [Real.norm_of_nonneg (sub_nonneg.mpr hab)] at h
  calc _ ≤ |t| / a * (b - a) := h
    _ = |t| * (b - a) / a := by ring

theorem norm_twG_sub_le (t : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ‖twG t b - twG t a‖ ≤ b - a := by
  have hd : ∀ y ∈ Set.Icc a b, HasDerivWithinAt (twG t)
      ((y : ℂ) ^ ((t : ℂ) * Complex.I)) (Set.Icc a b) y :=
    fun y hy => (hasDerivAt_twG t (lt_of_lt_of_le ha hy.1)).hasDerivWithinAt
  have hb : ∀ y ∈ Set.Icc a b, ‖(y : ℂ) ^ ((t : ℂ) * Complex.I)‖ ≤ 1 :=
    fun y hy => (norm_ofReal_cpow_mul_I t (lt_of_lt_of_le ha hy.1)).le
  have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
  rwa [Real.norm_of_nonneg (sub_nonneg.mpr hab), one_mul] at h

theorem norm_twG_step_le (t : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ‖twG t b - twG t a - (b : ℂ) ^ ((t : ℂ) * Complex.I) * ((b : ℂ) - (a : ℂ))‖ ≤
      |t| * (b - a) / a * (b - a) := by
  set c : ℂ := (b : ℂ) ^ ((t : ℂ) * Complex.I) with hc
  have hd : ∀ y ∈ Set.Icc a b, HasDerivWithinAt (fun y : ℝ => twG t y - c * (y : ℂ))
      ((y : ℂ) ^ ((t : ℂ) * Complex.I) - c) (Set.Icc a b) y := by
    intro y hy
    have h1 : HasDerivAt (fun y : ℝ => c * (y : ℂ)) c y := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul c
    exact ((hasDerivAt_twG t (lt_of_lt_of_le ha hy.1)).sub h1).hasDerivWithinAt
  have hb : ∀ y ∈ Set.Icc a b,
      ‖(y : ℂ) ^ ((t : ℂ) * Complex.I) - c‖ ≤ |t| * (b - a) / a := by
    intro y hy
    have hy0 : 0 < y := lt_of_lt_of_le ha hy.1
    rw [norm_sub_rev]
    refine (norm_ofReal_cpow_sub_le t hy0 hy.2).trans ?_
    have h1 : |t| * (b - y) ≤ |t| * (b - a) :=
      mul_le_mul_of_nonneg_left (by linarith [hy.1]) (abs_nonneg t)
    have h2 : 0 ≤ |t| * (b - a) := mul_nonneg (abs_nonneg t) (by linarith)
    calc |t| * (b - y) / y ≤ |t| * (b - a) / y := div_le_div_of_nonneg_right h1 hy0.le
      _ ≤ |t| * (b - a) / a := div_le_div_of_nonneg_left h2 ha hy.1
  have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
  rw [Real.norm_of_nonneg (sub_nonneg.mpr hab)] at h
  have he : twG t b - c * (b : ℂ) - (twG t a - c * (a : ℂ)) =
      twG t b - twG t a - c * ((b : ℂ) - (a : ℂ)) := by ring
  rwa [he] at h

theorem inv_succ_le_sqrt_diff (n : ℕ) :
    1 / ((n : ℝ) + 1) ≤ 2 * (Real.sqrt ((n : ℝ) + 1) - Real.sqrt n) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set a : ℝ := Real.sqrt ((n : ℝ) + 1) with ha
  set b : ℝ := Real.sqrt n with hb
  have ha2 : a * a = (n : ℝ) + 1 := Real.mul_self_sqrt (by linarith)
  have hb2 : b * b = n := Real.mul_self_sqrt hn
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hab : b ≤ a := Real.sqrt_le_sqrt (by linarith)
  have ha1 : 1 ≤ a := by
    rw [ha]; exact Real.one_le_sqrt.mpr (by linarith)
  rw [div_le_iff₀ (by linarith), ← ha2]
  have h1 : (a - b) * (a + b) = 1 := by nlinarith
  have h2 : 0 ≤ (a - b) * (2 * (a * a) - (a + b)) :=
    mul_nonneg (by linarith) (by nlinarith)
  nlinarith

/-- `∑_{j ≤ N+1} j^{it} = (N+1)^{1+it}/(1+it) + O(1 + |t| √N)`. -/
theorem norm_sum_twF_sub_twG_le (t : ℝ) (N : ℕ) :
    ‖(∑ j ∈ Finset.Icc 1 (N + 1), twF t j) - twG t ((N + 1 : ℕ) : ℝ)‖ ≤
      2 + |t| * (2 * Real.sqrt N) := by
  induction N with
  | zero =>
    have h1 : ‖twG t ((0 + 1 : ℕ) : ℝ)‖ ≤ 1 := by
      unfold twG
      have hden : 1 ≤ ‖(t : ℂ) * Complex.I + 1‖ := by
        have := Complex.abs_re_le_norm ((t : ℂ) * Complex.I + 1)
        simpa using this
      simp only [zero_add, Nat.cast_one, Complex.ofReal_one, Complex.one_cpow, norm_div, norm_one]
      rw [div_le_iff₀ (by linarith)]
      linarith
    have h2 : ∑ j ∈ Finset.Icc 1 (0 + 1), twF t j = 1 := by
      simp [twF_one]
    rw [h2]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero, add_zero]
    linarith
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 (N + 1))]
    have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hle : ((N + 1 : ℕ) : ℝ) ≤ ((N + 1 + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_succ (N + 1)
    have hstep := norm_twG_step_le t hpos hle
    have hdiff : ((N + 1 + 1 : ℕ) : ℝ) - ((N + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
    have hdiffC : (((N + 1 + 1 : ℕ) : ℝ) : ℂ) - (((N + 1 : ℕ) : ℝ) : ℂ) = 1 := by
      push_cast; ring
    rw [hdiff, hdiffC, mul_one, mul_one, mul_one, Complex.ofReal_natCast] at hstep
    have hf : ((N + 1 + 1 : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I) = twF t (N + 1 + 1) := rfl
    rw [hf] at hstep
    have hs := inv_succ_le_sqrt_diff N
    have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
    have hbound : |t| / ((N + 1 : ℕ) : ℝ) ≤
        |t| * (2 * (Real.sqrt ((N : ℝ) + 1) - Real.sqrt N)) := by
      rw [hcast, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hs (abs_nonneg t)
    have he : (∑ j ∈ Finset.Icc 1 (N + 1), twF t j) + twF t (N + 1 + 1) -
          twG t ((N + 1 + 1 : ℕ) : ℝ) =
        ((∑ j ∈ Finset.Icc 1 (N + 1), twF t j) - twG t ((N + 1 : ℕ) : ℝ)) -
          (twG t ((N + 1 + 1 : ℕ) : ℝ) - twG t ((N + 1 : ℕ) : ℝ) - twF t (N + 1 + 1)) := by
      ring
    rw [he]
    refine (norm_sub_le _ _).trans ?_
    have hc2 : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := hcast
    rw [hcast] at ih hstep hbound ⊢
    linarith [ih, hstep, hbound]

/-- `∑_{j ≤ X} j^{it} = X^{1+it}/(1+it) + O(1 + |t| √X)`. -/
theorem norm_sum_twF_sub_le (t : ℝ) {X : ℝ} (hX : 1 ≤ X) :
    ‖(∑ j ∈ Finset.Icc 1 ⌊X⌋₊, twF t j) - twG t X‖ ≤ 3 + 2 * |t| * Real.sqrt X := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ⌊X⌋₊ = N + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Nat.floor_pos.mpr hX).ne'
  have hX0 : 0 ≤ X := by linarith
  have hfl : ((N + 1 : ℕ) : ℝ) ≤ X := hN ▸ Nat.floor_le hX0
  have hlt : X < ((N + 1 : ℕ) : ℝ) + 1 := hN ▸ Nat.lt_floor_add_one X
  have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have h1 := norm_sum_twF_sub_twG_le t N
  have h2 := norm_twG_sub_le t hpos hfl
  have hsq : Real.sqrt N ≤ Real.sqrt X :=
    Real.sqrt_le_sqrt (by push_cast at hfl; linarith)
  have h3 : |t| * (2 * Real.sqrt N) ≤ |t| * (2 * Real.sqrt X) :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg t)
  rw [hN]
  have he : (∑ j ∈ Finset.Icc 1 (N + 1), twF t j) - twG t X =
      ((∑ j ∈ Finset.Icc 1 (N + 1), twF t j) - twG t ((N + 1 : ℕ) : ℝ)) -
        (twG t X - twG t ((N + 1 : ℕ) : ℝ)) := by ring
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  linarith

section Abel

variable {K : Type*} [Field K] [NumberField K]

/-- **Abel summation bound.** If `‖S(j) - m j‖ ≤ Rb j` for `1 ≤ j ≤ N`, then
`∑ c(pe) (N pe)^{it}` is `m ∑_{j ≤ N} j^{it}` up to `Rb N + ∑_{1 ≤ j < N} (|t|/j) Rb j`. -/
theorem norm_twisted_sub_le (c : HeightOneSpectrum (𝓞 K) × ℕ → ℂ) (m : ℂ) (t : ℝ) {N : ℕ}
    (hN : 1 ≤ N) (Rb : ℕ → ℝ)
    (hR : ∀ j : ℕ, 1 ≤ j → j ≤ N → ‖(∑ pe ∈ ppS K j, c pe) - m * (j : ℂ)‖ ≤ Rb j) :
    ‖(∑ pe ∈ ppS K N, c pe * twF t (ppN pe)) - m * ∑ j ∈ Finset.Icc 1 N, twF t j‖ ≤
      Rb N + ∑ j ∈ Finset.range N, if j = 0 then 0 else |t| / (j : ℝ) * Rb j := by
  rw [sum_ppS_mul_eq_abel, sum_Icc_eq_abel]
  have e : (∑ j ∈ Finset.range N, (twF t (j + 1) - twF t j) * ∑ pe ∈ ppS K j, c pe) -
      m * ∑ j ∈ Finset.range N, (twF t (j + 1) - twF t j) * (j : ℂ) =
      ∑ j ∈ Finset.range N, (twF t (j + 1) - twF t j) *
        ((∑ pe ∈ ppS K j, c pe) - m * (j : ℂ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e2 : twF t N * (∑ pe ∈ ppS K N, c pe) -
        (∑ j ∈ Finset.range N, (twF t (j + 1) - twF t j) * ∑ pe ∈ ppS K j, c pe) -
        m * (twF t N * (N : ℂ) -
          ∑ j ∈ Finset.range N, (twF t (j + 1) - twF t j) * (j : ℂ)) =
      twF t N * ((∑ pe ∈ ppS K N, c pe) - m * (N : ℂ)) -
        ∑ j ∈ Finset.range N, (twF t (j + 1) - twF t j) *
          ((∑ pe ∈ ppS K j, c pe) - m * (j : ℂ)) := by
    rw [← e]; ring
  rw [e2]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, norm_twF t hN, one_mul]
    exact hR N hN le_rfl
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    have hjN : j < N := Finset.mem_range.mp hj
    by_cases hj0 : j = 0
    · subst hj0
      simp [ppS_zero]
    · simp only [hj0, ↓reduceIte]
      rw [norm_mul]
      have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
      have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
      have hd := norm_ofReal_cpow_sub_le t hjpos (show (j : ℝ) ≤ (j : ℝ) + 1 by linarith)
      have hd' : ‖twF t (j + 1) - twF t j‖ ≤ |t| / (j : ℝ) := by
        unfold twF
        have h1 : (((j : ℝ) + 1 : ℝ) : ℂ) = ((j + 1 : ℕ) : ℂ) := by push_cast; ring
        rw [h1, Complex.ofReal_natCast] at hd
        refine hd.trans (le_of_eq ?_)
        ring
      exact mul_le_mul hd' (hR j hj1 hjN.le) (norm_nonneg _)
        (div_nonneg (abs_nonneg t) hjpos.le)

end Abel

end ManinKP.Kai
