module

public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.NumberTheory.LSeries.Positivity
public import Mathlib.NumberTheory.LSeries.Deriv

@[expose] public section

/-!
# K2: the Siegel–Lang key lemma for an abstract Dirichlet series with nonnegative coefficients

This is the abstract form of PaperLib's `NumberField.BrauerSiegel.siegel_lang_residue_lower_bound_of_bound`
(`PaperLib/NumberTheory/ClassFieldHecke/SiegelLowerBound.lean`, formal-papers@73c76b4), whose proof is
copied here with `ζ_K` replaced by an arbitrary Dirichlet series `F = LSeries a` with `a ≥ 0`,
`F(2) ≥ 1` (real part), and `f(s) = (s - 1) F(s)` holomorphic on `Re s > 0`.

The only change of substance: the residue `f 1` is allowed to be complex, and the conclusion bounds
its real part. Nothing about `ζ_K` is used.

Main result: `ManinKP.Kai.siegelLang_abstract`.
-/

namespace ManinKP.Kai

open Complex Filter Metric Set
open scoped ComplexOrder Topology

/-- Iterated derivative of `w ↦ (1 - w)⁻¹` away from `1` (copied from PaperLib, where it is
private). -/
theorem iteratedDeriv_inv_one_sub' (n : ℕ) :
    ∀ z : ℂ, z ≠ 1 →
      iteratedDeriv n (fun w : ℂ ↦ (1 - w)⁻¹) z =
        (n.factorial : ℂ) * (1 - z) ^ (-(n + 1 : ℤ)) := by
  induction n with
  | zero =>
    intro z _
    simp
  | succ n ih =>
    intro z hz
    rw [iteratedDeriv_succ]
    have hne : 1 - z ≠ 0 := sub_ne_zero.mpr hz.symm
    have hnhds : ({(1 : ℂ)}ᶜ : Set ℂ) ∈ 𝓝 z := isOpen_compl_singleton.mem_nhds hz
    have heq : iteratedDeriv n (fun w : ℂ ↦ (1 - w)⁻¹) =ᶠ[𝓝 z]
        fun w ↦ (n.factorial : ℂ) * (1 - w) ^ (-(n + 1 : ℤ)) := by
      filter_upwards [hnhds] with w hw
      exact ih w hw
    rw [heq.deriv_eq]
    have hd1 : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := (hasDerivAt_id z).const_sub (1 : ℂ)
    have hd2 : HasDerivAt (fun w : ℂ ↦ (1 - w) ^ (-(n + 1 : ℤ)))
        (((-(n + 1 : ℤ) : ℤ) : ℂ) * (1 - z) ^ (-(n + 1 : ℤ) - 1) * (-1)) z :=
      (hasDerivAt_zpow (-(n + 1 : ℤ)) (1 - z) (Or.inl hne)).comp z hd1
    rw [(hd2.const_mul (n.factorial : ℂ)).deriv]
    have hexp : -(n + 1 : ℤ) - 1 = -((n + 1 : ℕ) + 1 : ℤ) := by omega
    rw [hexp, Nat.factorial_succ]
    push_cast
    ring

/-- **Siegel–Lang key lemma, abstract form.** Let `a : ℕ → ℂ` be nonnegative with
`abscissaOfAbsConv a < 2` and `Re (LSeries a 2) ≥ 1`. Let `f` be holomorphic on `Re s > 0` with
`f s = (s - 1) * LSeries a s` on `Re s > 1` and `‖f‖ ≤ B` on `closedBall 2 (3/2)`, `B ≥ 1`. If
`β ∈ [3/4, 1)` and `Re f(β) ≥ 0` (e.g. `F(β) = 0`), then
`((1 - β) / (2e)) * (48 B)^(-6(1 - β)) ≤ Re f(1)`. -/
theorem siegelLang_abstract {a : ℕ → ℂ} (ha : 0 ≤ a)
    (habs : LSeries.abscissaOfAbsConv a < (2 : ℝ)) (ha2 : 1 ≤ (LSeries a 2).re)
    {f : ℂ → ℂ} (hf_diff : DifferentiableOn ℂ f {s : ℂ | 0 < s.re})
    (hfL : ∀ s : ℂ, 1 < s.re → f s = (s - 1) * LSeries a s)
    {B : ℝ} (hB1 : 1 ≤ B) (hB : ∀ s ∈ closedBall (2 : ℂ) (3 / 2), ‖f s‖ ≤ B)
    {β : ℝ} (hβ_lo : 3 / 4 ≤ β) (hβ_hi : β < 1) (hfβ : 0 ≤ (f β).re) :
    ((1 - β) / (2 * Real.exp 1)) * (48 * B) ^ (-6 * (1 - β)) ≤ (f 1).re := by
  set g : ℂ → ℂ := dslope f 1
  set G : ℂ → ℂ := fun z ↦ g (2 - z)
  set κc : ℂ := f 1
  set κ : ℝ := (f 1).re
  have hopen_pos : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hg_diff : DifferentiableOn ℂ g {s : ℂ | 0 < s.re} :=
    (Complex.differentiableOn_dslope
      (hopen_pos.mem_nhds (by norm_num : (1 : ℂ) ∈ {s : ℂ | 0 < s.re}))).mpr hf_diff
  have hG_diff : DifferentiableOn ℂ G {z : ℂ | z.re < 2} := by
    intro z hz
    have h2z : 2 - z ∈ {s : ℂ | 0 < s.re} := by
      change 0 < (2 - z).re
      have : z.re < 2 := hz
      simp; linarith
    have h1 : DifferentiableAt ℂ g (2 - z) :=
      (hg_diff (2 - z) h2z).differentiableAt (hopen_pos.mem_nhds h2z)
    exact (h1.comp z
      ((differentiableAt_const (2 : ℂ)).sub differentiableAt_id)).differentiableWithinAt
  have hball_sub : closedBall (0 : ℂ) (3 / 2) ⊆ {z : ℂ | z.re < 2} := fun z hz ↦ by
    have hnorm : ‖z‖ ≤ 3 / 2 := by simpa [mem_closedBall] using hz
    have hre : z.re ≤ 3 / 2 := (le_abs_self z.re).trans ((Complex.abs_re_le_norm z).trans hnorm)
    change z.re < 2
    linarith
  have hG_diff_ball : DifferentiableOn ℂ G (ball (0 : ℂ) (3 / 2)) :=
    hG_diff.mono (ball_subset_closedBall.trans hball_sub)
  have hG_diffCont : DiffContOnCl ℂ G (ball (0 : ℂ) (3 / 2)) := by
    refine ⟨hG_diff_ball, ?_⟩
    rw [closure_ball (0 : ℂ) (by norm_num)]
    exact (hG_diff.mono hball_sub).continuousOn
  -- Step 1: Bound `‖G z‖ ≤ 4 * B` on `sphere 0 (3 / 2)`.
  have hG_sphere : ∀ z ∈ sphere (0 : ℂ) (3 / 2), ‖G z‖ ≤ 4 * B := fun z hz ↦ by
    have hz_norm : ‖z‖ = 3 / 2 := by simpa [mem_sphere] using hz
    have h2z_mem : 2 - z ∈ closedBall (2 : ℂ) (3 / 2) := by
      simp [mem_closedBall, hz_norm]
    have h1_mem : (1 : ℂ) ∈ closedBall (2 : ℂ) (3 / 2) := by
      simp [mem_closedBall, dist_eq_norm]
      norm_num
    have hsub_ge : (1 / 2 : ℝ) ≤ ‖(2 - z) - 1‖ := by
      have htri := norm_sub_norm_le z (1 : ℂ)
      rw [hz_norm, norm_one] at htri
      have heq : ‖(2 - z) - 1‖ = ‖z - 1‖ := by
        rw [show (2 - z) - 1 = -(z - 1) by ring, norm_neg]
      rw [heq]; linarith
    have h2z_ne1 : 2 - z ≠ 1 := fun h ↦ by
      rw [h, sub_self, norm_zero] at hsub_ge; linarith
    have hG_eq : G z = (f (2 - z) - f 1) / ((2 - z) - 1) := by
      dsimp [G, g]
      rw [dslope_of_ne f h2z_ne1, slope_def_field]
    rw [hG_eq, norm_div]
    calc ‖f (2 - z) - f 1‖ / ‖(2 - z) - 1‖
        ≤ (‖f (2 - z)‖ + ‖f 1‖) / (1 / 2) :=
          div_le_div₀ (by positivity) (norm_sub_le _ _) (by norm_num) hsub_ge
      _ ≤ (B + B) / (1 / 2) := by
          gcongr
          · exact hB (2 - z) h2z_mem
          · exact hB 1 h1_mem
      _ = 4 * B := by ring
  -- Step 2: Cauchy bound on Taylor coefficients `b m := (m! : ℂ)⁻¹ * iteratedDeriv m G 0`.
  set b : ℕ → ℂ := fun m ↦ ((m.factorial : ℂ)⁻¹ * iteratedDeriv m G 0)
  have hb_norm : ∀ m : ℕ, ‖b m‖ ≤ 4 * B / (3 / 2 : ℝ) ^ m := fun m ↦ by
    have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m
      (by norm_num : (0 : ℝ) < 3 / 2) hG_diffCont hG_sphere
    dsimp [b]
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hfac : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
    calc (m.factorial : ℝ)⁻¹ * ‖iteratedDeriv m G 0‖
        ≤ (m.factorial : ℝ)⁻¹ * ((m.factorial : ℝ) * (4 * B) / (3 / 2 : ℝ) ^ m) :=
          mul_le_mul_of_nonneg_left hcauchy (by positivity)
      _ = 4 * B / (3 / 2 : ℝ) ^ m := by field_simp [hfac.ne']
  -- Step 3: Identify `b m = c m - κc` with `c m ≥ 0` and `c 0 ≥ 1`.
  have hG_eq_near0 : G =ᶠ[𝓝 (0 : ℂ)] fun z ↦ LSeries a (2 - z) - κc * (1 - z)⁻¹ := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 1))] with z hz
    have hzn : ‖z‖ < 1 := by simpa [mem_ball] using hz
    have hre_gt1 : 1 < (2 - z).re := by
      have hre : z.re < 1 := (le_abs_self z.re).trans_lt ((Complex.abs_re_le_norm z).trans_lt hzn)
      simp; linarith
    have h2z_ne1 : 2 - z ≠ 1 := fun h ↦ by rw [h, Complex.one_re] at hre_gt1; linarith
    dsimp [G, g]
    rw [dslope_of_ne f h2z_ne1, slope_def_field]
    have hf2z : f (2 - z) = ((2 - z) - 1) * LSeries a (2 - z) := hfL _ hre_gt1
    have hsub : (2 - z) - 1 = 1 - z := by ring
    have h1z : 1 - z ≠ 0 := by rw [← hsub]; exact sub_ne_zero.mpr h2z_ne1
    rw [hf2z, hsub]
    field_simp [h1z]
    rfl
  have hb_re_lower : ∀ m : ℕ, -κ ≤ (b m).re := fun m ↦ by
    have hiter_eq : iteratedDeriv m G 0 =
        iteratedDeriv m (fun z ↦ LSeries a (2 - z) - κc * (1 - z)⁻¹) 0 :=
      hG_eq_near0.iteratedDeriv_eq m
    have hL2 : AnalyticAt ℂ (LSeries a) (2 : ℂ) := by
      apply LSeries_analyticOnNhd a
      change LSeries.abscissaOfAbsConv a < ((2 : ℂ).re : EReal)
      simpa using habs
    have hL_comp_diff : ContDiffAt ℂ ⊤ (fun z ↦ LSeries a (2 - z)) 0 := by
      have h2sub : AnalyticAt ℂ (fun z : ℂ ↦ (2 : ℂ) - z) 0 :=
        analyticAt_const.sub analyticAt_id
      have hL2' : AnalyticAt ℂ (LSeries a) ((2 : ℂ) - 0) := by simpa using hL2
      have han : AnalyticAt ℂ (fun z ↦ LSeries a (2 - z)) 0 :=
        AnalyticAt.comp hL2' h2sub
      exact han.contDiffAt.of_le le_top
    have hinv_diff : ContDiffAt ℂ ⊤ (fun z : ℂ ↦ κc * (1 - z)⁻¹) 0 := by
      have h1sub : AnalyticAt ℂ (fun z : ℂ ↦ (1 : ℂ) - z) 0 :=
        analyticAt_const.sub analyticAt_id
      have han : AnalyticAt ℂ (fun z : ℂ ↦ κc * (1 - z)⁻¹) 0 :=
        analyticAt_const.mul (h1sub.inv (by norm_num))
      exact han.contDiffAt.of_le le_top
    have hsub_iter : iteratedDeriv m (fun z ↦ LSeries a (2 - z) - κc * (1 - z)⁻¹) 0 =
        iteratedDeriv m (fun z ↦ LSeries a (2 - z)) 0 -
          iteratedDeriv m (fun z ↦ κc * (1 - z)⁻¹) 0 :=
      iteratedDeriv_sub (hL_comp_diff.of_le (by exact_mod_cast le_top))
        (hinv_diff.of_le (by exact_mod_cast le_top))
    have hterm1 : iteratedDeriv m (fun z ↦ LSeries a (2 - z)) 0 =
        (-1) ^ m * iteratedDeriv m (LSeries a) 2 := by
      simpa using congrFun (iteratedDeriv_comp_const_sub (f := LSeries a) (n := m) (s := (2 : ℂ))) 0
    have hterm2 : iteratedDeriv m (fun z : ℂ ↦ κc * (1 - z)⁻¹) 0 =
        κc * (m.factorial : ℂ) := by
      rw [iteratedDeriv_const_mul_field κc (fun z : ℂ ↦ (1 - z)⁻¹),
        iteratedDeriv_inv_one_sub' m 0 zero_ne_one]
      simp
    have hbm : b m =
        (m.factorial : ℂ)⁻¹ * ((-1) ^ m * iteratedDeriv m (LSeries a) 2) - κc := by
      dsimp [b]
      rw [hiter_eq, hsub_iter, hterm1, hterm2, mul_sub]
      congr 1
      have hfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      field_simp [hfac]
    have halt : 0 ≤ (-1) ^ m * iteratedDeriv m (LSeries a) ((2 : ℝ) : ℂ) :=
      LSeries.iteratedDeriv_alternating ha habs m
    have halt_re : 0 ≤ ((-1) ^ m * iteratedDeriv m (LSeries a) 2).re := by
      have h := (Complex.le_def.mp halt).1
      simpa using h
    rw [hbm, Complex.sub_re]
    have hfac_real : ((m.factorial : ℂ)⁻¹ * ((-1) ^ m * iteratedDeriv m (LSeries a) 2)).re =
        (m.factorial : ℝ)⁻¹ * ((-1) ^ m * iteratedDeriv m (LSeries a) 2).re := by
      rw [show (m.factorial : ℂ)⁻¹ = (((m.factorial : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
        Complex.re_ofReal_mul]
    rw [hfac_real]
    have hpos : 0 ≤ (m.factorial : ℝ)⁻¹ * ((-1) ^ m * iteratedDeriv m (LSeries a) 2).re :=
      mul_nonneg (by positivity) halt_re
    change -κ ≤ _ - κc.re
    linarith
  have hb0_lower : 1 - κ ≤ (b 0).re := by
    have hb0 : b 0 = G 0 := by dsimp [b]; simp
    have hG0 : G 0 = LSeries a 2 - κc := by
      have h := hG_eq_near0.eq_of_nhds
      simpa using h
    rw [hb0, hG0, Complex.sub_re]
    change 1 - κc.re ≤ _ - κc.re
    linarith
  -- Step 4: Evaluate Taylor series at `z₀ = 2 - β ∈ (1, 5 / 4] ⊂ ball 0 (3 / 2)`.
  set z₀ : ℝ := 2 - β
  have hz0_gt1 : 1 < z₀ := by dsimp [z₀]; linarith
  have hz0_le : z₀ ≤ 5 / 4 := by dsimp [z₀]; linarith
  have hz0_nonneg : 0 ≤ z₀ := by linarith
  have hz0_mem : (z₀ : ℂ) ∈ ball (0 : ℂ) (3 / 2) := by
    simp only [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hz0_nonneg]
    linarith
  have htaylor : HasSum (fun m : ℕ ↦ b m * (z₀ : ℂ) ^ m) (G (z₀ : ℂ)) := by
    have h := Complex.hasSum_taylorSeries_on_ball hG_diff_ball hz0_mem
    refine h.congr_fun fun m ↦ ?_
    dsimp [b]
    simp only [sub_zero]
    ring
  have htaylor_re : HasSum (fun m : ℕ ↦ (b m).re * z₀ ^ m) (G (z₀ : ℂ)).re := by
    have h := (Complex.reCLM.hasSum htaylor)
    refine h.congr_fun fun m ↦ ?_
    change (b m).re * z₀ ^ m = (b m * (z₀ : ℂ) ^ m).re
    symm
    rw [← Complex.ofReal_pow, mul_comm, Complex.re_ofReal_mul, mul_comm]
  have hGz0_le : (G (z₀ : ℂ)).re ≤ κ / (1 - β) := by
    have h2z0 : (2 : ℂ) - (z₀ : ℂ) = (β : ℂ) := by dsimp [z₀]; push_cast; ring
    have hβ_ne1 : (β : ℂ) ≠ 1 := by exact_mod_cast hβ_hi.ne
    have hGβ : G (z₀ : ℂ) = (f β - κc) / ((β : ℂ) - 1) := by
      dsimp [G, g]
      rw [h2z0, dslope_of_ne f hβ_ne1, slope_def_field]
    have hden : ((β : ℂ) - 1) = (((β - 1 : ℝ)) : ℂ) := by push_cast; ring
    rw [hGβ, hden, Complex.div_ofReal_re, Complex.sub_re]
    have h1β : β - 1 < 0 := by linarith
    change ((f β).re - κ) / (β - 1) ≤ κ / (1 - β)
    have hrw : ((f β).re - κ) / (β - 1) = (κ - (f β).re) / (1 - β) := by
      rw [← neg_div_neg_eq]; congr 1 <;> ring
    rw [hrw]
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  -- Step 5: Split the Taylor series at `M = ⌊6 * log(48 * B)⌋₊ + 1`.
  set M : ℕ := ⌊6 * Real.log (48 * B)⌋₊ + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  have hsplit : (G (z₀ : ℂ)).re =
      (∑ m ∈ Finset.range M, (b m).re * z₀ ^ m) +
        ∑' m : ℕ, (b (m + M)).re * z₀ ^ (m + M) := by
    rw [← htaylor_re.tsum_eq]
    exact (htaylor_re.summable.sum_add_tsum_nat_add M).symm
  have hhead : 1 + κ / (1 - β) - κ * z₀ ^ M / (1 - β) ≤
      ∑ m ∈ Finset.range M, (b m).re * z₀ ^ m := by
    have hgeom : (∑ m ∈ Finset.range M, z₀ ^ m) = (z₀ ^ M - 1) / (1 - β) := by
      have h := geom_sum_eq (ne_of_gt hz0_gt1) M
      have hz1 : z₀ - 1 = 1 - β := by dsimp [z₀]; ring
      rwa [hz1] at h
    have hsum_ge : 1 - κ * ∑ m ∈ Finset.range M, z₀ ^ m ≤
        ∑ m ∈ Finset.range M, (b m).re * z₀ ^ m := by
      obtain ⟨M', hM'⟩ := Nat.exists_eq_succ_of_ne_zero hM_pos.ne'
      rw [hM', Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [pow_zero, mul_one]
      have hrest : ∑ x ∈ Finset.range M', (-κ) * z₀ ^ (x + 1) ≤
          ∑ x ∈ Finset.range M', (b (x + 1)).re * z₀ ^ (x + 1) :=
        Finset.sum_le_sum fun x _ ↦
          mul_le_mul_of_nonneg_right (hb_re_lower (x + 1)) (pow_nonneg hz0_nonneg _)
      rw [← Finset.mul_sum] at hrest
      linarith
    rw [hgeom] at hsum_ge
    have h1β : 1 - β ≠ 0 := by linarith
    have halg : 1 - κ * ((z₀ ^ M - 1) / (1 - β)) = 1 + κ / (1 - β) - κ * z₀ ^ M / (1 - β) := by
      field_simp [h1β]; ring
    linarith
  have htail_le : |∑' m : ℕ, (b (m + M)).re * z₀ ^ (m + M)| ≤ 1 / 2 := by
    have hterm_le : ∀ m : ℕ, ‖(b (m + M)).re * z₀ ^ (m + M)‖ ≤
        4 * B * (5 / 6 : ℝ) ^ M * (5 / 6 : ℝ) ^ m := fun m ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hz0_nonneg _)]
      calc |(b (m + M)).re| * z₀ ^ (m + M)
          ≤ ‖b (m + M)‖ * z₀ ^ (m + M) :=
            mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (pow_nonneg hz0_nonneg _)
        _ ≤ (4 * B / (3 / 2 : ℝ) ^ (m + M)) * (5 / 4 : ℝ) ^ (m + M) :=
            mul_le_mul (hb_norm (m + M)) (pow_le_pow_left₀ hz0_nonneg hz0_le _)
              (pow_nonneg hz0_nonneg _) (by positivity)
        _ = 4 * B * ((5 / 4 : ℝ) ^ (m + M) / (3 / 2 : ℝ) ^ (m + M)) := by ring
        _ = 4 * B * ((5 / 4 : ℝ) / (3 / 2 : ℝ)) ^ (m + M) := by rw [← div_pow]
        _ = 4 * B * (5 / 6 : ℝ) ^ M * (5 / 6 : ℝ) ^ m := by
            have h56 : (5 / 4 : ℝ) / (3 / 2 : ℝ) = 5 / 6 := by norm_num
            rw [h56, pow_add]; ring
    have hgeom_sum : Summable (fun m : ℕ ↦ 4 * B * (5 / 6 : ℝ) ^ M * (5 / 6 : ℝ) ^ m) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have htail_sum : Summable (fun m : ℕ ↦ (b (m + M)).re * z₀ ^ (m + M)) :=
      (htaylor_re.summable.comp_injective (add_left_injective M))
    have htsum_bound : ‖∑' m : ℕ, (b (m + M)).re * z₀ ^ (m + M)‖ ≤
        24 * B * (5 / 6 : ℝ) ^ M := by
      calc ‖∑' m : ℕ, (b (m + M)).re * z₀ ^ (m + M)‖
          ≤ ∑' m : ℕ, ‖(b (m + M)).re * z₀ ^ (m + M)‖ := norm_tsum_le_tsum_norm htail_sum.norm
        _ ≤ ∑' m : ℕ, 4 * B * (5 / 6 : ℝ) ^ M * (5 / 6 : ℝ) ^ m :=
            htail_sum.norm.tsum_le_tsum hterm_le hgeom_sum
        _ = 4 * B * (5 / 6 : ℝ) ^ M * ∑' m : ℕ, (5 / 6 : ℝ) ^ m := tsum_mul_left
        _ = 4 * B * (5 / 6 : ℝ) ^ M * (1 - 5 / 6 : ℝ)⁻¹ := by
            rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        _ = 24 * B * (5 / 6 : ℝ) ^ M := by norm_num; ring
    have h56_le : (5 / 6 : ℝ) ^ M ≤ (48 * B)⁻¹ := by
      have hexp1 : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 6 : ℝ))]
      have hlog_pos : 0 < Real.log (48 * B) := Real.log_pos (by linarith)
      have hM_gt : 6 * Real.log (48 * B) < (M : ℝ) := by
        dsimp [M]
        push_cast
        exact Nat.lt_floor_add_one _
      calc (5 / 6 : ℝ) ^ M
          ≤ (Real.exp (-(1 / 6 : ℝ))) ^ M := pow_le_pow_left₀ (by norm_num) hexp1 M
        _ = Real.exp (-(M : ℝ) / 6) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-Real.log (48 * B)) := Real.exp_le_exp.mpr (by linarith)
        _ = (48 * B)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by linarith)]
    rw [Real.norm_eq_abs] at htsum_bound
    calc |∑' m : ℕ, (b (m + M)).re * z₀ ^ (m + M)|
        ≤ 24 * B * (5 / 6 : ℝ) ^ M := htsum_bound
      _ ≤ 24 * B * (48 * B)⁻¹ := mul_le_mul_of_nonneg_left h56_le (by positivity)
      _ = 1 / 2 := by field_simp [show (B : ℝ) ≠ 0 by linarith]; ring
  have hhalf : 1 / 2 ≤ κ * z₀ ^ M / (1 - β) := by
    have ht : -(1 / 2 : ℝ) ≤ ∑' m : ℕ, (b (m + M)).re * z₀ ^ (m + M) := (abs_le.mp htail_le).1
    linarith
  have hz0_pow_le : z₀ ^ M ≤ Real.exp 1 * (48 * B) ^ (6 * (1 - β)) := by
    have hz0_exp : z₀ ≤ Real.exp (1 - β) := by
      have : z₀ = (1 - β) + 1 := by dsimp [z₀]; ring
      rw [this]
      exact Real.add_one_le_exp (1 - β)
    have hlog_nonneg : 0 ≤ 6 * Real.log (48 * B) := by
      have := Real.log_pos (by linarith : (1 : ℝ) < 48 * B)
      linarith
    have hM_le : (M : ℝ) ≤ 6 * Real.log (48 * B) + 1 := by
      dsimp [M]
      push_cast
      linarith [Nat.floor_le hlog_nonneg]
    have h1β_pos : 0 < 1 - β := by linarith
    have h1β_le1 : 1 - β ≤ 1 := by linarith
    calc z₀ ^ M
        ≤ (Real.exp (1 - β)) ^ M := pow_le_pow_left₀ hz0_nonneg hz0_exp M
      _ = Real.exp ((M : ℝ) * (1 - β)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (1 + 6 * (1 - β) * Real.log (48 * B)) := by
          refine Real.exp_le_exp.mpr ?_
          nlinarith
      _ = Real.exp 1 * Real.exp (Real.log (48 * B) * (6 * (1 - β))) := by
          rw [Real.exp_add]; congr 2; ring
      _ = Real.exp 1 * (48 * B) ^ (6 * (1 - β)) := by
          rw [Real.rpow_def_of_pos (by linarith)]
  have h1β_pos : 0 < 1 - β := by linarith
  have h48_pos : 0 < (48 * B) ^ (6 * (1 - β)) := Real.rpow_pos_of_pos (by linarith) _
  have hmul : (1 - β) / 2 ≤ κ * z₀ ^ M := by
    have := (le_div_iff₀ h1β_pos).mp hhalf
    linarith
  have hκ_pos : 0 < κ := by
    by_contra hneg
    replace hneg := not_lt.mp hneg
    have : κ * z₀ ^ M ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg (pow_nonneg hz0_nonneg _)
    linarith
  have hmul2 : (1 - β) / 2 ≤ κ * (Real.exp 1 * (48 * B) ^ (6 * (1 - β))) :=
    hmul.trans (mul_le_mul_of_nonneg_left hz0_pow_le hκ_pos.le)
  have hexp_eq : -6 * (1 - β) = -(6 * (1 - β)) := by ring
  rw [hexp_eq, Real.rpow_neg (by linarith)]
  calc ((1 - β) / (2 * Real.exp 1)) * ((48 * B) ^ (6 * (1 - β)))⁻¹
      = ((1 - β) / 2) / (Real.exp 1 * (48 * B) ^ (6 * (1 - β))) := by ring
    _ ≤ κ := (div_le_iff₀ (by positivity)).mpr hmul2

end ManinKP.Kai
