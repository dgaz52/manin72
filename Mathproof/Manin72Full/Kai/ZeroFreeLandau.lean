module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.GammaBounds
import all PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.GammaBounds

@[expose] public section

/-!
# K1 (Kai campaign): Landau's inequality for completed L-functions with shifted gamma factors

PaperLib's Weiss zero-free region (`WeissZfr.lean`, `HeckeMaster.lean`) is stated for ray class
characters of finite order, whose analytic data pin the gamma shifts to `gammaR ⊆ {0, 1}` and
`gammaC = ∅`. A unitary Grössencharacter with infinity type has gamma factor
`∏_v Γ_ℝ(s + μ_v) ∏_w Γ_ℂ(s + ν_w)` with complex shifts `μ_v, ν_w` of nonnegative real part
(`μ_v = a_v + i t_v`, `a_v ∈ {0, 1}`; `ν_w = |k_w| / 2 + i t_w`). This file works with TauCeti's
general record `AnalyticLFunctionData`, which already allows arbitrary complex shifts, and proves
the analytic input of every de la Vallée Poussin argument for it:

* `ShiftBound d H`: every gamma shift has `Re ≥ 0` and `‖·‖ ≤ H` (the infinity-type height).
* `StandardL d`: Dirichlet agreement, meromorphic continuation, functional equation, order `≤ 1`
  of the entire completion, nonvanishing of the entire completion on `Re s ≥ 1`, and recorded
  poles in `Re s ≤ 1`. These hold for Hecke L-functions of unitary Grössencharacters.
* `norm_logDeriv_gammaFactor_le_shift`: `‖γ'/γ(s)‖ ≤ C · deg · log(|Im s| + H + 5)` on
  `1/2 ≤ Re s ≤ 2`, uniformly in the shifts.
* `neg_re_logDeriv_LSeries_le`: **Landau's inequality.** For `1 < Re s ≤ 2` and any finite set
  `F` of points,
  `-Re L'/L(s) ≤ ½ log N + C · deg · log(|t| + H + 5) + Σ_p m_p Re 1/(s - p) - Σ_{ρ ∈ F} m(ρ) Re 1/(s - ρ)`,
  where `p` runs over the recorded poles and `m(ρ)` is the order of the zero of the entire
  completion at `ρ`. The constant `C` is absolute.

The Hadamard input is PaperLib's `re_logDeriv_entireCompletion_eq_tsum`
(google-deepmind/formal-papers @73c76b4, `HeckeAnalytic/Hadamard.lean`, copied verbatim).
-/

open Complex ComplexConjugate Filter Topology
open TauCeti.LFunctions PaperLib.LSeries

namespace ManinKP.Kai

/-- Gamma shifts with nonnegative real part and norm at most `H` (the infinity-type height). -/
def ShiftBound (d : AnalyticLFunctionData) (H : ℝ) : Prop :=
  (∀ μ ∈ d.gammaR, 0 ≤ μ.re ∧ ‖μ‖ ≤ H) ∧ (∀ ν ∈ d.gammaC, 0 ≤ ν.re ∧ ‖ν‖ ≤ H)

/-- The standard analytic properties of a (primitive) Hecke L-function, for a general record. -/
structure StandardL (d : AnalyticLFunctionData) : Prop where
  dir : d.HasDirichletAgreement
  mero : d.HasMeromorphicContinuation
  fe : d.HasFunctionalEquation
  order : TauCeti.OrderLE d.entireCompletion 1
  ne_zero : ∀ z : ℂ, 1 ≤ z.re → d.entireCompletion z ≠ 0
  pole_re : ∀ p : ℂ, d.polarOrder p ≠ 0 → p.re ≤ 1

/-- Multiplicity of a zero of the entire completion. -/
noncomputable abbrev zmult (d : AnalyticLFunctionData) (ρ : ℂ) : ℕ :=
  analyticOrderNatAt d.entireCompletion ρ

namespace StandardL

variable {d : AnalyticLFunctionData}

theorem re_mem_Ioo (hd : StandardL d) {ρ : ℂ} (hρ : d.entireCompletion ρ = 0) :
    ρ.re ∈ Set.Ioo 0 1 :=
  AnalyticLFunctionData.HasFunctionalEquation.re_mem_Ioo_of_entireCompletion_eq_zero
    hd.mero hd.fe hd.ne_zero hρ

theorem entireCompletion_zero_ne (hd : StandardL d) : d.entireCompletion 0 ≠ 0 :=
  AnalyticLFunctionData.HasFunctionalEquation.entireCompletion_ne_zero_of_re_nonpos
    hd.mero hd.fe hd.ne_zero (by simp)

theorem strip (hd : StandardL d) (ρ : ℂ) (hρ : d.entireCompletion ρ = 0) :
    0 ≤ ρ.re ∧ ρ.re ≤ 1 :=
  ⟨(hd.re_mem_Ioo hρ).1.le, (hd.re_mem_Ioo hρ).2.le⟩

theorem zmult_eq_zero (hd : StandardL d) {ρ : ℂ} (h : d.entireCompletion ρ ≠ 0) :
    zmult d ρ = 0 := by
  rw [zmult, analyticOrderNatAt,
    (hd.mero.analyticAt_entireCompletion ρ).analyticOrderAt_eq_zero.mpr h]
  simp

theorem one_le_zmult (hd : StandardL d) {ρ : ℂ} (hρ : d.entireCompletion ρ = 0) :
    1 ≤ zmult d ρ := by
  have h0 := hd.entireCompletion_zero_ne
  have hE_ntop : analyticOrderAt d.entireCompletion ρ ≠ ⊤ := fun htop ↦
    h0 (AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (fun z _ ↦ hd.mero.differentiable_entireCompletion.analyticAt z)
      isPreconnected_univ (Set.mem_univ ρ) (analyticOrderAt_eq_top.mp htop) (Set.mem_univ 0))
  have hne0 : analyticOrderAt d.entireCompletion ρ ≠ 0 := by
    rw [Ne, (hd.mero.differentiable_entireCompletion.analyticAt ρ).analyticOrderAt_eq_zero]
    exact not_not.mpr hρ
  cases ho : analyticOrderAt d.entireCompletion ρ with
  | top => exact absurd ho hE_ntop
  | coe n =>
    simp only [zmult, analyticOrderNatAt, ho, ENat.toNat_natCast]
    exact Nat.pos_of_ne_zero fun h ↦ hne0 (by simp [ho, h])

end StandardL

/-! ### Gamma factor with shifts -/

theorem gammaFactor_ne_zero_of_shiftBound {d : AnalyticLFunctionData} {H : ℝ}
    (hH : ShiftBound d H) {s : ℂ} (hs : 0 < s.re) : d.gammaFactor s ≠ 0 := by
  rw [Ne, d.gammaFactor_eq_zero_iff]
  rintro (⟨μ, hμ, n, hn⟩ | ⟨ν, hν, n, hn⟩)
  · have hre := congrArg Complex.re hn
    simp only [add_re, neg_re, mul_re, re_ofNat, im_ofNat, natCast_re, natCast_im, mul_zero,
      sub_zero] at hre
    linarith [(hH.1 μ hμ).1, Nat.cast_nonneg (α := ℝ) n]
  · have hre := congrArg Complex.re hn
    simp only [add_re, neg_re, natCast_re] at hre
    linarith [(hH.2 ν hν).1, Nat.cast_nonneg (α := ℝ) n]

lemma one_le_log_five_add {x : ℝ} (hx : 0 ≤ x) : 1 ≤ Real.log (x + 5) := by
  have h5 : Real.exp 1 ≤ 5 := by
    have := Real.exp_one_lt_d9; linarith
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith

lemma log_pi_le_two : Real.log Real.pi ≤ 2 := by
  rw [Real.log_le_iff_le_exp Real.pi_pos]
  have h1 : (2 : ℝ) + 1 ≤ Real.exp 2 := by
    have := Real.add_one_le_exp (2 : ℝ); linarith
  have h2 : (1 : ℝ) + 2 + 2 ^ 2 / 2 ≤ Real.exp 2 := by
    have := Real.quadratic_le_exp_of_nonneg (x := (2 : ℝ)) (by norm_num)
    linarith
  linarith [Real.pi_lt_four]

lemma log_two_pi_le_two : Real.log (2 * Real.pi) ≤ 2 := by
  rw [Real.log_le_iff_le_exp (by positivity)]
  have he : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have h1 := Real.exp_one_gt_d9
  have h2 : (7 : ℝ) ≤ Real.exp 2 := by rw [he]; nlinarith
  have : 2 * Real.pi ≤ 2 * 3.15 := by linarith [Real.pi_lt_d2]
  linarith

lemma norm_sum_map_le {α : Type*} (m : Multiset α) (f : α → ℂ) (B : ℝ)
    (h : ∀ a ∈ m, ‖f a‖ ≤ B) : ‖(m.map f).sum‖ ≤ (m.card : ℝ) * B := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    have h1 := h a (Multiset.mem_cons_self a m)
    have h2 := ih fun x hx ↦ h x (Multiset.mem_cons_of_mem hx)
    calc ‖f a + (m.map f).sum‖ ≤ ‖f a‖ + ‖(m.map f).sum‖ := norm_add_le _ _
      _ ≤ B + (m.card : ℝ) * B := add_le_add h1 h2
      _ = ((m.card + 1 : ℕ) : ℝ) * B := by push_cast; ring

/-- **Uniform bound for the logarithmic derivative of a shifted gamma factor.** -/
theorem norm_logDeriv_gammaFactor_le_shift :
    ∃ C > (0 : ℝ), ∀ (d : AnalyticLFunctionData) (H : ℝ), ShiftBound d H → 0 ≤ H →
      ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 2 →
        ‖logDeriv d.gammaFactor s‖ ≤ C * (d.degree : ℝ) * Real.log (|s.im| + H + 5) := by
  obtain ⟨C₀, hC₀, hdig⟩ := norm_logDeriv_Gamma_le_of_quarter_le_re
  refine ⟨C₀ + 2, by linarith, fun d H hH hH0 s hlo hhi ↦ ?_⟩
  set Lg : ℝ := Real.log (|s.im| + H + 5) with hLg
  have hL1 : 1 ≤ Lg := one_le_log_five_add (by positivity)
  have hs_norm : ‖s‖ ≤ 2 + |s.im| := by
    have := Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_nonneg (by linarith : 0 ≤ s.re)] at this
    linarith
  have hlog_mono : ∀ w : ℂ, ‖w‖ ≤ ‖s‖ + H → Real.log (‖w‖ + 3) ≤ Lg := fun w hw ↦
    Real.log_le_log (by positivity) (by linarith)
  have hne := gammaFactor_ne_zero_of_shiftBound hH (s := s) (by linarith)
  rw [logDeriv_gammaFactor_eq_sum hne]
  have hR : ‖(d.gammaR.map fun μ ↦ logDeriv Complex.Gammaℝ (s + μ)).sum‖ ≤
      (d.gammaR.card : ℝ) * ((C₀ + 2) * Lg) := by
    refine norm_sum_map_le _ _ _ fun μ hμ ↦ ?_
    obtain ⟨hμre, hμn⟩ := hH.1 μ hμ
    have hz : 0 < (s + μ).re := by simp; linarith
    have hnp : ∀ n : ℕ, s + μ ≠ -(2 * (n : ℂ)) := by
      intro n hn
      have hre := congrArg Complex.re hn
      simp only [neg_re, mul_re, re_ofNat, im_ofNat, natCast_re, natCast_im, mul_zero,
        sub_zero] at hre
      linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [Complex.logDeriv_Gammaℝ hnp]
    have hq : 1 / 4 ≤ ((s + μ) / 2).re := by simp; linarith
    have hd := hdig ((s + μ) / 2) hq
    have hdg : Complex.digamma ((s + μ) / 2) =
        deriv Complex.Gamma ((s + μ) / 2) / Complex.Gamma ((s + μ) / 2) := by
      rw [Complex.digamma_def, logDeriv_apply]
    have hnorm : ‖(s + μ) / 2‖ ≤ ‖s‖ + H := by
      rw [norm_div, Complex.norm_two]
      have := norm_add_le s μ
      linarith [norm_nonneg (s + μ)]
    have hlg := hlog_mono _ hnorm
    have hpi : |Real.log Real.pi| ≤ 2 := by
      rw [abs_of_nonneg (Real.log_nonneg (by linarith [Real.pi_gt_three]))]
      exact log_pi_le_two
    calc ‖Complex.digamma ((s + μ) / 2) / 2 - (Real.log Real.pi : ℂ) / 2‖
        ≤ ‖Complex.digamma ((s + μ) / 2) / 2‖ + ‖(Real.log Real.pi : ℂ) / 2‖ := norm_sub_le _ _
      _ = ‖Complex.digamma ((s + μ) / 2)‖ / 2 + |Real.log Real.pi| / 2 := by
          rw [norm_div, norm_div, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ C₀ * Lg / 2 + 2 / 2 := by
          rw [hdg]
          gcongr
          exact hd.trans (mul_le_mul_of_nonneg_left hlg hC₀.le)
      _ ≤ (C₀ + 2) * Lg := by nlinarith
  have hC : ‖(d.gammaC.map fun ν ↦ logDeriv Complex.Gammaℂ (s + ν)).sum‖ ≤
      (d.gammaC.card : ℝ) * (2 * ((C₀ + 2) * Lg)) := by
    refine norm_sum_map_le _ _ _ fun ν hν ↦ ?_
    obtain ⟨hνre, hνn⟩ := hH.2 ν hν
    have hnp : ∀ n : ℕ, s + ν ≠ -(n : ℂ) := by
      intro n hn
      have hre := congrArg Complex.re hn
      simp only [add_re, neg_re, natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [Complex.logDeriv_Gammaℂ hnp]
    have hq : 1 / 4 ≤ (s + ν).re := by simp; linarith
    have hd := hdig (s + ν) hq
    have hdg : Complex.digamma (s + ν) = deriv Complex.Gamma (s + ν) / Complex.Gamma (s + ν) := by
      rw [Complex.digamma_def, logDeriv_apply]
    have hnorm : ‖s + ν‖ ≤ ‖s‖ + H := by
      have := norm_add_le s ν
      linarith
    have hlg := hlog_mono _ hnorm
    have hpi : |Real.log (2 * Real.pi)| ≤ 2 := by
      rw [abs_of_nonneg (Real.log_nonneg (by linarith [Real.pi_gt_three]))]
      exact log_two_pi_le_two
    calc ‖Complex.digamma (s + ν) - (Real.log (2 * Real.pi) : ℂ)‖
        ≤ ‖Complex.digamma (s + ν)‖ + ‖(Real.log (2 * Real.pi) : ℂ)‖ := norm_sub_le _ _
      _ = ‖Complex.digamma (s + ν)‖ + |Real.log (2 * Real.pi)| := by
          rw [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ C₀ * Lg + 2 := by
          rw [hdg]
          gcongr
          exact hd.trans (mul_le_mul_of_nonneg_left hlg hC₀.le)
      _ ≤ 2 * ((C₀ + 2) * Lg) := by nlinarith
  have hdeg : (d.degree : ℝ) = (d.gammaR.card : ℝ) + 2 * (d.gammaC.card : ℝ) := by
    rw [d.degree_def]; push_cast; ring
  calc _ ≤ ‖(d.gammaR.map fun μ ↦ logDeriv Complex.Gammaℝ (s + μ)).sum‖ +
        ‖(d.gammaC.map fun ν ↦ logDeriv Complex.Gammaℂ (s + ν)).sum‖ := norm_add_le _ _
    _ ≤ (d.gammaR.card : ℝ) * ((C₀ + 2) * Lg) + (d.gammaC.card : ℝ) * (2 * ((C₀ + 2) * Lg)) :=
        add_le_add hR hC
    _ = (C₀ + 2) * (d.degree : ℝ) * Lg := by rw [hdeg]; ring

/-! ### Landau's inequality -/

/-- For `Re s > 1` the uncompleted L-function and the Dirichlet series have the same logarithmic
derivative. -/
theorem logDeriv_lFunction_eq_LSeries {d : AnalyticLFunctionData} {H : ℝ} (hd : StandardL d)
    (hH : ShiftBound d H) {s : ℂ} (hs : 1 < s.re) :
    logDeriv (lFunction d) s = logDeriv (LSeries d.coeff) s := by
  have hev : lFunction d =ᶠ[𝓝 s] LSeries d.coeff := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds hs] with z hz
    have hz' : 1 < z.re := hz
    have hp : d.polarOrder z = 0 := by
      by_contra hne
      have := hd.pole_re z hne
      linarith
    exact HasDirichletAgreement.lFunction_eq_LSeries hd.dir hd.mero hz' hp
      (gammaFactor_ne_zero_of_shiftBound hH (by linarith))
  exact (logDeriv_congr_nhds hev).eq_of_nhds

/-- Every term `m(ρ) Re 1/(s - ρ)` of the Hadamard sum is nonnegative when `Re s > 1`. -/
theorem zmult_mul_re_inv_nonneg {d : AnalyticLFunctionData} (hd : StandardL d) {s : ℂ}
    (hs : 1 < s.re) (ρ : ℂ) : 0 ≤ (zmult d ρ : ℝ) * ((s - ρ)⁻¹).re := by
  by_cases hρ : d.entireCompletion ρ = 0
  · refine mul_nonneg (Nat.cast_nonneg _) ?_
    have hle := (hd.strip ρ hρ).2
    rw [Complex.inv_re]
    exact div_nonneg (by simp; linarith) (Complex.normSq_nonneg _)
  · rw [hd.zmult_eq_zero hρ]; simp

/-- **Landau's inequality** for a standard L-function with shifted gamma factor. -/
theorem neg_re_logDeriv_LSeries_le :
    ∃ C > (0 : ℝ), ∀ (d : AnalyticLFunctionData) (H : ℝ), StandardL d → ShiftBound d H → 0 ≤ H →
      ∀ s : ℂ, 1 < s.re → s.re ≤ 2 → ∀ F : Finset ℂ,
        -(logDeriv (LSeries d.coeff) s).re ≤
          Real.log ((d.conductor : ℕ) : ℝ) / 2 +
            C * (d.degree : ℝ) * Real.log (|s.im| + H + 5) +
            (∑ p ∈ d.polarOrder.support, (d.polarOrder p : ℝ) * ((s - p)⁻¹).re) -
            ∑ ρ ∈ F, (zmult d ρ : ℝ) * ((s - ρ)⁻¹).re := by
  obtain ⟨C, hC, hγb⟩ := norm_logDeriv_gammaFactor_le_shift
  refine ⟨C, hC, fun d H hd hH hH0 s hs1 hs2 F ↦ ?_⟩
  have hγ : d.gammaFactor s ≠ 0 := gammaFactor_ne_zero_of_shiftBound hH (by linarith)
  have hp : d.polarOrder s = 0 := by
    by_contra hne
    have := hd.pole_re s hne
    linarith
  have hΛ : d.entireCompletion s ≠ 0 := hd.ne_zero s hs1.le
  have hL : lFunction d s ≠ 0 := by
    intro h0
    apply hΛ
    rw [hd.mero.entireCompletion_eq hp,
      HasMeromorphicContinuation.completed_eq_mul_lFunction hd.mero hp hγ, h0]
    ring
  have hdec := logDeriv_entireCompletion_eq_add_logDeriv_lFunction hd.mero hp hγ hL
  rw [logDeriv_lFunction_eq_LSeries hd hH hs1] at hdec
  obtain ⟨hsum, hhad⟩ := re_logDeriv_entireCompletion_eq_tsum hd.mero hd.fe hd.order
    hd.entireCompletion_zero_ne (hd.strip) hΛ
  have hpart : ∑ ρ ∈ F, (zmult d ρ : ℝ) * ((s - ρ)⁻¹).re ≤
      ∑' ρ : ℂ, (analyticOrderNatAt d.entireCompletion ρ : ℝ) * ((s - ρ)⁻¹).re :=
    hsum.sum_le_tsum F fun ρ _ ↦ zmult_mul_re_inv_nonneg hd hs1 ρ
  have hre_dec : (logDeriv d.entireCompletion s).re =
      (∑ p ∈ d.polarOrder.support, (d.polarOrder p : ℝ) * ((s - p)⁻¹).re) +
        Real.log ((d.conductor : ℕ) : ℝ) / 2 + (logDeriv d.gammaFactor s).re +
        (logDeriv (LSeries d.coeff) s).re := by
    rw [hdec]
    have hsumre : (∑ p ∈ d.polarOrder.support, (d.polarOrder p : ℂ) / (s - p)).re =
        ∑ p ∈ d.polarOrder.support, (d.polarOrder p : ℝ) * ((s - p)⁻¹).re := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [div_eq_mul_inv, ← Complex.ofReal_natCast, Complex.re_ofReal_mul]
    have hlogre : ((Real.log ((d.conductor : ℕ) : ℝ) : ℂ) / 2).re =
        Real.log ((d.conductor : ℕ) : ℝ) / 2 := by
      first
        | rw [Complex.div_ofNat_re, Complex.ofReal_re]
        | simp
    simp only [add_re]
    rw [hsumre, hlogre]
  have hγre : (logDeriv d.gammaFactor s).re ≤ C * (d.degree : ℝ) * Real.log (|s.im| + H + 5) :=
    (Complex.re_le_norm _).trans (hγb d H hH hH0 s (by linarith) hs2)
  have hld : (logDeriv d.entireCompletion s).re =
      ∑' ρ : ℂ, (analyticOrderNatAt d.entireCompletion ρ : ℝ) * ((s - ρ)⁻¹).re := by
    rw [logDeriv_apply]; exact hhad
  linarith

end ManinKP.Kai
