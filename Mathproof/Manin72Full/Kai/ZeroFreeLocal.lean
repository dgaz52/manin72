module

public import Mathproof.Manin72Full.Kai.ZeroFreeCount

@[expose] public section

/-!
# K1-2 (Kai campaign): the local partial-fraction formula for `L'/L`, with shifted gamma factors

The input to every contour-shift explicit formula is the classical local formula
(Davenport, *Multiplicative Number Theory*, Ch. 15–16, Lemma (16.1) form):
for `1/2 ≤ Re s ≤ 2`,
`L'/L(s) + Σ_p m_p/(s - p) = Σ_{|Im ρ - Im s| ≤ 1} m(ρ)/(s - ρ) + O(log N + deg · log(|t| + H + 5) + Σ_p m_p + M)`,
where `p` runs over the recorded poles, `M` bounds `|L'/L|` on `Re s = 2`, and the implied
constant is absolute. It is proved here for every `StandardL` record with `ShiftBound d H`, so it
covers unitary Grössencharacters with infinity type uniformly in the infinity-type height `H`.

The proof is Davenport's: subtract the Hadamard formulas at `s` and `s₂ = 2 + i Im s`, and bound
every remaining zero term by `4 Re 1/(s₂ - ρ)`. Summed over all zeros that is `4 Re Λ'/Λ(s₂)`, which
is bounded by Landau's identity at `s₂`. No zero counting in dyadic windows is needed.

## Main results
* `exists_nearZeros`: the zeros with `|Im ρ - t| ≤ 1` form a finite set.
* `local_logDeriv_bound`: the local formula above, with an absolute constant.
-/

open Complex ComplexConjugate Filter Topology
open TauCeti.LFunctions PaperLib.LSeries

namespace ManinKP.Kai

/-- The polar part `Σ_p m_p / (s - p)` of the logarithmic derivative of the completion. -/
noncomputable def polarPart (d : AnalyticLFunctionData) (s : ℂ) : ℂ :=
  ∑ p ∈ d.polarOrder.support, (d.polarOrder p : ℂ) / (s - p)

/-- The total polar order `Σ_p m_p`. -/
noncomputable def polarDeg (d : AnalyticLFunctionData) : ℝ :=
  ∑ p ∈ d.polarOrder.support, (d.polarOrder p : ℝ)

theorem norm_polarPart_le {d : AnalyticLFunctionData} (hd : StandardL d) {s : ℂ}
    (hs : 2 ≤ s.re) : ‖polarPart d s‖ ≤ polarDeg d := by
  unfold polarPart polarDeg
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp ↦ ?_)
  have hpre := hd.pole_re p (Finsupp.mem_support_iff.mp hp)
  have hre : 1 ≤ (s - p).re := by simp; linarith
  have hn : 1 ≤ ‖s - p‖ := le_trans hre (Complex.re_le_norm _)
  rw [norm_div, Complex.norm_natCast]
  have := Nat.cast_nonneg (α := ℝ) (d.polarOrder p)
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem polarDeg_nonneg (d : AnalyticLFunctionData) : 0 ≤ polarDeg d :=
  Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

/-- `Re (polarPart d s) = Σ_p m_p Re 1/(s - p)`. -/
theorem re_polarPart (d : AnalyticLFunctionData) (s : ℂ) :
    (polarPart d s).re = ∑ p ∈ d.polarOrder.support, (d.polarOrder p : ℝ) * ((s - p)⁻¹).re := by
  unfold polarPart
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [div_eq_mul_inv, ← Complex.ofReal_natCast, Complex.re_ofReal_mul]

/-- The logarithmic-derivative decomposition at a regular point with `Re s > 0`. -/
theorem logDeriv_entire_decomp {d : AnalyticLFunctionData} {H : ℝ} (hd : StandardL d)
    (hH : ShiftBound d H) {s : ℂ} (hs : 0 < s.re) (hp : d.polarOrder s = 0)
    (hΛ : d.entireCompletion s ≠ 0) :
    logDeriv d.entireCompletion s =
      polarPart d s + (Real.log ((d.conductor : ℕ) : ℝ) : ℂ) / 2 + logDeriv d.gammaFactor s +
        logDeriv (lFunction d) s := by
  have hγ : d.gammaFactor s ≠ 0 := gammaFactor_ne_zero_of_shiftBound hH hs
  have hL : lFunction d s ≠ 0 := by
    intro h0
    apply hΛ
    rw [hd.mero.entireCompletion_eq hp,
      HasMeromorphicContinuation.completed_eq_mul_lFunction hd.mero hp hγ, h0]
    ring
  exact logDeriv_entireCompletion_eq_add_logDeriv_lFunction hd.mero hp hγ hL

/-! ### Finiteness of the near zeros -/

/-- The zeros with `|Im ρ - t| ≤ 1` form a finite set (of the entire completion). -/
theorem exists_nearZeros {d : AnalyticLFunctionData} (hd : StandardL d) (t : ℝ) :
    ∃ F : Finset ℂ, ∀ ρ : ℂ, ρ ∈ F ↔ (d.entireCompletion ρ = 0 ∧ |ρ.im - t| ≤ 1) := by
  set s₂ : ℂ := 2 + (t : ℂ) * I with hs₂
  have hs₂re : s₂.re = 2 := by simp [hs₂]
  have hs₂im : s₂.im = t := by simp [hs₂]
  have hΛ : d.entireCompletion s₂ ≠ 0 := hd.ne_zero s₂ (by rw [hs₂re]; norm_num)
  obtain ⟨hsum, -⟩ := re_logDeriv_entireCompletion_eq_tsum hd.mero hd.fe hd.order
    hd.entireCompletion_zero_ne hd.strip hΛ
  have hfin : {ρ : ℂ | ¬ (analyticOrderNatAt d.entireCompletion ρ : ℝ) * ((s₂ - ρ)⁻¹).re <
      1 / 5}.Finite := by
    have := hsum.tendsto_cofinite_zero
    exact this.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 5))
  have hsub : {ρ : ℂ | d.entireCompletion ρ = 0 ∧ |ρ.im - t| ≤ 1} ⊆
      {ρ : ℂ | ¬ (analyticOrderNatAt d.entireCompletion ρ : ℝ) * ((s₂ - ρ)⁻¹).re < 1 / 5} := by
    rintro ρ ⟨hz, hw⟩
    simp only [Set.mem_setOf_eq, not_lt]
    have hβ := hd.re_mem_Ioo hz
    have hm : (1 : ℝ) ≤ (analyticOrderNatAt d.entireCompletion ρ : ℝ) := by
      exact_mod_cast hd.one_le_zmult hz
    have hre : 1 / 5 ≤ ((s₂ - ρ)⁻¹).re := by
      rw [Complex.inv_re, Complex.normSq_apply]
      have hx : (s₂ - ρ).re = 2 - ρ.re := by simp [hs₂re]
      have hy : (s₂ - ρ).im = t - ρ.im := by simp [hs₂im]
      rw [hx, hy]
      have hy1 : (t - ρ.im) * (t - ρ.im) ≤ 1 := by
        have : |t - ρ.im| ≤ 1 := by rw [abs_sub_comm]; exact hw
        have h0 : 0 ≤ |t - ρ.im| := abs_nonneg _
        have : |t - ρ.im| * |t - ρ.im| ≤ 1 := by nlinarith
        rwa [← abs_mul, abs_mul_self] at this
      rw [le_div_iff₀ (by nlinarith [hβ.2])]
      nlinarith [hβ.1, hβ.2]
    have h0 : 0 ≤ ((s₂ - ρ)⁻¹).re := by linarith
    nlinarith
  obtain ⟨F, hF⟩ := (hfin.subset hsub).exists_finset
  exact ⟨F, fun ρ ↦ by rw [hF]; rfl⟩

/-! ### Pointwise comparison with `Re 1/(s₂ - ρ)` -/

theorem norm_inv_le_three_re {w : ℂ} (hre1 : 1 ≤ w.re) (hn : Complex.normSq w ≤ 9) :
    ‖w⁻¹‖ ≤ 3 * (w⁻¹).re := by
  have hpos : 0 < Complex.normSq w := by
    rw [Complex.normSq_apply]; nlinarith [mul_self_nonneg w.im]
  have hnorm : ‖w‖ ^ 2 = Complex.normSq w := Complex.sq_norm w
  have hw0 : 0 < ‖w‖ := by
    rcases (norm_nonneg w).lt_or_eq with h | h
    · exact h
    · rw [← h] at hnorm; simp at hnorm; linarith
  have hw3 : ‖w‖ ≤ 3 := by nlinarith
  rw [norm_inv, Complex.inv_re, ← hnorm]
  rw [inv_le_iff_one_le_mul₀ hw0]
  have hr : 3 * (w.re / ‖w‖ ^ 2) * ‖w‖ = 3 * w.re * ‖w‖ / ‖w‖ ^ 2 := by ring
  rw [hr, le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hw3 hw0.le, mul_le_mul_of_nonneg_right hre1 hw0.le]

theorem norm_inv_sub_inv_le {s s₂ ρ : ℂ} (hsre : 1 / 2 ≤ s.re) (hsre2 : s.re ≤ 2)
    (hs₂ : s₂ = 2 + (s.im : ℂ) * I) (hβl : 0 ≤ ρ.re) (hβ : ρ.re ≤ 1)
    (hγ : 1 < |ρ.im - s.im|) :
    ‖(s - ρ)⁻¹ - (s₂ - ρ)⁻¹‖ ≤ 4 * ((s₂ - ρ)⁻¹).re := by
  set u := s - ρ with hu
  set w := s₂ - ρ with hw
  have hwre : w.re = 2 - ρ.re := by simp [hw, hs₂]
  have hwim : w.im = s.im - ρ.im := by simp [hw, hs₂]
  have huim : u.im = s.im - ρ.im := by simp [hu]
  have hg2 : 1 < (s.im - ρ.im) ^ 2 := by
    have : |s.im - ρ.im| = |ρ.im - s.im| := abs_sub_comm _ _
    have h1 : 1 < |s.im - ρ.im| := this ▸ hγ
    have := sq_abs (s.im - ρ.im)
    nlinarith [abs_nonneg (s.im - ρ.im)]
  -- norms
  have hnu2 : (s.im - ρ.im) ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, huim]; nlinarith [mul_self_nonneg u.re]
  have hnw2 : ‖w‖ ^ 2 = (2 - ρ.re) ^ 2 + (s.im - ρ.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hwre, hwim]; ring
  have hβ0 : 1 ≤ 2 - ρ.re := by linarith
  have hu0 : 0 < ‖u‖ := by
    have : 0 < ‖u‖ ^ 2 := by linarith
    by_contra hle; push Not at hle
    have h0 : ‖u‖ = 0 := le_antisymm hle (norm_nonneg u)
    rw [h0] at this; norm_num at this
  have hw0 : 0 < ‖w‖ := by
    have : 0 < ‖w‖ ^ 2 := by rw [hnw2]; positivity
    by_contra hle; push Not at hle
    have h0 : ‖w‖ = 0 := le_antisymm hle (norm_nonneg w)
    rw [h0] at this; norm_num at this
  have hune : u ≠ 0 := norm_pos_iff.mp hu0
  have hwne : w ≠ 0 := norm_pos_iff.mp hw0
  -- the difference
  have hdiff : u⁻¹ - w⁻¹ = (w - u) / (u * w) := by field_simp
  have hwu : w - u = ((2 - s.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [hw, hu, hs₂]
  rw [hdiff, hwu, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by linarith)]
  -- right side: `Re w⁻¹ = (2 - β)/‖w‖² ≥ 1/‖w‖²`
  have hrew : (w⁻¹).re = (2 - ρ.re) / ‖w‖ ^ 2 := by
    rw [Complex.inv_re, hwre, Complex.sq_norm]
  rw [hrew]
  -- `‖w‖² ≤ 5 ‖u‖²`
  have h5 : ‖w‖ ^ 2 ≤ 5 * ‖u‖ ^ 2 := by
    rw [hnw2]
    have : (2 - ρ.re) ^ 2 ≤ 4 := by nlinarith
    nlinarith
  -- `(3/2)/(‖u‖‖w‖) ≤ 4/‖w‖² ≤ 4 (2-β)/‖w‖²`
  have hkey : (2 - s.re) / (‖u‖ * ‖w‖) ≤ 4 / ‖w‖ ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    -- `(2 - σ) ‖w‖² ≤ 4 ‖u‖ ‖w‖`, i.e. `(2 - σ) ‖w‖ ≤ 4 ‖u‖`
    have hσ : 2 - s.re ≤ 3 / 2 := by linarith
    have h0 : 0 ≤ 2 - s.re := by linarith
    have h1 : (2 - s.re) * ‖w‖ ≤ 4 * ‖u‖ := by
      have hsq : ((2 - s.re) * ‖w‖) ^ 2 ≤ (4 * ‖u‖) ^ 2 := by
        have h94 : (2 - s.re) ^ 2 ≤ 9 / 4 := by nlinarith
        rw [mul_pow, mul_pow]
        calc (2 - s.re) ^ 2 * ‖w‖ ^ 2 ≤ 9 / 4 * ‖w‖ ^ 2 :=
              mul_le_mul_of_nonneg_right h94 (sq_nonneg _)
          _ ≤ 9 / 4 * (5 * ‖u‖ ^ 2) := by gcongr
          _ ≤ 4 ^ 2 * ‖u‖ ^ 2 := by nlinarith [sq_nonneg ‖u‖]
      exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hsq
    have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg w)
    nlinarith [norm_nonneg w]
  have hfin : 4 / ‖w‖ ^ 2 ≤ 4 * ((2 - ρ.re) / ‖w‖ ^ 2) := by
    rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
    linarith
  linarith

/-! ### The local formula -/

/-- **Local partial-fraction formula for `L'/L`** (Davenport (16.1)), uniform in the conductor, the
degree and the infinity-type height. -/
theorem local_logDeriv_bound :
    ∃ C > (0 : ℝ), ∀ (d : AnalyticLFunctionData) (H : ℝ), StandardL d → ShiftBound d H → 0 ≤ H →
      ∀ M : ℝ, (∀ t : ℝ, ‖logDeriv (LSeries d.coeff) (2 + t * I)‖ ≤ M) →
      ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 2 → d.polarOrder s = 0 → d.entireCompletion s ≠ 0 →
      ∀ F : Finset ℂ, (∀ ρ : ℂ, ρ ∈ F ↔ (d.entireCompletion ρ = 0 ∧ |ρ.im - s.im| ≤ 1)) →
        ‖logDeriv (lFunction d) s + polarPart d s - ∑ ρ ∈ F, (zmult d ρ : ℂ) / (s - ρ)‖ ≤
          C * (Real.log ((d.conductor : ℕ) : ℝ) + (d.degree : ℝ) * Real.log (|s.im| + H + 5) +
            polarDeg d + M) := by
  obtain ⟨C₀, hC₀, hγb⟩ := norm_logDeriv_gammaFactor_le_shift
  refine ⟨6 * C₀ + 8, by positivity, ?_⟩
  intro d H hd hH hH0 M hM s hs1 hs2 hp hΛ F hF
  set s₂ : ℂ := 2 + (s.im : ℂ) * I with hs₂
  have hs₂re : s₂.re = 2 := by simp [hs₂]
  have hs₂im : s₂.im = s.im := by simp [hs₂]
  have hp₂ : d.polarOrder s₂ = 0 := by
    by_contra hne; have := hd.pole_re s₂ hne; linarith
  have hΛ₂ : d.entireCompletion s₂ ≠ 0 := hd.ne_zero s₂ (by rw [hs₂re]; norm_num)
  set lam := Real.log (|s.im| + H + 5) with hlam
  have hlam1 : 1 ≤ lam := one_le_log_add_five (by positivity)
  have hdeg0 := Nat.cast_nonneg (α := ℝ) d.degree
  have hlogN := log_conductor_nonneg d
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0)
  have hP0 := polarDeg_nonneg d
  -- decompositions
  have hdec := logDeriv_entire_decomp hd hH (by linarith) hp hΛ
  have hdec₂ := logDeriv_entire_decomp hd hH (by rw [hs₂re]; norm_num) hp₂ hΛ₂
  rw [logDeriv_lFunction_eq_LSeries hd hH (by rw [hs₂re]; norm_num)] at hdec₂
  -- Hadamard difference
  have hEne : d.entireCompletion ≠ 0 := fun h ↦ hΛ (by simp [h])
  obtain ⟨hgsum, hgeq⟩ := logDeriv_sub_logDeriv_hadamard_orderOne
    hd.mero.differentiable_entireCompletion hEne hd.order hΛ hΛ₂
  rw [← logDeriv_apply, ← logDeriv_apply] at hgeq
  -- the real identity at `s₂`
  obtain ⟨hrsum, hreq⟩ := re_logDeriv_entireCompletion_eq_tsum hd.mero hd.fe hd.order
    hd.entireCompletion_zero_ne hd.strip hΛ₂
  rw [← logDeriv_apply] at hreq
  set g : ℂ → ℂ := fun ρ ↦
    (analyticOrderNatAt d.entireCompletion ρ : ℂ) * ((s - ρ)⁻¹ - (s₂ - ρ)⁻¹) with hgdef
  set h : ℂ → ℂ := fun ρ ↦ if ρ ∈ F then 0 else g ρ with hhdef
  set r : ℂ → ℝ := fun ρ ↦ (analyticOrderNatAt d.entireCompletion ρ : ℝ) * ((s₂ - ρ)⁻¹).re
    with hrdef
  -- split the Hadamard sum
  have hsplit : ∑' ρ, g ρ = (∑ ρ ∈ F, g ρ) + ∑' ρ, h ρ := by
    have hfinpart : ∑' ρ, (if ρ ∈ F then g ρ else 0) = ∑ ρ ∈ F, g ρ := by
      rw [tsum_eq_sum (s := F) (fun b hb ↦ by simp [hb])]
      exact Finset.sum_congr rfl fun ρ hρ ↦ by simp [hρ]
    have hfs : Summable (fun ρ ↦ if ρ ∈ F then g ρ else 0) :=
      summable_of_ne_finset_zero (s := F) (fun b hb ↦ by simp [hb])
    have hhs : Summable h := by
      have : h = fun ρ ↦ g ρ - (if ρ ∈ F then g ρ else 0) := by
        funext ρ; by_cases hρ : ρ ∈ F <;> simp [hhdef, hρ]
      rw [this]; exact hgsum.sub hfs
    rw [← hfinpart, ← hfs.tsum_add hhs]
    congr 1; funext ρ; by_cases hρ : ρ ∈ F <;> simp [hhdef, hρ]
  -- identity for the quantity to bound
  have hident : logDeriv (lFunction d) s + polarPart d s - ∑ ρ ∈ F, (zmult d ρ : ℂ) / (s - ρ) =
      polarPart d s₂ + logDeriv d.gammaFactor s₂ + logDeriv (LSeries d.coeff) s₂ -
        logDeriv d.gammaFactor s -
        (∑ ρ ∈ F, (zmult d ρ : ℂ) * (s₂ - ρ)⁻¹) + ∑' ρ, h ρ := by
    have hFg : ∑ ρ ∈ F, g ρ = ∑ ρ ∈ F, (zmult d ρ : ℂ) / (s - ρ) -
        ∑ ρ ∈ F, (zmult d ρ : ℂ) * (s₂ - ρ)⁻¹ := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      simp only [hgdef, zmult]; ring
    have h1 : logDeriv d.entireCompletion s - logDeriv d.entireCompletion s₂ =
        (∑ ρ ∈ F, g ρ) + ∑' ρ, h ρ := by rw [hgeq, hsplit]
    rw [hdec, hdec₂, hFg] at h1
    linear_combination h1
  -- bounds
  have hγs := hγb d H hH hH0 s hs1 hs2
  have hγs₂ := hγb d H hH hH0 s₂ (by rw [hs₂re]; norm_num) (by rw [hs₂re])
  rw [hs₂im] at hγs₂
  have hP₂ := norm_polarPart_le hd (s := s₂) (by rw [hs₂re])
  have hL₂ : ‖logDeriv (LSeries d.coeff) s₂‖ ≤ M := hM s.im
  -- the zero terms are dominated by `4 r`
  have hr_nonneg : ∀ ρ, 0 ≤ r ρ := fun ρ ↦
    zmult_mul_re_inv_nonneg hd (by rw [hs₂re]; norm_num) ρ
  have hdom : ∀ ρ, (if ρ ∈ F then ‖(zmult d ρ : ℂ) * (s₂ - ρ)⁻¹‖ else ‖h ρ‖) ≤ 4 * r ρ := by
    intro ρ
    by_cases hz : d.entireCompletion ρ = 0
    · have hβ := hd.re_mem_Ioo hz
      have hm0 : (0 : ℝ) ≤ (zmult d ρ : ℝ) := Nat.cast_nonneg _
      by_cases hρ : ρ ∈ F
      · simp only [hρ, if_true]
        have hw := (hF ρ).mp hρ
        rw [norm_mul, Complex.norm_natCast]
        have hwre : 1 ≤ (s₂ - ρ).re := by simp [hs₂re]; linarith [hβ.2]
        have hwn : Complex.normSq (s₂ - ρ) ≤ 9 := by
          rw [Complex.normSq_apply]
          have hx : (s₂ - ρ).re = 2 - ρ.re := by simp [hs₂re]
          have hy : (s₂ - ρ).im = s.im - ρ.im := by simp [hs₂im]
          rw [hx, hy]
          have : |s.im - ρ.im| ≤ 1 := by rw [abs_sub_comm]; exact hw.2
          have hy1 : (s.im - ρ.im) * (s.im - ρ.im) ≤ 1 := by
            have h0 : 0 ≤ |s.im - ρ.im| := abs_nonneg _
            have : |s.im - ρ.im| * |s.im - ρ.im| ≤ 1 := by nlinarith
            rwa [← abs_mul, abs_mul_self] at this
          nlinarith [hβ.1, hβ.2]
        have h3 := norm_inv_le_three_re hwre hwn
        have hm' : (0 : ℝ) ≤ (analyticOrderNatAt d.entireCompletion ρ : ℝ) := Nat.cast_nonneg _
        have h4 := mul_le_mul_of_nonneg_left h3 hm'
        have h5 : 0 ≤ (analyticOrderNatAt d.entireCompletion ρ : ℝ) * ((s₂ - ρ)⁻¹).re :=
          mul_nonneg hm' (by linarith [norm_nonneg ((s₂ - ρ)⁻¹)])
        simp only [hrdef, zmult]
        linarith
      · simp only [hρ, if_false, hhdef, hgdef]
        have hfar : 1 < |ρ.im - s.im| := by
          by_contra hle; push_neg at hle; exact hρ ((hF ρ).mpr ⟨hz, hle⟩)
        rw [norm_mul, Complex.norm_natCast]
        have h3 := norm_inv_sub_inv_le hs1 hs2 hs₂ hβ.1.le hβ.2.le hfar
        have hm' : (0 : ℝ) ≤ (analyticOrderNatAt d.entireCompletion ρ : ℝ) := Nat.cast_nonneg _
        have h4 := mul_le_mul_of_nonneg_left h3 hm'
        simp only [hrdef]
        linarith
    · have hm : analyticOrderNatAt d.entireCompletion ρ = 0 := hd.zmult_eq_zero hz
      have hρF : ρ ∉ F := fun hρ ↦ hz ((hF ρ).mp hρ).1
      simp [hρF, hhdef, hgdef, hrdef, hm]
  have hdom_nonneg : ∀ ρ, 0 ≤ (if ρ ∈ F then ‖(zmult d ρ : ℂ) * (s₂ - ρ)⁻¹‖ else ‖h ρ‖) := by
    intro ρ; split_ifs <;> exact norm_nonneg _
  have hdsum : Summable (fun ρ ↦
      if ρ ∈ F then ‖(zmult d ρ : ℂ) * (s₂ - ρ)⁻¹‖ else ‖h ρ‖) :=
    Summable.of_nonneg_of_le hdom_nonneg hdom (hrsum.mul_left 4)
  have hhnorm : Summable (fun ρ ↦ ‖h ρ‖) := by
    refine Summable.of_nonneg_of_le (fun ρ ↦ norm_nonneg _) (fun ρ ↦ ?_) hdsum
    by_cases hρ : ρ ∈ F
    · simp [hhdef, hρ] <;> positivity
    · simp [hρ]
  have hsplit2 : (∑ ρ ∈ F, ‖(zmult d ρ : ℂ) * (s₂ - ρ)⁻¹‖) + ∑' ρ, ‖h ρ‖ =
      ∑' ρ, (if ρ ∈ F then ‖(zmult d ρ : ℂ) * (s₂ - ρ)⁻¹‖ else ‖h ρ‖) := by
    have hfin : ∑' ρ, (if ρ ∈ F then ‖(zmult d ρ : ℂ) * (s₂ - ρ)⁻¹‖ else 0) =
        ∑ ρ ∈ F, ‖(zmult d ρ : ℂ) * (s₂ - ρ)⁻¹‖ := by
      rw [tsum_eq_sum (s := F) (fun b hb ↦ by simp [hb])]
      exact Finset.sum_congr rfl fun ρ hρ ↦ by simp [hρ]
    have hfs : Summable (fun ρ ↦ if ρ ∈ F then ‖(zmult d ρ : ℂ) * (s₂ - ρ)⁻¹‖ else 0) :=
      summable_of_ne_finset_zero (s := F) (fun b hb ↦ by simp [hb])
    rw [← hfin, ← hfs.tsum_add hhnorm]
    congr 1; funext ρ
    by_cases hρ : ρ ∈ F
    · simp [hρ, hhdef]
    · simp [hρ]
  have hzero_bound : (∑ ρ ∈ F, ‖(zmult d ρ : ℂ) * (s₂ - ρ)⁻¹‖) + ∑' ρ, ‖h ρ‖ ≤
      4 * ∑' ρ, r ρ := by
    rw [hsplit2, ← tsum_mul_left]
    exact hdsum.tsum_le_tsum hdom (hrsum.mul_left 4)
  -- `Σ' r = Re Λ'/Λ(s₂) ≤ polarDeg + log N/2 + C₀ deg λ + M`
  have hr_eq : ∑' ρ, r ρ = (logDeriv d.entireCompletion s₂).re := hreq.symm
  have hre_bound : (logDeriv d.entireCompletion s₂).re ≤
      polarDeg d + Real.log ((d.conductor : ℕ) : ℝ) / 2 + C₀ * (d.degree : ℝ) * lam + M := by
    rw [hdec₂]
    have h1 : (polarPart d s₂).re ≤ polarDeg d := (Complex.re_le_norm _).trans hP₂
    have h2 : ((Real.log ((d.conductor : ℕ) : ℝ) : ℂ) / 2).re =
        Real.log ((d.conductor : ℕ) : ℝ) / 2 := by
      first
        | rw [Complex.div_ofNat_re, Complex.ofReal_re]
        | simp
    have h3 : (logDeriv d.gammaFactor s₂).re ≤ C₀ * (d.degree : ℝ) * lam :=
      (Complex.re_le_norm _).trans hγs₂
    have h4 : (logDeriv (LSeries d.coeff) s₂).re ≤ M := (Complex.re_le_norm _).trans hL₂
    simp only [add_re]
    linarith
  -- assemble
  rw [hident]
  have hnF : ‖∑ ρ ∈ F, (zmult d ρ : ℂ) * (s₂ - ρ)⁻¹‖ ≤
      ∑ ρ ∈ F, ‖(zmult d ρ : ℂ) * (s₂ - ρ)⁻¹‖ := norm_sum_le _ _
  have hnh : ‖∑' ρ, h ρ‖ ≤ ∑' ρ, ‖h ρ‖ := norm_tsum_le_tsum_norm hhnorm
  have htri : ‖polarPart d s₂ + logDeriv d.gammaFactor s₂ + logDeriv (LSeries d.coeff) s₂ -
        logDeriv d.gammaFactor s - (∑ ρ ∈ F, (zmult d ρ : ℂ) * (s₂ - ρ)⁻¹) + ∑' ρ, h ρ‖ ≤
      ‖polarPart d s₂‖ + ‖logDeriv d.gammaFactor s₂‖ + ‖logDeriv (LSeries d.coeff) s₂‖ +
        ‖logDeriv d.gammaFactor s‖ + ‖∑ ρ ∈ F, (zmult d ρ : ℂ) * (s₂ - ρ)⁻¹‖ +
        ‖∑' ρ, h ρ‖ := by
    have e1 := norm_add_le (polarPart d s₂ + logDeriv d.gammaFactor s₂ +
      logDeriv (LSeries d.coeff) s₂ - logDeriv d.gammaFactor s -
      (∑ ρ ∈ F, (zmult d ρ : ℂ) * (s₂ - ρ)⁻¹)) (∑' ρ, h ρ)
    have e2 := norm_sub_le (polarPart d s₂ + logDeriv d.gammaFactor s₂ +
      logDeriv (LSeries d.coeff) s₂ - logDeriv d.gammaFactor s)
      (∑ ρ ∈ F, (zmult d ρ : ℂ) * (s₂ - ρ)⁻¹)
    have e3 := norm_sub_le (polarPart d s₂ + logDeriv d.gammaFactor s₂ +
      logDeriv (LSeries d.coeff) s₂) (logDeriv d.gammaFactor s)
    have e4 := norm_add_le (polarPart d s₂ + logDeriv d.gammaFactor s₂)
      (logDeriv (LSeries d.coeff) s₂)
    have e5 := norm_add_le (polarPart d s₂) (logDeriv d.gammaFactor s₂)
    linarith
  have hCdl : 0 ≤ C₀ * (d.degree : ℝ) * lam := by positivity
  have hgoal_rhs : (6 * C₀ + 8) * (Real.log ((d.conductor : ℕ) : ℝ) + (d.degree : ℝ) * lam +
      polarDeg d + M) =
      6 * C₀ * Real.log ((d.conductor : ℕ) : ℝ) + 8 * Real.log ((d.conductor : ℕ) : ℝ) +
      6 * (C₀ * (d.degree : ℝ) * lam) + 8 * ((d.degree : ℝ) * lam) +
      (6 * C₀ + 8) * polarDeg d + (6 * C₀ + 8) * M := by ring
  rw [hgoal_rhs]
  have hx1 : 0 ≤ 6 * C₀ * Real.log ((d.conductor : ℕ) : ℝ) := by positivity
  have hx2 : 0 ≤ 8 * ((d.degree : ℝ) * lam) := by positivity
  have hx3 : 0 ≤ 6 * C₀ * polarDeg d := by positivity
  have hx4 : 0 ≤ 6 * C₀ * M := by positivity
  nlinarith

end ManinKP.Kai
