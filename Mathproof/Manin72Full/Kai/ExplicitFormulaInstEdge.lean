module

public import Mathproof.Manin72Full.Kai.ExplicitFormulaInst
public import Mathproof.Manin72Full.Kai.ExplicitFormulaInstPole

@[expose] public section

/-!
# De-smoothing on one dyadic block

* `norm_lamOf_le` : `‖lamOf w n‖ ≤ [K:ℚ] · log n` (crude edge bound).
* `norm_smooth_sub_block_le` : the smoothed sum with the window `[1/2, 1]` differs from the sharp
  sum over `x/2 < n ≤ x` by at most `[K:ℚ] · log x · (2δx + 2)`.
* `lamOf_block_sqrtLog` : the sharp block sum `∑_{x/2 < n ≤ x} lamOf w n` with its main terms and
  error `≪ x · log x · exp(-(κ/5) √log x)`.
-/

open Complex MeasureTheory Set Filter Topology
open TauCeti TauCeti.LFunctions PaperLib.LSeries
open IsDedekindDomain
open scoped Real NumberField

namespace ManinKP.Kai

variable {K : Type*} [Field K] [NumberField K]

/-! ### The crude bound for `lamOf` -/

theorem ppCoeff_norm_le (w : UnitaryIdealWeight K) (pe : HeightOneSpectrum (𝓞 K) × ℕ) :
    ‖ppCoeff w.1 pe‖ ≤ Real.log (ppNorm pe) := by
  unfold ppCoeff
  rw [norm_mul, norm_pow, log_absNorm_eq, Complex.norm_real,
    Real.norm_of_nonneg (log_absNorm_nonneg pe.1)]
  have h1 : ‖w.1 pe.1.asIdeal‖ ^ (pe.2 + 1) ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) (w.norm_le_one _)
  have hN : (Ideal.absNorm pe.1.asIdeal : ℝ) ≤ (ppNorm pe : ℝ) := by
    unfold ppNorm
    exact_mod_cast Nat.le_self_pow (Nat.succ_ne_zero _) _
  calc Real.log (Ideal.absNorm pe.1.asIdeal : ℝ) * ‖w.1 pe.1.asIdeal‖ ^ (pe.2 + 1)
      ≤ Real.log (Ideal.absNorm pe.1.asIdeal : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left h1 (log_absNorm_nonneg pe.1)
    _ = Real.log (Ideal.absNorm pe.1.asIdeal : ℝ) := mul_one _
    _ ≤ Real.log (ppNorm pe) :=
        Real.log_le_log (by exact_mod_cast absNorm_pos_zf pe.1) hN

theorem rationalPrimeBelow_eq_minFac (pe : HeightOneSpectrum (𝓞 K) × ℕ) :
    rationalPrimeBelow pe.1 = (ppNorm pe).minFac := by
  have hp := prime_rationalPrimeBelow pe.1
  have h := absNorm_eq_rationalPrimeBelow_pow pe.1
  have h1 := NumberField.HeightOneSpectrum.one_lt_absNorm pe.1
  have hf : ∀ f : ℕ, Ideal.absNorm pe.1.asIdeal = rationalPrimeBelow pe.1 ^ f → f ≠ 0 :=
    fun f hf h0 ↦ by
      rw [hf, h0, pow_zero] at h1; exact lt_irrefl _ h1
  unfold ppNorm
  rw [h, ← pow_mul, Nat.pow_minFac (Nat.mul_ne_zero (hf _ h) (Nat.succ_ne_zero _)),
    hp.minFac_eq]

/-- **Crude bound**: `‖lamOf w n‖ ≤ [K:ℚ] · log n`. -/
theorem norm_lamOf_le (w : UnitaryIdealWeight K) (n : ℕ) :
    ‖lamOf w.1 n‖ ≤ (Module.finrank ℚ K : ℝ) * Real.log n := by
  classical
  unfold lamOf
  have hln : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
  have hfin : ∀ u : Finset (ppNorm (K := K) ⁻¹' {n}),
      ∑ pe ∈ u, ‖ppCoeff w.1 pe.1‖ ≤ (Module.finrank ℚ K : ℝ) * Real.log n := by
    intro u
    have hterm : ∀ pe ∈ u, ‖ppCoeff w.1 pe.1‖ ≤ Real.log n := fun pe _ ↦ by
      have h := ppCoeff_norm_le w pe.1
      have e : ppNorm pe.1 = n := pe.2
      rwa [e] at h
    have hcard : u.card ≤ Module.finrank ℚ K := by
      have hinj : Function.Injective
          (fun pe : (ppNorm (K := K) ⁻¹' {n}) ↦ pe.1.1) := by
        intro pe pe' h
        have e : ppNorm pe.1 = n := pe.2
        have e' : ppNorm pe'.1 = n := pe'.2
        have h' : pe.1.1 = pe'.1.1 := h
        have hk : pe.1.2 = pe'.1.2 := by
          have h2 := NumberField.HeightOneSpectrum.one_lt_absNorm pe.1.1
          have h3 : ppNorm pe.1 = ppNorm pe'.1 := e.trans e'.symm
          unfold ppNorm at h3
          rw [← h'] at h3
          exact Nat.succ_injective (Nat.pow_right_injective h2 h3)
        exact Subtype.ext (Prod.ext h' hk)
      have hF : (u.image fun pe ↦ pe.1.1).filter
          (fun 𝔮 ↦ rationalPrimeBelow 𝔮 = n.minFac) = u.image fun pe ↦ pe.1.1 := by
        refine Finset.filter_true_of_mem fun 𝔮 h𝔮 ↦ ?_
        obtain ⟨pe, _, rfl⟩ := Finset.mem_image.1 h𝔮
        have e : ppNorm pe.1 = n := pe.2
        exact (rationalPrimeBelow_eq_minFac pe.1).trans (congrArg Nat.minFac e)
      have h := card_filter_rationalPrimeBelow_le_finrank (u.image fun pe ↦ pe.1.1) n.minFac
      rwa [hF, Finset.card_image_of_injective _ hinj] at h
    calc ∑ pe ∈ u, ‖ppCoeff w.1 pe.1‖ ≤ ∑ pe ∈ u, Real.log n := Finset.sum_le_sum hterm
      _ = (u.card : ℝ) * Real.log n := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Module.finrank ℚ K : ℝ) * Real.log n :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hln
  have hs : Summable fun pe : (ppNorm (K := K) ⁻¹' {n}) ↦ ‖ppCoeff w.1 pe.1‖ :=
    summable_of_sum_le (fun _ ↦ norm_nonneg _) hfin
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_of_sum_le hfin)

/-! ### Smoothed sum versus sharp block sum -/

theorem norm_smooth_sub_block_le (w : UnitaryIdealWeight K) {x δ : ℝ} (hx : 1 ≤ x)
    (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) :
    ‖(∑' n : ℕ, lamOf w.1 n * window (1 / 2) 1 δ (n / x)) -
        ∑ n ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊, lamOf w.1 n‖ ≤
      (Module.finrank ℚ K : ℝ) * Real.log x * (2 * δ * x + 2) := by
  classical
  have hx0 : 0 < x := by linarith
  have hab : (1 / 2 : ℝ) + 2 * δ ≤ 1 := by linarith
  have hδx0 : 0 ≤ δ * x := by positivity
  have hδx : δ * x ≤ x / 4 := by nlinarith
  have hmemI : ∀ n ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊, x / 2 < n ∧ (n : ℝ) ≤ x ∧ 0 < n := fun n hn ↦ by
    rw [Finset.mem_Ioc] at hn
    exact ⟨Nat.lt_of_floor_lt hn.1, (Nat.le_floor_iff hx0.le).1 hn.2, by omega⟩
  have hout : ∀ n ∉ Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊,
      lamOf w.1 n * window (1 / 2) 1 δ (n / x) = 0 := fun n hn ↦ by
    have h0 : window (1 / 2) 1 δ (n / x) = 0 := by
      refine window_eq_zero hδ hab fun hmem ↦ hn ?_
      rw [Finset.mem_Ioc]
      have h1 : x / 2 < n := by
        have h := hmem.1
        rw [lt_div_iff₀ hx0] at h
        linarith
      have h2 : (n : ℝ) ≤ x := by
        have h := hmem.2
        rwa [div_le_one hx0] at h
      exact ⟨(Nat.floor_lt (by positivity)).2 h1, Nat.le_floor h2⟩
    rw [h0, mul_zero]
  rw [tsum_eq_sum hout, ← Finset.sum_sub_distrib]
  have hc0 : 0 ≤ (Module.finrank ℚ K : ℝ) * Real.log x :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hx)
  have hpt : ∀ n ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊,
      ‖lamOf w.1 n * window (1 / 2) 1 δ (n / x) - lamOf w.1 n‖ ≤
        if n ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊x / 2 + δ * x⌋₊ ∪ Finset.Ioc ⌊x - δ * x⌋₊ ⌊x⌋₊
          then (Module.finrank ℚ K : ℝ) * Real.log x else 0 := fun n hn ↦ by
    obtain ⟨h1, h2, h3⟩ := hmemI n hn
    have hn1 : (0 : ℝ) < n := by exact_mod_cast h3
    have hlam : ‖lamOf w.1 n‖ ≤ (Module.finrank ℚ K : ℝ) * Real.log x :=
      (norm_lamOf_le w n).trans
        (mul_le_mul_of_nonneg_left (Real.log_le_log hn1 h2) (Nat.cast_nonneg _))
    have e : lamOf w.1 n * window (1 / 2) 1 δ (n / x) - lamOf w.1 n =
        lamOf w.1 n * (window (1 / 2) 1 δ (n / x) - 1) := by ring
    rw [e, norm_mul]
    split_ifs with hB
    · calc ‖lamOf w.1 n‖ * ‖window (1 / 2) 1 δ (n / x) - 1‖
          ≤ ((Module.finrank ℚ K : ℝ) * Real.log x) * 1 :=
            mul_le_mul hlam (norm_window_sub_one_le hδ hab _) (norm_nonneg _) hc0
        _ = (Module.finrank ℚ K : ℝ) * Real.log x := mul_one _
    · rw [Finset.mem_union, not_or] at hB
      have g1 : x / 2 + δ * x < n := by
        by_contra hcon
        exact hB.1 (Finset.mem_Ioc.2 ⟨(Finset.mem_Ioc.1 hn).1, Nat.le_floor (not_lt.1 hcon)⟩)
      have g2 : (n : ℝ) ≤ x - δ * x := by
        by_contra hcon
        refine hB.2 (Finset.mem_Ioc.2 ⟨?_, (Finset.mem_Ioc.1 hn).2⟩)
        exact (Nat.floor_lt (by linarith)).2 (not_le.1 hcon)
      have hone : window (1 / 2) 1 δ (n / x) = 1 := by
        rw [window_apply, winD_zero_eq_one hδ (by rw [le_div_iff₀ hx0]; linarith)
          (by rw [div_le_iff₀ hx0]; linarith), Complex.ofReal_one]
      rw [hone, sub_self, norm_zero, mul_zero]
  have hB1 : ((Finset.Ioc ⌊x / 2⌋₊ ⌊x / 2 + δ * x⌋₊).card : ℝ) ≤ δ * x + 1 := by
    rw [Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono (by linarith))]
    have h1 := Nat.floor_le (show 0 ≤ x / 2 + δ * x by positivity)
    have h2 := Nat.lt_floor_add_one (x / 2)
    linarith
  have hB2 : ((Finset.Ioc ⌊x - δ * x⌋₊ ⌊x⌋₊).card : ℝ) ≤ δ * x + 1 := by
    rw [Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono (by linarith))]
    have h1 := Nat.floor_le hx0.le
    have h2 := Nat.lt_floor_add_one (x - δ * x)
    linarith
  have hcard : (((Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊) ∩
      (Finset.Ioc ⌊x / 2⌋₊ ⌊x / 2 + δ * x⌋₊ ∪ Finset.Ioc ⌊x - δ * x⌋₊ ⌊x⌋₊)).card : ℝ) ≤
      2 * δ * x + 2 := by
    have h1 : ((Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊) ∩
        (Finset.Ioc ⌊x / 2⌋₊ ⌊x / 2 + δ * x⌋₊ ∪ Finset.Ioc ⌊x - δ * x⌋₊ ⌊x⌋₊)).card ≤
        (Finset.Ioc ⌊x / 2⌋₊ ⌊x / 2 + δ * x⌋₊).card + (Finset.Ioc ⌊x - δ * x⌋₊ ⌊x⌋₊).card :=
      (Finset.card_le_card Finset.inter_subset_right).trans (Finset.card_union_le _ _)
    have h2 : (((Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊) ∩
        (Finset.Ioc ⌊x / 2⌋₊ ⌊x / 2 + δ * x⌋₊ ∪ Finset.Ioc ⌊x - δ * x⌋₊ ⌊x⌋₊)).card : ℝ) ≤
        ((Finset.Ioc ⌊x / 2⌋₊ ⌊x / 2 + δ * x⌋₊).card : ℝ) +
          ((Finset.Ioc ⌊x - δ * x⌋₊ ⌊x⌋₊).card : ℝ) := by exact_mod_cast h1
    linarith
  calc ‖∑ n ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊,
        (lamOf w.1 n * window (1 / 2) 1 δ (n / x) - lamOf w.1 n)‖
      ≤ ∑ n ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊,
          ‖lamOf w.1 n * window (1 / 2) 1 δ (n / x) - lamOf w.1 n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊,
          (if n ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊x / 2 + δ * x⌋₊ ∪ Finset.Ioc ⌊x - δ * x⌋₊ ⌊x⌋₊
            then (Module.finrank ℚ K : ℝ) * Real.log x else 0) := Finset.sum_le_sum hpt
    _ = ∑ n ∈ (Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊) ∩
          (Finset.Ioc ⌊x / 2⌋₊ ⌊x / 2 + δ * x⌋₊ ∪ Finset.Ioc ⌊x - δ * x⌋₊ ⌊x⌋₊),
          (Module.finrank ℚ K : ℝ) * Real.log x := Finset.sum_ite_mem _ _ _
    _ = (((Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊) ∩
          (Finset.Ioc ⌊x / 2⌋₊ ⌊x / 2 + δ * x⌋₊ ∪ Finset.Ioc ⌊x - δ * x⌋₊ ⌊x⌋₊)).card : ℝ) *
          ((Module.finrank ℚ K : ℝ) * Real.log x) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * δ * x + 2) * ((Module.finrank ℚ K : ℝ) * Real.log x) :=
        mul_le_mul_of_nonneg_right hcard hc0
    _ = (Module.finrank ℚ K : ℝ) * Real.log x * (2 * δ * x + 2) := by ring

/-! ### The block theorem -/

/-- The absolute constant of `smoothWeight_window`. -/
noncomputable def winConst : ℝ := Classical.choose smoothWeight_window

theorem winConst_pos : 0 < winConst := (Classical.choose_spec smoothWeight_window).1

theorem smoothWeight_window' {a b δ : ℝ} (ha : 1 / 2 ≤ a) (hδ : 0 < δ) (hab : a + 2 * δ ≤ b) :
    SmoothWeight (window a b δ) b (64 * (b + 1) ^ 2 + winConst * (b + 1) ^ 6 * (δ⁻¹) ^ 4) :=
  (Classical.choose_spec smoothWeight_window).2 a b δ ha hδ hab

/-- Total multiplicity of the exceptional set. -/
noncomputable def excCount (d : AnalyticLFunctionData) (E : Finset ℂ) : ℝ :=
  ∑ ρ ∈ E, (zmult d ρ : ℝ)

theorem excCount_nonneg (d : AnalyticLFunctionData) (E : Finset ℂ) : 0 ≤ excCount d E :=
  Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

/-- The absolute constant of the block theorem. -/
noncomputable def blockConst : ℝ := efConst * (256 + 16384 * winConst) + 3

theorem blockConst_pos : 0 < blockConst := by
  have h1 := efConst_pos
  have h2 := winConst_pos
  unfold blockConst
  positivity

/-- **Sharp explicit formula on a dyadic block** (poles at `0` and `1` allowed; F19: the pole at
`0` contributes `ord₀ · mellin w 0 = O(ord₀)`, absorbed in `lcond`).  With `κ = min (1/2) (c₀/(1+2D))`:
`∑_{x/2 < n ≤ x} lamOf w n = ord₁ · x/2 - ∑_{ρ ∈ E} m_ρ (x^ρ - (x/2)^ρ)/ρ + O(x log x e^{-(κ/5)√log x})`,
uniformly in `w`, `H`, and the zero-free data. -/
theorem lamOf_block_sqrtLog01 (w : UnitaryIdealWeight K) (d : AnalyticLFunctionData)
    (hcoeff : d.coeff = normCoeff K w.1.toIdealArithmeticFunction) {H : ℝ}
    (hd : StandardL d) (hH : ShiftBound d H) (hH0 : 0 ≤ H)
    (hpole : ∀ p : ℂ, d.polarOrder p ≠ 0 → p = 0 ∨ p = 1)
    (E : Finset ℂ) (hE : ∀ ρ ∈ E, 0 < ρ.re ∧ ρ.re ≤ 1)
    {c₀ Q D : ℝ} (hc₀ : 0 < c₀) (hQ : 0 ≤ Q) (hD : 0 < D)
    (hzf : ∀ ρ : ℂ, d.entireCompletion ρ = 0 → ρ ∉ E →
      c₀ / (Q + D * Real.log (2 * |ρ.im| + H + 5)) ≤ 1 - ρ.re)
    {x : ℝ} (hx : 3 ≤ x) (hcond : Q + D * Real.log (H + 5) ≤ Real.sqrt (Real.log x)) :
    ‖(∑ n ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊, lamOf w.1 n) - (d.polarOrder 1 : ℂ) * ((x : ℂ) / 2) +
        ∑ ρ ∈ E, (zmult d ρ : ℂ) * (((x : ℂ) ^ ρ - ((x / 2 : ℝ) : ℂ) ^ ρ) / ρ)‖ ≤
      blockConst * (lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) + (Module.finrank ℚ K : ℝ) +
          (d.polarOrder 1 : ℝ) + excCount d E) * x * Real.log x *
        Real.exp (-(min (1 / 2) (c₀ / (1 + 2 * D)) / 5) * Real.sqrt (Real.log x)) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  -- abbreviations
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = min (1 / 2) (c₀ / (1 + 2 * D)) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = Real.sqrt (Real.log x) := ⟨_, rfl⟩
  rw [← hκ, ← ht]
  have hκ0 : 0 < κ := by
    rw [hκ]; exact lt_min (by norm_num) (div_pos hc₀ (by linarith))
  have hκ2 : κ ≤ 1 / 2 := by rw [hκ]; exact min_le_left _ _
  have hlogx : 1 ≤ Real.log x := by
    have h3 : Real.exp 1 ≤ x := by
      have := Real.exp_one_lt_d9
      linarith
    exact (Real.le_log_iff_exp_le hx0).2 h3
  have ht1 : 1 ≤ t := by
    rw [ht]
    have h := Real.sqrt_le_sqrt hlogx
    rwa [Real.sqrt_one] at h
  have hL : t ^ 2 = Real.log x := by rw [ht]; exact Real.sq_sqrt (by linarith)
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = Real.exp (-(κ / 5) * t) := ⟨_, rfl⟩
  rw [← hη]
  have hη0 : 0 < η := by rw [hη]; exact Real.exp_pos _
  have hη1 : η ≤ 1 := by
    rw [hη]; exact Real.exp_le_one_iff.2 (by nlinarith)
  have hη5 : Real.exp (-κ * t) = η ^ 5 := by
    rw [hη, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hxη : 1 ≤ x * η := by
    have h1 : κ / 5 * t ≤ t := by nlinarith
    have h2 : t ≤ t ^ 2 := by nlinarith
    calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
      _ ≤ Real.exp (Real.log x + -(κ / 5) * t) := Real.exp_le_exp.2 (by linarith)
      _ = x * η := by rw [Real.exp_add, Real.exp_log hx0, hη]
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = η / 4 := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδdef]; positivity
  have hδ4 : δ ≤ 1 / 4 := by rw [hδdef]; linarith
  have hab : (1 / 2 : ℝ) + 2 * δ ≤ 1 := by linarith
  have hW := smoothWeight_window' (a := 1 / 2) (b := 1) (δ := δ) le_rfl hδ hab
  -- the four inputs
  have hA1 := norm_smooth_sub_block_le w (x := x) (δ := δ) hx1 hδ hδ4
  have hR := explicit_formula_sqrtLog_weight w d hcoeff hd hH hH0 hW E hc₀ hQ hD hzf hx hcond
  rw [← hκ, ← ht, poleTerm_eq_of_pole_zero_one hpole, hη5] at hR
  have hM1 := norm_mellin_window_one_sub_le (a := 1 / 2) (b := 1) (δ := δ) (by norm_num) hδ hab
  have hc1 : (((1 : ℝ) - 1 / 2 : ℝ) : ℂ) = 1 / 2 := by push_cast; ring
  rw [hc1] at hM1
  -- the constant `B`
  have hBη : (64 * ((1 : ℝ) + 1) ^ 2 + winConst * ((1 : ℝ) + 1) ^ 6 * (δ⁻¹) ^ 4) * η ^ 5 ≤
      (256 + 16384 * winConst) * η := by
    have hinv : δ⁻¹ = 4 * η⁻¹ := by rw [hδdef, inv_div, div_eq_mul_inv]
    have h1 : η⁻¹ * η = 1 := inv_mul_cancel₀ hη0.ne'
    have h5 : η ^ 5 ≤ η := by
      calc η ^ 5 = η * η ^ 4 := by ring
        _ ≤ η * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hη0.le hη1) hη0.le
        _ = η := mul_one η
    have hw := winConst_pos
    calc (64 * ((1 : ℝ) + 1) ^ 2 + winConst * ((1 : ℝ) + 1) ^ 6 * (δ⁻¹) ^ 4) * η ^ 5
        = 256 * η ^ 5 + 16384 * winConst * (η⁻¹ * η) ^ 4 * η := by rw [hinv]; ring
      _ = 256 * η ^ 5 + 16384 * winConst * η := by rw [h1]; ring
      _ ≤ 256 * η + 16384 * winConst * η := by linarith
      _ = (256 + 16384 * winConst) * η := by ring
  -- the exceptional sum
  have hρ0 : ∀ ρ ∈ E, ρ ≠ 0 := fun ρ hρ h0 ↦ by
    have h := (hE ρ hρ).1
    rw [h0, Complex.zero_re] at h
    exact lt_irrefl _ h
  have hxI : ∀ ρ ∈ E, (x : ℂ) ^ ρ * (∫ y in (1 / 2 : ℝ)..1, (y : ℂ) ^ (ρ - 1)) =
      ((x : ℂ) ^ ρ - ((x / 2 : ℝ) : ℂ) ^ ρ) / ρ := fun ρ hρ ↦ by
    rw [integral_cpow_sub_one (by norm_num) (by norm_num) (hρ0 ρ hρ)]
    have e2 : x / 2 = x * (1 / 2) := by ring
    have h2 : ((x / 2 : ℝ) : ℂ) ^ ρ = (x : ℂ) ^ ρ * (((1 / 2 : ℝ)) : ℂ) ^ ρ := by
      rw [e2, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hx0.le (by norm_num)]
    rw [h2, Complex.ofReal_one, Complex.one_cpow]
    ring
  have hxρ : ∀ ρ ∈ E, ‖(x : ℂ) ^ ρ‖ ≤ x := fun ρ hρ ↦ by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    calc x ^ ρ.re ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (hE ρ hρ).2
      _ = x := Real.rpow_one x
  have hA3 : ‖∑ ρ ∈ E, (zmult d ρ : ℂ) * (x : ℂ) ^ ρ *
      (mellin (window (1 / 2) 1 δ) ρ - ∫ y in (1 / 2 : ℝ)..1, (y : ℂ) ^ (ρ - 1))‖ ≤
      excCount d E * (x * (4 * δ)) := by
    unfold excCount
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ hρ ↦ ?_)
    rw [norm_mul, norm_mul, Complex.norm_natCast, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hxρ ρ hρ)
        (norm_mellin_window_sub_le le_rfl hδ hab (hE ρ hρ).1.le (hE ρ hρ).2)
        (norm_nonneg _) hx0.le) (Nat.cast_nonneg _)
  have hsum : (∑ ρ ∈ E, (zmult d ρ : ℂ) * (x : ℂ) ^ ρ * mellin (window (1 / 2) 1 δ) ρ) -
      ∑ ρ ∈ E, (zmult d ρ : ℂ) * (x : ℂ) ^ ρ *
        (mellin (window (1 / 2) 1 δ) ρ - ∫ y in (1 / 2 : ℝ)..1, (y : ℂ) ^ (ρ - 1)) =
      ∑ ρ ∈ E, (zmult d ρ : ℂ) * (((x : ℂ) ^ ρ - ((x / 2 : ℝ) : ℂ) ^ ρ) / ρ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
    rw [← hxI ρ hρ]
    ring
  -- abstract the complex quantities
  obtain ⟨S, hS⟩ : ∃ S : ℂ, S = ∑' n : ℕ, lamOf w.1 n * window (1 / 2) 1 δ (n / x) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℂ, T = ∑ n ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊, lamOf w.1 n := ⟨_, rfl⟩
  obtain ⟨M1, hMdef⟩ : ∃ M1 : ℂ, M1 = mellin (window (1 / 2) 1 δ) 1 := ⟨_, rfl⟩
  obtain ⟨SM, hSM⟩ : ∃ SM : ℂ, SM =
      ∑ ρ ∈ E, (zmult d ρ : ℂ) * (x : ℂ) ^ ρ * mellin (window (1 / 2) 1 δ) ρ := ⟨_, rfl⟩
  obtain ⟨A3, hA3def⟩ : ∃ A3 : ℂ, A3 = ∑ ρ ∈ E, (zmult d ρ : ℂ) * (x : ℂ) ^ ρ *
      (mellin (window (1 / 2) 1 δ) ρ - ∫ y in (1 / 2 : ℝ)..1, (y : ℂ) ^ (ρ - 1)) := ⟨_, rfl⟩
  obtain ⟨SI, hSI⟩ : ∃ SI : ℂ, SI =
      ∑ ρ ∈ E, (zmult d ρ : ℂ) * (((x : ℂ) ^ ρ - ((x / 2 : ℝ) : ℂ) ^ ρ) / ρ) := ⟨_, rfl⟩
  rw [← hS, ← hT] at hA1
  obtain ⟨M0, hM0def⟩ : ∃ M0 : ℂ, M0 = mellin (window (1 / 2) 1 δ) 0 := ⟨_, rfl⟩
  have hM0 : ‖M0‖ ≤ 2 := by rw [hM0def]; exact norm_mellin_window_zero_le hδ hδ4
  rw [← hS, ← hMdef, ← hSM, ← hM0def] at hR
  rw [← hMdef] at hM1
  rw [← hA3def] at hA3
  rw [← hSM, ← hA3def, ← hSI] at hsum
  rw [← hT, ← hSI]
  have key : T - (d.polarOrder 1 : ℂ) * ((x : ℂ) / 2) + SI =
      -(S - T) + (S - ((d.polarOrder 1 : ℂ) * x * M1 + (d.polarOrder 0 : ℂ) * M0) + SM) +
        (d.polarOrder 1 : ℂ) * x * (M1 - 1 / 2) - A3 + (d.polarOrder 0 : ℂ) * M0 := by
    linear_combination (-1 : ℂ) * hsum
  have hA0 : ‖(d.polarOrder 0 : ℂ) * M0‖ ≤ (d.polarOrder 0 : ℝ) * 2 := by
    rw [norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left hM0 (Nat.cast_nonneg _)
  have hA2 : ‖(d.polarOrder 1 : ℂ) * x * (M1 - 1 / 2)‖ ≤ (d.polarOrder 1 : ℝ) * x * (2 * δ) := by
    rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg hx0.le]
    exact mul_le_mul_of_nonneg_left hM1 (mul_nonneg (Nat.cast_nonneg _) hx0.le)
  have hnorm : ‖T - (d.polarOrder 1 : ℂ) * ((x : ℂ) / 2) + SI‖ ≤
      (Module.finrank ℚ K : ℝ) * Real.log x * (2 * δ * x + 2) +
        efConst * (64 * ((1 : ℝ) + 1) ^ 2 + winConst * ((1 : ℝ) + 1) ^ 6 * (δ⁻¹) ^ 4) *
          lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) * x * η ^ 5 +
        (d.polarOrder 1 : ℝ) * x * (2 * δ) + excCount d E * (x * (4 * δ)) +
        (d.polarOrder 0 : ℝ) * 2 := by
    rw [key]
    refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add ?_ hR)) hA2)) hA3)) hA0)
    rw [norm_neg]; exact hA1
  refine hnorm.trans ?_
  -- real arithmetic
  have hef := efConst_pos
  have hwc := winConst_pos
  have hlc : 0 ≤ lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) :=
    lcond_nonneg d hH0 (mul_nonneg (Nat.cast_nonneg _) hlConst_nonneg)
  have hexc := excCount_nonneg d E
  have hdeg : (0 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := Nat.cast_nonneg _
  have ho : (0 : ℝ) ≤ (d.polarOrder 1 : ℝ) := Nat.cast_nonneg _
  have hL0 : 0 ≤ Real.log x := by linarith
  have hU : 0 ≤ x * Real.log x * η := by positivity
  have hU1 : x * η ≤ x * Real.log x * η := by
    have : x * η * 1 ≤ x * η * Real.log x :=
      mul_le_mul_of_nonneg_left hlogx (by positivity)
    linarith
  have t1 : (Module.finrank ℚ K : ℝ) * Real.log x * (2 * δ * x + 2) ≤
      3 * (Module.finrank ℚ K : ℝ) * (x * Real.log x * η) := by
    have h2 : 2 * δ * x + 2 ≤ 3 * (x * η) := by rw [hδdef]; linarith
    calc (Module.finrank ℚ K : ℝ) * Real.log x * (2 * δ * x + 2)
        ≤ (Module.finrank ℚ K : ℝ) * Real.log x * (3 * (x * η)) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg hdeg hL0)
      _ = 3 * (Module.finrank ℚ K : ℝ) * (x * Real.log x * η) := by ring
  have t2 : efConst * (64 * ((1 : ℝ) + 1) ^ 2 + winConst * ((1 : ℝ) + 1) ^ 6 * (δ⁻¹) ^ 4) *
        lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) * x * η ^ 5 ≤
      efConst * (256 + 16384 * winConst) * lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) *
        (x * Real.log x * η) := by
    have hk : 0 ≤ efConst * lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) * x := by positivity
    have hk2 : 0 ≤ efConst * (256 + 16384 * winConst) *
        lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) := by positivity
    calc efConst * (64 * ((1 : ℝ) + 1) ^ 2 + winConst * ((1 : ℝ) + 1) ^ 6 * (δ⁻¹) ^ 4) *
          lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) * x * η ^ 5
        = (efConst * lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) * x) *
            ((64 * ((1 : ℝ) + 1) ^ 2 + winConst * ((1 : ℝ) + 1) ^ 6 * (δ⁻¹) ^ 4) * η ^ 5) := by
          ring
      _ ≤ (efConst * lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) * x) *
            ((256 + 16384 * winConst) * η) := mul_le_mul_of_nonneg_left hBη hk
      _ = efConst * (256 + 16384 * winConst) *
            lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) * (x * η) := by ring
      _ ≤ efConst * (256 + 16384 * winConst) *
            lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) * (x * Real.log x * η) :=
          mul_le_mul_of_nonneg_left hU1 hk2
  have t3 : (d.polarOrder 1 : ℝ) * x * (2 * δ) ≤ 3 * (d.polarOrder 1 : ℝ) * (x * Real.log x * η) := by
    have h2 : x * (2 * δ) ≤ 3 * (x * Real.log x * η) := by
      rw [hδdef]
      have : 0 ≤ x * η := by positivity
      linarith
    calc (d.polarOrder 1 : ℝ) * x * (2 * δ) = (d.polarOrder 1 : ℝ) * (x * (2 * δ)) := by ring
      _ ≤ (d.polarOrder 1 : ℝ) * (3 * (x * Real.log x * η)) := mul_le_mul_of_nonneg_left h2 ho
      _ = 3 * (d.polarOrder 1 : ℝ) * (x * Real.log x * η) := by ring
  have t4 : excCount d E * (x * (4 * δ)) ≤ 3 * excCount d E * (x * Real.log x * η) := by
    have h2 : x * (4 * δ) ≤ 3 * (x * Real.log x * η) := by
      rw [hδdef]
      have : 0 ≤ x * η := by positivity
      linarith
    calc excCount d E * (x * (4 * δ)) ≤ excCount d E * (3 * (x * Real.log x * η)) :=
          mul_le_mul_of_nonneg_left h2 hexc
      _ = 3 * excCount d E * (x * Real.log x * η) := by ring
  have hp0 : (d.polarOrder 0 : ℝ) ≤ lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) := by
    have h1 := polarOrder_le_polarDeg d 0
    have h2 := log_conductor_nonneg d
    have h3 : 0 ≤ (d.degree : ℝ) * Real.log (H + 5) :=
      mul_nonneg (Nat.cast_nonneg _) (by have := one_le_log_add_five hH0; linarith)
    have h4 : 0 ≤ (Module.finrank ℚ K : ℝ) * hlConst :=
      mul_nonneg (Nat.cast_nonneg _) hlConst_nonneg
    unfold lcond
    linarith
  have hone : 1 ≤ x * Real.log x * η := hxη.trans hU1
  have t5 : (d.polarOrder 0 : ℝ) * 2 ≤
      2 * lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) * (x * Real.log x * η) := by
    calc (d.polarOrder 0 : ℝ) * 2 ≤ lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) * 2 :=
          mul_le_mul_of_nonneg_right hp0 (by norm_num)
      _ = 2 * lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) * 1 := by ring
      _ ≤ 2 * lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) * (x * Real.log x * η) :=
          mul_le_mul_of_nonneg_left hone (by linarith)
  have hcoef : (efConst * (256 + 16384 * winConst) + 2) *
        lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) + 3 * (Module.finrank ℚ K : ℝ) +
        3 * (d.polarOrder 1 : ℝ) + 3 * excCount d E ≤
      blockConst * (lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) + (Module.finrank ℚ K : ℝ) +
          (d.polarOrder 1 : ℝ) + excCount d E) := by
    unfold blockConst
    have h1 : 0 ≤ efConst * (256 + 16384 * winConst) *
        ((Module.finrank ℚ K : ℝ) + (d.polarOrder 1 : ℝ) + excCount d E) := by positivity
    have e : (efConst * (256 + 16384 * winConst) + 3) *
        (lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) + (Module.finrank ℚ K : ℝ) +
          (d.polarOrder 1 : ℝ) + excCount d E) =
        ((efConst * (256 + 16384 * winConst) + 2) *
          lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) + 3 * (Module.finrank ℚ K : ℝ) +
          3 * (d.polarOrder 1 : ℝ) + 3 * excCount d E) +
        (efConst * (256 + 16384 * winConst) *
          ((Module.finrank ℚ K : ℝ) + (d.polarOrder 1 : ℝ) + excCount d E) +
          lcond d H ((Module.finrank ℚ K : ℝ) * hlConst)) := by ring
    rw [e]
    linarith only [h1, hlc]
  calc (Module.finrank ℚ K : ℝ) * Real.log x * (2 * δ * x + 2) +
        efConst * (64 * ((1 : ℝ) + 1) ^ 2 + winConst * ((1 : ℝ) + 1) ^ 6 * (δ⁻¹) ^ 4) *
          lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) * x * η ^ 5 +
        (d.polarOrder 1 : ℝ) * x * (2 * δ) + excCount d E * (x * (4 * δ)) +
        (d.polarOrder 0 : ℝ) * 2
      ≤ ((efConst * (256 + 16384 * winConst) + 2) *
          lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) + 3 * (Module.finrank ℚ K : ℝ) +
          3 * (d.polarOrder 1 : ℝ) + 3 * excCount d E) * (x * Real.log x * η) := by linarith
    _ ≤ (blockConst * (lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) +
          (Module.finrank ℚ K : ℝ) + (d.polarOrder 1 : ℝ) + excCount d E)) *
          (x * Real.log x * η) := mul_le_mul_of_nonneg_right hcoef hU
    _ = blockConst * (lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) +
          (Module.finrank ℚ K : ℝ) + (d.polarOrder 1 : ℝ) + excCount d E) * x * Real.log x * η := by
        ring

/-- **Sharp explicit formula on a dyadic block**, poles only at `s = 1` (the original F1
statement; a special case of `lamOf_block_sqrtLog01`). -/
theorem lamOf_block_sqrtLog (w : UnitaryIdealWeight K) (d : AnalyticLFunctionData)
    (hcoeff : d.coeff = normCoeff K w.1.toIdealArithmeticFunction) {H : ℝ}
    (hd : StandardL d) (hH : ShiftBound d H) (hH0 : 0 ≤ H)
    (hpole : ∀ p : ℂ, d.polarOrder p ≠ 0 → p = 1)
    (E : Finset ℂ) (hE : ∀ ρ ∈ E, 0 < ρ.re ∧ ρ.re ≤ 1)
    {c₀ Q D : ℝ} (hc₀ : 0 < c₀) (hQ : 0 ≤ Q) (hD : 0 < D)
    (hzf : ∀ ρ : ℂ, d.entireCompletion ρ = 0 → ρ ∉ E →
      c₀ / (Q + D * Real.log (2 * |ρ.im| + H + 5)) ≤ 1 - ρ.re)
    {x : ℝ} (hx : 3 ≤ x) (hcond : Q + D * Real.log (H + 5) ≤ Real.sqrt (Real.log x)) :
    ‖(∑ n ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊, lamOf w.1 n) - (d.polarOrder 1 : ℂ) * ((x : ℂ) / 2) +
        ∑ ρ ∈ E, (zmult d ρ : ℂ) * (((x : ℂ) ^ ρ - ((x / 2 : ℝ) : ℂ) ^ ρ) / ρ)‖ ≤
      blockConst * (lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) + (Module.finrank ℚ K : ℝ) +
          (d.polarOrder 1 : ℝ) + excCount d E) * x * Real.log x *
        Real.exp (-(min (1 / 2) (c₀ / (1 + 2 * D)) / 5) * Real.sqrt (Real.log x)) :=
  lamOf_block_sqrtLog01 w d hcoeff hd hH hH0 (fun p hp ↦ Or.inr (hpole p hp)) E hE hc₀ hQ hD hzf
    hx hcond

end ManinKP.Kai
