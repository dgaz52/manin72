module

public import Mathproof.Manin72Full.Kai.ExplicitFormulaInstEdge

@[expose] public section

/-!
# The sharp-cutoff explicit formula for `lamOf w` (dyadic summation)

`lamOf_sharp_sqrtLog` :
`∑_{n ≤ x} lamOf w n = ord₁ · x - ∑_{ρ ∈ E} m_ρ x^ρ/ρ + O(W · x · log x · exp(-(κ/10) √log x))`,
`κ = min (1/2) (c₀/(1+2D))`, uniformly in the unitary weight `w`, the shift height `H` and the
zero-free data, conditional only on `StandardL d`, `ShiftBound d H`, the zero-free region off `E`,
poles only at `1`, and `E ⊆ {0 < Re ≤ 1}`.
-/

open Complex MeasureTheory Set Filter Topology
open TauCeti TauCeti.LFunctions PaperLib.LSeries
open IsDedekindDomain
open scoped Real NumberField

namespace ManinKP.Kai

variable {K : Type*} [Field K] [NumberField K]

/-- `ψ_w(u) = ∑_{n ≤ u} lamOf w n`. -/
noncomputable def psiLam (w : MultiplicativeIdealWeight K) (u : ℝ) : ℂ :=
  ∑ n ∈ Finset.Ioc 0 ⌊u⌋₊, lamOf w n

/-- The main term `ord₁ · u - ∑_{ρ ∈ E} m_ρ u^ρ / ρ`. -/
noncomputable def mainP (d : AnalyticLFunctionData) (E : Finset ℂ) (u : ℝ) : ℂ :=
  (d.polarOrder 1 : ℂ) * u - ∑ ρ ∈ E, (zmult d ρ : ℂ) * ((u : ℂ) ^ ρ / ρ)

/-- `∑_{ρ ∈ E} m_ρ / |ρ|`. -/
noncomputable def excInv (d : AnalyticLFunctionData) (E : Finset ℂ) : ℝ :=
  ∑ ρ ∈ E, (zmult d ρ : ℝ) * ‖ρ‖⁻¹

/-- The weight of the exceptional set: `∑_{ρ ∈ E} m_ρ (1 + 1/|ρ|)`. -/
noncomputable def excW (d : AnalyticLFunctionData) (E : Finset ℂ) : ℝ :=
  ∑ ρ ∈ E, (zmult d ρ : ℝ) * (1 + ‖ρ‖⁻¹)

theorem excW_eq (d : AnalyticLFunctionData) (E : Finset ℂ) :
    excW d E = excCount d E + excInv d E := by
  unfold excW excCount excInv
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ρ _ ↦ by ring

theorem excInv_nonneg (d : AnalyticLFunctionData) (E : Finset ℂ) : 0 ≤ excInv d E :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.2 (norm_nonneg _))

theorem telescope_norm (g : ℕ → ℂ) (e : ℕ → ℝ) (J : ℕ)
    (h : ∀ j < J, ‖g j - g (j + 1)‖ ≤ e j) :
    ‖g 0 - g J‖ ≤ ∑ j ∈ Finset.range J, e j := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ]
    have h1 := ih fun j hj ↦ h j (Nat.lt_succ_of_lt hj)
    have h2 := h J (Nat.lt_succ_self J)
    calc ‖g 0 - g (J + 1)‖ = ‖(g 0 - g J) + (g J - g (J + 1))‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖g 0 - g J‖ + ‖g J - g (J + 1)‖ := norm_add_le _ _
      _ ≤ ∑ j ∈ Finset.range J, e j + e J := add_le_add h1 h2

theorem exists_dyadic {y : ℝ} (hy : 1 ≤ y) :
    ∃ J : ℕ, (2 : ℝ) ^ J ≤ y ∧ y < (2 : ℝ) ^ (J + 1) := by
  have hf : ⌊y⌋₊ ≠ 0 := (Nat.floor_pos.2 hy).ne'
  refine ⟨Nat.log 2 ⌊y⌋₊, ?_, ?_⟩
  · have h := Nat.pow_log_le_self 2 hf
    have h' : ((2 ^ Nat.log 2 ⌊y⌋₊ : ℕ) : ℝ) ≤ (⌊y⌋₊ : ℝ) := by exact_mod_cast h
    have h2 := Nat.floor_le (by linarith : 0 ≤ y)
    push_cast at h'
    linarith
  · have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ⌊y⌋₊
    have h' : ((⌊y⌋₊ + 1 : ℕ) : ℝ) ≤ ((2 ^ (Nat.log 2 ⌊y⌋₊ + 1) : ℕ) : ℝ) := by
      exact_mod_cast h
    have h2 := Nat.lt_floor_add_one y
    push_cast at h'
    linarith

theorem norm_psiLam_le (w : UnitaryIdealWeight K) {u : ℝ} (hu : 1 ≤ u) :
    ‖psiLam w.1 u‖ ≤ (Module.finrank ℚ K : ℝ) * u * Real.log u := by
  unfold psiLam
  have hu0 : 0 ≤ u := by linarith
  have hpt : ∀ n ∈ Finset.Ioc 0 ⌊u⌋₊,
      ‖lamOf w.1 n‖ ≤ (Module.finrank ℚ K : ℝ) * Real.log u := fun n hn ↦ by
    rw [Finset.mem_Ioc] at hn
    have h2 : (n : ℝ) ≤ u := (Nat.le_floor_iff hu0).1 hn.2
    have hn1 : (0 : ℝ) < n := by exact_mod_cast hn.1
    exact (norm_lamOf_le w n).trans
      (mul_le_mul_of_nonneg_left (Real.log_le_log hn1 h2) (Nat.cast_nonneg _))
  calc ‖∑ n ∈ Finset.Ioc 0 ⌊u⌋₊, lamOf w.1 n‖
      ≤ ∑ n ∈ Finset.Ioc 0 ⌊u⌋₊, ‖lamOf w.1 n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Ioc 0 ⌊u⌋₊, (Module.finrank ℚ K : ℝ) * Real.log u :=
        Finset.sum_le_sum hpt
    _ = (⌊u⌋₊ : ℝ) * ((Module.finrank ℚ K : ℝ) * Real.log u) := by
        rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.sub_zero]
    _ ≤ u * ((Module.finrank ℚ K : ℝ) * Real.log u) :=
        mul_le_mul_of_nonneg_right (Nat.floor_le hu0)
          (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hu))
    _ = (Module.finrank ℚ K : ℝ) * u * Real.log u := by ring

theorem norm_mainP_le (d : AnalyticLFunctionData) (E : Finset ℂ)
    (hE : ∀ ρ ∈ E, 0 < ρ.re ∧ ρ.re ≤ 1) {u : ℝ} (hu : 1 ≤ u) :
    ‖mainP d E u‖ ≤ u * ((d.polarOrder 1 : ℝ) + excInv d E) := by
  have hu0 : 0 < u := by linarith
  unfold mainP
  have h1 : ‖(d.polarOrder 1 : ℂ) * (u : ℂ)‖ = (d.polarOrder 1 : ℝ) * u := by
    rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg hu0.le]
  have h2 : ‖∑ ρ ∈ E, (zmult d ρ : ℂ) * ((u : ℂ) ^ ρ / ρ)‖ ≤ u * excInv d E := by
    unfold excInv
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ hρ ↦ ?_)
    rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hu0,
      div_eq_mul_inv]
    have h3 : u ^ ρ.re ≤ u :=
      (Real.rpow_le_rpow_of_exponent_le hu (hE ρ hρ).2).trans_eq (Real.rpow_one u)
    calc (zmult d ρ : ℝ) * (u ^ ρ.re * ‖ρ‖⁻¹) ≤ (zmult d ρ : ℝ) * (u * ‖ρ‖⁻¹) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h3 (inv_nonneg.2 (norm_nonneg _))) (Nat.cast_nonneg _)
      _ = u * ((zmult d ρ : ℝ) * ‖ρ‖⁻¹) := by ring
  calc ‖(d.polarOrder 1 : ℂ) * (u : ℂ) - ∑ ρ ∈ E, (zmult d ρ : ℂ) * ((u : ℂ) ^ ρ / ρ)‖
      ≤ ‖(d.polarOrder 1 : ℂ) * (u : ℂ)‖ + ‖∑ ρ ∈ E, (zmult d ρ : ℂ) * ((u : ℂ) ^ ρ / ρ)‖ :=
        norm_sub_le _ _
    _ ≤ (d.polarOrder 1 : ℝ) * u + u * excInv d E := by rw [h1]; linarith
    _ = u * ((d.polarOrder 1 : ℝ) + excInv d E) := by ring

/-- The block theorem in telescoping form. -/
theorem block_step01 (w : UnitaryIdealWeight K) (d : AnalyticLFunctionData)
    (hcoeff : d.coeff = normCoeff K w.1.toIdealArithmeticFunction) {H : ℝ}
    (hd : StandardL d) (hH : ShiftBound d H) (hH0 : 0 ≤ H)
    (hpole : ∀ p : ℂ, d.polarOrder p ≠ 0 → p = 0 ∨ p = 1)
    (E : Finset ℂ) (hE : ∀ ρ ∈ E, 0 < ρ.re ∧ ρ.re ≤ 1)
    {c₀ Q D : ℝ} (hc₀ : 0 < c₀) (hQ : 0 ≤ Q) (hD : 0 < D)
    (hzf : ∀ ρ : ℂ, d.entireCompletion ρ = 0 → ρ ∉ E →
      c₀ / (Q + D * Real.log (2 * |ρ.im| + H + 5)) ≤ 1 - ρ.re)
    {u : ℝ} (hu : 3 ≤ u) (hcond : Q + D * Real.log (H + 5) ≤ Real.sqrt (Real.log u)) :
    ‖(psiLam w.1 u - mainP d E u) - (psiLam w.1 (u / 2) - mainP d E (u / 2))‖ ≤
      blockConst * (lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) + (Module.finrank ℚ K : ℝ) +
          (d.polarOrder 1 : ℝ) + excCount d E) * u * Real.log u *
        Real.exp (-(min (1 / 2) (c₀ / (1 + 2 * D)) / 5) * Real.sqrt (Real.log u)) := by
  have h := lamOf_block_sqrtLog01 w d hcoeff hd hH hH0 hpole E hE hc₀ hQ hD hzf hu hcond
  have hT : ∑ n ∈ Finset.Ioc ⌊u / 2⌋₊ ⌊u⌋₊, lamOf w.1 n =
      psiLam w.1 u - psiLam w.1 (u / 2) := by
    unfold psiLam
    rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le _)
      (Nat.floor_mono (by linarith : u / 2 ≤ u))]
    ring
  have e3 : ∑ ρ ∈ E, (zmult d ρ : ℂ) * (((u : ℂ) ^ ρ - ((u / 2 : ℝ) : ℂ) ^ ρ) / ρ) =
      (∑ ρ ∈ E, (zmult d ρ : ℂ) * ((u : ℂ) ^ ρ / ρ)) -
        ∑ ρ ∈ E, (zmult d ρ : ℂ) * (((u / 2 : ℝ) : ℂ) ^ ρ / ρ) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ρ _ ↦ by ring
  have hc : (u : ℂ) / 2 = ((u / 2 : ℝ) : ℂ) := by push_cast; ring
  have e : (psiLam w.1 u - mainP d E u) - (psiLam w.1 (u / 2) - mainP d E (u / 2)) =
      (∑ n ∈ Finset.Ioc ⌊u / 2⌋₊ ⌊u⌋₊, lamOf w.1 n) - (d.polarOrder 1 : ℂ) * ((u : ℂ) / 2) +
        ∑ ρ ∈ E, (zmult d ρ : ℂ) * (((u : ℂ) ^ ρ - ((u / 2 : ℝ) : ℂ) ^ ρ) / ρ) := by
    rw [hT, e3, hc]
    unfold mainP
    have hc2 : ((u / 2 : ℝ) : ℂ) = (u : ℂ) - ((u / 2 : ℝ) : ℂ) := by push_cast; ring
    linear_combination (d.polarOrder 1 : ℂ) * hc2
  rw [e]
  exact h

/-- The absolute constant of the sharp theorem. -/
noncomputable def sharpConst : ℝ := 2 * blockConst + 2

theorem sharpConst_pos : 0 < sharpConst := by
  have := blockConst_pos
  unfold sharpConst
  linarith

/-- **Sharp-cutoff explicit formula** for the von Mangoldt-weighted coefficients of a unitary
ideal weight, with the classical `√log` error (a `log x` factor is kept explicit):
`∑_{n ≤ x} lamOf w n = ord₁ · x - ∑_{ρ ∈ E} m_ρ x^ρ/ρ + O(W x log x e^{-(κ/10)√log x})`. -/
theorem lamOf_sharp_sqrtLog01 (w : UnitaryIdealWeight K) (d : AnalyticLFunctionData)
    (hcoeff : d.coeff = normCoeff K w.1.toIdealArithmeticFunction) {H : ℝ}
    (hd : StandardL d) (hH : ShiftBound d H) (hH0 : 0 ≤ H)
    (hpole : ∀ p : ℂ, d.polarOrder p ≠ 0 → p = 0 ∨ p = 1)
    (E : Finset ℂ) (hE : ∀ ρ ∈ E, 0 < ρ.re ∧ ρ.re ≤ 1)
    {c₀ Q D : ℝ} (hc₀ : 0 < c₀) (hQ : 0 ≤ Q) (hD : 0 < D)
    (hzf : ∀ ρ : ℂ, d.entireCompletion ρ = 0 → ρ ∉ E →
      c₀ / (Q + D * Real.log (2 * |ρ.im| + H + 5)) ≤ 1 - ρ.re)
    {x : ℝ} (hx : 9 ≤ x)
    (hcond : Q + D * Real.log (H + 5) ≤ Real.sqrt (Real.log x) / 2) :
    ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, lamOf w.1 n) - (d.polarOrder 1 : ℂ) * x +
        ∑ ρ ∈ E, (zmult d ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)‖ ≤
      sharpConst * (lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) + (Module.finrank ℚ K : ℝ) +
          (d.polarOrder 1 : ℝ) + excW d E) * x * Real.log x *
        Real.exp (-(min (1 / 2) (c₀ / (1 + 2 * D)) / 10) * Real.sqrt (Real.log x)) := by
  have hx0 : 0 < x := by linarith
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = min (1 / 2) (c₀ / (1 + 2 * D)) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = Real.sqrt (Real.log x) := ⟨_, rfl⟩
  rw [← hκ, ← ht]
  rw [← ht] at hcond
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
  have hκt : κ * t ≤ 1 / 2 * t := mul_le_mul_of_nonneg_right hκ2 (by linarith)
  have htt : t ≤ t ^ 2 := by nlinarith
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = Real.exp (-(κ / 10) * t) := ⟨_, rfl⟩
  rw [← hθ]
  have hθ0 : 0 < θ := by rw [hθ]; exact Real.exp_pos _
  -- `y = √x`
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = Real.sqrt x := ⟨_, rfl⟩
  have hyy : y * y = x := by rw [hy]; exact Real.mul_self_sqrt hx0.le
  have hy3 : 3 ≤ y := by
    rw [hy]
    have h := Real.sqrt_le_sqrt (show (3 : ℝ) ^ 2 ≤ x by norm_num; linarith)
    rwa [Real.sqrt_sq (by norm_num)] at h
  have hy0 : 0 < y := by linarith
  have hlogy : Real.log y = Real.log x / 2 := by rw [hy]; exact Real.log_sqrt hx0.le
  have hyθ : y ≤ x * θ := by
    have h1 : 1 ≤ θ * y := by
      calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
        _ ≤ Real.exp (-(κ / 10) * t + Real.log y) :=
            Real.exp_le_exp.2 (by rw [hlogy, ← hL]; linarith)
        _ = θ * y := by rw [Real.exp_add, Real.exp_log hy0, hθ]
    calc y = y * 1 := (mul_one y).symm
      _ ≤ y * (θ * y) := mul_le_mul_of_nonneg_left h1 hy0.le
      _ = x * θ := by rw [← hyy]; ring
  obtain ⟨J, hJ1, hJ2⟩ := exists_dyadic (by linarith : (1 : ℝ) ≤ y)
  have hxj : ∀ j ≤ J, y ≤ x / 2 ^ j ∧ x / 2 ^ j ≤ x := fun j hj ↦ by
    have hp : (0 : ℝ) < 2 ^ j := by positivity
    have h2 : (2 : ℝ) ^ j ≤ 2 ^ J := pow_le_pow_right₀ (by norm_num) hj
    have h1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    constructor
    · rw [le_div_iff₀ hp]
      calc y * 2 ^ j ≤ y * y := mul_le_mul_of_nonneg_left (h2.trans hJ1) hy0.le
        _ = x := hyy
    · exact div_le_self hx0.le h1
  -- weights
  obtain ⟨Wt, hWt⟩ : ∃ Wt : ℝ, Wt = lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) +
      (Module.finrank ℚ K : ℝ) + (d.polarOrder 1 : ℝ) + excCount d E := ⟨_, rfl⟩
  have hlc : 0 ≤ lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) :=
    lcond_nonneg d hH0 (mul_nonneg (Nat.cast_nonneg _) hlConst_nonneg)
  have hexc := excCount_nonneg d E
  have hinv := excInv_nonneg d E
  have hdeg : (0 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := Nat.cast_nonneg _
  have ho : (0 : ℝ) ≤ (d.polarOrder 1 : ℝ) := Nat.cast_nonneg _
  have hWt0 : (Module.finrank ℚ K : ℝ) + (d.polarOrder 1 : ℝ) ≤ Wt := by rw [hWt]; linarith
  have hWtn : 0 ≤ Wt := by linarith
  have hbc := blockConst_pos
  have hL0 : 0 ≤ Real.log x := by linarith
  -- the telescoping steps
  have hstep : ∀ j < J,
      ‖(psiLam w.1 (x / 2 ^ j) - mainP d E (x / 2 ^ j)) -
          (psiLam w.1 (x / 2 ^ (j + 1)) - mainP d E (x / 2 ^ (j + 1)))‖ ≤
        blockConst * Wt * (x * (1 / 2) ^ j) * Real.log x * θ := fun j hj ↦ by
    obtain ⟨h1, h2⟩ := hxj j hj.le
    have hu3 : 3 ≤ x / 2 ^ j := hy3.trans h1
    have hu0 : 0 < x / 2 ^ j := by linarith
    have hlog1 : Real.log x / 2 ≤ Real.log (x / 2 ^ j) := by
      rw [← hlogy]; exact Real.log_le_log hy0 h1
    have hlog2 : Real.log (x / 2 ^ j) ≤ Real.log x := Real.log_le_log hu0 h2
    have hsq : t / 2 ≤ Real.sqrt (Real.log (x / 2 ^ j)) := by
      have e4 : (t / 2) ^ 2 = Real.log x / 4 := by rw [← hL]; ring
      have h := Real.sqrt_le_sqrt (show (t / 2) ^ 2 ≤ Real.log (x / 2 ^ j) by linarith)
      rwa [Real.sqrt_sq (by linarith)] at h
    have hb := block_step01 w d hcoeff hd hH hH0 hpole E hE hc₀ hQ hD hzf hu3 (hcond.trans hsq)
    rw [← hκ, ← hWt] at hb
    have e2 : x / 2 ^ j / 2 = x / 2 ^ (j + 1) := by rw [pow_succ, div_div]
    rw [e2] at hb
    refine hb.trans ?_
    have hexp : Real.exp (-(κ / 5) * Real.sqrt (Real.log (x / 2 ^ j))) ≤ θ := by
      rw [hθ]
      have h5 := mul_le_mul_of_nonneg_left hsq (by linarith : 0 ≤ κ / 5)
      exact Real.exp_le_exp.2 (by linarith)
    have eu : x / 2 ^ j = x * (1 / 2) ^ j := by rw [one_div, inv_pow, div_eq_mul_inv]
    rw [eu] at hlog2 hexp hu0 ⊢
    have hk : 0 ≤ blockConst * Wt * (x * (1 / 2) ^ j) := by positivity
    exact mul_le_mul (mul_le_mul_of_nonneg_left hlog2 hk) hexp (Real.exp_pos _).le
      (mul_nonneg hk hL0)
  have htel := telescope_norm (fun j ↦ psiLam w.1 (x / 2 ^ j) - mainP d E (x / 2 ^ j))
    (fun j ↦ blockConst * Wt * (x * (1 / 2) ^ j) * Real.log x * θ) J hstep
  beta_reduce at htel
  have hgeo : ∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ j ≤ 2 :=
    sum_le_hasSum _ (fun _ _ ↦ by positivity) hasSum_geometric_two
  have hsumE : ∑ j ∈ Finset.range J, blockConst * Wt * (x * (1 / 2) ^ j) * Real.log x * θ ≤
      2 * blockConst * Wt * x * Real.log x * θ := by
    have e : ∀ j : ℕ, blockConst * Wt * (x * (1 / 2 : ℝ) ^ j) * Real.log x * θ =
        (blockConst * Wt * x * Real.log x * θ) * (1 / 2 : ℝ) ^ j := fun j ↦ by ring
    rw [Finset.sum_congr rfl fun j _ ↦ e j, ← Finset.mul_sum]
    calc (blockConst * Wt * x * Real.log x * θ) * ∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ j
        ≤ (blockConst * Wt * x * Real.log x * θ) * 2 :=
          mul_le_mul_of_nonneg_left hgeo (by positivity)
      _ = 2 * blockConst * Wt * x * Real.log x * θ := by ring
  -- the tail
  obtain ⟨hJa, hJb⟩ := hxj J le_rfl
  have hxJ2 : x / 2 ^ J ≤ 2 * y := by
    rw [div_le_iff₀ (by positivity)]
    have h : y * y ≤ y * (2 ^ J * 2) :=
      mul_le_mul_of_nonneg_left (by rw [← pow_succ]; exact hJ2.le) hy0.le
    rw [← hyy]; linarith
  have hu1 : 1 ≤ x / 2 ^ J := by linarith
  have hψ := norm_psiLam_le w hu1
  have hP := norm_mainP_le d E hE hu1
  have hlogJ : Real.log (x / 2 ^ J) ≤ Real.log x := Real.log_le_log (by linarith) hJb
  have htail : ‖psiLam w.1 (x / 2 ^ J) - mainP d E (x / 2 ^ J)‖ ≤
      2 * (x * θ) * Real.log x *
        ((Module.finrank ℚ K : ℝ) + (d.polarOrder 1 : ℝ) + excInv d E) := by
    have hA : (Module.finrank ℚ K : ℝ) * (x / 2 ^ J) * Real.log (x / 2 ^ J) ≤
        (x / 2 ^ J) * Real.log x * (Module.finrank ℚ K : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hlogJ
        (mul_nonneg hdeg (by linarith : (0 : ℝ) ≤ x / 2 ^ J))
      linarith
    have hB : (x / 2 ^ J) * ((d.polarOrder 1 : ℝ) + excInv d E) ≤
        (x / 2 ^ J) * Real.log x * ((d.polarOrder 1 : ℝ) + excInv d E) := by
      have h0 : 0 ≤ (x / 2 ^ J) * ((d.polarOrder 1 : ℝ) + excInv d E) :=
        mul_nonneg (by linarith) (by linarith)
      have h := mul_le_mul_of_nonneg_left hlogx h0
      linarith
    have hC : (x / 2 ^ J) * Real.log x *
          ((Module.finrank ℚ K : ℝ) + (d.polarOrder 1 : ℝ) + excInv d E) ≤
        2 * (x * θ) * Real.log x *
          ((Module.finrank ℚ K : ℝ) + (d.polarOrder 1 : ℝ) + excInv d E) := by
      have h0 : 0 ≤ Real.log x *
          ((Module.finrank ℚ K : ℝ) + (d.polarOrder 1 : ℝ) + excInv d E) :=
        mul_nonneg hL0 (by linarith)
      have h1 : x / 2 ^ J ≤ 2 * (x * θ) := by linarith
      have h := mul_le_mul_of_nonneg_right h1 h0
      linarith
    calc ‖psiLam w.1 (x / 2 ^ J) - mainP d E (x / 2 ^ J)‖
        ≤ ‖psiLam w.1 (x / 2 ^ J)‖ + ‖mainP d E (x / 2 ^ J)‖ := norm_sub_le _ _
      _ ≤ 2 * (x * θ) * Real.log x *
          ((Module.finrank ℚ K : ℝ) + (d.polarOrder 1 : ℝ) + excInv d E) := by linarith
  -- the value at `j = 0`
  have hg0 : psiLam w.1 (x / 2 ^ 0) - mainP d E (x / 2 ^ 0) =
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, lamOf w.1 n) - (d.polarOrder 1 : ℂ) * x +
        ∑ ρ ∈ E, (zmult d ρ : ℂ) * ((x : ℂ) ^ ρ / ρ) := by
    rw [pow_zero, div_one]
    unfold psiLam mainP
    have hI : Finset.Icc 1 ⌊x⌋₊ = Finset.Ioc 0 ⌊x⌋₊ := by
      ext n; rw [Finset.mem_Icc, Finset.mem_Ioc]; exact Iff.rfl
    rw [hI]
    ring
  rw [← hg0]
  have hWeq : lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) + (Module.finrank ℚ K : ℝ) +
      (d.polarOrder 1 : ℝ) + excW d E = Wt + excInv d E := by
    rw [excW_eq, hWt]; ring
  rw [hWeq]
  have hX : 0 ≤ x * Real.log x * θ := by positivity
  have h1 : 0 ≤ blockConst * excInv d E * (x * Real.log x * θ) := by positivity
  have h2 : ((Module.finrank ℚ K : ℝ) + (d.polarOrder 1 : ℝ)) * (x * Real.log x * θ) ≤
      Wt * (x * Real.log x * θ) := mul_le_mul_of_nonneg_right hWt0 hX
  calc ‖psiLam w.1 (x / 2 ^ 0) - mainP d E (x / 2 ^ 0)‖
      = ‖((psiLam w.1 (x / 2 ^ 0) - mainP d E (x / 2 ^ 0)) -
          (psiLam w.1 (x / 2 ^ J) - mainP d E (x / 2 ^ J))) +
          (psiLam w.1 (x / 2 ^ J) - mainP d E (x / 2 ^ J))‖ := by rw [sub_add_cancel]
    _ ≤ ‖(psiLam w.1 (x / 2 ^ 0) - mainP d E (x / 2 ^ 0)) -
          (psiLam w.1 (x / 2 ^ J) - mainP d E (x / 2 ^ J))‖ +
          ‖psiLam w.1 (x / 2 ^ J) - mainP d E (x / 2 ^ J)‖ := norm_add_le _ _
    _ ≤ 2 * blockConst * Wt * x * Real.log x * θ +
          2 * (x * θ) * Real.log x *
            ((Module.finrank ℚ K : ℝ) + (d.polarOrder 1 : ℝ) + excInv d E) :=
        add_le_add (htel.trans hsumE) htail
    _ ≤ sharpConst * (Wt + excInv d E) * x * Real.log x * θ := by
        unfold sharpConst
        nlinarith

/-- **Sharp-cutoff explicit formula**, poles only at `s = 1` (the original F1 statement; a special
case of `lamOf_sharp_sqrtLog01`, which allows poles at `0` and `1`). -/
theorem lamOf_sharp_sqrtLog (w : UnitaryIdealWeight K) (d : AnalyticLFunctionData)
    (hcoeff : d.coeff = normCoeff K w.1.toIdealArithmeticFunction) {H : ℝ}
    (hd : StandardL d) (hH : ShiftBound d H) (hH0 : 0 ≤ H)
    (hpole : ∀ p : ℂ, d.polarOrder p ≠ 0 → p = 1)
    (E : Finset ℂ) (hE : ∀ ρ ∈ E, 0 < ρ.re ∧ ρ.re ≤ 1)
    {c₀ Q D : ℝ} (hc₀ : 0 < c₀) (hQ : 0 ≤ Q) (hD : 0 < D)
    (hzf : ∀ ρ : ℂ, d.entireCompletion ρ = 0 → ρ ∉ E →
      c₀ / (Q + D * Real.log (2 * |ρ.im| + H + 5)) ≤ 1 - ρ.re)
    {x : ℝ} (hx : 9 ≤ x)
    (hcond : Q + D * Real.log (H + 5) ≤ Real.sqrt (Real.log x) / 2) :
    ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, lamOf w.1 n) - (d.polarOrder 1 : ℂ) * x +
        ∑ ρ ∈ E, (zmult d ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)‖ ≤
      sharpConst * (lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) + (Module.finrank ℚ K : ℝ) +
          (d.polarOrder 1 : ℝ) + excW d E) * x * Real.log x *
        Real.exp (-(min (1 / 2) (c₀ / (1 + 2 * D)) / 10) * Real.sqrt (Real.log x)) :=
  lamOf_sharp_sqrtLog01 w d hcoeff hd hH hH0 (fun p hp ↦ Or.inr (hpole p hp)) E hE hc₀ hQ hD hzf
    hx hcond

end ManinKP.Kai
