module

public import Mathproof.Manin72Full.Kai.GrossenPNTBase
public import Mathproof.Manin72Full.Kai.GrossenPNTNum
public import Mathproof.Manin72Full.Kai.ExplicitFormulaInstSharp

@[expose] public section

/-!
# F14 (analytic half): `weightPNT : WeightPNT`

From K1's zero-free regions (`zeroFree_complex`, `zeroFree_real`), K1-2's positivity
(`pos341_of_weights`, `pos11_of_weights`) and F1-3's sharp explicit formula
(`lamOf_sharp_sqrtLog`):

* `genericPNT : GenericPNT` (no exceptional zero);
* `realPNT : RealPNT` (one possible exceptional zero, controlled by the Siegel hypothesis);
* `trivialPsi : TrivialPsi`.
-/

open Complex
open TauCeti TauCeti.LFunctions IsDedekindDomain
open scoped NumberField

namespace ManinKP.Kai

variable {K : Type*} [Field K] [NumberField K]

theorem ppSum_eq_sum_lamOf (w : MultiplicativeIdealWeight K) (N : ℕ) :
    ppSum w N = ∑ n ∈ Finset.Icc 1 N, lamOf w n := by
  have h1 : ∀ n ∈ Finset.Icc 1 N, lamOf w n =
      ∑ pe ∈ ppS K N, (ppNorm (K := K) ⁻¹' {n}).indicator (ppCoeff w) pe := by
    intro n hn
    unfold lamOf
    rw [tsum_subtype (ppNorm (K := K) ⁻¹' {n}) (ppCoeff w)]
    refine tsum_eq_sum fun pe hpe => ?_
    refine Set.indicator_of_notMem (fun h => hpe ?_) _
    have h' : ppNorm pe = n := h
    exact mem_ppS.mpr (h'.le.trans (Finset.mem_Icc.mp hn).2)
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  unfold ppSum
  refine Finset.sum_congr rfl fun pe hpe => ?_
  rw [Finset.sum_eq_single (ppNorm pe)]
  · rw [Set.indicator_of_mem (show pe ∈ ppNorm (K := K) ⁻¹' {ppNorm pe} from rfl)]
    rfl
  · intro n _ hne
    exact Set.indicator_of_notMem (fun h => hne (show ppNorm pe = n from h).symm) _
  · intro h
    exact absurd (Finset.mem_Icc.mpr ⟨ppNorm_pos pe, mem_ppS.mp hpe⟩) h

theorem trivialPsi : TrivialPsi := by
  intro K _ _
  refine ⟨(Module.finrank ℚ K : ℝ), Nat.cast_nonneg _, fun w N => ?_⟩
  rw [ppSum_eq_sum_lamOf]
  refine (norm_sum_le _ _).trans ?_
  have h : ∀ n ∈ Finset.Icc 1 N,
      ‖lamOf w.1 n‖ ≤ (Module.finrank ℚ K : ℝ) * (1 + Real.log N) := by
    intro n hn
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
    refine (norm_lamOf_le w n).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    have : Real.log n ≤ Real.log N :=
      Real.log_le_log (by exact_mod_cast h1) (by exact_mod_cast h2)
    linarith
  refine (Finset.sum_le_sum h).trans ?_
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
  simp only [Nat.add_sub_cancel]
  apply le_of_eq
  ring

theorem shiftBound_mono {d : AnalyticLFunctionData} {H H' : ℝ} (h : ShiftBound d H)
    (hH : H ≤ H') : ShiftBound d H' :=
  ⟨fun μ hμ => ⟨(h.1 μ hμ).1, (h.1 μ hμ).2.trans hH⟩,
    fun ν hν => ⟨(h.2 ν hν).1, (h.2 ν hν).2.trans hH⟩⟩

/-- The sharp explicit formula for a non-polar card, in `ppSum` form, with the weight bounded
through `hcond`. -/
theorem ppSum_sharp (w : UnitaryIdealWeight K) (d : AnalyticLFunctionData)
    (hcoeff : d.coeff = normCoeff K w.1.toIdealArithmeticFunction) {H : ℝ}
    (hd : StandardL d) (hH : ShiftBound d H) (hH0 : 0 ≤ H)
    (hp : d.polarOrder = 0) (E : Finset ℂ) (hE : ∀ ρ ∈ E, 0 < ρ.re ∧ ρ.re ≤ 1)
    (hEW : excW d E ≤ 3)
    {c₀ Q D : ℝ} (hc₀ : 0 < c₀) (hQ : 0 ≤ Q) (hD : 0 < D)
    (hNQ : Real.log ((d.conductor : ℕ) : ℝ) ≤ Q) (hdD : (d.degree : ℝ) ≤ D)
    (hzf : ∀ ρ : ℂ, d.entireCompletion ρ = 0 → ρ ∉ E →
      c₀ / (Q + D * Real.log (2 * |ρ.im| + H + 5)) ≤ 1 - ρ.re)
    {x : ℝ} (hx : 9 ≤ x)
    (hcond : Q + D * Real.log (H + 5) ≤ Real.sqrt (Real.log x) / 2) :
    ‖ppSum w.1 ⌊x⌋₊ + ∑ ρ ∈ E, (zmult d ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)‖ ≤
      sharpConst * (Real.sqrt (Real.log x) / 2 +
          ((Module.finrank ℚ K : ℝ) * hlConst + (Module.finrank ℚ K : ℝ) + 3)) * x *
          Real.log x *
        Real.exp (-(min (1 / 2) (c₀ / (1 + 2 * D)) / 10) * Real.sqrt (Real.log x)) := by
  have hpole : ∀ p : ℂ, d.polarOrder p ≠ 0 → p = 1 :=
    fun p h => absurd (by rw [hp]; rfl) h
  have h := lamOf_sharp_sqrtLog w d hcoeff hd hH hH0 hpole E hE hc₀ hQ hD hzf hx hcond
  have h1 : d.polarOrder 1 = 0 := by rw [hp]; rfl
  rw [← ppSum_eq_sum_lamOf, h1] at h
  simp only [Nat.cast_zero, zero_mul, sub_zero, add_zero] at h
  refine h.trans ?_
  have hpd : polarDeg d = 0 := by
    unfold polarDeg
    rw [hp]
    simp
  have hl5 : 0 ≤ Real.log (H + 5) := by
    have := one_le_log_add_five hH0
    linarith
  have hdl : (d.degree : ℝ) * Real.log (H + 5) ≤ D * Real.log (H + 5) :=
    mul_le_mul_of_nonneg_right hdD hl5
  have hW : lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) + (Module.finrank ℚ K : ℝ) +
      excW d E ≤ Real.sqrt (Real.log x) / 2 +
        ((Module.finrank ℚ K : ℝ) * hlConst + (Module.finrank ℚ K : ℝ) + 3) := by
    unfold lcond
    rw [hpd]
    linarith
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hl0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hW sharpConst_pos.le) hx0) hl0) (Real.exp_pos _).le

/-- `log N(d) ≤ log D + D B log L` for a card of conductor `≤ D q^D`, `q ≤ L^B`. -/
theorem CardFor.log_cond_le {w : UnitaryIdealWeight K} {d : AnalyticLFunctionData} {H D : ℝ}
    {q : ℕ} (hc : CardFor w d H D q) (hD : 1 ≤ D) (hq : 1 ≤ q) {L B : ℝ} (hL : 1 ≤ L)
    (hB : 0 < B) (hqL : (q : ℝ) ≤ L ^ B) :
    Real.log ((d.conductor : ℕ) : ℝ) ≤ Real.log D + D * B * Real.log L := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hL0 : (0 : ℝ) < L := by linarith
  have hD0 : (0 : ℝ) < D := by linarith
  have hN : (0 : ℝ) < ((d.conductor : ℕ) : ℝ) := by exact_mod_cast d.conductor.pos
  have h1 : Real.log ((d.conductor : ℕ) : ℝ) ≤ Real.log (D * (q : ℝ) ^ D) :=
    Real.log_le_log hN hc.cond
  rw [Real.log_mul hD0.ne' (Real.rpow_pos_of_pos hq0 D).ne', Real.log_rpow hq0] at h1
  have h2 : Real.log (q : ℝ) ≤ B * Real.log L := by
    rw [← Real.log_rpow hL0]
    exact Real.log_le_log hq0 hqL
  have h3 : D * Real.log (q : ℝ) ≤ D * (B * Real.log L) :=
    mul_le_mul_of_nonneg_left h2 hD0.le
  linarith

theorem le_log_of_exp_le {M x : ℝ} (hx : 0 < x) (h : Real.exp M ≤ x) : M ≤ Real.log x :=
  (Real.le_log_iff_exp_le hx).mpr h

theorem genericPNT : GenericPNT := by
  intro K _ _ D A B hD hA hB w₀ d₀ hZ
  obtain ⟨c, hc, hzfc⟩ := zeroFree_complex
  have hD0 : (0 : ℝ) < D := by linarith
  set n : ℝ := (Module.finrank ℚ K : ℝ) with hn
  set Q₀ : ℝ := Real.log ((d₀.conductor : ℕ) : ℝ) with hQ₀
  have hQ₀0 : 0 ≤ Q₀ := log_conductor_nonneg d₀
  set Dbig : ℝ := (d₀.degree : ℝ) + 2 * D with hDbig
  have hDbig0 : 0 < Dbig := by
    have : (0 : ℝ) ≤ (d₀.degree : ℝ) := Nat.cast_nonneg _
    linarith
  set κ : ℝ := min (1 / 2) (c / (1 + 2 * Dbig)) / 10 with hκ
  have hκ0 : 0 < κ := by
    rw [hκ]
    have : 0 < c / (1 + 2 * Dbig) := div_pos hc (by linarith)
    have : 0 < min (1 / 2 : ℝ) (c / (1 + 2 * Dbig)) := lt_min (by norm_num) this
    linarith
  obtain ⟨L₁, hL₁1, hL₁⟩ := exists_log_le_sqrt
    (Q₀ + 2 * Real.log D + Dbig * Real.log (2 * D + 5)) (2 * D * B + Dbig * B)
  obtain ⟨L₂, hL₂1, hL₂⟩ := exists_exp_sqrt_le κ (n * hlConst + n + 3) A hκ0
  refine ⟨sharpConst, max (Real.exp (max L₁ L₂)) 9, ?_⟩
  intro x hx q hq hqL S hS0 hSL w₁ w₂ d₁ d₂ hsq c1 c2 hp1 hp2
  have hx9 : 9 ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 < x := by linarith
  set L : ℝ := Real.log x with hL
  have hLmax : max L₁ L₂ ≤ L := le_log_of_exp_le hx0 ((le_max_left _ _).trans hx)
  have hLL₁ : L₁ ≤ L := (le_max_left _ _).trans hLmax
  have hLL₂ : L₂ ≤ L := (le_max_right _ _).trans hLmax
  have hL1 : 1 ≤ L := hL₁1.trans hLL₁
  have hL0 : 0 < L := by linarith
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL1
  set H : ℝ := D * (S + 1) with hH
  have hHD : D ≤ H := by rw [hH]; nlinarith
  have hH0 : 0 ≤ H := by linarith
  have h341 : Pos341 d₀ d₁ d₂ :=
    pos341_of_weights w₀ w₁ w₂ hZ.coeff c1.coeff c2.coeff hZ.one hsq
  have hN1 := c1.log_cond_le hD hq hL1 hB hqL
  have hN2 := c2.log_cond_le hD hq hL1 hB hqL
  set Qbig : ℝ := Q₀ + 2 * (Real.log D + D * B * Real.log L) with hQbig
  have hlogD : 0 ≤ Real.log D := Real.log_nonneg hD
  have hDBL : 0 ≤ D * B * Real.log L := by positivity
  have hQbig0 : 0 ≤ Qbig := by rw [hQbig]; linarith
  have hbig : ∀ t : ℝ, logAnCond d₀ d₁ d₂ H t ≤
      Qbig + Dbig * Real.log (2 * |t| + H + 5) := by
    intro t
    have hl5 : 0 ≤ Real.log (2 * |t| + H + 5) := by
      have := one_le_log_add_five (x := 2 * |t| + H) (by positivity)
      linarith
    have hdeg : (d₀.degree : ℝ) + (d₁.degree : ℝ) + (d₂.degree : ℝ) ≤ Dbig := by
      have := c1.deg; have := c2.deg
      rw [hDbig]; linarith
    have := mul_le_mul_of_nonneg_right hdeg hl5
    unfold logAnCond
    rw [hQbig]
    linarith
  have hzf : ∀ ρ : ℂ, d₁.entireCompletion ρ = 0 → ρ ∉ (∅ : Finset ℂ) →
      c / (Qbig + Dbig * Real.log (2 * |ρ.im| + H + 5)) ≤ 1 - ρ.re := by
    intro ρ hρ _
    have h1 := hzfc d₀ d₁ d₂ H hH0 hZ.std c1.std c2.std (shiftBound_mono hZ.shift hHD)
      c1.shift c2.shift hZ.poles hp1 hp2 h341 ρ hρ
    have hpos : 0 < logAnCond d₀ d₁ d₂ H ρ.im :=
      lt_of_lt_of_le one_pos (one_le_logAnCond hZ.std hH0 _)
    exact (div_le_div_of_nonneg_left hc.le hpos (hbig ρ.im)).trans h1
  have hLB1 : 1 ≤ L ^ B := Real.one_le_rpow hL1 hB.le
  have hH5 : Real.log (H + 5) ≤ Real.log (2 * D + 5) + B * Real.log L := by
    rw [← Real.log_rpow hL0, ← Real.log_mul (by positivity) (by positivity)]
    refine Real.log_le_log (by linarith) ?_
    rw [hH]
    nlinarith
  have hcond : Qbig + Dbig * Real.log (H + 5) ≤ Real.sqrt L / 2 := by
    refine le_trans ?_ (hL₁ L hLL₁)
    have := mul_le_mul_of_nonneg_left hH5 hDbig0.le
    rw [hQbig]
    nlinarith
  have hQN : Real.log ((d₁.conductor : ℕ) : ℝ) ≤ Qbig := by rw [hQbig]; linarith
  have hdD : (d₁.degree : ℝ) ≤ Dbig := by
    have := c1.deg
    have : (0 : ℝ) ≤ (d₀.degree : ℝ) := Nat.cast_nonneg _
    rw [hDbig]; linarith
  have hmain := ppSum_sharp w₁ d₁ c1.coeff c1.std c1.shift hH0 hp1 ∅ (by simp)
    (by simp [excW]) hc hQbig0 hDbig0 hQN hdD hzf hx9 hcond
  rw [Finset.sum_empty, add_zero] at hmain
  refine hmain.trans ?_
  have hN2' := hL₂ L hLL₂
  calc sharpConst * (Real.sqrt L / 2 + (n * hlConst + n + 3)) * x * L *
        Real.exp (-κ * Real.sqrt L)
      = sharpConst * x * ((Real.sqrt L / 2 + (n * hlConst + n + 3)) * L *
          Real.exp (-κ * Real.sqrt L)) := by ring
    _ ≤ sharpConst * x * L ^ (-A) :=
        mul_le_mul_of_nonneg_left hN2' (mul_nonneg sharpConst_pos.le hx0.le)

set_option maxHeartbeats 1600000 in
theorem realPNT : RealPNT := by
  intro K _ _ D A B hD hA hB w₀ d₀ hZ sg hsg
  obtain ⟨c, hc, hzr⟩ := zeroFree_real
  have hD0 : (0 : ℝ) < D := by linarith
  set c' : ℝ := min c (1 / 2) with hc'
  have hc'0 : 0 < c' := lt_min hc (by norm_num)
  have hc'c : c' ≤ c := min_le_left _ _
  have hc'2 : c' ≤ 1 / 2 := min_le_right _ _
  set n : ℝ := (Module.finrank ℚ K : ℝ) with hn
  set Q₀ : ℝ := Real.log ((d₀.conductor : ℕ) : ℝ) with hQ₀
  have hQ₀0 : 0 ≤ Q₀ := log_conductor_nonneg d₀
  set Dbig : ℝ := 2 * (d₀.degree : ℝ) + D with hDbig
  have hdeg0 : (0 : ℝ) ≤ (d₀.degree : ℝ) := Nat.cast_nonneg _
  have hDbig0 : 0 < Dbig := by linarith
  set κ : ℝ := min (1 / 2) (c' / (1 + 2 * Dbig)) / 10 with hκ
  have hκ0 : 0 < κ := by
    rw [hκ]
    have : 0 < c' / (1 + 2 * Dbig) := div_pos hc'0 (by linarith)
    have : 0 < min (1 / 2 : ℝ) (c' / (1 + 2 * Dbig)) := lt_min (by norm_num) this
    linarith
  set ε : ℝ := 1 / (2 * B) with hε
  have hε0 : 0 < ε := by positivity
  set s : ℝ := sg ε with hs
  have hs0 : 0 < s := hsg ε hε0
  obtain ⟨L₁, hL₁1, hL₁⟩ := exists_log_le_sqrt
    (2 * Q₀ + Real.log D + Dbig * Real.log (D + 5)) (D * B)
  obtain ⟨L₂, hL₂1, hL₂⟩ := exists_exp_sqrt_le κ (n * hlConst + n + 3) A hκ0
  obtain ⟨L₃, hL₃1, hL₃⟩ := exists_exp_sqrt_le s 2 A hs0
  refine ⟨sharpConst + 1, max (Real.exp (max L₁ (max L₂ L₃))) 9, ?_⟩
  intro x hx q hq hqL w₁ d₁ hreal c1 hp1 hdual hsieg
  have hx9 : 9 ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 < x := by linarith
  set L : ℝ := Real.log x with hL
  have hLmax : max L₁ (max L₂ L₃) ≤ L := le_log_of_exp_le hx0 ((le_max_left _ _).trans hx)
  have hLL₁ : L₁ ≤ L := (le_max_left _ _).trans hLmax
  have hLL₂ : L₂ ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hLmax
  have hLL₃ : L₃ ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hLmax
  have hL1 : 1 ≤ L := hL₁1.trans hLL₁
  have hL0 : 0 < L := by linarith
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have h341 : Pos341 d₀ d₁ d₀ :=
    pos341_of_weights w₀ w₁ w₀ hZ.coeff c1.coeff hZ.coeff hZ.one
      (fun P hP => (hZ.one P).trans (hreal P hP).symm)
  have h11 : Pos11 d₀ d₁ := pos11_of_weights w₀ w₁ hZ.coeff c1.coeff hZ.one
  obtain ⟨Znr, Zr⟩ := hzr d₀ d₁ d₀ D hD0.le hZ.std c1.std hZ.std hZ.shift c1.shift hZ.shift
    hZ.poles hp1 hZ.poles h341 h11 hdual
  have hN1 := c1.log_cond_le hD hq hL1 hB hqL
  set Qbig : ℝ := 2 * Q₀ + (Real.log D + D * B * Real.log L) with hQbig
  have hlogD : 0 ≤ Real.log D := Real.log_nonneg hD
  have hDBL : 0 ≤ D * B * Real.log L := by positivity
  have hQbig0 : 0 ≤ Qbig := by rw [hQbig]; linarith
  have hbig : ∀ t : ℝ, logAnCond d₀ d₁ d₀ D t ≤
      Qbig + Dbig * Real.log (2 * |t| + D + 5) := by
    intro t
    have hl5 : 0 ≤ Real.log (2 * |t| + D + 5) := by
      have := one_le_log_add_five (x := 2 * |t| + D) (by positivity)
      linarith
    have hdeg : (d₀.degree : ℝ) + (d₁.degree : ℝ) + (d₀.degree : ℝ) ≤ Dbig := by
      have := c1.deg
      rw [hDbig]; linarith
    have := mul_le_mul_of_nonneg_right hdeg hl5
    unfold logAnCond
    rw [hQbig]
    linarith
  have hposL : ∀ t : ℝ, 0 < logAnCond d₀ d₁ d₀ D t :=
    fun t => lt_of_lt_of_le one_pos (one_le_logAnCond hZ.std hD0.le t)
  set Lc : ℝ := logAnCond d₀ d₁ d₀ D 0 with hLc
  have hLc1 : 1 ≤ Lc := one_le_logAnCond hZ.std hD0.le 0
  have hLc0 : 0 < Lc := by linarith
  have hc'big : ∀ t : ℝ, c' / (Qbig + Dbig * Real.log (2 * |t| + D + 5)) ≤
      c' / logAnCond d₀ d₁ d₀ D t :=
    fun t => div_le_div_of_nonneg_left hc'0.le (hposL t) (hbig t)
  have hc'cL : ∀ t : ℝ, c' / logAnCond d₀ d₁ d₀ D t ≤ c / logAnCond d₀ d₁ d₀ D t :=
    fun t => div_le_div_of_nonneg_right hc'c (hposL t).le
  set r : ℝ := Real.sqrt L with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr hL0
  have hrr : r * r = L := Real.mul_self_sqrt hL0.le
  have key : ∃ E : Finset ℂ, (∀ ρ ∈ E, 0 < ρ.re ∧ ρ.re ≤ 1) ∧ excW d₁ E ≤ 3 ∧
      (∀ ρ : ℂ, d₁.entireCompletion ρ = 0 → ρ ∉ E →
        c' / (Qbig + Dbig * Real.log (2 * |ρ.im| + D + 5)) ≤ 1 - ρ.re) ∧
      ‖∑ ρ ∈ E, (zmult d₁ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)‖ ≤ 2 * x * Real.exp (-s * r) := by
    by_cases hex : ∃ ρ : ℂ, d₁.entireCompletion ρ = 0 ∧ ρ.im = 0 ∧ 1 - ρ.re < c' / Lc
    · obtain ⟨ρ₀, hz, him, hlt⟩ := hex
      have hltc : 1 - ρ₀.re < c / logAnCond d₀ d₁ d₀ D 0 := lt_of_lt_of_le hlt (hc'cL 0)
      have hre1 : ρ₀.re < 1 := by
        by_contra h
        exact c1.std.ne_zero ρ₀ (not_lt.mp h) hz
      have hre2 : 1 / 2 < ρ₀.re := by
        have : c' / Lc ≤ c' := div_le_self hc'0.le hLc1
        linarith
      have hzm : zmult d₁ ρ₀ = 1 := (Zr ρ₀ ρ₀ hz hz him him hltc hltc).2
      have hβ : ρ₀ = ((ρ₀.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
      have hnorm : 1 / 2 ≤ ‖ρ₀‖ :=
        hre2.le.trans ((le_abs_self _).trans (Complex.abs_re_le_norm ρ₀))
      have hinv : ‖ρ₀‖⁻¹ ≤ 2 := by
        have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hnorm
        norm_num at this
        exact this
      refine ⟨{ρ₀}, ?_, ?_, ?_, ?_⟩
      · intro ρ hρ
        rw [Finset.mem_singleton] at hρ
        rw [hρ]
        exact ⟨by linarith, hre1.le⟩
      · unfold excW
        rw [Finset.sum_singleton, hzm, Nat.cast_one, one_mul]
        linarith
      · intro ρ hρ hρE
        by_cases him' : ρ.im = 0
        · by_contra hn
          push Not at hn
          have h1 : 1 - ρ.re < c' / logAnCond d₀ d₁ d₀ D ρ.im := lt_of_lt_of_le hn (hc'big _)
          rw [him'] at h1
          have h2 : 1 - ρ.re < c / logAnCond d₀ d₁ d₀ D 0 := lt_of_lt_of_le h1 (hc'cL 0)
          exact hρE (Finset.mem_singleton.mpr (Zr ρ ρ₀ hρ hz him' him h2 hltc).1)
        · exact ((hc'big _).trans (hc'cL _)).trans (Znr ρ hρ him')
      · rw [Finset.sum_singleton, hzm, Nat.cast_one, one_mul, norm_div,
          Complex.norm_cpow_eq_rpow_re_of_pos hx0, div_eq_mul_inv]
        have hsb := hsieg ε hε0 ρ₀.re (by rw [← hβ]; exact hz)
        have hqε : r⁻¹ ≤ (q : ℝ) ^ (-ε) := by
          have h1 : (L ^ B) ^ (-ε) ≤ (q : ℝ) ^ (-ε) :=
            Real.rpow_le_rpow_of_nonpos hq0 hqL (by linarith)
          have h2 : (L ^ B) ^ (-ε) = r⁻¹ := by
            rw [← Real.rpow_mul hL0.le, hr, Real.sqrt_eq_rpow, ← Real.rpow_neg hL0.le]
            congr 1
            rw [hε]
            field_simp
          rwa [h2] at h1
        have hβle : ρ₀.re ≤ 1 - s * r⁻¹ := by
          have := mul_le_mul_of_nonneg_left hqε hs0.le
          linarith
        have hLβ : L * ρ₀.re ≤ L - s * r := by
          have h1 := mul_le_mul_of_nonneg_left hβle hL0.le
          have h2 : L * (1 - s * r⁻¹) = L - s * r := by
            rw [← hrr]
            field_simp
          linarith
        have hxβ : x ^ ρ₀.re ≤ x * Real.exp (-s * r) := by
          rw [Real.rpow_def_of_pos hx0, ← hL]
          have h1 : Real.exp (L * ρ₀.re) ≤ Real.exp (L - s * r) := Real.exp_le_exp.mpr hLβ
          have h2 : Real.exp (L - s * r) = x * Real.exp (-s * r) := by
            rw [sub_eq_add_neg, Real.exp_add, hL, Real.exp_log hx0, neg_mul]
          rwa [h2] at h1
        have hxβ0 : 0 ≤ x ^ ρ₀.re := Real.rpow_nonneg hx0.le _
        calc x ^ ρ₀.re * ‖ρ₀‖⁻¹ ≤ x ^ ρ₀.re * 2 := mul_le_mul_of_nonneg_left hinv hxβ0
          _ ≤ x * Real.exp (-s * r) * 2 := mul_le_mul_of_nonneg_right hxβ (by norm_num)
          _ = 2 * x * Real.exp (-s * r) := by ring
    · push Not at hex
      refine ⟨∅, by simp, by simp [excW], ?_, ?_⟩
      · intro ρ hρ _
        by_cases him' : ρ.im = 0
        · have h1 := hex ρ hρ him'
          have h2 := hc'big ρ.im
          rw [him'] at h2
          rw [him']
          exact h2.trans h1
        · exact ((hc'big _).trans (hc'cL _)).trans (Znr ρ hρ him')
      · rw [Finset.sum_empty, norm_zero]
        positivity
  obtain ⟨E, hE, hEW, hzf, hEsum⟩ := key
  have hD5 : Real.log (D + 5) = Real.log (D + 5) := rfl
  have hcond : Qbig + Dbig * Real.log (D + 5) ≤ Real.sqrt L / 2 := by
    refine le_trans ?_ (hL₁ L hLL₁)
    rw [hQbig]
    nlinarith
  have hQN : Real.log ((d₁.conductor : ℕ) : ℝ) ≤ Qbig := by rw [hQbig]; linarith
  have hdD : (d₁.degree : ℝ) ≤ Dbig := by
    have := c1.deg
    rw [hDbig]; linarith
  have hmain := ppSum_sharp w₁ d₁ c1.coeff c1.std c1.shift hD0.le hp1 E hE hEW hc'0 hQbig0
    hDbig0 hQN hdD hzf hx9 hcond
  have htri := norm_le_add_norm_add (ppSum w₁.1 ⌊x⌋₊)
    (∑ ρ ∈ E, (zmult d₁ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ))
  have hN2' := hL₂ L hLL₂
  have hN3' := hL₃ L hLL₃
  have hr0' : 0 ≤ Real.sqrt L := Real.sqrt_nonneg L
  have hexp3 : 2 * Real.exp (-s * r) ≤ L ^ (-A) := by
    refine le_trans ?_ hN3'
    have hE0 : 0 < Real.exp (-s * Real.sqrt L) := Real.exp_pos _
    have h2 : (2 : ℝ) ≤ (Real.sqrt L / 2 + 2) * L := by
      have h21 : (2 : ℝ) ≤ Real.sqrt L / 2 + 2 := by linarith only [hr0']
      calc (2 : ℝ) = 2 * 1 := by norm_num
        _ ≤ (Real.sqrt L / 2 + 2) * L := mul_le_mul h21 hL1 (by norm_num) (by linarith only [hr0'])
    rw [hr]
    exact mul_le_mul_of_nonneg_right h2 hE0.le
  have hA1 : sharpConst * (Real.sqrt L / 2 + (n * hlConst + n + 3)) * x * L *
        Real.exp (-κ * Real.sqrt L) ≤ sharpConst * x * L ^ (-A) := by
    calc sharpConst * (Real.sqrt L / 2 + (n * hlConst + n + 3)) * x * L *
          Real.exp (-κ * Real.sqrt L)
        = sharpConst * x * ((Real.sqrt L / 2 + (n * hlConst + n + 3)) * L *
            Real.exp (-κ * Real.sqrt L)) := by ring
      _ ≤ sharpConst * x * L ^ (-A) :=
          mul_le_mul_of_nonneg_left hN2' (mul_nonneg sharpConst_pos.le hx0.le)
  have hA2 : 2 * x * Real.exp (-s * r) ≤ x * L ^ (-A) := by
    have := mul_le_mul_of_nonneg_left hexp3 hx0.le
    linarith
  calc ‖ppSum w₁.1 ⌊x⌋₊‖ ≤ _ := htri
    _ ≤ sharpConst * x * L ^ (-A) + x * L ^ (-A) := add_le_add (hmain.trans hA1) (hEsum.trans hA2)
    _ = (sharpConst + 1) * x * L ^ (-A) := by ring

theorem weightPNT : WeightPNT := ⟨genericPNT, realPNT, trivialPsi⟩

end ManinKP.Kai
