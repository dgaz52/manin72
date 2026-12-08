module

public import Mathproof.Manin72Full.Kai.ZeroFreeLandau

@[expose] public section

/-!
# K1 (Kai campaign): de la Vallée Poussin–Weiss zero-free region with shifted gamma factors

The zero-free region for Hecke L-functions of unitary Grössencharacters **with infinity type**,
over a general number field, uniform in the analytic conductor including the infinity-type height.
It is proved for TauCeti's general record `AnalyticLFunctionData` with arbitrary complex gamma
shifts, from the analytic properties packaged in `StandardL` and the classical Euler-product
positivity, so it applies to every unitary Grössencharacter once its L-function is presented as
such a record.

Setting. `d₁` is the L-function of `ψ`, `d₂` that of `ψ²`, and `d₀` that of the trivial character
(the Dedekind zeta function). All three satisfy `StandardL` and have gamma shifts with `Re ≥ 0`,
`‖·‖ ≤ H` (`ShiftBound`); `d₀` has at most simple poles at `0` and `1` (`PolesInZeroOne`), and `d₁`
is entire. The arithmetic input is the 3-4-1 inequality `Pos341`
(`3 Re ζ'/ζ(σ) + 4 Re L'/L(σ + it, ψ) + Re L'/L(σ + 2it, ψ²) ≤ 0` for `σ > 1`), which for Hecke
characters is `Σ Λ(𝔞) N𝔞^{-σ} (3 + 4 Re ψ(𝔞)N𝔞^{-it} + Re ψ²(𝔞)N𝔞^{-2it}) ≥ 0`.

The analytic conductor enters as
`logAnCond d₀ d₁ d₂ H t = Σ log N_i + (Σ deg_i) · log(2|t| + H + 5)`,
which is `≍ log(N(ψ) · (|t| + H + 3)^n)` for `ψ` of conductor `N(ψ)` and infinity-type height `H`
over a field of degree `n`.

## Main results (`c > 0` absolute: independent of `K`, `ψ`, `H`, the degrees and the conductors)

* `zeroFree_complex`: if `d₂` (the `ψ²` L-function) is entire, then every zero `ρ` of `d₁`
  satisfies `1 - Re ρ ≥ c / logAnCond d₀ d₁ d₂ H (Im ρ)`.
* `zeroFree_real`: if `d₂` has at most simple poles at `0, 1` (e.g. `ψ²` trivial), `d₁` is
  self-dual (real coefficients) and `Re ζ'/ζ(σ) + Re L'/L(σ, ψ) ≤ 0` (`Pos11`), then
  (i) every nonreal zero satisfies the same bound, and (ii) at most one real zero `β` has
  `1 - β < c / logAnCond d₀ d₁ d₂ H 0`, and it is simple: the exceptional (Siegel) zero.
-/

open Complex ComplexConjugate Filter Topology
open TauCeti.LFunctions PaperLib.LSeries

namespace ManinKP.Kai

/-- Recorded poles only at `0` and `1`, each at most simple (the Dedekind zeta function, or any
record with no poles at all). -/
def PolesInZeroOne (d : AnalyticLFunctionData) : Prop :=
  (∀ p : ℂ, d.polarOrder p ≠ 0 → p = 0 ∨ p = 1) ∧ d.polarOrder 0 ≤ 1 ∧ d.polarOrder 1 ≤ 1

/-- The 3-4-1 positivity of the logarithmic derivatives of `ζ_K`, `L(·, ψ)` and `L(·, ψ²)`. -/
def Pos341 (d₀ d₁ d₂ : AnalyticLFunctionData) : Prop :=
  ∀ σ : ℝ, 1 < σ → ∀ t : ℝ,
    3 * (logDeriv (LSeries d₀.coeff) σ).re +
      4 * (logDeriv (LSeries d₁.coeff) (σ + t * I)).re +
      (logDeriv (LSeries d₂.coeff) (σ + 2 * t * I)).re ≤ 0

/-- The positivity `1 + ψ ≥ 0` of `ζ_K · L(·, ψ)` on the real axis (real `ψ`). -/
def Pos11 (d₀ d₁ : AnalyticLFunctionData) : Prop :=
  ∀ σ : ℝ, 1 < σ →
    (logDeriv (LSeries d₀.coeff) σ).re + (logDeriv (LSeries d₁.coeff) σ).re ≤ 0

/-- The logarithm of the analytic conductor at height `t` of the triple `(d₀, d₁, d₂)` with
infinity-type height `H`. -/
noncomputable def logAnCond (d₀ d₁ d₂ : AnalyticLFunctionData) (H t : ℝ) : ℝ :=
  Real.log ((d₀.conductor : ℕ) : ℝ) + Real.log ((d₁.conductor : ℕ) : ℝ) +
    Real.log ((d₂.conductor : ℕ) : ℝ) +
    ((d₀.degree : ℝ) + (d₁.degree : ℝ) + (d₂.degree : ℝ)) * Real.log (2 * |t| + H + 5)

/-- The body of Landau's inequality with constant `C`. -/
def LandauBound (C : ℝ) : Prop :=
  ∀ (d : AnalyticLFunctionData) (H : ℝ), StandardL d → ShiftBound d H → 0 ≤ H →
    ∀ s : ℂ, 1 < s.re → s.re ≤ 2 → ∀ F : Finset ℂ,
      -(logDeriv (LSeries d.coeff) s).re ≤
        Real.log ((d.conductor : ℕ) : ℝ) / 2 +
          C * (d.degree : ℝ) * Real.log (|s.im| + H + 5) +
          (∑ p ∈ d.polarOrder.support, (d.polarOrder p : ℝ) * ((s - p)⁻¹).re) -
          ∑ ρ ∈ F, (zmult d ρ : ℝ) * ((s - ρ)⁻¹).re

theorem exists_landauBound : ∃ C > (0 : ℝ), LandauBound C :=
  neg_re_logDeriv_LSeries_le

/-! ### Elementary facts -/

theorem re_inv_nonneg {w : ℂ} (h : 0 ≤ w.re) : 0 ≤ (w⁻¹).re := by
  rw [Complex.inv_re]; exact div_nonneg h (Complex.normSq_nonneg _)

theorem re_inv_le_one {w : ℂ} (h : 1 ≤ w.re) : (w⁻¹).re ≤ 1 := by
  rw [Complex.inv_re]
  have hpos : 0 < Complex.normSq w := by
    rw [Complex.normSq_apply]; nlinarith [mul_self_nonneg w.im]
  rw [div_le_one hpos, Complex.normSq_apply]
  nlinarith [mul_self_nonneg w.im]

theorem re_inv_le_of_im {w : ℂ} (h : 0 ≤ w.re) (him : w.im ≠ 0) :
    (w⁻¹).re ≤ w.re / w.im ^ 2 := by
  rw [Complex.inv_re, Complex.normSq_apply]
  have h2 : 0 < w.im ^ 2 := by positivity
  apply div_le_div_of_nonneg_left h h2
  nlinarith [mul_self_nonneg w.re]

theorem re_inv_ofReal (x : ℝ) : (((x : ℂ))⁻¹).re = x⁻¹ := by
  rw [← Complex.ofReal_inv, Complex.ofReal_re]

theorem re_inv_ofReal_sub (σ : ℝ) (ρ : ℂ) :
    (((σ : ℂ) - ρ)⁻¹).re = (σ - ρ.re) / ((σ - ρ.re) ^ 2 + ρ.im ^ 2) := by
  rw [Complex.inv_re, Complex.normSq_apply]
  simp [sq]

theorem poleSum_le {d : AnalyticLFunctionData} (hP : PolesInZeroOne d) {s : ℂ} (hs : 1 < s.re) :
    ∑ p ∈ d.polarOrder.support, (d.polarOrder p : ℝ) * ((s - p)⁻¹).re ≤
      (s⁻¹).re + ((s - 1)⁻¹).re := by
  classical
  have hsub : d.polarOrder.support ⊆ {0, 1} := fun p hp ↦ by
    rcases hP.1 p (Finsupp.mem_support_iff.mp hp) with h | h <;> simp [h]
  rw [Finset.sum_subset hsub (fun p _ hp ↦ by
    simp only [Finsupp.mem_support_iff, not_not] at hp
    rw [hp]; simp)]
  rw [Finset.sum_pair zero_ne_one, sub_zero]
  have h0 : 0 ≤ (s⁻¹).re := re_inv_nonneg (by linarith)
  have h1 : 0 ≤ ((s - 1)⁻¹).re := re_inv_nonneg (by simp; linarith)
  have hm0 : (d.polarOrder 0 : ℝ) ≤ 1 := by exact_mod_cast hP.2.1
  have hm1 : (d.polarOrder 1 : ℝ) ≤ 1 := by exact_mod_cast hP.2.2
  have hn0 := Nat.cast_nonneg (α := ℝ) (d.polarOrder 0)
  have hn1 := Nat.cast_nonneg (α := ℝ) (d.polarOrder 1)
  nlinarith

theorem poleSum_eq_zero {d : AnalyticLFunctionData} (hP : d.polarOrder = 0) (s : ℂ) :
    ∑ p ∈ d.polarOrder.support, (d.polarOrder p : ℝ) * ((s - p)⁻¹).re = 0 := by
  rw [hP]; simp

theorem polesInZeroOne_of_eq_zero {d : AnalyticLFunctionData} (hP : d.polarOrder = 0) :
    PolesInZeroOne d := by
  refine ⟨fun p hp ↦ ?_, ?_, ?_⟩ <;> simp_all

/-- Landau's inequality with `|Im s|` replaced by any larger `T`. -/
theorem landau_mono {C : ℝ} (hC : 0 ≤ C) (hLan : LandauBound C) {d : AnalyticLFunctionData}
    {H : ℝ} (hd : StandardL d) (hH : ShiftBound d H) (hH0 : 0 ≤ H) {s : ℂ} (hs1 : 1 < s.re)
    (hs2 : s.re ≤ 2) {T : ℝ} (hT : |s.im| ≤ T) (F : Finset ℂ) :
    -(logDeriv (LSeries d.coeff) s).re ≤
      Real.log ((d.conductor : ℕ) : ℝ) / 2 + C * (d.degree : ℝ) * Real.log (T + H + 5) +
        (∑ p ∈ d.polarOrder.support, (d.polarOrder p : ℝ) * ((s - p)⁻¹).re) -
        ∑ ρ ∈ F, (zmult d ρ : ℝ) * ((s - ρ)⁻¹).re := by
  have h := hLan d H hd hH hH0 s hs1 hs2 F
  have hlog : Real.log (|s.im| + H + 5) ≤ Real.log (T + H + 5) :=
    Real.log_le_log (by positivity) (by linarith)
  have hCd : 0 ≤ C * (d.degree : ℝ) := mul_nonneg hC (Nat.cast_nonneg _)
  have := mul_le_mul_of_nonneg_left hlog hCd
  linarith

theorem log_conductor_nonneg (d : AnalyticLFunctionData) :
    0 ≤ Real.log ((d.conductor : ℕ) : ℝ) :=
  Real.log_nonneg (by exact_mod_cast d.conductor.pos)

theorem one_le_log_add_five {x : ℝ} (hx : 0 ≤ x) : 1 ≤ Real.log (x + 5) := by
  have h5 : Real.exp 1 ≤ 5 := by
    have := Real.exp_one_lt_d9; linarith
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith

theorem one_le_logAnCond {d₀ d₁ d₂ : AnalyticLFunctionData} (hd₀ : StandardL d₀) {H : ℝ}
    (hH0 : 0 ≤ H) (t : ℝ) : 1 ≤ logAnCond d₀ d₁ d₂ H t := by
  have hl := one_le_log_add_five (x := 2 * |t| + H) (by positivity)
  have hdeg : (1 : ℝ) ≤ d₀.degree := by exact_mod_cast hd₀.dir.degree_pos
  have h0 := log_conductor_nonneg d₀
  have h1 := log_conductor_nonneg d₁
  have h2 := log_conductor_nonneg d₂
  have hg1 := Nat.cast_nonneg (α := ℝ) d₁.degree
  have hg2 := Nat.cast_nonneg (α := ℝ) d₂.degree
  unfold logAnCond
  have : Real.log (2 * |t| + H + 5) ≤
      ((d₀.degree : ℝ) + (d₁.degree : ℝ) + (d₂.degree : ℝ)) * Real.log (2 * |t| + H + 5) := by
    nlinarith
  linarith

/-! ### The 3-4-1 core -/

/-- **3-4-1 core.** With `L = logAnCond`, `E = 4 + (2 + 4C) L`, `σ = 1 + 1/(50E)`: if the polar
contribution of `d₂` at `σ + 2iγ` is at most `1 + (25/8) E`, then `1 - β ≥ 1/(200 (6 + 4C) L)`. -/
theorem core341 {C : ℝ} (hC : 0 ≤ C) (hLan : LandauBound C)
    {d₀ d₁ d₂ : AnalyticLFunctionData} {H : ℝ} (hH0 : 0 ≤ H)
    (hd₀ : StandardL d₀) (hd₁ : StandardL d₁) (hd₂ : StandardL d₂)
    (hH₀ : ShiftBound d₀ H) (hH₁ : ShiftBound d₁ H) (hH₂ : ShiftBound d₂ H)
    (hP₀ : PolesInZeroOne d₀) (hP₁ : d₁.polarOrder = 0) (h341 : Pos341 d₀ d₁ d₂)
    {ρ : ℂ} (hρ : d₁.entireCompletion ρ = 0)
    (hpole₂ : ∑ p ∈ d₂.polarOrder.support, (d₂.polarOrder p : ℝ) *
        (((((1 + 1 / (50 * (4 + (2 + 4 * C) * logAnCond d₀ d₁ d₂ H ρ.im)) : ℝ) : ℂ) +
          2 * (ρ.im : ℂ) * I) - p)⁻¹).re ≤
        1 + 25 / 8 * (4 + (2 + 4 * C) * logAnCond d₀ d₁ d₂ H ρ.im)) :
    1 / (200 * (6 + 4 * C)) / logAnCond d₀ d₁ d₂ H ρ.im ≤ 1 - ρ.re := by
  set L := logAnCond d₀ d₁ d₂ H ρ.im with hLdef
  set E := 4 + (2 + 4 * C) * L with hEdef
  set η : ℝ := 1 / (50 * E) with hηdef
  set σ : ℝ := 1 + η with hσdef
  have hL1 : 1 ≤ L := one_le_logAnCond hd₀ hH0 _
  have hE4 : 4 ≤ E := by nlinarith
  have hEpos : 0 < E := by linarith
  have hEK : E ≤ (6 + 4 * C) * L := by nlinarith
  have hηpos : 0 < η := by positivity
  have hηinv : η⁻¹ = 50 * E := by rw [hηdef, one_div, inv_inv]
  have hη_le : η ≤ 1 := by
    rw [hηdef, div_le_one (by positivity)]; linarith
  have hσ1 : 1 < σ := by linarith
  have hσ2 : σ ≤ 2 := by linarith
  have hβ := hd₁.re_mem_Ioo hρ
  by_contra hcon
  push_neg at hcon
  have hKpos : 0 < 6 + 4 * C := by linarith
  -- (1 - β) E < 1/200
  have hδ : (1 - ρ.re) * E < 1 / 200 := by
    have h1 : (1 - ρ.re) * L < 1 / (200 * (6 + 4 * C)) := by
      rwa [lt_div_iff₀ (by linarith)] at hcon
    have h2 : (1 - ρ.re) * E ≤ (1 - ρ.re) * ((6 + 4 * C) * L) :=
      mul_le_mul_of_nonneg_left hEK (by linarith [hβ.2])
    have h3 : (1 - ρ.re) * ((6 + 4 * C) * L) < 1 / 200 := by
      have : (1 - ρ.re) * ((6 + 4 * C) * L) = (6 + 4 * C) * ((1 - ρ.re) * L) := by ring
      rw [this]
      calc (6 + 4 * C) * ((1 - ρ.re) * L) < (6 + 4 * C) * (1 / (200 * (6 + 4 * C))) :=
            mul_lt_mul_of_pos_left h1 hKpos
        _ = 1 / 200 := by field_simp
    linarith
  set x : ℝ := σ - ρ.re with hxdef
  have hxpos : 0 < x := by rw [hxdef]; linarith [hβ.2]
  have hxE : x * E < 1 / 40 := by
    have : x * E = η * E + (1 - ρ.re) * E := by rw [hxdef, hσdef]; ring
    have hηE : η * E = 1 / 50 := by rw [hηdef]; field_simp
    linarith
  have hxinv : 40 * E < x⁻¹ := by
    rw [← one_div, lt_div_iff₀ hxpos]; linarith
  -- logarithm and degree atoms
  set lam := Real.log (2 * |ρ.im| + H + 5) with hlam
  have hlam0 : 0 ≤ lam := le_trans zero_le_one (one_le_log_add_five (by positivity))
  have hl0 := log_conductor_nonneg d₀
  have hl1 := log_conductor_nonneg d₁
  have hl2 := log_conductor_nonneg d₂
  have hg0 := Nat.cast_nonneg (α := ℝ) d₀.degree
  have hg1 := Nat.cast_nonneg (α := ℝ) d₁.degree
  have hg2 := Nat.cast_nonneg (α := ℝ) d₂.degree
  -- Landau at the three points
  have hA0 := landau_mono hC hLan hd₀ hH₀ hH0 (s := (σ : ℂ)) (by simpa using hσ1)
    (by simpa using hσ2) (T := 2 * |ρ.im|) (by simp) ∅
  have hA1 := landau_mono hC hLan hd₁ hH₁ hH0 (s := (σ : ℂ) + (ρ.im : ℂ) * I)
    (by simpa using hσ1) (by simpa using hσ2) (T := 2 * |ρ.im|)
    (by simp; linarith [abs_nonneg ρ.im]) {ρ}
  have hA2 := landau_mono hC hLan hd₂ hH₂ hH0 (s := (σ : ℂ) + 2 * (ρ.im : ℂ) * I)
    (by simpa using hσ1) (by simpa using hσ2) (T := 2 * |ρ.im|)
    (by simp [abs_mul]) ∅
  simp only [Finset.sum_empty, sub_zero, Finset.sum_singleton] at hA0 hA1 hA2
  rw [poleSum_eq_zero hP₁] at hA1
  -- the pole of ζ_K
  have hP0 := poleSum_le hP₀ (s := (σ : ℂ)) (by simpa using hσ1)
  have hσinv : (((σ : ℂ))⁻¹).re ≤ 1 := re_inv_le_one (by simp; linarith)
  have hσ1inv : (((σ : ℂ) - 1)⁻¹).re = η⁻¹ := by
    have : (σ : ℂ) - 1 = ((η : ℝ) : ℂ) := by rw [hσdef]; push_cast; ring
    rw [this, re_inv_ofReal]
  -- the zero
  have hsρ : (σ : ℂ) + (ρ.im : ℂ) * I - ρ = ((x : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [hxdef]
  rw [hsρ, re_inv_ofReal] at hA1
  have hm : (1 : ℝ) ≤ (zmult d₁ ρ : ℝ) := by exact_mod_cast hd₁.one_le_zmult hρ
  have hmx : x⁻¹ ≤ (zmult d₁ ρ : ℝ) * x⁻¹ := by
    have : 0 ≤ x⁻¹ := (inv_pos.mpr hxpos).le
    nlinarith
  -- the pole of `d₂`
  have hpole₂' := hpole₂
  -- positivity
  have hpos := h341 σ hσ1 ρ.im
  -- assemble
  have hEexp : E = 4 + 2 * (Real.log ((d₀.conductor : ℕ) : ℝ) + Real.log ((d₁.conductor : ℕ) : ℝ) +
      Real.log ((d₂.conductor : ℕ) : ℝ)) + 4 * (C * (d₀.degree : ℝ) * lam +
      C * (d₁.degree : ℝ) * lam + C * (d₂.degree : ℝ) * lam) +
      (4 * C * (Real.log ((d₀.conductor : ℕ) : ℝ) + Real.log ((d₁.conductor : ℕ) : ℝ) +
      Real.log ((d₂.conductor : ℕ) : ℝ)) +
      2 * (((d₀.degree : ℝ) + (d₁.degree : ℝ) + (d₂.degree : ℝ)) * lam)) := by
    rw [hEdef, hLdef, logAnCond]; ring
  have hextra : 0 ≤ 4 * C * (Real.log ((d₀.conductor : ℕ) : ℝ) +
      Real.log ((d₁.conductor : ℕ) : ℝ) + Real.log ((d₂.conductor : ℕ) : ℝ)) +
      2 * (((d₀.degree : ℝ) + (d₁.degree : ℝ) + (d₂.degree : ℝ)) * lam) := by positivity
  have ht0 : 0 ≤ C * (d₀.degree : ℝ) * lam := by positivity
  have ht1 : 0 ≤ C * (d₁.degree : ℝ) * lam := by positivity
  have ht2 : 0 ≤ C * (d₂.degree : ℝ) * lam := by positivity
  have hσsimp : ((1 + 1 / (50 * E) : ℝ) : ℂ) = (σ : ℂ) := by rw [hσdef, hηdef]
  rw [hσsimp] at hpole₂'
  linarith

/-! ### Small imaginary part: the pairing argument -/

theorem re_inv_box {E x g : ℝ} (hE : 0 < E) (hx1 : 1 / 20 ≤ x * E) (hx2 : x * E ≤ 11 / 200)
    (hg : |g| * E < 1 / 25) : 43 / 4 * E ≤ x / (x ^ 2 + g ^ 2) := by
  have hxpos : 0 < x := by
    by_contra h; push_neg at h; nlinarith
  have hden : 0 < x ^ 2 + g ^ 2 := by positivity
  rw [le_div_iff₀ hden]
  have hu : (x * E) ^ 2 ≤ 11 / 200 * (x * E) := by nlinarith
  have hw : (g * E) ^ 2 ≤ 1 / 625 := by
    have : (g * E) ^ 2 = (|g| * E) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]
    rw [this]
    have h0 : 0 ≤ |g| * E := by positivity
    nlinarith
  have key : 43 / 4 * ((x * E) ^ 2 + (g * E) ^ 2) ≤ x * E := by nlinarith
  have : E * (43 / 4 * E * (x ^ 2 + g ^ 2)) ≤ E * x := by
    have h1 : E * (43 / 4 * E * (x ^ 2 + g ^ 2)) = 43 / 4 * ((x * E) ^ 2 + (g * E) ^ 2) := by ring
    rw [h1]; linarith
  exact le_of_mul_le_mul_left this hE

/-- **Pairing core.** No finite set of zeros of total multiplicity `≥ 2` lies in the box
`(1 - β) E < 1/200`, `|γ| E < 1/25`, where `E = 4 + (2 + 4C) logAnCond d₀ d₁ d₂ H T`. -/
theorem pair_core {C : ℝ} (hC : 0 ≤ C) (hLan : LandauBound C)
    {d₀ d₁ d₂ : AnalyticLFunctionData} {H : ℝ} (hH0 : 0 ≤ H)
    (hd₀ : StandardL d₀) (hd₁ : StandardL d₁)
    (hH₀ : ShiftBound d₀ H) (hH₁ : ShiftBound d₁ H)
    (hP₀ : PolesInZeroOne d₀) (hP₁ : d₁.polarOrder = 0) (h11 : Pos11 d₀ d₁) (T : ℝ)
    (F : Finset ℂ)
    (hF : ∀ ρ ∈ F, d₁.entireCompletion ρ = 0 ∧
      (1 - ρ.re) * (4 + (2 + 4 * C) * logAnCond d₀ d₁ d₂ H T) < 1 / 200 ∧
      |ρ.im| * (4 + (2 + 4 * C) * logAnCond d₀ d₁ d₂ H T) < 1 / 25)
    (hm : 2 ≤ ∑ ρ ∈ F, zmult d₁ ρ) : False := by
  set L := logAnCond d₀ d₁ d₂ H T with hLdef
  set E := 4 + (2 + 4 * C) * L with hEdef
  set η : ℝ := 1 / (20 * E) with hηdef
  set σ : ℝ := 1 + η with hσdef
  have hL1 : 1 ≤ L := one_le_logAnCond hd₀ hH0 _
  have hE4 : 4 ≤ E := by nlinarith
  have hEpos : 0 < E := by linarith
  have hηpos : 0 < η := by positivity
  have hηinv : η⁻¹ = 20 * E := by rw [hηdef, one_div, inv_inv]
  have hη_le : η ≤ 1 := by
    rw [hηdef, div_le_one (by positivity)]; linarith
  have hσ1 : 1 < σ := by linarith
  have hσ2 : σ ≤ 2 := by linarith
  have hA0 := landau_mono hC hLan hd₀ hH₀ hH0 (s := (σ : ℂ)) (by simpa using hσ1)
    (by simpa using hσ2) (T := 2 * |T|) (by simp) ∅
  have hA1 := landau_mono hC hLan hd₁ hH₁ hH0 (s := (σ : ℂ)) (by simpa using hσ1)
    (by simpa using hσ2) (T := 2 * |T|) (by simp) F
  simp only [Finset.sum_empty, sub_zero] at hA0
  rw [poleSum_eq_zero hP₁] at hA1
  have hP0 := poleSum_le hP₀ (s := (σ : ℂ)) (by simpa using hσ1)
  have hσinv : (((σ : ℂ))⁻¹).re ≤ 1 := re_inv_le_one (by simp; linarith)
  have hσ1inv : (((σ : ℂ) - 1)⁻¹).re = η⁻¹ := by
    have : (σ : ℂ) - 1 = ((η : ℝ) : ℂ) := by rw [hσdef]; push_cast; ring
    rw [this, re_inv_ofReal]
  have hpos := h11 σ hσ1
  -- lower bound for the zero sum
  have hterm : ∀ ρ ∈ F, (zmult d₁ ρ : ℝ) * (43 / 4 * E) ≤
      (zmult d₁ ρ : ℝ) * (((σ : ℂ) - ρ)⁻¹).re := by
    intro ρ hρF
    obtain ⟨hz, hb, hg⟩ := hF ρ hρF
    have hβ := hd₁.re_mem_Ioo hz
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [re_inv_ofReal_sub]
    apply re_inv_box hEpos
    · have : (σ - ρ.re) * E = η * E + (1 - ρ.re) * E := by rw [hσdef]; ring
      have hηE : η * E = 1 / 20 := by rw [hηdef]; field_simp
      have : 0 ≤ (1 - ρ.re) * E := mul_nonneg (by linarith [hβ.2]) hEpos.le
      linarith
    · have : (σ - ρ.re) * E = η * E + (1 - ρ.re) * E := by rw [hσdef]; ring
      have hηE : η * E = 1 / 20 := by rw [hηdef]; field_simp
      linarith
    · exact hg
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.sum_mul] at hsum
  have hm' : (2 : ℝ) ≤ ∑ ρ ∈ F, (zmult d₁ ρ : ℝ) := by exact_mod_cast hm
  set lam := Real.log (2 * |T| + H + 5) with hlam
  have hlam0 : 0 ≤ lam := le_trans zero_le_one (one_le_log_add_five (by positivity))
  have hl0 := log_conductor_nonneg d₀
  have hl1 := log_conductor_nonneg d₁
  have hl2 := log_conductor_nonneg d₂
  have hg0 := Nat.cast_nonneg (α := ℝ) d₀.degree
  have hg1 := Nat.cast_nonneg (α := ℝ) d₁.degree
  have hg2 := Nat.cast_nonneg (α := ℝ) d₂.degree
  have hEexp : E = 4 + 2 * (Real.log ((d₀.conductor : ℕ) : ℝ) + Real.log ((d₁.conductor : ℕ) : ℝ) +
      Real.log ((d₂.conductor : ℕ) : ℝ)) + 4 * (C * (d₀.degree : ℝ) * lam +
      C * (d₁.degree : ℝ) * lam + C * (d₂.degree : ℝ) * lam) +
      (4 * C * (Real.log ((d₀.conductor : ℕ) : ℝ) + Real.log ((d₁.conductor : ℕ) : ℝ) +
      Real.log ((d₂.conductor : ℕ) : ℝ)) +
      2 * (((d₀.degree : ℝ) + (d₁.degree : ℝ) + (d₂.degree : ℝ)) * lam)) := by
    rw [hEdef, hLdef, logAnCond]; ring
  have hextra : 0 ≤ 4 * C * (Real.log ((d₀.conductor : ℕ) : ℝ) +
      Real.log ((d₁.conductor : ℕ) : ℝ) + Real.log ((d₂.conductor : ℕ) : ℝ)) +
      2 * (((d₀.degree : ℝ) + (d₁.degree : ℝ) + (d₂.degree : ℝ)) * lam) := by positivity
  have ht0 : 0 ≤ C * (d₀.degree : ℝ) * lam := by positivity
  have ht1 : 0 ≤ C * (d₁.degree : ℝ) * lam := by positivity
  have ht2 : 0 ≤ C * (d₂.degree : ℝ) * lam := by positivity
  have hbig : 2 * (43 / 4 * E) ≤ (∑ ρ ∈ F, (zmult d₁ ρ : ℝ)) * (43 / 4 * E) :=
    mul_le_mul_of_nonneg_right hm' (by positivity)
  have hσim : |((σ : ℂ)).im| = 0 := by simp
  linarith

/-! ### Main theorems -/

/-- **Zero-free region, complex case** (`ψ²` has an entire L-function). -/
theorem zeroFree_complex :
    ∃ c > (0 : ℝ), ∀ (d₀ d₁ d₂ : AnalyticLFunctionData) (H : ℝ), 0 ≤ H →
      StandardL d₀ → StandardL d₁ → StandardL d₂ →
      ShiftBound d₀ H → ShiftBound d₁ H → ShiftBound d₂ H →
      PolesInZeroOne d₀ → d₁.polarOrder = 0 → d₂.polarOrder = 0 → Pos341 d₀ d₁ d₂ →
      ∀ ρ : ℂ, d₁.entireCompletion ρ = 0 →
        c / logAnCond d₀ d₁ d₂ H ρ.im ≤ 1 - ρ.re := by
  obtain ⟨C, hC, hLan⟩ := exists_landauBound
  refine ⟨1 / (200 * (6 + 4 * C)), by positivity, ?_⟩
  intro d₀ d₁ d₂ H hH0 hd₀ hd₁ hd₂ hH₀ hH₁ hH₂ hP₀ hP₁ hP₂ h341 ρ hρ
  refine core341 hC.le hLan hH0 hd₀ hd₁ hd₂ hH₀ hH₁ hH₂ hP₀ hP₁ h341 hρ ?_
  rw [poleSum_eq_zero hP₂]
  have hL1 : 1 ≤ logAnCond d₀ d₁ d₂ H ρ.im := one_le_logAnCond hd₀ hH0 _
  nlinarith

/-- **Zero-free region, real case, with the exceptional zero.** -/
theorem zeroFree_real :
    ∃ c > (0 : ℝ), ∀ (d₀ d₁ d₂ : AnalyticLFunctionData) (H : ℝ), 0 ≤ H →
      StandardL d₀ → StandardL d₁ → StandardL d₂ →
      ShiftBound d₀ H → ShiftBound d₁ H → ShiftBound d₂ H →
      PolesInZeroOne d₀ → d₁.polarOrder = 0 → PolesInZeroOne d₂ →
      Pos341 d₀ d₁ d₂ → Pos11 d₀ d₁ → d₁.dual = d₁ →
      (∀ ρ : ℂ, d₁.entireCompletion ρ = 0 → ρ.im ≠ 0 →
        c / logAnCond d₀ d₁ d₂ H ρ.im ≤ 1 - ρ.re) ∧
      (∀ ρ ρ' : ℂ, d₁.entireCompletion ρ = 0 → d₁.entireCompletion ρ' = 0 →
        ρ.im = 0 → ρ'.im = 0 →
        1 - ρ.re < c / logAnCond d₀ d₁ d₂ H 0 → 1 - ρ'.re < c / logAnCond d₀ d₁ d₂ H 0 →
        ρ = ρ' ∧ zmult d₁ ρ = 1) := by
  obtain ⟨C, hC, hLan⟩ := exists_landauBound
  refine ⟨1 / (200 * (6 + 4 * C)), by positivity, ?_⟩
  intro d₀ d₁ d₂ H hH0 hd₀ hd₁ hd₂ hH₀ hH₁ hH₂ hP₀ hP₁ hP₂ h341 h11 hdual
  have hKpos : 0 < 6 + 4 * C := by linarith
  -- turning `1 - β < c / L` into `(1 - β) E < 1/200`
  have hbox : ∀ (t : ℝ) (ρ : ℂ), d₁.entireCompletion ρ = 0 →
      1 - ρ.re < 1 / (200 * (6 + 4 * C)) / logAnCond d₀ d₁ d₂ H t →
      (1 - ρ.re) * (4 + (2 + 4 * C) * logAnCond d₀ d₁ d₂ H t) < 1 / 200 := by
    intro t ρ hρ hcon
    have hL1 : 1 ≤ logAnCond d₀ d₁ d₂ H t := one_le_logAnCond hd₀ hH0 _
    have hβ := hd₁.re_mem_Ioo hρ
    have hEK : 4 + (2 + 4 * C) * logAnCond d₀ d₁ d₂ H t ≤
        (6 + 4 * C) * logAnCond d₀ d₁ d₂ H t := by nlinarith
    have h1 : (1 - ρ.re) * logAnCond d₀ d₁ d₂ H t < 1 / (200 * (6 + 4 * C)) := by
      rwa [lt_div_iff₀ (by linarith)] at hcon
    have h2 := mul_le_mul_of_nonneg_left hEK (by linarith [hβ.2] : (0 : ℝ) ≤ 1 - ρ.re)
    have h3 : (1 - ρ.re) * ((6 + 4 * C) * logAnCond d₀ d₁ d₂ H t) < 1 / 200 := by
      have : (1 - ρ.re) * ((6 + 4 * C) * logAnCond d₀ d₁ d₂ H t) =
          (6 + 4 * C) * ((1 - ρ.re) * logAnCond d₀ d₁ d₂ H t) := by ring
      rw [this]
      calc (6 + 4 * C) * ((1 - ρ.re) * logAnCond d₀ d₁ d₂ H t)
          < (6 + 4 * C) * (1 / (200 * (6 + 4 * C))) := mul_lt_mul_of_pos_left h1 hKpos
        _ = 1 / 200 := by field_simp
    linarith
  have hconj : ∀ ρ : ℂ, d₁.entireCompletion ρ = 0 → d₁.entireCompletion (conj ρ) = 0 := by
    intro ρ hρ
    have h := hd₁.mero.dual_entireCompletion (conj ρ)
    rw [hdual, Complex.conj_conj, hρ, map_zero] at h
    exact h
  refine ⟨fun ρ hρ hγ ↦ ?_, fun ρ ρ' hρ hρ' hγ hγ' hb hb' ↦ ?_⟩
  · set L := logAnCond d₀ d₁ d₂ H ρ.im with hLdef
    set E := 4 + (2 + 4 * C) * L with hEdef
    have hL1 : 1 ≤ L := one_le_logAnCond hd₀ hH0 _
    have hEpos : 0 < E := by nlinarith
    by_cases hbig : 1 / 25 ≤ |ρ.im| * E
    · -- large imaginary part: 3-4-1 with the pole of `L(ψ²)` at `1` kept small
      refine core341 hC.le hLan hH0 hd₀ hd₁ hd₂ hH₀ hH₁ hH₂ hP₀ hP₁ h341 hρ ?_
      set η : ℝ := 1 / (50 * E) with hηdef
      have hηpos : 0 < η := by positivity
      have hs : 1 < ((((1 + η : ℝ) : ℂ) + 2 * (ρ.im : ℂ) * I)).re := by simp; linarith
      refine (poleSum_le hP₂ hs).trans ?_
      have h0 : (((((1 + η : ℝ) : ℂ) + 2 * (ρ.im : ℂ) * I))⁻¹).re ≤ 1 :=
        re_inv_le_one (by simp; linarith)
      have hw : (((1 + η : ℝ) : ℂ) + 2 * (ρ.im : ℂ) * I) - 1 =
          ((η : ℂ) + 2 * (ρ.im : ℂ) * I) := by push_cast; ring
      have hwre : ((η : ℂ) + 2 * (ρ.im : ℂ) * I).re = η := by simp
      have hwim : ((η : ℂ) + 2 * (ρ.im : ℂ) * I).im = 2 * ρ.im := by simp
      have h1 := re_inv_le_of_im (w := (η : ℂ) + 2 * (ρ.im : ℂ) * I) (by rw [hwre]; exact hηpos.le)
        (by rw [hwim]; exact mul_ne_zero two_ne_zero hγ)
      rw [hwre, hwim] at h1
      rw [hw]
      -- `η / (2γ)² ≤ (25/8) E` from `|γ| E ≥ 1/25`
      have hγE : (1 / 25) ^ 2 ≤ (|ρ.im| * E) ^ 2 := by
        have : (0 : ℝ) ≤ 1 / 25 := by norm_num
        exact pow_le_pow_left₀ this hbig 2
      have hsq : (2 * ρ.im) ^ 2 = 4 * |ρ.im| ^ 2 := by rw [mul_pow, sq_abs]; norm_num
      have hγpos : 0 < |ρ.im| := abs_pos.mpr hγ
      have h2 : η / (2 * ρ.im) ^ 2 ≤ 25 / 8 * E := by
        rw [hsq, div_le_iff₀ (by positivity), hηdef]
        rw [div_le_iff₀ (by positivity)]
        have : (|ρ.im| * E) ^ 2 = |ρ.im| ^ 2 * E ^ 2 := by ring
        nlinarith
      have hηeq : (1 + η : ℝ) = 1 + 1 / (50 * (4 + (2 + 4 * C) * logAnCond d₀ d₁ d₂ H ρ.im)) := by
        rw [hηdef, hEdef, hLdef]
      linarith
    · -- small imaginary part: pair `ρ` with `conj ρ`
      push_neg at hbig
      by_contra hcon
      push_neg at hcon
      have hb := hbox ρ.im ρ hρ hcon
      have hne : conj ρ ≠ ρ := by
        intro h
        apply hγ
        have := congrArg Complex.im h
        simp at this
        linarith
      classical
      refine pair_core hC.le hLan hH0 hd₀ hd₁ hH₀ hH₁ hP₀ hP₁ h11 (d₂ := d₂) ρ.im {conj ρ, ρ} ?_ ?_
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · refine ⟨hconj ρ hρ, ?_, ?_⟩
          · simpa using hb
          · simpa using hbig
        · rw [Finset.mem_singleton.mp hz]
          exact ⟨hρ, hb, hbig⟩
      · rw [Finset.sum_pair hne]
        have := hd₁.one_le_zmult hρ
        have := hd₁.one_le_zmult (hconj ρ hρ)
        omega
  · -- two real zeros near `1`
    have hE := hbox 0 ρ hρ hb
    have hE' := hbox 0 ρ' hρ' hb'
    have hgE : |ρ.im| * (4 + (2 + 4 * C) * logAnCond d₀ d₁ d₂ H 0) < 1 / 25 := by
      rw [hγ]; simp
    have hgE' : |ρ'.im| * (4 + (2 + 4 * C) * logAnCond d₀ d₁ d₂ H 0) < 1 / 25 := by
      rw [hγ']; simp
    classical
    have hm1 := hd₁.one_le_zmult hρ
    by_cases hne : ρ = ρ'
    · refine ⟨hne, ?_⟩
      by_contra h1
      refine pair_core hC.le hLan hH0 hd₀ hd₁ hH₀ hH₁ hP₀ hP₁ h11 (d₂ := d₂) 0 {ρ} ?_ ?_
      · intro z hz
        rw [Finset.mem_singleton.mp hz]
        exact ⟨hρ, hE, hgE⟩
      · rw [Finset.sum_singleton]; omega
    · exfalso
      refine pair_core hC.le hLan hH0 hd₀ hd₁ hH₀ hH₁ hP₀ hP₁ h11 (d₂ := d₂) 0 {ρ, ρ'} ?_ ?_
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact ⟨hρ, hE, hgE⟩
        · rw [Finset.mem_singleton.mp hz]
          exact ⟨hρ', hE', hgE'⟩
      · rw [Finset.sum_pair hne]
        have := hd₁.one_le_zmult hρ'
        omega

end ManinKP.Kai
