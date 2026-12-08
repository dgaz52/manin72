module

public import Mathproof.Manin72Full.Kai.ZeroFree
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.Deriv
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.Deriv
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates

import all TauCeti.NumberTheory.ArithmeticDirichletSeries.Weight
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.Regroup
@[expose] public section

/-!
# K1-2 (Kai campaign): the 3-4-1 and 1-1 positivity from the Euler product

`Pos341` and `Pos11` (from `Kai/ZeroFree.lean`) for L-function records whose Dirichlet
coefficients are those of unitary ideal weights (TauCeti `UnitaryIdealWeight`: completely
multiplicative, modulus `1` at good primes, `0` at the finitely many bad ones).

Setting for `Pos341`: `w₀` is `1` at every prime (the Dedekind zeta function), `w₁` is the weight
of `ψ`, and `w₂` that of `ψ²`, with the only link `w₂(𝔭) = w₁(𝔭)²` at primes where `w₁(𝔭) ≠ 0`.
At primes where `w₁` vanishes nothing is assumed about `w₂` (beyond `‖w₂‖ ≤ 1`), which covers the
primitive character attached to `ψ²` being unramified at a prime where `ψ` ramifies.

`Pos11` needs no reality hypothesis: `1 + Re z ≥ 0` for every `‖z‖ ≤ 1`.

Proof: TauCeti's `logDeriv_LSeries_eq_tsum_prime_pow` writes each logarithmic derivative as
`-Σ_{(𝔭,e)} log N𝔭 · (w(𝔭) N𝔭^{-s})^{e+1}`; termwise the combination is
`-log N𝔭 · N𝔭^{-kσ} · (3 + 4 Re z + Re z²)` with `z = (w₁(𝔭) N𝔭^{-it})^k`, and
`3 + 4x + (x² - y²) = 2(1+x)² + 1 - (x²+y²) ≥ 0`.
-/

open Complex
open TauCeti TauCeti.LFunctions
open IsDedekindDomain
open scoped NumberField

namespace ManinKP.Kai

section Pos

variable {K : Type*} [Field K] [NumberField K]

/-- The prime-power term of the logarithmic derivative of the L-series of a weight `w`. -/
noncomputable def ppTerm (w : MultiplicativeIdealWeight K) (s : ℂ)
    (pe : HeightOneSpectrum (𝓞 K) × ℕ) : ℂ :=
  -(Complex.log (Ideal.absNorm pe.1.asIdeal : ℂ)
    * (w pe.1.asIdeal / (Ideal.absNorm pe.1.asIdeal : ℂ) ^ s) ^ (pe.2 + 1))

theorem summable_ppTerm (w : UnitaryIdealWeight K) {s : ℂ} (hs : 1 < s.re) :
    Summable (ppTerm w.1 s) := by
  have h1 : 1 < ((((1 + (1 + s.re) / 2) / 2 : ℝ)) : ℂ).re := by
    rw [Complex.ofReal_re]; linarith
  have hsum := TauCeti.summable_idealTerm_of_unitary_of_one_lt_re w h1
  have hlt : ((((1 + (1 + s.re) / 2) / 2 : ℝ)) : ℂ).re < ((((1 + s.re) / 2 : ℝ)) : ℂ).re := by
    rw [Complex.ofReal_re, Complex.ofReal_re]; linarith
  have hmaj := w.1.summable_log_absNorm_mul_norm_prime_pow hlt hsum
  refine hmaj.of_norm_bounded fun pe => ?_
  exact w.1.norm_log_mul_prime_pow_le pe.1 pe.2 (by linarith)

theorem logDeriv_normCoeff_eq_tsum (w : UnitaryIdealWeight K) {s : ℂ} (hs : 1 < s.re) :
    logDeriv (LSeries (normCoeff K w.1.toIdealArithmeticFunction)) s
      = ∑' pe, ppTerm w.1 s pe := by
  have h1 : 1 < ((((1 + s.re) / 2 : ℝ)) : ℂ).re := by rw [Complex.ofReal_re]; linarith
  have hsum := TauCeti.summable_idealTerm_of_unitary_of_one_lt_re w h1
  have hab : idealAbscissaOfAbsConv K w.1.toIdealArithmeticFunction < (s.re : EReal) := by
    refine (idealAbscissaOfAbsConv_le K hsum).trans_lt ?_
    rw [Complex.ofReal_re]
    exact EReal.coe_lt_coe_iff.mpr (by linarith)
  exact w.1.logDeriv_LSeries_eq_tsum_prime_pow hab

/-- `3 + 4 Re z + Re z² ≥ 0` on the closed unit disc. -/
theorem re_three_four_one_nonneg {z : ℂ} (hz : ‖z‖ ≤ 1) : 0 ≤ (3 + 4 * z + z ^ 2).re := by
  have hn : z.re * z.re + z.im * z.im ≤ 1 := by
    have h2 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
    rw [Complex.sq_norm, Complex.normSq_apply] at h2
    exact h2
  have he : (3 + 4 * z + z ^ 2).re = 3 + 4 * z.re + (z.re * z.re - z.im * z.im) := by
    simp [pow_two, Complex.mul_re]
  rw [he]
  nlinarith [sq_nonneg (1 + z.re)]

/-- `1 + Re z ≥ 0` on the closed unit disc. -/
theorem re_one_add_nonneg {z : ℂ} (hz : ‖z‖ ≤ 1) : 0 ≤ (1 + z).re := by
  have h := (abs_le.mp ((Complex.abs_re_le_norm z).trans hz)).1
  rw [Complex.add_re, Complex.one_re]
  linarith

/-- Pointwise kernel of `Pos341` at a prime of norm `n`, exponent `k ≥ 1`. -/
theorem re_combo341_nonneg {n : ℕ} (hn : 0 < n) (σ t : ℝ) {b c : ℂ} (hb : ‖b‖ ≤ 1)
    (hc : ‖c‖ ≤ 1) (hbc : b ≠ 0 → c = b ^ 2) {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ (3 * (1 / (n : ℂ) ^ (σ : ℂ)) ^ k + 4 * (b / (n : ℂ) ^ ((σ : ℂ) + t * I)) ^ k
        + (c / (n : ℂ) ^ ((σ : ℂ) + 2 * t * I)) ^ k).re := by
  have hp : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hRpos : 0 < (n : ℝ) ^ σ := Real.rpow_pos_of_pos (by exact_mod_cast hn) σ
  have hR : (n : ℂ) ^ (σ : ℂ) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast]
  have hR0 : (n : ℂ) ^ (σ : ℂ) ≠ 0 := by rw [hR]; exact_mod_cast hRpos.ne'
  have hu : ‖(n : ℂ) ^ ((t : ℂ) * I)‖ = 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hn]; simp
  have hu0 : (n : ℂ) ^ ((t : ℂ) * I) ≠ 0 := by
    intro h; rw [h, norm_zero] at hu; exact zero_ne_one hu
  have h1 : (n : ℂ) ^ ((σ : ℂ) + t * I) = (n : ℂ) ^ (σ : ℂ) * (n : ℂ) ^ ((t : ℂ) * I) := by
    rw [Complex.cpow_add _ _ hp]
  have h2 : (n : ℂ) ^ ((σ : ℂ) + 2 * t * I)
      = (n : ℂ) ^ (σ : ℂ) * (n : ℂ) ^ ((t : ℂ) * I) * (n : ℂ) ^ ((t : ℂ) * I) := by
    rw [show (σ : ℂ) + 2 * t * I = (σ : ℂ) + t * I + t * I by ring, Complex.cpow_add _ _ hp, h1]
  rw [h1, h2]
  generalize (n : ℂ) ^ ((t : ℂ) * I) = u at hu hu0 ⊢
  have hRi : ((n : ℂ) ^ (σ : ℂ))⁻¹ ^ k = ((((n : ℝ) ^ σ)⁻¹ ^ k : ℝ) : ℂ) := by
    rw [hR, ← Complex.ofReal_inv, ← Complex.ofReal_pow]
  generalize hRg : (n : ℂ) ^ (σ : ℂ) = R at hRi hR0 ⊢
  have e1 : b / (R * u) = R⁻¹ * (b / u) := by
    rw [mul_comm R u, ← div_div, div_eq_inv_mul (b / u) R]
  have e2 : c / (R * u * u) = R⁻¹ * (c / (u * u)) := by
    rw [mul_assoc, mul_comm R (u * u), ← div_div, div_eq_inv_mul (c / (u * u)) R]
  have key : 3 * (1 / R) ^ k + 4 * (b / (R * u)) ^ k + (c / (R * u * u)) ^ k
      = ((((n : ℝ) ^ σ)⁻¹ ^ k : ℝ) : ℂ) * (3 + 4 * (b / u) ^ k + (c / (u * u)) ^ k) := by
    rw [e1, e2, one_div, mul_pow, mul_pow, hRi]
    ring
  rw [key, Complex.re_ofReal_mul]
  refine mul_nonneg (by positivity) ?_
  by_cases hb0 : b = 0
  · have z0 : (b / u) ^ k = 0 := by rw [hb0, zero_div, zero_pow (by omega)]
    have hn2 : ‖(c / (u * u)) ^ k‖ ≤ 1 := by
      rw [norm_pow, norm_div, norm_mul, hu, mul_one, div_one]
      exact pow_le_one₀ (norm_nonneg _) hc
    have hlow := (abs_le.mp ((Complex.abs_re_le_norm _).trans hn2)).1
    rw [z0, Complex.add_re, Complex.add_re, mul_zero, Complex.zero_re]
    norm_num
    linarith
  · have hz : (c / (u * u)) ^ k = ((b / u) ^ k) ^ 2 := by
      rw [hbc hb0, show b ^ 2 / (u * u) = (b / u) ^ 2 by ring, ← pow_mul, ← pow_mul,
        mul_comm 2 k]
    have hzn : ‖(b / u) ^ k‖ ≤ 1 := by
      rw [norm_pow, norm_div, hu, div_one]
      exact pow_le_one₀ (norm_nonneg _) hb
    rw [hz]
    exact re_three_four_one_nonneg hzn

theorem log_absNorm_eq (P : HeightOneSpectrum (𝓞 K)) :
    Complex.log (Ideal.absNorm P.asIdeal : ℂ) = ((Real.log (Ideal.absNorm P.asIdeal) : ℝ) : ℂ) := by
  rw [Complex.ofReal_log (Nat.cast_nonneg _), Complex.ofReal_natCast]

theorem log_absNorm_nonneg (P : HeightOneSpectrum (𝓞 K)) :
    0 ≤ Real.log (Ideal.absNorm P.asIdeal : ℝ) :=
  Real.log_nonneg (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm P).le)

theorem absNorm_pos_zf (P : HeightOneSpectrum (𝓞 K)) : 0 < Ideal.absNorm P.asIdeal := by
  have := NumberField.HeightOneSpectrum.one_lt_absNorm P
  omega

/-- Termwise 3-4-1 inequality. -/
theorem re_ppTerm341_nonpos (w₀ w₁ w₂ : UnitaryIdealWeight K)
    (h₀ : ∀ P : HeightOneSpectrum (𝓞 K), w₀.1 P.asIdeal = 1)
    (h₂ : ∀ P : HeightOneSpectrum (𝓞 K), w₁.1 P.asIdeal ≠ 0 →
      w₂.1 P.asIdeal = w₁.1 P.asIdeal ^ 2) (σ t : ℝ) (pe : HeightOneSpectrum (𝓞 K) × ℕ) :
    3 * (ppTerm w₀.1 σ pe).re + 4 * (ppTerm w₁.1 ((σ : ℂ) + t * I) pe).re
      + (ppTerm w₂.1 ((σ : ℂ) + 2 * t * I) pe).re ≤ 0 := by
  obtain ⟨P, e⟩ := pe
  have hW := re_combo341_nonneg (absNorm_pos_zf P) σ t (w₁.norm_le_one P.asIdeal)
    (w₂.norm_le_one P.asIdeal) (h₂ P) (k := e + 1) (by omega)
  have hsplit : 3 * ppTerm w₀.1 σ (P, e) + 4 * ppTerm w₁.1 ((σ : ℂ) + t * I) (P, e)
      + ppTerm w₂.1 ((σ : ℂ) + 2 * t * I) (P, e)
      = -(((Real.log (Ideal.absNorm P.asIdeal) : ℝ) : ℂ)
        * (3 * (1 / (Ideal.absNorm P.asIdeal : ℂ) ^ (σ : ℂ)) ^ (e + 1)
          + 4 * (w₁.1 P.asIdeal / (Ideal.absNorm P.asIdeal : ℂ) ^ ((σ : ℂ) + t * I)) ^ (e + 1)
          + (w₂.1 P.asIdeal / (Ideal.absNorm P.asIdeal : ℂ) ^ ((σ : ℂ) + 2 * t * I)) ^ (e + 1)))
      := by
    simp only [ppTerm, h₀ P, log_absNorm_eq P]
    ring
  have hre : 3 * (ppTerm w₀.1 σ (P, e)).re + 4 * (ppTerm w₁.1 ((σ : ℂ) + t * I) (P, e)).re
      + (ppTerm w₂.1 ((σ : ℂ) + 2 * t * I) (P, e)).re
      = (3 * ppTerm w₀.1 σ (P, e) + 4 * ppTerm w₁.1 ((σ : ℂ) + t * I) (P, e)
      + ppTerm w₂.1 ((σ : ℂ) + 2 * t * I) (P, e)).re := by
    simp [Complex.add_re, Complex.mul_re]
  rw [hre, hsplit, Complex.neg_re, Complex.re_ofReal_mul]
  exact neg_nonpos.mpr (mul_nonneg (log_absNorm_nonneg P) hW)

/-- Termwise 1-1 inequality. -/
theorem re_ppTerm11_nonpos (w₀ w₁ : UnitaryIdealWeight K)
    (h₀ : ∀ P : HeightOneSpectrum (𝓞 K), w₀.1 P.asIdeal = 1) (σ : ℝ)
    (pe : HeightOneSpectrum (𝓞 K) × ℕ) :
    (ppTerm w₀.1 σ pe).re + (ppTerm w₁.1 σ pe).re ≤ 0 := by
  obtain ⟨P, e⟩ := pe
  have hn := absNorm_pos_zf P
  have hRpos : 0 < ((Ideal.absNorm P.asIdeal : ℕ) : ℝ) ^ σ :=
    Real.rpow_pos_of_pos (by exact_mod_cast hn) σ
  have hR : ((Ideal.absNorm P.asIdeal : ℕ) : ℂ) ^ (σ : ℂ)
      = ((((Ideal.absNorm P.asIdeal : ℕ) : ℝ) ^ σ : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_natCast]
  have hz : ‖w₁.1 P.asIdeal ^ (e + 1)‖ ≤ 1 := by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (w₁.norm_le_one P.asIdeal)
  have hW := re_one_add_nonneg hz
  have hsplit : ppTerm w₀.1 σ (P, e) + ppTerm w₁.1 σ (P, e)
      = -((((Real.log (Ideal.absNorm P.asIdeal) * ((((Ideal.absNorm P.asIdeal : ℕ) : ℝ) ^ σ)⁻¹
          ^ (e + 1))) : ℝ) : ℂ) * (1 + w₁.1 P.asIdeal ^ (e + 1))) := by
    simp only [ppTerm, h₀ P, log_absNorm_eq P, hR]
    push_cast
    ring
  rw [← Complex.add_re, hsplit, Complex.neg_re, Complex.re_ofReal_mul]
  exact neg_nonpos.mpr (mul_nonneg (mul_nonneg (log_absNorm_nonneg P) (by positivity)) hW)

/-- **`Pos341` from the Euler product.** `d₀, d₁, d₂` carry the Dirichlet coefficients of unitary
ideal weights `w₀ = 1` (at primes), `w₁ = ψ` and `w₂ = ψ²` (where `ψ(𝔭) ≠ 0`). -/
theorem pos341_of_weights {d₀ d₁ d₂ : AnalyticLFunctionData} (w₀ w₁ w₂ : UnitaryIdealWeight K)
    (hd₀ : d₀.coeff = normCoeff K w₀.1.toIdealArithmeticFunction)
    (hd₁ : d₁.coeff = normCoeff K w₁.1.toIdealArithmeticFunction)
    (hd₂ : d₂.coeff = normCoeff K w₂.1.toIdealArithmeticFunction)
    (h₀ : ∀ P : HeightOneSpectrum (𝓞 K), w₀.1 P.asIdeal = 1)
    (h₂ : ∀ P : HeightOneSpectrum (𝓞 K), w₁.1 P.asIdeal ≠ 0 →
      w₂.1 P.asIdeal = w₁.1 P.asIdeal ^ 2) :
    Pos341 d₀ d₁ d₂ := by
  intro σ hσ t
  have hs0 : 1 < (σ : ℂ).re := by simpa using hσ
  have hs1 : 1 < ((σ : ℂ) + t * I).re := by simpa using hσ
  have hs2 : 1 < ((σ : ℂ) + 2 * t * I).re := by simpa using hσ
  rw [hd₀, hd₁, hd₂, logDeriv_normCoeff_eq_tsum w₀ hs0, logDeriv_normCoeff_eq_tsum w₁ hs1,
    logDeriv_normCoeff_eq_tsum w₂ hs2, Complex.re_tsum (summable_ppTerm w₀ hs0),
    Complex.re_tsum (summable_ppTerm w₁ hs1), Complex.re_tsum (summable_ppTerm w₂ hs2)]
  have S0 := (Complex.hasSum_re (summable_ppTerm w₀ hs0).hasSum).summable
  have S1 := (Complex.hasSum_re (summable_ppTerm w₁ hs1).hasSum).summable
  have S2 := (Complex.hasSum_re (summable_ppTerm w₂ hs2).hasSum).summable
  rw [← tsum_mul_left, ← tsum_mul_left, ← (S0.mul_left 3).tsum_add (S1.mul_left 4),
    ← ((S0.mul_left 3).add (S1.mul_left 4)).tsum_add S2]
  exact tsum_nonpos fun pe => re_ppTerm341_nonpos w₀ w₁ w₂ h₀ h₂ σ t pe

/-- **`Pos11` from the Euler product**, for any unitary weight `w₁` (no reality needed). -/
theorem pos11_of_weights {d₀ d₁ : AnalyticLFunctionData} (w₀ w₁ : UnitaryIdealWeight K)
    (hd₀ : d₀.coeff = normCoeff K w₀.1.toIdealArithmeticFunction)
    (hd₁ : d₁.coeff = normCoeff K w₁.1.toIdealArithmeticFunction)
    (h₀ : ∀ P : HeightOneSpectrum (𝓞 K), w₀.1 P.asIdeal = 1) :
    Pos11 d₀ d₁ := by
  intro σ hσ
  have hs0 : 1 < (σ : ℂ).re := by simpa using hσ
  rw [hd₀, hd₁, logDeriv_normCoeff_eq_tsum w₀ hs0, logDeriv_normCoeff_eq_tsum w₁ hs0,
    Complex.re_tsum (summable_ppTerm w₀ hs0), Complex.re_tsum (summable_ppTerm w₁ hs0)]
  have S0 := (Complex.hasSum_re (summable_ppTerm w₀ hs0).hasSum).summable
  have S1 := (Complex.hasSum_re (summable_ppTerm w₁ hs0).hasSum).summable
  rw [← S0.tsum_add S1]
  exact tsum_nonpos fun pe => re_ppTerm11_nonpos w₀ w₁ h₀ σ pe

/-- The trivial unitary weight is `1` at every prime: `h₀` is inhabited. -/
theorem one_apply_prime (P : HeightOneSpectrum (𝓞 K)) :
    (1 : UnitaryIdealWeight K).1 P.asIdeal = 1 := by
  rw [UnitaryIdealWeight.val_one, MultiplicativeIdealWeight.one_apply]
  simp [P.ne_bot]

end Pos

end ManinKP.Kai
