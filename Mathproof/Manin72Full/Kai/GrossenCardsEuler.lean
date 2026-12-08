module

public import Mathproof.Manin72Full.Kai.HeckeBridgeLType
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Restrict
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Restrict

import all TauCeti.NumberTheory.ArithmeticDirichletSeries.Weight
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.Regroup
@[expose] public section

/-! # Lane F20: verbatim copy of F3-4 `HeckeBridgeLEuler` in namespace `ManinKP.Kai.GC`
(the original clashes with K2 `SiegelBounds` on `ManinKP.Kai.norm_eulerCorrection_le`).

The Euler factors at the primes of the modulus

`L(ψ, s) = L(χ, s) · ∏_{𝔭 ∣ 𝔪} (1 − χ(𝔭) N𝔭^{-s})` on `Re s > 1`, where `χ = ψ.heckeChar` and
`χ(𝔭)` is the PaperLib (primitive) ideal weight, which is `0` at the primes dividing the conductor
of `χ` (`GrossenChar.LSeries_eq_mul_eulerCorrection`). The finite product is entire in `s`
and satisfies `(1 − 2^{-σ})^{#S} ≤ |∏| ≤ 2^{#S}` on `Re s ≥ 0`, `σ = Re s`
(`norm_eulerCorrection_le`, `le_norm_eulerCorrection`), in particular it does not vanish on
`Re s > 0` (`eulerCorrection_ne_zero`).
-/

namespace ManinKP.Kai.GC

open TauCeti TauCeti.GlobalNumberFields TauCeti.LFunctions NumberField NumberField.InfinitePlace
  IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

/-- The finite Euler correction `∏_{𝔭 ∈ S} (1 − W(𝔭) N𝔭^{-s})`. -/
noncomputable def eulerCorrection (W : UnitaryIdealWeight K) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (s : ℂ) : ℂ :=
  ∏ P ∈ S, (1 - W.1 P.asIdeal / ((Ideal.absNorm P.asIdeal : ℕ) : ℂ) ^ s)

theorem two_le_absNorm (P : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm P.asIdeal := by
  have h0 : Ideal.absNorm P.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact P.ne_bot
  have h1 : Ideal.absNorm P.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]
    exact P.isPrime.ne_top
  omega

theorem norm_eulerTerm_le (W : UnitaryIdealWeight K) (P : HeightOneSpectrum (𝓞 K)) {s : ℂ}
    (hs : 0 ≤ s.re) :
    ‖W.1 P.asIdeal / ((Ideal.absNorm P.asIdeal : ℕ) : ℂ) ^ s‖ ≤ (2 : ℝ) ^ (-s.re) := by
  have hN := two_le_absNorm P
  have hpos : 0 < Ideal.absNorm P.asIdeal := by omega
  rw [norm_div, Complex.norm_natCast_cpow_of_pos hpos]
  have h2 : (2 : ℝ) ≤ (Ideal.absNorm P.asIdeal : ℝ) := by exact_mod_cast hN
  have h3 : (2 : ℝ) ^ s.re ≤ (Ideal.absNorm P.asIdeal : ℝ) ^ s.re :=
    Real.rpow_le_rpow (by norm_num) h2 hs
  have h4 : (0 : ℝ) < 2 ^ s.re := Real.rpow_pos_of_pos (by norm_num) _
  rw [Real.rpow_neg (by norm_num), ← one_div]
  exact div_le_div₀ zero_le_one (W.norm_le_one _) h4 h3

theorem two_rpow_neg_le_one {σ : ℝ} (hσ : 0 ≤ σ) : (2 : ℝ) ^ (-σ) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)

/-- Upper bound: `|∏_{𝔭 ∈ S} (1 − W(𝔭)N𝔭^{-s})| ≤ 2^{#S}` on `Re s ≥ 0`. -/
theorem norm_eulerCorrection_le (W : UnitaryIdealWeight K)
    (S : Finset (HeightOneSpectrum (𝓞 K))) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖eulerCorrection W S s‖ ≤ 2 ^ S.card := by
  unfold eulerCorrection
  rw [norm_prod]
  calc ∏ P ∈ S, ‖1 - W.1 P.asIdeal / ((Ideal.absNorm P.asIdeal : ℕ) : ℂ) ^ s‖
      ≤ ∏ _P ∈ S, (2 : ℝ) := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun P _ => by
        have h := norm_eulerTerm_le W P hs
        have h1 := two_rpow_neg_le_one hs
        calc ‖1 - W.1 P.asIdeal / ((Ideal.absNorm P.asIdeal : ℕ) : ℂ) ^ s‖
            ≤ ‖(1 : ℂ)‖ + ‖W.1 P.asIdeal / ((Ideal.absNorm P.asIdeal : ℕ) : ℂ) ^ s‖ :=
              norm_sub_le _ _
          _ ≤ 2 := by rw [norm_one]; linarith
    _ = 2 ^ S.card := by rw [Finset.prod_const]

/-- Lower bound: `(1 − 2^{-σ})^{#S} ≤ |∏_{𝔭 ∈ S} (1 − W(𝔭)N𝔭^{-s})|` on `Re s = σ ≥ 0`. -/
theorem le_norm_eulerCorrection (W : UnitaryIdealWeight K)
    (S : Finset (HeightOneSpectrum (𝓞 K))) {s : ℂ} (hs : 0 ≤ s.re) :
    (1 - (2 : ℝ) ^ (-s.re)) ^ S.card ≤ ‖eulerCorrection W S s‖ := by
  unfold eulerCorrection
  rw [norm_prod]
  have h1 := two_rpow_neg_le_one hs
  calc (1 - (2 : ℝ) ^ (-s.re)) ^ S.card = ∏ _P ∈ S, (1 - (2 : ℝ) ^ (-s.re)) :=
        (Finset.prod_const _).symm
    _ ≤ ∏ P ∈ S, ‖1 - W.1 P.asIdeal / ((Ideal.absNorm P.asIdeal : ℕ) : ℂ) ^ s‖ :=
        Finset.prod_le_prod₀ (fun _ _ => by linarith) fun P _ => by
          have h := norm_eulerTerm_le W P hs
          have h2 := norm_sub_norm_le (1 : ℂ)
            (W.1 P.asIdeal / ((Ideal.absNorm P.asIdeal : ℕ) : ℂ) ^ s)
          rw [norm_one] at h2
          linarith

/-- The Euler correction does not vanish on `Re s > 0`. -/
theorem eulerCorrection_ne_zero (W : UnitaryIdealWeight K)
    (S : Finset (HeightOneSpectrum (𝓞 K))) {s : ℂ} (hs : 0 < s.re) :
    eulerCorrection W S s ≠ 0 := by
  have h1 : (2 : ℝ) ^ (-s.re) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h2 : 0 < (1 - (2 : ℝ) ^ (-s.re)) ^ S.card := pow_pos (by linarith) _
  have h3 := le_norm_eulerCorrection W S hs.le
  exact norm_pos_iff.mp (lt_of_lt_of_le h2 h3)

/-- On `Re s ≥ 1/2`: `(1 − 2^{-1/2})^{#S} ≤ |∏| ≤ 2^{#S}`. -/
theorem eulerCorrection_bounds_half (W : UnitaryIdealWeight K)
    (S : Finset (HeightOneSpectrum (𝓞 K))) {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ S.card ≤ ‖eulerCorrection W S s‖ ∧
      ‖eulerCorrection W S s‖ ≤ 2 ^ S.card := by
  have hs0 : 0 ≤ s.re := by linarith
  refine ⟨le_trans ?_ (le_norm_eulerCorrection W S hs0), norm_eulerCorrection_le W S hs0⟩
  have h1 : (2 : ℝ) ^ (-s.re) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h2 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 := two_rpow_neg_le_one (by norm_num)
  exact pow_le_pow_left₀ (by linarith) (by linarith) _

/-- **Deleting Euler factors of a unitary weight**, on `Re s > 1`. -/
theorem LSeries_restrictAway_eq_mul_eulerCorrection (W : UnitaryIdealWeight K)
    (S : Finset (HeightOneSpectrum (𝓞 K))) {s : ℂ} (hs : 1 < s.re) :
    LSeries (normCoeff K (W.restrictAway (S : Set (HeightOneSpectrum (𝓞 K)))
        S.finite_toSet).toIdealArithmeticFunction) s =
      LSeries (normCoeff K W.toIdealArithmeticFunction) s * eulerCorrection W S s :=
  MultiplicativeIdealWeight.LSeries_restrictAway W.1 S
    (summable_idealTerm_of_unitary_of_one_lt_re W hs)

variable {𝔪 : Modulus K} {T : InfType K}

/-- **Euler factors at the primes of `𝔪`.** On `Re s > 1`,
`L(ψ, s) = L(ψ.heckeChar, s) · ∏_{𝔭 ∣ 𝔪} (1 − χ(𝔭) N𝔭^{-s})`, with `χ(𝔭)` the PaperLib weight of
`ψ.heckeChar` (zero when `𝔭` divides its conductor). -/
theorem GrossenChar.LSeries_eq_mul_eulerCorrection (ψ : GrossenChar 𝔪 T)
    (hinf : 𝔪.infinitePart = ∅) {s : ℂ} (hs : 1 < s.re) :
    LSeries (normCoeff K ψ.unitaryWeight.toIdealArithmeticFunction) s =
      LSeries (normCoeff K
          (unitaryHeckeWeight (ψ.heckeChar hinf)
            (ψ.shift_heckeChar hinf)).toIdealArithmeticFunction) s *
        eulerCorrection (unitaryHeckeWeight (ψ.heckeChar hinf) (ψ.shift_heckeChar hinf))
          𝔪.support s := by
  rw [← LSeries_restrictAway_eq_mul_eulerCorrection _ _ hs, ← ψ.unitaryWeight_eq_restrictAway hinf]

end ManinKP.Kai.GC
