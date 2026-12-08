module

public import Mathlib.NumberTheory.LSeries.Convolution
public import TauCeti.RingTheory.DedekindDomain.Ideal.Basic
import all TauCeti.RingTheory.DedekindDomain.Ideal.Basic
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convolution.Basic
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.Convolution.Basic
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Convolution.Basic
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Convolution.Basic
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Regroup
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.Regroup
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Character.Weight
import all TauCeti.NumberTheory.NumberField.Global.RayClass.Character.Weight

@[expose] public section

/-!
# K2: nonnegative coefficients of `L(1_𝔪) L(χ₁) L(χ₂) L(χ₁χ₂)` for real ray class characters

For two ray class characters `χ₁, χ₂` of the same modulus `𝔪` with `χ₁² = χ₂² = 1`, the ideal
Dirichlet convolution `1_𝔪 * χ₁ * χ₂ * (χ₁ χ₂)` (all presented at `𝔪`) has nonnegative values,
hence nonnegative norm coefficients. This is the positivity input of the Goldfeld/Lang proof of
Siegel's theorem.

At a prime `P ∤ 𝔪` with `a = χ₁(P), b = χ₂(P) ∈ {±1}` the local series is
`((1-X)(1-aX)(1-bX)(1-abX))⁻¹`, which is `(1-X)⁻⁴` or `(1-X²)⁻²`; at `P ∣ 𝔪` it is `1`.

Main results: `ManinKP.Kai.fourFn_nonneg`, `ManinKP.Kai.normCoeff_fourFn_nonneg`,
`ManinKP.Kai.LSeries_fourFn_eq`, `ManinKP.Kai.abscissa_fourFn_lt_two`,
`ManinKP.Kai.one_le_re_LSeries_fourFn_two`.
-/

namespace ManinKP.Kai

open TauCeti TauCeti.GlobalNumberFields IsDedekindDomain
open scoped NumberField nonZeroDivisors ComplexOrder

/-- The geometric power series `∑ cⁿ Xⁿ`. -/
noncomputable def geomPS (c : ℂ) : PowerSeries ℂ := PowerSeries.mk fun n ↦ c ^ n

/-- All coefficients are nonnegative (in the complex order, i.e. real and `≥ 0`). -/
def NNCoeff (p : PowerSeries ℂ) : Prop := ∀ n, 0 ≤ PowerSeries.coeff n p

theorem NNCoeff.mul {p q : PowerSeries ℂ} (hp : NNCoeff p) (hq : NNCoeff q) :
    NNCoeff (p * q) := fun n ↦ by
  rw [PowerSeries.coeff_mul]
  exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (hp _) (hq _)

theorem nnCoeff_geomPS {c : ℂ} (hc : 0 ≤ c) : NNCoeff (geomPS c) := fun n ↦ by
  simp only [geomPS, PowerSeries.coeff_mk]
  exact pow_nonneg hc n

theorem nnCoeff_geomPS_neg_one_mul : NNCoeff (geomPS (-1) * geomPS 1) := fun n ↦ by
  rw [PowerSeries.coeff_mul]
  simp only [geomPS, PowerSeries.coeff_mk, one_pow, mul_one]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i _ ↦ (-1 : ℂ) ^ i) n,
    neg_one_geom_sum]
  split_ifs <;> norm_num

theorem nnCoeff_pair : NNCoeff ((geomPS (-1) * geomPS 1) * (geomPS (-1) * geomPS 1)) :=
  nnCoeff_geomPS_neg_one_mul.mul nnCoeff_geomPS_neg_one_mul

variable {K : Type*} [Field K] [NumberField K] {𝔪 : Modulus K}

/-- The ideal arithmetic function of a ray class character presented at `𝔪`. -/
noncomputable abbrev wt (χ : RayClassCharacter 𝔪) : IdealArithmeticFunction K :=
  χ.toUnitaryIdealWeight.toIdealArithmeticFunction

/-- The four-character convolution `1_𝔪 * χ₁ * χ₂ * (χ₁ χ₂)`. -/
noncomputable def fourFn (χ₁ χ₂ : RayClassCharacter 𝔪) : IdealArithmeticFunction K :=
  IdealArithmeticFunction.convolution (wt (1 : RayClassCharacter 𝔪))
    (IdealArithmeticFunction.convolution (wt χ₁)
      (IdealArithmeticFunction.convolution (wt χ₂) (wt (χ₁ * χ₂))))

theorem localPowerSeries_wt (χ : RayClassCharacter 𝔪) (P : HeightOneSpectrum (𝓞 K)) :
    IdealArithmeticFunction.localPowerSeries (wt χ) P =
      geomPS (χ.toMultiplicativeIdealWeight P.asIdeal) := by
  ext n
  simp only [IdealArithmeticFunction.coeff_localPowerSeries, geomPS, PowerSeries.coeff_mk,
    UnitaryIdealWeight.toIdealArithmeticFunction_apply,
    RayClassCharacter.val_toUnitaryIdealWeight, HeightOneSpectrum.coe_primeIdealPow, map_pow]

theorem wt_one_prime_cases (P : HeightOneSpectrum (𝓞 K)) :
    (1 : RayClassCharacter 𝔪).toMultiplicativeIdealWeight P.asIdeal = 0 ∨
      (1 : RayClassCharacter 𝔪).toMultiplicativeIdealWeight P.asIdeal = 1 := by
  rw [RayClassCharacter.toMultiplicativeIdealWeight_one,
    MultiplicativeIdealWeight.ofBadPrimes_apply]
  split_ifs <;> simp

theorem wt_sq_of_sq_eq_one {χ : RayClassCharacter 𝔪} (hχ : χ ^ 2 = 1)
    (P : HeightOneSpectrum (𝓞 K)) :
    χ.toMultiplicativeIdealWeight P.asIdeal ^ 2 =
      (1 : RayClassCharacter 𝔪).toMultiplicativeIdealWeight P.asIdeal := by
  rw [← hχ, sq, sq, RayClassCharacter.toMultiplicativeIdealWeight_mul,
    MultiplicativeIdealWeight.mul_apply]

theorem localPowerSeries_fourFn (χ₁ χ₂ : RayClassCharacter 𝔪) (P : HeightOneSpectrum (𝓞 K)) :
    IdealArithmeticFunction.localPowerSeries (fourFn χ₁ χ₂) P =
      geomPS ((1 : RayClassCharacter 𝔪).toMultiplicativeIdealWeight P.asIdeal) *
        (geomPS (χ₁.toMultiplicativeIdealWeight P.asIdeal) *
          (geomPS (χ₂.toMultiplicativeIdealWeight P.asIdeal) *
            geomPS (χ₁.toMultiplicativeIdealWeight P.asIdeal *
              χ₂.toMultiplicativeIdealWeight P.asIdeal))) := by
  simp only [fourFn, IdealArithmeticFunction.localPowerSeries_convolution, localPowerSeries_wt,
    RayClassCharacter.toMultiplicativeIdealWeight_mul, MultiplicativeIdealWeight.mul_apply]

theorem nnCoeff_localPowerSeries_fourFn {χ₁ χ₂ : RayClassCharacter 𝔪} (h₁ : χ₁ ^ 2 = 1)
    (h₂ : χ₂ ^ 2 = 1) (P : HeightOneSpectrum (𝓞 K)) :
    NNCoeff (IdealArithmeticFunction.localPowerSeries (fourFn χ₁ χ₂) P) := by
  rw [localPowerSeries_fourFn]
  have ha := wt_sq_of_sq_eq_one h₁ P
  have hb := wt_sq_of_sq_eq_one h₂ P
  set a := χ₁.toMultiplicativeIdealWeight P.asIdeal
  set b := χ₂.toMultiplicativeIdealWeight P.asIdeal
  set u := (1 : RayClassCharacter 𝔪).toMultiplicativeIdealWeight P.asIdeal
  rcases wt_one_prime_cases (𝔪 := 𝔪) P with hu | hu <;> change u = _ at hu
  · rw [hu] at ha hb ⊢
    have ha0 : a = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp ha
    have hb0 : b = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp hb
    rw [ha0, hb0, mul_zero]
    have h0 := nnCoeff_geomPS (le_refl (0 : ℂ))
    exact h0.mul (h0.mul (h0.mul h0))
  · rw [hu] at ha hb ⊢
    have h1 := nnCoeff_geomPS (zero_le_one (α := ℂ))
    rcases sq_eq_one_iff.mp ha with ha1 | ha1 <;>
    rcases sq_eq_one_iff.mp hb with hb1 | hb1 <;>
    rw [ha1, hb1]
    · norm_num
      exact h1.mul (h1.mul (h1.mul h1))
    · have : geomPS 1 * (geomPS 1 * (geomPS (-1) * geomPS (1 * -1))) =
          (geomPS (-1) * geomPS 1) * (geomPS (-1) * geomPS 1) := by
        rw [one_mul]; ring
      rw [this]; exact nnCoeff_pair
    · have : geomPS 1 * (geomPS (-1) * (geomPS 1 * geomPS (-1 * 1))) =
          (geomPS (-1) * geomPS 1) * (geomPS (-1) * geomPS 1) := by
        rw [mul_one]; ring
      rw [this]; exact nnCoeff_pair
    · have : geomPS 1 * (geomPS (-1) * (geomPS (-1) * geomPS (-1 * -1))) =
          (geomPS (-1) * geomPS 1) * (geomPS (-1) * geomPS 1) := by
        rw [neg_one_mul, neg_neg]; ring
      rw [this]; exact nnCoeff_pair

theorem isMultiplicative_fourFn (χ₁ χ₂ : RayClassCharacter 𝔪) :
    (fourFn χ₁ χ₂).IsMultiplicative := by
  unfold fourFn
  refine IdealArithmeticFunction.IsMultiplicative.convolution
    (UnitaryIdealWeight.isMultiplicative_toIdealArithmeticFunction _) ?_
  refine IdealArithmeticFunction.IsMultiplicative.convolution
    (UnitaryIdealWeight.isMultiplicative_toIdealArithmeticFunction _) ?_
  exact IdealArithmeticFunction.IsMultiplicative.convolution
    (UnitaryIdealWeight.isMultiplicative_toIdealArithmeticFunction _)
    (UnitaryIdealWeight.isMultiplicative_toIdealArithmeticFunction _)

/-- **Positivity of the four-character convolution** at every nonzero ideal. -/
theorem fourFn_nonneg {χ₁ χ₂ : RayClassCharacter 𝔪} (h₁ : χ₁ ^ 2 = 1) (h₂ : χ₂ ^ 2 = 1)
    (A : (Ideal (𝓞 K))⁰) : 0 ≤ fourFn χ₁ χ₂ A := by
  have hA : (A : Ideal (𝓞 K)) ≠ ⊥ := fun h ↦ by
    have := A.2
    rw [h] at this
    exact zero_notMem_nonZeroDivisors this
  obtain ⟨S, e, hSe⟩ := Ideal.exists_eq_prod_pow hA
  rw [(isMultiplicative_fourFn χ₁ χ₂).map_prod_pow S e A hSe]
  refine Finset.prod_nonneg fun P _ ↦ ?_
  have h := nnCoeff_localPowerSeries_fourFn h₁ h₂ P (e P)
  rw [IdealArithmeticFunction.coeff_localPowerSeries] at h
  exact h

theorem normCoeff_fourFn_nonneg {χ₁ χ₂ : RayClassCharacter 𝔪} (h₁ : χ₁ ^ 2 = 1)
    (h₂ : χ₂ ^ 2 = 1) : (0 : ℕ → ℂ) ≤ fun n ↦ normCoeff K (fourFn χ₁ χ₂) n := fun n ↦ by
  change 0 ≤ normCoeff K (fourFn χ₁ χ₂) n
  rw [normCoeff_eq_sum_normFiber]
  exact Finset.sum_nonneg fun A _ ↦ fourFn_nonneg h₁ h₂ A

theorem LSeriesSummable_wt (χ : RayClassCharacter 𝔪) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (normCoeff K (wt χ)) s :=
  LSeriesSummable_normCoeff K (summable_idealTerm_of_bounded_of_one_lt_re (f := wt χ) (C := 1)
    (fun I ↦ by
      show ‖χ.toUnitaryIdealWeight.toIdealArithmeticFunction I‖ ≤ 1
      rw [UnitaryIdealWeight.toIdealArithmeticFunction_apply]
      exact χ.toUnitaryIdealWeight.norm_le_one _) hs)

theorem normCoeff_fourFn (χ₁ χ₂ : RayClassCharacter 𝔪) :
    normCoeff K (fourFn χ₁ χ₂) = normCoeff K (wt (1 : RayClassCharacter 𝔪)) *
      (normCoeff K (wt χ₁) * (normCoeff K (wt χ₂) * normCoeff K (wt (χ₁ * χ₂)))) := by
  simp only [fourFn, normCoeff_convolution]

theorem LSeriesSummable_fourFn (χ₁ χ₂ : RayClassCharacter 𝔪) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (normCoeff K (fourFn χ₁ χ₂)) s := by
  rw [normCoeff_fourFn]
  exact ArithmeticFunction.LSeriesSummable_mul (LSeriesSummable_wt _ hs)
    (ArithmeticFunction.LSeriesSummable_mul (LSeriesSummable_wt _ hs)
      (ArithmeticFunction.LSeriesSummable_mul (LSeriesSummable_wt _ hs)
        (LSeriesSummable_wt _ hs)))

/-- On `Re s > 1` the L-series of the four-character convolution is the product of the four
presented L-series. -/
theorem LSeries_fourFn_eq (χ₁ χ₂ : RayClassCharacter 𝔪) {s : ℂ} (hs : 1 < s.re) :
    LSeries (normCoeff K (fourFn χ₁ χ₂)) s =
      LSeries (normCoeff K (wt (1 : RayClassCharacter 𝔪))) s *
        (LSeries (normCoeff K (wt χ₁)) s *
          (LSeries (normCoeff K (wt χ₂)) s * LSeries (normCoeff K (wt (χ₁ * χ₂))) s)) := by
  rw [normCoeff_fourFn,
    ArithmeticFunction.LSeries_mul' (LSeriesSummable_wt _ hs)
      (ArithmeticFunction.LSeriesSummable_mul (LSeriesSummable_wt _ hs)
        (ArithmeticFunction.LSeriesSummable_mul (LSeriesSummable_wt _ hs)
          (LSeriesSummable_wt _ hs))),
    ArithmeticFunction.LSeries_mul' (LSeriesSummable_wt _ hs)
      (ArithmeticFunction.LSeriesSummable_mul (LSeriesSummable_wt _ hs)
        (LSeriesSummable_wt _ hs)),
    ArithmeticFunction.LSeries_mul' (LSeriesSummable_wt _ hs) (LSeriesSummable_wt _ hs)]

theorem abscissa_fourFn_lt_two (χ₁ χ₂ : RayClassCharacter 𝔪) :
    LSeries.abscissaOfAbsConv (normCoeff K (fourFn χ₁ χ₂)) < ((2 : ℝ) : EReal) := by
  have h : LSeries.abscissaOfAbsConv (normCoeff K (fourFn χ₁ χ₂)) ≤ ((1 : ℝ) : EReal) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦
      LSeriesSummable_fourFn χ₁ χ₂ (by simpa using hy)
  exact h.trans_lt (by exact_mod_cast (by norm_num : (1 : ℝ) < 2))

theorem fourFn_one (χ₁ χ₂ : RayClassCharacter 𝔪) : fourFn χ₁ χ₂ 1 = 1 := by
  simp only [fourFn, IdealArithmeticFunction.convolution_apply_one,
    UnitaryIdealWeight.toIdealArithmeticFunction_apply, OneMemClass.coe_one, map_one, one_mul]

theorem one_le_re_LSeries_fourFn_two {χ₁ χ₂ : RayClassCharacter 𝔪} (h₁ : χ₁ ^ 2 = 1)
    (h₂ : χ₂ ^ 2 = 1) : 1 ≤ (LSeries (normCoeff K (fourFn χ₁ χ₂)) 2).re := by
  set a : ℕ → ℂ := fun n ↦ normCoeff K (fourFn χ₁ χ₂) n
  have ha : (0 : ℕ → ℂ) ≤ a := normCoeff_fourFn_nonneg h₁ h₂
  have hs : LSeriesSummable a 2 := LSeriesSummable_fourFn χ₁ χ₂ (by norm_num)
  have hterm : ∀ n, 0 ≤ (LSeries.term a 2 n).re := fun n ↦ by
    rcases n with _ | n
    · simp
    · rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n)]
      have hn : (0 : ℂ) ≤ a (n + 1) / ((n + 1 : ℕ) : ℂ) ^ (2 : ℂ) := by
        have hpow : ((n + 1 : ℕ) : ℂ) ^ (2 : ℂ) = (((n + 1 : ℕ) : ℝ) ^ (2 : ℕ) : ℝ) := by
          rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]; push_cast; ring
        rw [hpow]
        exact div_nonneg (ha (n + 1)) (by exact_mod_cast (by positivity))
      exact (Complex.le_def.mp hn).1
  have h1 : LSeries.term a 2 1 = 1 := by
    rw [LSeries.term_of_ne_zero one_ne_zero]
    simp [a, normCoeff_apply_one, fourFn_one]
  have hre : Summable fun n ↦ (LSeries.term a 2 n).re := (Complex.reCLM.summable hs)
  have : (LSeries a 2).re = ∑' n, (LSeries.term a 2 n).re := by
    rw [LSeries, Complex.re_tsum hs]
  rw [show LSeries (normCoeff K (fourFn χ₁ χ₂)) 2 = LSeries a 2 from rfl, this]
  have := hre.le_tsum 1 (fun n _ ↦ hterm n)
  rw [h1, Complex.one_re] at this
  exact this

end ManinKP.Kai
