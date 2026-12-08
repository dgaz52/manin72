module

public import Mathproof.Manin72Full.Kai.GrossenLClassFEXi
public import Mathproof.Manin72Full.Kai.GrossenLNonvanish
public import Mathproof.Manin72Full.Kai.GrossenLCardAbs

import all TauCeti.NumberTheory.ArithmeticDirichletSeries.Weight
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.NormCoeff
@[expose] public section

/-!
# The `StandardL` card of a unitary Grössencharacter  (lane F16)

For every `χ : HeckeCharacter K` with `χ.shift = 0` (no normalisation of `heckeAvgImShift χ`) the
card `heckeCard χ hχ : AnalyticLFunctionData` has

* `coeff = normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction` (definitional),
* `conductor = |d_K| · N𝔣`,
* `gammaR = {[p_w] - i v_w + i τ : w real}`, `gammaC = {|m_w| / 2 - i v_w + i τ : w complex}`,
  `τ = heckeAvgImShift χ`, `(p, m, v) = (heckeRealParity, heckeComplexFreq, heckeImagExp) χ`,
* `polarOrder = 0`.

`standardL_heckeCard`: if `χ` is not a pure imaginary norm power and the entire function
`heckeXi` of the normalised twist `heckeNormalize χ = χ · |N|^{-iτ}` satisfies the class-sum
functional equation `HeckeXiFE` (with SOME constant), then `StandardL (heckeCard χ hχ)`.
`HeckeXiFE` is the only open input; it is the subject of `GrossenLClassFE.lean`.
-/

open Complex ComplexConjugate Filter IsDedekindDomain NumberField NumberField.InfinitePlace
  NumberField.mixedEmbedding NumberField.Units Set
  TauCeti TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
  TauCeti.NumberField.mixedEmbedding TauCeti.LFunctions Topology
open scoped BigOperators NumberField nonZeroDivisors

namespace ManinKP.Kai

noncomputable section

attribute [local instance] Classical.propDecidable

variable {K : Type*} [Field K] [NumberField K]

/-! ### Conductor, functional equation, normalisation -/

/-- The analytic conductor `|d_K| · N𝔣`. -/
def heckeCondNat (χ : HeckeCharacter K) : ℕ+ :=
  ⟨(discr K).natAbs * Ideal.absNorm χ.finiteConductor,
    Nat.mul_pos (Int.natAbs_pos.mpr (discr_ne_zero K))
      (Nat.pos_of_ne_zero (by
        rw [Ne, Ideal.absNorm_eq_zero_iff]
        exact χ.finiteConductor_ne_bot))⟩

/-- **The class-sum functional equation** of `Ξ_χ`, with some constant `ε`:
`Ξ(1 - z) = ε · (|d_K| N𝔣)^z · 4^{-r₂ z} · conj Ξ(conj z)`. -/
def HeckeXiFE (χ : HeckeCharacter K) : Prop :=
  ∃ ε : ℂ, ∀ z : ℂ, heckeXi χ (1 - z) =
    ε * ((((heckeCondNat χ : ℕ+) : ℕ) : ℂ) ^ z *
      (2 : ℂ) ^ (-(2 * (Fintype.card {w : InfinitePlace K // w.IsComplex} : ℂ) * z))) *
      conj (heckeXi χ (conj z))

/-- `χ · |N|^{-iτ}`, `τ = heckeAvgImShift χ`: the twist with zero average imaginary shift. -/
def heckeNormalize (χ : HeckeCharacter K) : HeckeCharacter K :=
  χ * HeckeCharacter.normPow K (Complex.I * ((-heckeAvgImShift χ : ℝ) : ℂ))

theorem shift_heckeNormalize {χ : HeckeCharacter K} (hχ : χ.shift = 0) :
    (heckeNormalize χ).shift = 0 :=
  shift_mul_normPow_I_mul hχ _

theorem heckeAvgImShift_heckeNormalize (χ : HeckeCharacter K) :
    heckeAvgImShift (heckeNormalize χ) = 0 := by
  have hcast : -(Complex.I * (heckeAvgImShift χ : ℂ)) =
      Complex.I * ((-heckeAvgImShift χ : ℝ) : ℂ) := by
    push_cast; ring
  rw [heckeNormalize, ← hcast]
  exact heckeAvgImShift_mul_normPow_neg χ

theorem heckeRealParity_heckeNormalize (χ : HeckeCharacter K) :
    heckeRealParity (heckeNormalize χ) = heckeRealParity χ :=
  heckeRealParity_mul_normPow χ _

theorem heckeComplexFreq_heckeNormalize (χ : HeckeCharacter K) :
    heckeComplexFreq (heckeNormalize χ) = heckeComplexFreq χ :=
  heckeComplexFreq_mul_normPow χ _

theorem heckeImagExp_heckeNormalize (χ : HeckeCharacter K) :
    heckeImagExp (heckeNormalize χ) = heckeImagExp χ := by
  funext w
  rw [heckeImagExp_def, heckeAvgImShift_heckeNormalize, heckeNormalize,
    heckeRawIm_mul_normPow_I_mul, heckeImagExp_def]
  ring

theorem finiteConductor_heckeNormalize (χ : HeckeCharacter K) :
    (heckeNormalize χ).finiteConductor = χ.finiteConductor :=
  finiteConductor_mul_normPow χ _

theorem heckeCondNat_heckeNormalize (χ : HeckeCharacter K) :
    heckeCondNat (heckeNormalize χ) = heckeCondNat χ :=
  Subtype.ext (by
    change (discr K).natAbs * Ideal.absNorm (heckeNormalize χ).finiteConductor =
      (discr K).natAbs * Ideal.absNorm χ.finiteConductor
    rw [finiteConductor_heckeNormalize])

theorem heckeNormalize_ne_normPow {χ : HeckeCharacter K}
    (hnt : ∀ t : ℝ, χ ≠ HeckeCharacter.normPow K (Complex.I * t)) (t : ℝ) :
    heckeNormalize χ ≠ HeckeCharacter.normPow K (Complex.I * t) := by
  intro h
  apply hnt (t + heckeAvgImShift χ)
  refine ContinuousMonoidHom.ext fun x ↦ ?_
  have h2 := congrArg (fun f : HeckeCharacter K ↦ f x) h
  have h3 := congrArg (fun f : HeckeCharacter K ↦ f x)
    (HeckeCharacter.normPow_add (K := K) (Complex.I * ((-heckeAvgImShift χ : ℝ) : ℂ))
      (Complex.I * (heckeAvgImShift χ : ℂ)))
  have h0 : Complex.I * ((-heckeAvgImShift χ : ℝ) : ℂ) + Complex.I * (heckeAvgImShift χ : ℂ) = 0 := by
    push_cast; ring
  rw [h0, HeckeCharacter.normPow_zero] at h3
  have h4 := congrArg (fun f : HeckeCharacter K ↦ f x)
    (HeckeCharacter.normPow_add (K := K) (Complex.I * (t : ℂ))
      (Complex.I * (heckeAvgImShift χ : ℂ)))
  have h5 : Complex.I * (t : ℂ) + Complex.I * (heckeAvgImShift χ : ℂ) =
      Complex.I * ((t + heckeAvgImShift χ : ℝ) : ℂ) := by
    push_cast; ring
  rw [h5] at h4
  simp only [heckeNormalize, ContinuousMonoidHom.mul_apply, ContinuousMonoidHom.coe_one,
    Pi.one_apply] at h2 h3 h4
  calc χ x = χ x * (HeckeCharacter.normPow K (Complex.I * ((-heckeAvgImShift χ : ℝ) : ℂ)) x *
        HeckeCharacter.normPow K (Complex.I * (heckeAvgImShift χ : ℂ)) x) := by
        rw [← h3, mul_one]
    _ = χ x * HeckeCharacter.normPow K (Complex.I * ((-heckeAvgImShift χ : ℝ) : ℂ)) x *
        HeckeCharacter.normPow K (Complex.I * (heckeAvgImShift χ : ℂ)) x :=
        (mul_assoc _ _ _).symm
    _ = HeckeCharacter.normPow K (Complex.I * (t : ℂ)) x *
        HeckeCharacter.normPow K (Complex.I * (heckeAvgImShift χ : ℂ)) x := by
        rw [h2]
    _ = HeckeCharacter.normPow K (Complex.I * ((t + heckeAvgImShift χ : ℝ) : ℂ)) x := h4.symm

/-- `L(χ · |N|^{-iτ}, z) = L(χ, z - iτ)`. -/
theorem LSeries_heckeNormalize (χ : HeckeCharacter K) (hχ : χ.shift = 0) (z : ℂ) :
    LSeries (normCoeff K (unitaryHeckeWeight (heckeNormalize χ)
        (shift_heckeNormalize hχ)).toIdealArithmeticFunction) z =
      LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction)
        (z + Complex.I * ((-heckeAvgImShift χ : ℝ) : ℂ)) := by
  have h := unitaryHeckeWeight_mul_normPow χ hχ (-heckeAvgImShift χ)
  rw [show unitaryHeckeWeight (heckeNormalize χ) (shift_heckeNormalize hχ) = _ from h,
    funext (UnitaryIdealWeight.normCoeff_normTwist
      (Complex.I * ((-heckeAvgImShift χ : ℝ) : ℂ)) (by simp) (unitaryHeckeWeight χ hχ))]
  exact LSeries.LSeries_mul_natCast_cpow_neg _ _ z

/-! ### The gamma factor in `Γ_ℝ / Γ_ℂ` form -/

/-- `Γ_ℝ(2x) = 2^{x-1} Γ_ℂ(x)`. -/
theorem Gammaℝ_two_mul (x : ℂ) : Gammaℝ (2 * x) = (2 : ℂ) ^ (x - 1) * Gammaℂ x := by
  rw [Gammaℝ_def, Gammaℂ_def]
  have h1 : -(2 * x) / 2 = -x := by ring
  have h2 : 2 * x / 2 = x := by ring
  rw [h1, h2]
  have hmul : ((2 : ℂ) * (Real.pi : ℂ)) ^ (-x) = (2 : ℂ) ^ (-x) * (Real.pi : ℂ) ^ (-x) := by
    have h := Complex.mul_cpow_ofReal_nonneg (a := 2) (b := Real.pi) (by norm_num)
      Real.pi_pos.le (-x)
    simpa using h
  have h3 : (2 : ℂ) ^ (x - 1) * 2 * (2 : ℂ) ^ (-x) = 1 := by
    have hx : (2 : ℂ) ^ x ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero two_ne_zero]; exact Complex.exp_ne_zero _
    rw [Complex.cpow_sub _ _ two_ne_zero, Complex.cpow_neg, Complex.cpow_one]
    field_simp
  rw [hmul]
  linear_combination (-(Real.pi : ℂ) ^ (-x) * Complex.Gamma x) * h3

/-- The real gamma shifts `[p_w] - i v_w + i τ`. -/
def heckeGammaR (χ : HeckeCharacter K) : Multiset ℂ :=
  (Finset.univ : Finset {w : InfinitePlace K // w.IsReal}).val.map fun w ↦
    (harmonicPlaceDeg (heckeRealParity χ) (heckeComplexFreq χ) w.1 : ℂ) -
      Complex.I * (heckeImagExp χ w.1 : ℂ) + Complex.I * (heckeAvgImShift χ : ℂ)

/-- The complex gamma shifts `|m_w| / 2 - i v_w + i τ`. -/
def heckeGammaC (χ : HeckeCharacter K) : Multiset ℂ :=
  (Finset.univ : Finset {w : InfinitePlace K // w.IsComplex}).val.map fun w ↦
    (harmonicPlaceDeg (heckeRealParity χ) (heckeComplexFreq χ) w.1 : ℂ) / 2 -
      Complex.I * (heckeImagExp χ w.1 : ℂ) + Complex.I * (heckeAvgImShift χ : ℂ)

/-- The constant `∏_{w complex} 2^{|m_w|/2 - i v_w - 1}` relating `heckeGammaFactor` to the
standard gamma factor. -/
def heckeC0 (χ : HeckeCharacter K) : ℂ :=
  ∏ w : {w : InfinitePlace K // w.IsComplex},
    (2 : ℂ) ^ ((harmonicPlaceDeg (heckeRealParity χ) (heckeComplexFreq χ) w.1 : ℂ) / 2 -
      Complex.I * (heckeImagExp χ w.1 : ℂ) - 1)

theorem heckeC0_ne_zero (χ : HeckeCharacter K) : heckeC0 χ ≠ 0 := by
  rw [heckeC0, Finset.prod_ne_zero_iff]
  intro w _
  rw [Complex.cpow_def_of_ne_zero two_ne_zero]
  exact Complex.exp_ne_zero _

theorem prod_not_isReal_eq_prod_isComplex (G : InfinitePlace K → ℂ) :
    (∏ w : {w : InfinitePlace K // ¬ w.IsReal}, G w.1) =
      ∏ w : {w : InfinitePlace K // w.IsComplex}, G w.1 :=
  (Fintype.prod_equiv
    (Equiv.subtypeEquivRight fun w : InfinitePlace K ↦ (not_isReal_iff_isComplex (w := w)).symm)
    (fun w ↦ G w.1) (fun w ↦ G w.1) fun _ ↦ rfl).symm

/-- `heckeGammaFactor` at `s + iτ` is `c₀ · 2^{r₂ (s + iτ)}` times the standard gamma factor of
the card at `s`. -/
theorem heckeGammaFactor_eq_card (χ : HeckeCharacter K) (s : ℂ) :
    heckeGammaFactor (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
        (s + Complex.I * (heckeAvgImShift χ : ℂ)) =
      heckeC0 χ * (2 : ℂ) ^ ((Fintype.card {w : InfinitePlace K // w.IsComplex} : ℂ) *
          (s + Complex.I * (heckeAvgImShift χ : ℂ))) *
        (((heckeGammaR χ).map fun μ ↦ Gammaℝ (s + μ)).prod *
          ((heckeGammaC χ).map fun ν ↦ Gammaℂ (s + ν)).prod) := by
  have hR : ((heckeGammaR χ).map fun μ ↦ Gammaℝ (s + μ)).prod =
      ∏ w : {w : InfinitePlace K // w.IsReal},
        Gammaℝ ((mult w.1 : ℂ) * (s + Complex.I * (heckeAvgImShift χ : ℂ) -
            Complex.I * (heckeImagExp χ w.1 : ℂ)) +
          (harmonicPlaceDeg (heckeRealParity χ) (heckeComplexFreq χ) w.1 : ℂ)) := by
    rw [heckeGammaR, Multiset.map_map, ← Finset.prod_eq_multiset_prod]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    simp only [Function.comp_apply]
    rw [mult_isReal w]
    congr 1
    push_cast
    ring
  have hC : ((heckeGammaC χ).map fun ν ↦ Gammaℂ (s + ν)).prod =
      ∏ w : {w : InfinitePlace K // w.IsComplex},
        Gammaℂ (s + ((harmonicPlaceDeg (heckeRealParity χ) (heckeComplexFreq χ) w.1 : ℂ) / 2 -
          Complex.I * (heckeImagExp χ w.1 : ℂ) + Complex.I * (heckeAvgImShift χ : ℂ))) := by
    rw [heckeGammaC, Multiset.map_map, ← Finset.prod_eq_multiset_prod]
    rfl
  have hsplit := Fintype.prod_subtype_mul_prod_subtype (fun w : InfinitePlace K ↦ w.IsReal)
    (fun w ↦ Gammaℝ ((mult w : ℂ) * (s + Complex.I * (heckeAvgImShift χ : ℂ) -
        Complex.I * (heckeImagExp χ w : ℂ)) +
      (harmonicPlaceDeg (heckeRealParity χ) (heckeComplexFreq χ) w : ℂ)))
  have hcxr := prod_not_isReal_eq_prod_isComplex
    (fun w ↦ Gammaℝ ((mult w : ℂ) * (s + Complex.I * (heckeAvgImShift χ : ℂ) -
        Complex.I * (heckeImagExp χ w : ℂ)) +
      (harmonicPlaceDeg (heckeRealParity χ) (heckeComplexFreq χ) w : ℂ)))
  beta_reduce at hsplit hcxr
  have hterm (w : {w : InfinitePlace K // w.IsComplex}) :
      Gammaℝ ((mult w.1 : ℂ) * (s + Complex.I * (heckeAvgImShift χ : ℂ) -
          Complex.I * (heckeImagExp χ w.1 : ℂ)) +
        (harmonicPlaceDeg (heckeRealParity χ) (heckeComplexFreq χ) w.1 : ℂ)) =
      (2 : ℂ) ^ (s + Complex.I * (heckeAvgImShift χ : ℂ)) *
        ((2 : ℂ) ^ ((harmonicPlaceDeg (heckeRealParity χ) (heckeComplexFreq χ) w.1 : ℂ) / 2 -
            Complex.I * (heckeImagExp χ w.1 : ℂ) - 1) *
          Gammaℂ (s + ((harmonicPlaceDeg (heckeRealParity χ) (heckeComplexFreq χ) w.1 : ℂ) / 2 -
            Complex.I * (heckeImagExp χ w.1 : ℂ) + Complex.I * (heckeAvgImShift χ : ℂ)))) := by
    rw [mult_isComplex w]
    have e : ((2 : ℕ) : ℂ) * (s + Complex.I * (heckeAvgImShift χ : ℂ) -
          Complex.I * (heckeImagExp χ w.1 : ℂ)) +
        (harmonicPlaceDeg (heckeRealParity χ) (heckeComplexFreq χ) w.1 : ℂ) =
        2 * (s + ((harmonicPlaceDeg (heckeRealParity χ) (heckeComplexFreq χ) w.1 : ℂ) / 2 -
          Complex.I * (heckeImagExp χ w.1 : ℂ) + Complex.I * (heckeAvgImShift χ : ℂ))) := by
      push_cast; ring
    rw [e, Gammaℝ_two_mul, ← mul_assoc, ← Complex.cpow_add _ _ two_ne_zero]
    congr 2
    ring
  rw [heckeGammaFactor_def, ← hsplit, hcxr, hR, hC, Finset.prod_congr rfl fun w _ ↦ hterm w,
    Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    ← Complex.cpow_nat_mul, heckeC0]
  ring

/-! ### The card -/

/-- **The analytic card of a unitary Grössencharacter.** -/
def heckeCard (χ : HeckeCharacter K) (hχ : χ.shift = 0) : AnalyticLFunctionData :=
  cardData (heckeXi (heckeNormalize χ))
    (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction : ℕ → ℂ)
    (heckeCondNat χ) (heckeGammaR χ) (heckeGammaC χ)
    (Fintype.card {w : InfinitePlace K // w.IsComplex}) (heckeC0 χ) (heckeAvgImShift χ)

theorem heckeCard_coeff (χ : HeckeCharacter K) (hχ : χ.shift = 0) :
    (heckeCard χ hχ).coeff = normCoeff K (unitaryHeckeWeight χ hχ).1.toIdealArithmeticFunction := by
  rfl

theorem heckeCard_conductor (χ : HeckeCharacter K) (hχ : χ.shift = 0) :
    ((heckeCard χ hχ).conductor : ℕ) = (discr K).natAbs * Ideal.absNorm χ.finiteConductor := rfl

theorem heckeCard_polarOrder (χ : HeckeCharacter K) (hχ : χ.shift = 0) :
    (heckeCard χ hχ).polarOrder = 0 := rfl

theorem heckeCard_gammaR (χ : HeckeCharacter K) (hχ : χ.shift = 0) :
    (heckeCard χ hχ).gammaR = heckeGammaR χ := rfl

theorem heckeCard_gammaC (χ : HeckeCharacter K) (hχ : χ.shift = 0) :
    (heckeCard χ hχ).gammaC = heckeGammaC χ := rfl

/-- `Ξ_χ(z) = z (z - 1) γ(z) F(z)` on `Re z > 0`, for any analytic continuation `F` of the
L-series to `Re z > 0` (identity theorem; normalised `χ`). -/
theorem heckeXi_eq_of_continuation {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (havg : heckeAvgImShift χ = 0) {F : ℂ → ℂ} (hF_an : AnalyticOnNhd ℂ F {s : ℂ | 0 < s.re})
    (hF_eq : Set.EqOn F
      (LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction))
      {s : ℂ | 1 < s.re}) {z : ℂ} (hz : 0 < z.re) :
    heckeXi χ z = z * (z - 1) *
      (heckeGammaFactor (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ) z * F z) := by
  have hU_open : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hU_conn : IsPreconnected {z : ℂ | 0 < z.re} := (convex_halfSpace_re_gt 0).isPreconnected
  have hγ_an : AnalyticOnNhd ℂ
      (heckeGammaFactor (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ))
      {z : ℂ | 0 < z.re} :=
    DifferentiableOn.analyticOnNhd
      (fun z hz ↦ (differentiableAt_heckeGammaFactor_of_re_pos _ _ _ hz).differentiableWithinAt)
      hU_open
  have hG : AnalyticOnNhd ℂ (fun z : ℂ ↦ z * (z - 1) *
      (heckeGammaFactor (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ) z * F z))
      {z : ℂ | 0 < z.re} := fun z hz ↦
    (analyticAt_id.mul (analyticAt_id.sub analyticAt_const)).mul ((hγ_an z hz).mul (hF_an z hz))
  have hΞ : AnalyticOnNhd ℂ (heckeXi χ) {z : ℂ | 0 < z.re} := fun z _ ↦
    (differentiable_heckeXi χ).analyticAt z
  have h2 : (2 : ℂ) ∈ {z : ℂ | 0 < z.re} := by simp
  have hev : heckeXi χ =ᶠ[𝓝 (2 : ℂ)] fun z : ℂ ↦ z * (z - 1) *
      (heckeGammaFactor (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ) z * F z) := by
    have hmem : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    filter_upwards [hmem] with z hz
    rw [heckeXi_eq hχ havg hz, hF_eq hz]
  exact hΞ.eqOn_of_preconnected_of_eventuallyEq hG hU_conn h2 hev hz

/-- **The `StandardL` card of a unitary Grössencharacter**, given the class-sum functional
equation of the normalised twist. -/
theorem standardL_heckeCard {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (hnt : ∀ t : ℝ, χ ≠ HeckeCharacter.normPow K (Complex.I * t))
    (hFE : HeckeXiFE (heckeNormalize χ)) : StandardL (heckeCard χ hχ) := by
  have hχ₀ := shift_heckeNormalize hχ
  have havg₀ := heckeAvgImShift_heckeNormalize χ
  have hnt₀ := heckeNormalize_ne_normPow hnt
  obtain ⟨F, hF_an, hF_eq⟩ := exists_analyticOnNhd_eqOn_LSeries_unitaryHeckeCharacter hχ₀ hnt₀
  have hΞf := fun z hz ↦ heckeXi_eq_of_continuation hχ₀ havg₀ hF_an hF_eq (z := z) hz
  simp only [heckeRealParity_heckeNormalize, heckeComplexFreq_heckeNormalize,
    heckeImagExp_heckeNormalize] at hΞf
  have hN := heckeCondNat_heckeNormalize χ
  unfold HeckeXiFE at hFE
  rw [hN] at hFE
  unfold heckeCard
  refine standardL_cardData (differentiable_heckeXi _) (orderLE_heckeXi _) ?_ ?_
    (heckeC0_ne_zero χ)
    (fun z ↦ heckeGammaFactor (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ) z * F z)
    ?_ ?_ hΞf ?_ hFE
  · rw [normCoeff_apply_one, UnitaryIdealWeight.toIdealArithmeticFunction_apply,
      OneMemClass.coe_one]
    exact map_one _
  · have hcR : (heckeGammaR χ).card = Fintype.card {w : InfinitePlace K // w.IsReal} := by
      rw [heckeGammaR, Multiset.card_map]; rfl
    have hcC : (heckeGammaC χ).card = Fintype.card {w : InfinitePlace K // w.IsComplex} := by
      rw [heckeGammaC, Multiset.card_map]; rfl
    rw [hcR, hcC]
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
    by_cases hw : w.IsReal
    · have : 0 < Fintype.card {w : InfinitePlace K // w.IsReal} :=
        Fintype.card_pos_iff.mpr ⟨⟨w, hw⟩⟩
      omega
    · have : 0 < Fintype.card {w : InfinitePlace K // w.IsComplex} :=
        Fintype.card_pos_iff.mpr ⟨⟨w, not_isReal_iff_isComplex.mp hw⟩⟩
      omega
  · exact ((differentiableAt_heckeGammaFactor_of_re_pos _ _ _ (by simp)).continuousAt).mul
      (hF_an 1 (by simp)).continuousAt
  · intro z hz
    exact mul_ne_zero (heckeGammaFactor_ne_zero_of_re_pos _ _ _ (by linarith))
      (unitaryHeckeLFunction_ne_zero_of_one_le_re hχ₀ hnt₀ hF_an hF_eq hz)
  · intro s hs
    have hz : 1 < (s + Complex.I * (heckeAvgImShift χ : ℂ)).re := by simpa using hs
    have h := heckeXi_eq hχ₀ havg₀ hz
    have hL := LSeries_heckeNormalize χ hχ (s + Complex.I * (heckeAvgImShift χ : ℂ))
    have hback : s + Complex.I * (heckeAvgImShift χ : ℂ) +
        Complex.I * ((-heckeAvgImShift χ : ℝ) : ℂ) = s := by
      push_cast; ring
    rw [hback] at hL
    rw [heckeRealParity_heckeNormalize, heckeComplexFreq_heckeNormalize,
      heckeImagExp_heckeNormalize, hL, heckeGammaFactor_eq_card] at h
    rw [h]
    ring

end

end ManinKP.Kai
