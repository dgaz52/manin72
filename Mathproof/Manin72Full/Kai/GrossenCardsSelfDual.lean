module

public import Mathproof.Manin72Full.Kai.GrossenCardsHeight
public import Mathproof.Manin72Full.Kai.GrossenLFEConj

import all TauCeti.NumberTheory.LFunctions.Data.Basic
@[expose] public section

/-!
# Lane F20, part 3: the card of a quadratic Hecke character is self-dual as a record

`heckeCard_dual_eq_of_mul_self : χ * χ = 1 → (heckeCard χ hχ).dual = heckeCard χ hχ`.

Coefficients are real (`χ⁻¹ = χ`), the gamma shifts are real (`v = 0`, `τ = 0`), and the completed
function satisfies `conj Λ(conj s) = Λ(s)` because `Ξ` does (identity theorem from `Re s > 1`).
-/

open Complex NumberField NumberField.InfinitePlace IsDedekindDomain Topology
  TauCeti TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter TauCeti.LFunctions
open scoped BigOperators NumberField ComplexConjugate

namespace ManinKP.Kai

noncomputable section

attribute [local instance] Classical.propDecidable

/-! ### Complex analysis -/

theorem conj_dslope_conj {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hsym : ∀ z : ℂ, conj (g (conj z)) = g z) {a : ℂ} (ha : conj a = a) (z : ℂ) :
    conj (dslope g a (conj z)) = dslope g a z := by
  have hd : Differentiable ℂ (dslope g a) :=
    differentiableOn_univ.mp
      ((Complex.differentiableOn_dslope Filter.univ_mem).mpr hg.differentiableOn)
  have hc1 : Continuous fun z : ℂ ↦ conj (dslope g a (conj z)) :=
    Complex.continuous_conj.comp (hd.continuous.comp Complex.continuous_conj)
  have hdense : Dense ({a}ᶜ : Set ℂ) := (Set.countable_singleton a).dense_compl ℝ
  have hon : Set.EqOn (fun z : ℂ ↦ conj (dslope g a (conj z))) (dslope g a) ({a}ᶜ : Set ℂ) := by
    intro z hz
    have hz' : z ≠ a := hz
    have hcz : conj z ≠ a := fun h ↦ hz' (by rw [← Complex.conj_conj z, h, ha])
    have hga : conj (g a) = g a := by
      have := hsym a
      rwa [ha] at this
    show conj (dslope g a (conj z)) = dslope g a z
    rw [dslope_of_ne _ hcz, dslope_of_ne _ hz', slope_def_field, slope_def_field, map_div₀,
      map_sub, map_sub, hsym z, hga, Complex.conj_conj, ha]
  exact congrFun (Continuous.ext_on hdense hc1 hd.continuous hon) z

theorem conj_divZeroOne_conj {Ξ : ℂ → ℂ} (hΞ : Differentiable ℂ Ξ)
    (hsym : ∀ z : ℂ, conj (Ξ (conj z)) = Ξ z) (z : ℂ) :
    conj (divZeroOne Ξ (conj z)) = divZeroOne Ξ z := by
  have h1 : Differentiable ℂ (dslope Ξ 0) :=
    differentiableOn_univ.mp
      ((Complex.differentiableOn_dslope Filter.univ_mem).mpr hΞ.differentiableOn)
  unfold divZeroOne
  exact conj_dslope_conj h1 (fun z ↦ conj_dslope_conj hΞ hsym (map_zero _) z) (map_one _) z

theorem conj_LSeries_conj {a : ℕ → ℂ} (ha : ∀ n, conj (a n) = a n) (s : ℂ) :
    conj (LSeries a (conj s)) = LSeries a s := by
  unfold LSeries
  rw [Complex.conj_tsum]
  refine tsum_congr fun n ↦ ?_
  by_cases hn : n = 0
  · simp [LSeries.term, hn]
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, map_div₀, ha,
      conj_natCast_cpow_conj]

theorem conj_cardCompleted_zero {Ξ : ℂ → ℂ} (hΞ : Differentiable ℂ Ξ)
    (hsym : ∀ z : ℂ, conj (Ξ (conj z)) = Ξ z) (N r₂ : ℕ) {c₀ : ℂ} (hc₀ : conj c₀ = c₀) (s : ℂ) :
    conj (cardCompleted Ξ N r₂ c₀ 0 (conj s)) = cardCompleted Ξ N r₂ c₀ 0 s := by
  unfold cardCompleted
  simp only [Complex.ofReal_zero, mul_zero, add_zero]
  rw [map_mul, map_mul, map_mul, map_inv₀, hc₀, conj_divZeroOne_conj hΞ hsym,
    show conj s / 2 = conj (s / 2) by rw [map_div₀, Complex.conj_ofNat], conj_natCast_cpow_conj,
    show -((r₂ : ℂ) * conj s) = conj (-((r₂ : ℂ) * s)) by
      rw [map_neg, map_mul, Complex.conj_natCast],
    conj_two_cpow_conj]

/-- A card with real data is self-dual as a record. -/
theorem cardData_dual_eq {Ξ : ℂ → ℂ} {a : ℕ → ℂ} {N : ℕ+} {R C : Multiset ℂ} {r₂ : ℕ} {c₀ : ℂ}
    (ha : ∀ n, conj (a n) = a n) (hR : R.map conj = R) (hC : C.map conj = C)
    (hΛ : ∀ s : ℂ, conj (cardCompleted Ξ N r₂ c₀ 0 (conj s)) = cardCompleted Ξ N r₂ c₀ 0 s) :
    (cardData Ξ a N R C r₂ c₀ 0).dual = cardData Ξ a N R C r₂ c₀ 0 := by
  have h2 : conj (cardCompleted Ξ N r₂ c₀ 0 2) = cardCompleted Ξ N r₂ c₀ 0 2 := by
    have := hΛ 2
    rwa [Complex.conj_ofNat] at this
  have hm1 : conj (cardCompleted Ξ N r₂ c₀ 0 (-1)) = cardCompleted Ξ N r₂ c₀ 0 (-1) := by
    have := hΛ (-1)
    rwa [map_neg, map_one] at this
  have e1 : (fun n ↦ conj (a n)) = a := funext ha
  have e5 : conj (cardCompleted Ξ N r₂ c₀ 0 2 / conj (cardCompleted Ξ N r₂ c₀ 0 (-1))) =
      cardCompleted Ξ N r₂ c₀ 0 2 / conj (cardCompleted Ξ N r₂ c₀ 0 (-1)) := by
    rw [map_div₀, Complex.conj_conj, h2, hm1]
  have e6 : (conj : ℂ → ℂ) ∘ cardCompleted Ξ N r₂ c₀ 0 ∘ conj = cardCompleted Ξ N r₂ c₀ 0 :=
    funext fun s ↦ hΛ s
  have e7 : (0 : ℂ →₀ ℕ).mapDomain (conj : ℂ → ℂ) = 0 := Finsupp.mapDomain_zero
  show ({ coeff := fun n ↦ conj (a n)
          conductor := N
          gammaR := R.map conj
          gammaC := C.map conj
          rootNumber := conj (cardCompleted Ξ N r₂ c₀ 0 2 / conj (cardCompleted Ξ N r₂ c₀ 0 (-1)))
          completed := (conj : ℂ → ℂ) ∘ cardCompleted Ξ N r₂ c₀ 0 ∘ conj
          polarOrder := (0 : ℂ →₀ ℕ).mapDomain (conj : ℂ → ℂ) } : AnalyticLFunctionData) =
      { coeff := a
        conductor := N
        gammaR := R
        gammaC := C
        rootNumber := cardCompleted Ξ N r₂ c₀ 0 2 / conj (cardCompleted Ξ N r₂ c₀ 0 (-1))
        completed := cardCompleted Ξ N r₂ c₀ 0
        polarOrder := 0 }
  rw [e1, hR, hC, e5, e6, e7]

/-! ### Quadratic Hecke characters -/

variable {K : Type*} [Field K] [NumberField K]

theorem heckeAvgImShift_eq_zero_of_mul_self {χ : HeckeCharacter K} (h : χ * χ = 1) :
    heckeAvgImShift χ = 0 := by
  rw [heckeAvgImShift_def]
  simp [heckeRawIm_eq_zero_of_mul_self h]

theorem heckeImagExp_eq_zero_of_mul_self {χ : HeckeCharacter K} (h : χ * χ = 1)
    (w : InfinitePlace K) : heckeImagExp χ w = 0 := by
  rw [heckeImagExp_def, heckeAvgImShift_eq_zero_of_mul_self h,
    heckeRawIm_eq_zero_of_mul_self h, sub_zero]

theorem heckeNormalize_eq_of_mul_self {χ : HeckeCharacter K} (h : χ * χ = 1) :
    heckeNormalize χ = χ := by
  have e0 : Complex.I * ((-(0 : ℝ) : ℝ) : ℂ) = 0 := by simp
  unfold heckeNormalize
  rw [heckeAvgImShift_eq_zero_of_mul_self h, e0, HeckeCharacter.normPow_zero]
  refine ContinuousMonoidHom.ext fun x ↦ ?_
  rw [ContinuousMonoidHom.mul_apply, ContinuousMonoidHom.coe_one, Pi.one_apply, mul_one]

/-- The ideal weight of a quadratic character is real. -/
theorem conj_unitaryHeckeWeight_of_mul_self {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (h : χ * χ = 1) (I : Ideal (𝓞 K)) :
    conj ((unitaryHeckeWeight χ hχ).1 I) = (unitaryHeckeWeight χ hχ).1 I := by
  have hinv : χ⁻¹ = χ := inv_eq_of_mul_eq_one_left h
  have hWc : (unitaryHeckeWeight χ hχ).conj = unitaryHeckeWeight χ hχ := by
    rw [← unitaryHeckeWeight_inv χ hχ]
    exact unitaryHeckeWeight_congr hinv _ _
  have h1 := congrArg (fun V : UnitaryIdealWeight K ↦ V.1 I) hWc
  simpa only [UnitaryIdealWeight.val_conj, MultiplicativeIdealWeight.conj_apply] using h1

theorem conj_normCoeff_of_mul_self {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (h : χ * χ = 1) (n : ℕ) :
    conj (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction n) =
      normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction n := by
  rw [normCoeff_eq_sum_normFiber, map_sum]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [UnitaryIdealWeight.toIdealArithmeticFunction_apply]
  exact conj_unitaryHeckeWeight_of_mul_self hχ h _

/-- `conj Ξ(conj z) = Ξ(z)` for a quadratic character. -/
theorem conj_heckeXi_conj_of_mul_self {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (h : χ * χ = 1) (z : ℂ) : conj (heckeXi χ (conj z)) = heckeXi χ z := by
  have havg := heckeAvgImShift_eq_zero_of_mul_self h
  have hm : heckeComplexFreq χ = 0 := funext fun w ↦ heckeComplexFreq_eq_zero_of_mul_self h w
  have hv : heckeImagExp χ = 0 := funext fun w ↦ heckeImagExp_eq_zero_of_mul_self h w
  have hcc : Differentiable ℂ (conj ∘ heckeXi χ ∘ conj) := fun x ↦
    differentiableAt_conj_conj_iff.mpr (differentiable_heckeXi χ _)
  have hf1 : AnalyticOnNhd ℂ (conj ∘ heckeXi χ ∘ conj) Set.univ := fun x _ ↦ hcc.analyticAt x
  have hf2 : AnalyticOnNhd ℂ (heckeXi χ) Set.univ := fun x _ ↦
    (differentiable_heckeXi χ).analyticAt x
  have hev : (conj ∘ heckeXi χ ∘ conj) =ᶠ[𝓝 (2 : ℂ)] heckeXi χ := by
    have hmem : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    filter_upwards [hmem] with z hz
    have hz' : 1 < (conj z).re := by rw [Complex.conj_re]; exact hz
    have h1 := heckeXi_eq hχ havg hz'
    have h2 := heckeXi_eq hχ havg hz
    have hγ := conj_heckeGammaFactor (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ) z
    rw [hm, hv, neg_zero, neg_zero] at hγ
    rw [hm, hv] at h1 h2
    show conj (heckeXi χ (conj z)) = heckeXi χ z
    rw [h1, h2, map_mul, map_mul, map_mul, map_sub, map_one, Complex.conj_conj, hγ,
      conj_LSeries_conj (conj_normCoeff_of_mul_self hχ h)]
  exact hf1.eqOn_of_preconnected_of_eventuallyEq hf2 isPreconnected_univ (Set.mem_univ 2) hev
    (Set.mem_univ z)

theorem conj_heckeC0_of_mul_self {χ : HeckeCharacter K} (h : χ * χ = 1) :
    conj (heckeC0 χ) = heckeC0 χ := by
  rw [heckeC0, map_prod]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  rw [heckeImagExp_eq_zero_of_mul_self h w.1]
  have hx : conj ((harmonicPlaceDeg (heckeRealParity χ) (heckeComplexFreq χ) w.1 : ℂ) / 2 -
      Complex.I * ((0 : ℝ) : ℂ) - 1) =
      (harmonicPlaceDeg (heckeRealParity χ) (heckeComplexFreq χ) w.1 : ℂ) / 2 -
        Complex.I * ((0 : ℝ) : ℂ) - 1 := by
    simp [show (starRingEnd ℂ) (2 : ℂ) = 2 from Complex.conj_ofNat 2]
  calc conj ((2 : ℂ) ^ ((harmonicPlaceDeg (heckeRealParity χ) (heckeComplexFreq χ) w.1 : ℂ) / 2 -
        Complex.I * ((0 : ℝ) : ℂ) - 1))
      = conj ((2 : ℂ) ^ conj ((harmonicPlaceDeg (heckeRealParity χ) (heckeComplexFreq χ) w.1 : ℂ)
          / 2 - Complex.I * ((0 : ℝ) : ℂ) - 1)) := by rw [hx]
    _ = _ := conj_two_cpow_conj _

theorem map_conj_heckeGammaR_of_mul_self {χ : HeckeCharacter K} (h : χ * χ = 1) :
    (heckeGammaR χ).map conj = heckeGammaR χ := by
  rw [heckeGammaR, Multiset.map_map]
  refine Multiset.map_congr rfl fun w _ ↦ ?_
  show conj ((harmonicPlaceDeg (heckeRealParity χ) (heckeComplexFreq χ) w.1 : ℂ) -
      Complex.I * (heckeImagExp χ w.1 : ℂ) + Complex.I * (heckeAvgImShift χ : ℂ)) = _
  rw [heckeImagExp_eq_zero_of_mul_self h w.1, heckeAvgImShift_eq_zero_of_mul_self h]
  simp

theorem map_conj_heckeGammaC_of_mul_self {χ : HeckeCharacter K} (h : χ * χ = 1) :
    (heckeGammaC χ).map conj = heckeGammaC χ := by
  rw [heckeGammaC, Multiset.map_map]
  refine Multiset.map_congr rfl fun w _ ↦ ?_
  show conj ((harmonicPlaceDeg (heckeRealParity χ) (heckeComplexFreq χ) w.1 : ℂ) / 2 -
      Complex.I * (heckeImagExp χ w.1 : ℂ) + Complex.I * (heckeAvgImShift χ : ℂ)) = _
  rw [heckeImagExp_eq_zero_of_mul_self h w.1, heckeAvgImShift_eq_zero_of_mul_self h]
  simp [show (starRingEnd ℂ) (2 : ℂ) = 2 from Complex.conj_ofNat 2]

/-- **The card of a quadratic Hecke character is self-dual as a record.** -/
theorem heckeCard_dual_eq_of_mul_self {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (h : χ * χ = 1) : (heckeCard χ hχ).dual = heckeCard χ hχ := by
  have hΞ : ∀ z : ℂ, conj (heckeXi χ (conj z)) = heckeXi χ z :=
    conj_heckeXi_conj_of_mul_self hχ h
  unfold heckeCard
  rw [heckeNormalize_eq_of_mul_self h, heckeAvgImShift_eq_zero_of_mul_self h]
  exact cardData_dual_eq (conj_normCoeff_of_mul_self hχ h) (map_conj_heckeGammaR_of_mul_self h)
    (map_conj_heckeGammaC_of_mul_self h)
    (conj_cardCompleted_zero (differentiable_heckeXi χ) hΞ _ _ (conj_heckeC0_of_mul_self h))

end

end ManinKP.Kai
