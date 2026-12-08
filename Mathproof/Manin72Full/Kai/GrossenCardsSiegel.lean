module

public import Mathproof.Manin72Full.Kai.GrossenCardsMain
public import Mathproof.Manin72Full.Kai.GrossenCardsEuler
public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.RayClassAnalytic
import all PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.RayClassAnalytic

@[expose] public section

/-!
# Lane F20, part 5: Siegel's theorem at card level, and `GrossenCards` from a `ZetaCard`

* `exists_rayClass_zero`: a nontrivial quadratic Hecke character `χ` of conductor dividing `(q)` is
  the pullback of a ray class character `η` of the modulus `(q)·∞`, and every zero `β ∈ (0, 1)` of
  the completed card of `χ` is a zero of `heckeLFunctionC η` (continuation identity:
  `heckeLFunctionC η = L(χ, ·) · E_χ / E_η` on `Re s > 0`).
* `heckeCardSiegel : HeckeCardSiegel` from `RayClassSiegel` (= K2 `siegel_zero_free`).
* `grossenCards_of_zetaCard`.
-/

open Complex NumberField NumberField.InfinitePlace IsDedekindDomain Topology
  TauCeti TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter TauCeti.LFunctions
open scoped BigOperators NumberField ComplexConjugate

namespace ManinKP.Kai

open GC

noncomputable section

attribute [local instance] Classical.propDecidable

theorem cpow_ne_zero' {a : ℂ} (ha : a ≠ 0) (w : ℂ) : a ^ w ≠ 0 := by
  rw [Complex.cpow_def_of_ne_zero ha]
  exact Complex.exp_ne_zero _

theorem differentiable_eulerCorrection_weight {K : Type*} [Field K] [NumberField K]
    (W : UnitaryIdealWeight K) (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Differentiable ℂ (eulerCorrection W S) := by
  show Differentiable ℂ (fun s : ℂ ↦
    ∏ P ∈ S, (1 - W.1 P.asIdeal / ((Ideal.absNorm P.asIdeal : ℕ) : ℂ) ^ s))
  refine Differentiable.fun_finsetProd fun P _ ↦ ?_
  have hN0 : ((Ideal.absNorm P.asIdeal : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr P.ne_bot)
  exact (differentiable_const 1).sub ((differentiable_const _).div
    (differentiable_id.const_cpow (Or.inl hN0)) fun s ↦ cpow_ne_zero' hN0 s)

/-- The modulus norm (same as `mN` of `SiegelBounds`, which cannot be imported next to
`HeckeBridgeLEuler`: both declare `ManinKP.Kai.norm_eulerCorrection_le`). -/
noncomputable abbrev modNorm {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K) : ℝ :=
  (Ideal.absNorm 𝔪.finitePart : ℝ)

/-- Verbatim the statement of K2 `siegel_zero_free` (file `Kai/Siegel.lean`), with `mN` unfolded. -/
def RayClassSiegel : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] {ε : ℝ}, 0 < ε →
    ∃ c > (0 : ℝ), ∀ (𝔪 : Modulus K) (χ : RayClassCharacter 𝔪), χ ≠ 1 → χ ^ 2 = 1 →
      ∀ β : ℝ, 1 - c * modNorm 𝔪 ^ (-ε) < β → β < 1 → heckeLFunctionC χ β ≠ 0

variable {K : Type} [Field K] [NumberField K]

/-- A nontrivial quadratic character is not a norm power. -/
theorem ne_normPow_of_mul_self {χ : HeckeCharacter K} (hsq : χ * χ = 1) (hne : χ ≠ 1) (t : ℝ) :
    χ ≠ HeckeCharacter.normPow K (Complex.I * t) := by
  intro h
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have h0 := heckeRawIm_eq_zero_of_mul_self hsq w
  have e : χ = (1 : HeckeCharacter K) * HeckeCharacter.normPow K (Complex.I * t) := by
    rw [hecke_one_mul]; exact h
  have ht : t = 0 := by
    have h1 : heckeRawIm ((1 : HeckeCharacter K) *
        HeckeCharacter.normPow K (Complex.I * t)) w = 0 := e ▸ h0
    rw [heckeRawIm_mul_normPow_I_mul, heckeRawIm_one, zero_add] at h1
    exact h1
  apply hne
  rw [h, ht, Complex.ofReal_zero, mul_zero, HeckeCharacter.normPow_zero]

/-- **Continuation identity.** -/
theorem exists_rayClass_zero {χ : HeckeCharacter K} (hχ : χ.shift = 0) (hsq : χ * χ = 1)
    (hne : χ ≠ 1) {q : ℕ} [NeZero q]
    (hcond : χ.finiteConductor ∣ Ideal.span {((q : ℕ) : 𝓞 K)}) :
    ∃ (𝔫 : Modulus K) (η : RayClassCharacter 𝔫),
      modNorm 𝔫 = (q : ℝ) ^ (Module.finrank ℚ K) ∧ η ≠ 1 ∧ η ^ 2 = 1 ∧
      ∀ β : ℝ, 0 < β → β < 1 → (heckeCard χ hχ).entireCompletion (β : ℂ) = 0 →
        heckeLFunctionC η (β : ℂ) = 0 := by
  have hfo : χ.IsFiniteOrder := by
    refine (HeckeCharacter.isFiniteOrder_iff χ).mpr ⟨2, two_pos, fun c ↦ ?_⟩
    have h1 := congrArg (fun f : HeckeCharacter K ↦ f c) hsq
    simp only [ContinuousMonoidHom.mul_apply, ContinuousMonoidHom.coe_one, Pi.one_apply] at h1
    rw [sq]; exact h1
  let 𝔫 : Modulus K :=
    { finitePart := Ideal.span {((q : ℕ) : 𝓞 K)}
      finitePart_ne_bot := by
        rw [Ne, Ideal.span_singleton_eq_bot, Nat.cast_eq_zero]
        exact NeZero.ne q
      infinitePart := Finset.univ }
  have hmem : χ ∈ (HeckeCharacter.ofRayClassCharacter 𝔫).range :=
    HeckeCharacter.mem_range_ofRayClassCharacter_of_conductorExponent_le
      (HeckeCharacter.mem_range_ofRayClassCharacter_conductor hfo) (Finset.subset_univ _)
      fun v ↦ (𝔫.pow_dvd_finitePart_iff_le_exponent v).mp
        (((χ.pow_dvd_finiteConductor_iff v _).mpr le_rfl).trans hcond)
  obtain ⟨η, hη⟩ := hmem
  have hη1 : η ≠ 1 := fun h ↦ hne (by rw [← hη, h, map_one])
  have hη2 : η ^ 2 = 1 := by
    apply HeckeCharacter.ofRayClassCharacter_injective 𝔫
    rw [map_pow, hη, map_one, sq, hsq]
  have hmN : modNorm 𝔫 = (q : ℝ) ^ (Module.finrank ℚ K) := by
    show ((Ideal.absNorm (Ideal.span {((q : ℕ) : 𝓞 K)}) : ℕ) : ℝ) = _
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank]
    push_cast
    rfl
  refine ⟨𝔫, η, hmN, hη1, hη2, fun β hβ0 hβ1 hz ↦ ?_⟩
  -- weights agree away from `𝔫`
  have hfc : ∀ (v : HeightOneSpectrum (𝓞 K)) (u : (v.adicCompletion K)ˣ),
      χ.finiteComponent v u = (HeckeCharacter.ofRayClassCharacter 𝔫 η).finiteComponent v u := by
    intro v u
    rw [hη]
  have hres : (unitaryHeckeWeight χ hχ).restrictAway
        (𝔫.support : Set (HeightOneSpectrum (𝓞 K))) 𝔫.support.finite_toSet =
      η.toUnitaryIdealWeight.restrictAway
        (𝔫.support : Set (HeightOneSpectrum (𝓞 K))) 𝔫.support.finite_toSet := by
    refine Subtype.ext (MultiplicativeIdealWeight.ext_heightOneSpectrum fun v ↦ ?_)
    rw [UnitaryIdealWeight.val_restrictAway, UnitaryIdealWeight.val_restrictAway,
      MultiplicativeIdealWeight.restrictAway_apply, MultiplicativeIdealWeight.restrictAway_apply]
    by_cases hv : v ∈ 𝔫.support
    · have hnp : ¬ Ideal.IsPrimeTo v.asIdeal (𝔫.support : Set (HeightOneSpectrum (𝓞 K))) :=
        fun hp ↦ (Ideal.isPrimeTo_asIdeal_iff.mp hp) (Finset.mem_coe.mpr hv)
      rw [if_neg hnp, if_neg hnp]
    · have hp : Ideal.IsPrimeTo v.asIdeal (𝔫.support : Set (HeightOneSpectrum (𝓞 K))) :=
        Ideal.isPrimeTo_asIdeal_iff.mpr fun h ↦ hv (Finset.mem_coe.mp h)
      have hvq : ¬ v.asIdeal ∣ 𝔫.finitePart := (𝔫.mem_support_iff v).not.mp hv
      have hvf : ¬ v.asIdeal ∣ χ.finiteConductor := fun h ↦ hvq (h.trans hcond)
      obtain ⟨u, hu⟩ := TauCeti.exists_isUniformizer (v.adicCompletion K)
      have hu' := v.isUniformizer_iff_valued_eq_exp_neg_one.mp hu
      rw [if_pos hp, if_pos hp, val_unitaryHeckeWeight,
        heckeMultiplicativeWeight_apply_prime _ hvf u hu', hfc,
        HeckeCharacter.finiteComponent_ofRayClassCharacter_of_isUniformizer η hv hu,
        RayClassCharacter.val_toUnitaryIdealWeight,
        RayClassCharacter.toMultiplicativeIdealWeight_apply_of_isPrimeTo η hp]
  -- the continuation
  set Eχ := eulerCorrection (unitaryHeckeWeight χ hχ) 𝔫.support with hEχ
  set Eη := eulerCorrection η.toUnitaryIdealWeight 𝔫.support with hEη
  have hEχd : Differentiable ℂ Eχ := differentiable_eulerCorrection_weight _ _
  have hEηd : Differentiable ℂ Eη := differentiable_eulerCorrection_weight _ _
  have hEχ0 : ∀ s : ℂ, 0 < s.re → Eχ s ≠ 0 := fun s hs ↦ eulerCorrection_ne_zero _ _ hs
  have hEη0 : ∀ s : ℂ, 0 < s.re → Eη s ≠ 0 := fun s hs ↦ eulerCorrection_ne_zero _ _ hs
  have hLd : Differentiable ℂ (heckeLFunctionC η) := differentiable_heckeLFunctionC hη1
  have hFan : AnalyticOnNhd ℂ (fun s : ℂ ↦ heckeLFunctionC η s * Eη s / Eχ s)
      {s : ℂ | 0 < s.re} := fun s hs ↦
    (((hLd.analyticAt s).mul (hEηd.analyticAt s)).div (hEχd.analyticAt s) (hEχ0 s hs))
  have hFeq : Set.EqOn (fun s : ℂ ↦ heckeLFunctionC η s * Eη s / Eχ s)
      (LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction))
      {s : ℂ | 1 < s.re} := by
    intro s hs
    have hs' : 1 < s.re := hs
    have hs0 : 0 < s.re := by linarith
    show heckeLFunctionC η s * Eη s / Eχ s = _
    rw [div_eq_iff (hEχ0 s hs0), heckeLFunctionC_eq_LSeries η hs', hEη, hEχ,
      ← LSeries_restrictAway_eq_mul_eulerCorrection η.toUnitaryIdealWeight 𝔫.support hs',
      ← LSeries_restrictAway_eq_mul_eulerCorrection (unitaryHeckeWeight χ hχ) 𝔫.support hs', hres]
  have havg := heckeAvgImShift_eq_zero_of_mul_self hsq
  have hΞ : ∀ z : ℂ, 0 < z.re → heckeXi χ z = z * (z - 1) *
      (heckeGammaFactor (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ) z *
        (heckeLFunctionC η z * Eη z / Eχ z)) := fun z hz ↦
    heckeXi_eq_of_continuation hχ havg hFan hFeq hz
  have hΞ1 : heckeXi χ 1 = 0 := by
    rw [hΞ 1 (by simp), sub_self, mul_zero, zero_mul]
  have hΞ0 : heckeXi χ 0 = 0 := by
    obtain ⟨ε, hε⟩ := heckeXiFE_of_dualClassFE hχ havg (heckeDualClassFE hχ havg)
    have h := hε 1
    rw [sub_self, map_one, hΞ1, map_zero, mul_zero] at h
    exact h
  -- the zero of the card is a zero of `Ξ`
  have hd := standardL_heckeCard_of_ne_normPow hχ (ne_normPow_of_mul_self hsq hne)
  have hcomp : (heckeCard χ hχ).completed (β : ℂ) = 0 := by
    have he : (heckeCard χ hχ).entireCompletion (β : ℂ) = (heckeCard χ hχ).completed (β : ℂ) := by
      rw [hd.mero.entireCompletion_eq rfl, AnalyticLFunctionData.polarPolynomial_eval]
      simp [heckeCard, cardData]
    rw [← he]; exact hz
  have hcc : (heckeCard χ hχ).completed (β : ℂ) =
      cardCompleted (heckeXi χ) (heckeCondNat χ)
        (Fintype.card {w : InfinitePlace K // w.IsComplex}) (heckeC0 χ) 0 (β : ℂ) := by
    unfold heckeCard cardData
    rw [heckeNormalize_eq_of_mul_self hsq, havg]
  rw [hcc] at hcomp
  simp only [cardCompleted, Complex.ofReal_zero, mul_zero, add_zero] at hcomp
  have hN0 : (((heckeCondNat χ : ℕ+) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (PNat.ne_zero _)
  have hdz : divZeroOne (heckeXi χ) (β : ℂ) = 0 := by
    rcases mul_eq_zero.mp hcomp with h1 | h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · exact absurd h2 (cpow_ne_zero' hN0 _)
      · exact absurd h2 (inv_ne_zero (heckeC0_ne_zero χ))
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · exact absurd h2 (cpow_ne_zero' two_ne_zero _)
      · exact h2
  have hβre : 0 < ((β : ℂ)).re := by rw [Complex.ofReal_re]; exact hβ0
  have hXi : heckeXi χ (β : ℂ) = 0 := by
    rw [← mul_divZeroOne hΞ0 hΞ1 (β : ℂ), hdz, mul_zero]
  rw [hΞ (β : ℂ) hβre] at hXi
  have hb0 : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ0.ne'
  have hb1 : (β : ℂ) - 1 ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast hβ1.ne
  have hγ := heckeGammaFactor_ne_zero_of_re_pos (heckeRealParity χ) (heckeComplexFreq χ)
    (heckeImagExp χ) hβre
  rcases mul_eq_zero.mp hXi with h1 | h1
  · exact absurd h1 (mul_ne_zero hb0 hb1)
  · rcases mul_eq_zero.mp h1 with h2 | h2
    · exact absurd h2 hγ
    · rcases div_eq_zero_iff.mp h2 with h3 | h3
      · rcases mul_eq_zero.mp h3 with h4 | h4
        · exact h4
        · exact absurd h4 (hEη0 _ hβre)
      · exact absurd h3 (hEχ0 _ hβre)

/-- **Siegel's theorem at card level.** -/
theorem heckeCardSiegel (hS : RayClassSiegel) : HeckeCardSiegel := by
  intro K _ _
  have hn : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hex : ∀ ε : ℝ, 0 < ε → ∃ c > (0 : ℝ), ∀ (𝔪 : Modulus K) (χ : RayClassCharacter 𝔪),
      χ ≠ 1 → χ ^ 2 = 1 → ∀ β : ℝ, 1 - c * modNorm 𝔪 ^ (-(ε / (Module.finrank ℚ K : ℝ))) < β →
        β < 1 → heckeLFunctionC χ β ≠ 0 := fun ε hε ↦
    hS K (div_pos hε hn)
  refine ⟨fun ε ↦ if h : 0 < ε then Classical.choose (hex ε h) else 1, fun ε hε ↦ ?_,
    fun χ hχ hsq hne q _ hcond ε hε β hz ↦ ?_⟩
  · simp only [dif_pos hε]
    exact (Classical.choose_spec (hex ε hε)).1
  · simp only [dif_pos hε]
    have hc := (Classical.choose_spec (hex ε hε)).2
    obtain ⟨𝔫, η, hmN, hη1, hη2, hzero⟩ := exists_rayClass_zero hχ hsq hne hcond
    have hd := standardL_heckeCard_of_ne_normPow hχ (ne_normPow_of_mul_self hsq hne)
    have hre := hd.re_mem_Ioo hz
    rw [Complex.ofReal_re] at hre
    have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg _
    have hpow : modNorm 𝔫 ^ (-(ε / (Module.finrank ℚ K : ℝ))) = (q : ℝ) ^ (-ε) := by
      rw [hmN, ← Real.rpow_natCast, ← Real.rpow_mul hq0]
      congr 1
      field_simp
    by_contra hlt
    rw [not_le] at hlt
    refine hc 𝔫 η hη1 hη2 β ?_ hre.2 (hzero β hre.1 hre.2 hz)
    rw [hpow]
    exact hlt

/-- **`GrossenCards` from a card of `ζ_K`.** -/
theorem grossenCards_of_zetaCard (hS : RayClassSiegel)
    (hZ : ∀ (K : Type) [Field K] [NumberField K],
      ∃ (D : ℝ) (w₀ : UnitaryIdealWeight K) (d₀ : AnalyticLFunctionData), ZetaCard w₀ d₀ D) :
    GrossenCards :=
  grossenCards_of_zetaCard_siegel hZ (heckeCardSiegel hS)

end

end ManinKP.Kai
