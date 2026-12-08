module

public import Mathproof.Manin72Full.Kai.GrossenLGaussNorm

@[expose] public section

/-!
# Grössencharacter functional equation, step 6: the root-number numerator  (lane F15)

For a normalised unitary Hecke character `χ` (`χ.shift = 0`, `heckeAvgImShift χ = 0`) with finite
conductor `𝔣` and infinity type `(p, m, v)`, put, for `y ∈ (𝔣𝔡)⁻¹`, `y ≠ 0`,

`W(y) = g(y) · λ̄(y)`,  `g(y) = gaussSum (heckeFiniteMulChar χ) (traceAddChar 𝔣 y)`,
`λ̄ = archChar p (-m) (-v) ∘ σ` (the conjugate infinity type).

* `finiteCondWeightRing_mul_archChar_eq_idealCharacter`: for `a ∈ 𝓞 K` prime to `𝔣`,
  `χ_f(a) · λ(a) = χ((a))` (`χ.idealCharacter` of the principal ideal);
* `heckeGaussTwist_mul`: `W(a y) = conj (χ_f(a) λ(a)) · W(y)`;
* `heckeGaussTwist_ratio`: if `b y = a y₀` then `conj (χ_f(b) λ(b)) · W(y) = conj (χ_f(a) λ(a)) · W(y₀)`,
  so `W(y) · χ((y)𝔣𝔡)` does not depend on `y` (class independence of the root number);
* `norm_heckeGaussTwist_sq`: `‖W(y)‖² = N𝔣` when `(y)𝔣𝔡` is integral and prime to `𝔣`.
-/

open Complex IsDedekindDomain NumberField NumberField.InfinitePlace
  NumberField.InfinitePlace.Completion NumberField.mixedEmbedding
  NumberField.Units Set Submodule
  TauCeti TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
  TauCeti.NumberField.mixedEmbedding TauCeti.LFunctions Topology
open scoped BigOperators ComplexConjugate NumberField nonZeroDivisors

namespace ManinKP.Kai

noncomputable section

attribute [local instance] Classical.propDecidable

variable {K : Type*} [Field K] [NumberField K]

/-- The infinity type of a normalised unitary Hecke character is multiplicative on `Kˣ`. -/
theorem archChar_mixedEmbedding_mul {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (havg : heckeAvgImShift χ = 0) (x y : Kˣ) :
    archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
        (mixedEmbedding K ((x * y : Kˣ) : K)) =
      archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
          (mixedEmbedding K (x : K)) *
        archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
          (mixedEmbedding K (y : K)) := by
  rw [← prod_infiniteComponent_inv_eq_archChar hχ havg (x * y),
    ← prod_infiniteComponent_inv_eq_archChar hχ havg x,
    ← prod_infiniteComponent_inv_eq_archChar hχ havg y,
    ← Units.val_mul, ← mul_inv, ← Finset.prod_mul_distrib]
  congr 2
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  rw [← map_mul, ← map_mul]

/-- The infinity type has absolute value `1` on `Kˣ`. -/
theorem norm_archChar_mixedEmbedding {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (havg : heckeAvgImShift χ = 0) (x : Kˣ) :
    ‖archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
        (mixedEmbedding K (x : K))‖ = 1 := by
  rw [← prod_infiniteComponent_inv_eq_archChar hχ havg x, Units.val_inv_eq_inv_val, norm_inv,
    Units.coe_prod, norm_prod, Finset.prod_eq_one, inv_one]
  intro w _
  rw [HeckeCharacter.infiniteComponent_apply, HeckeCharacter.norm_apply_eq_rpow_shift, hχ,
    Real.rpow_zero]

theorem norm_archChar_neg_mixedEmbedding {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (havg : heckeAvgImShift χ = 0) (x : Kˣ) :
    ‖archChar (heckeRealParity χ) (-heckeComplexFreq χ) (-heckeImagExp χ)
        (mixedEmbedding K (x : K))‖ = 1 :=
  (congrArg norm (conj_archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
    (mixedEmbedding K (x : K)))).symm.trans
    ((RCLike.norm_conj _).trans (norm_archChar_mixedEmbedding hχ havg x))

/-- The finite part takes values of absolute value `1` or `0`: `conj χ_f(a) = χ_f(a)⁻¹`. -/
theorem conj_finiteCondWeightRing (χ : HeckeCharacter K) (a : 𝓞 K) :
    conj (finiteCondWeightRing χ a) = (finiteCondWeightRing χ a)⁻¹ := by
  have : Finite (𝓞 K ⧸ χ.finiteConductor) :=
    Ring.HasFiniteQuotients.finiteQuotient χ.finiteConductor_ne_bot
  rw [starRingEnd_apply, ← heckeFiniteMulChar_mk, MulChar.star_apply',
    MulChar.inv_apply_eq_inv']

theorem finiteCondWeightRing_ne_zero (χ : HeckeCharacter K) {a : 𝓞 K}
    (hcop : ∀ v ∈ (finiteConductorModulus χ).support, a ∉ v.asIdeal) :
    finiteCondWeightRing χ a ≠ 0 := by
  rw [← heckeFiniteMulChar_mk]
  exact (((isUnit_mk_finiteConductor_iff χ a).mpr hcop).map (heckeFiniteMulChar χ)).ne_zero

/-- **Finite part times infinity type is the ideal character**: for `a ∈ 𝓞 K` prime to the
conductor, `χ_f(a) · λ(a) = χ((a))`. -/
theorem finiteCondWeightRing_mul_archChar_eq_idealCharacter {χ : HeckeCharacter K}
    (hχ : χ.shift = 0) (havg : heckeAvgImShift χ = 0) {a : 𝓞 K} (ha0 : a ≠ 0)
    (hcop : ∀ v ∈ (finiteConductorModulus χ).support, a ∉ v.asIdeal)
    (aK : Kˣ) (haK : (aK : K) = algebraMap (𝓞 K) K a)
    (hx : toPrincipalIdeal (𝓞 K) K aK ∈ idealsPrimeTo (finiteConductorModulus χ)) :
    finiteCondWeightRing χ a *
        archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
          (mixedEmbedding K (aK : K)) =
      (χ.idealCharacter ⟨toPrincipalIdeal (𝓞 K) K aK, hx⟩ : ℂ) := by
  have haK' : aK = Units.mk0 ((a : 𝓞 K) : K) (by exact_mod_cast ha0) := Units.ext haK
  subst haK'
  rw [finiteCondWeightRing_apply_of_ne_zero χ ha0 hcop,
    ← prod_infiniteComponent_inv_eq_archChar hχ havg _, ← Units.val_mul,
    ← idealCharacter_apply_toPrincipalIdeal_general χ _ hx]

theorem twist_aux {G1 G0 A1 Aa A0 c : ℂ} (hG : c * G1 = G0) (hc0 : c ≠ 0)
    (hcc : conj c = c⁻¹) (hA : A1 = conj Aa * A0) :
    G1 * A1 = conj (c * Aa) * (G0 * A0) := by
  rw [hA, map_mul, hcc, ← hG]
  field_simp

/-- **Transformation law of the twisted Gauss sum** `W(y) = g(y) · λ̄(y)`:
`W(a y) = conj (χ_f(a) λ(a)) · W(y)` for `a ∈ 𝓞 K` prime to the conductor. -/
theorem heckeGaussTwist_mul {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (havg : heckeAvgImShift χ = 0) [Fintype (𝓞 K ⧸ χ.finiteConductor)] {a : 𝓞 K}
    (hcop : ∀ v ∈ (finiteConductorModulus χ).support, a ∉ v.asIdeal)
    (aK : Kˣ) (y : Kˣ)
    (hy : (y : K) ∈ FractionalIdeal.dual ℤ ℚ (χ.finiteConductor : FractionalIdeal (𝓞 K)⁰ K)) :
    gaussSum (heckeFiniteMulChar χ)
          (traceAddChar χ.finiteConductor (algebraMap (𝓞 K) K a * (y : K))
            (algebraMap_mul_mem_dual hy a)) *
        archChar (heckeRealParity χ) (-heckeComplexFreq χ) (-heckeImagExp χ)
          (mixedEmbedding K ((aK * y : Kˣ) : K)) =
      conj (finiteCondWeightRing χ a *
          archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
            (mixedEmbedding K (aK : K))) *
        (gaussSum (heckeFiniteMulChar χ) (traceAddChar χ.finiteConductor (y : K) hy) *
          archChar (heckeRealParity χ) (-heckeComplexFreq χ) (-heckeImagExp χ)
            (mixedEmbedding K (y : K))) := by
  have hA : archChar (heckeRealParity χ) (-heckeComplexFreq χ) (-heckeImagExp χ)
        (mixedEmbedding K ((aK * y : Kˣ) : K)) =
      conj (archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
          (mixedEmbedding K (aK : K))) *
        archChar (heckeRealParity χ) (-heckeComplexFreq χ) (-heckeImagExp χ)
          (mixedEmbedding K (y : K)) := by
    calc archChar (heckeRealParity χ) (-heckeComplexFreq χ) (-heckeImagExp χ)
          (mixedEmbedding K ((aK * y : Kˣ) : K))
        = conj (archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
            (mixedEmbedding K ((aK * y : Kˣ) : K))) := (conj_archChar _ _ _ _).symm
      _ = conj (archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
            (mixedEmbedding K (aK : K))) *
          conj (archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
            (mixedEmbedding K (y : K))) := by
          rw [archChar_mixedEmbedding_mul hχ havg aK y, map_mul]
      _ = conj (archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
            (mixedEmbedding K (aK : K))) *
          archChar (heckeRealParity χ) (-heckeComplexFreq χ) (-heckeImagExp χ)
            (mixedEmbedding K (y : K)) :=
          congrArg₂ (· * ·) rfl (conj_archChar _ _ _ _)
  exact twist_aux (gaussSum_heckeFiniteMulChar_mul χ hy hcop)
    (finiteCondWeightRing_ne_zero χ hcop) (conj_finiteCondWeightRing χ a) hA

/-- **Class independence.**  If `b y = a y₀` with `a, b ∈ 𝓞 K` prime to the conductor, then
`conj (χ_f(b) λ(b)) · W(y) = conj (χ_f(a) λ(a)) · W(y₀)`. -/
theorem heckeGaussTwist_ratio {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (havg : heckeAvgImShift χ = 0) [Fintype (𝓞 K ⧸ χ.finiteConductor)] {a b : 𝓞 K}
    (ha : ∀ v ∈ (finiteConductorModulus χ).support, a ∉ v.asIdeal)
    (hb : ∀ v ∈ (finiteConductorModulus χ).support, b ∉ v.asIdeal)
    (aK bK : Kˣ) (haK : (aK : K) = algebraMap (𝓞 K) K a) (hbK : (bK : K) = algebraMap (𝓞 K) K b)
    (y y₀ : Kˣ)
    (hy : (y : K) ∈ FractionalIdeal.dual ℤ ℚ (χ.finiteConductor : FractionalIdeal (𝓞 K)⁰ K))
    (hy₀ : (y₀ : K) ∈ FractionalIdeal.dual ℤ ℚ (χ.finiteConductor : FractionalIdeal (𝓞 K)⁰ K))
    (h : bK * y = aK * y₀) :
    conj (finiteCondWeightRing χ b *
          archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
            (mixedEmbedding K (bK : K))) *
        (gaussSum (heckeFiniteMulChar χ) (traceAddChar χ.finiteConductor (y : K) hy) *
          archChar (heckeRealParity χ) (-heckeComplexFreq χ) (-heckeImagExp χ)
            (mixedEmbedding K (y : K))) =
      conj (finiteCondWeightRing χ a *
          archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
            (mixedEmbedding K (aK : K))) *
        (gaussSum (heckeFiniteMulChar χ) (traceAddChar χ.finiteConductor (y₀ : K) hy₀) *
          archChar (heckeRealParity χ) (-heckeComplexFreq χ) (-heckeImagExp χ)
            (mixedEmbedding K (y₀ : K))) := by
  have hK : algebraMap (𝓞 K) K b * (y : K) = algebraMap (𝓞 K) K a * (y₀ : K) := by
    rw [← hbK, ← haK, ← Units.val_mul, ← Units.val_mul, h]
  refine (heckeGaussTwist_mul hχ havg hb bK y hy).symm.trans
    (Eq.trans ?_ (heckeGaussTwist_mul hχ havg ha aK y₀ hy₀))
  rw [traceAddChar_congr hK _ (algebraMap_mul_mem_dual hy₀ a), h]

/-- **Absolute value of the twisted Gauss sum**: `‖g(y) · λ̄(y)‖² = N𝔣` when `(y)𝔣𝔡` is an
integral ideal prime to `𝔣`. -/
theorem norm_heckeGaussTwist_sq {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (havg : heckeAvgImShift χ = 0) [Fintype (𝓞 K ⧸ χ.finiteConductor)] (y : Kˣ)
    (hy : (y : K) ∈ FractionalIdeal.dual ℤ ℚ (χ.finiteConductor : FractionalIdeal (𝓞 K)⁰ K))
    {𝔟 : Ideal (𝓞 K)} (hcop : 𝔟 ⊔ χ.finiteConductor = ⊤)
    (heq : FractionalIdeal.spanSingleton (𝓞 K)⁰ (y : K) *
        (χ.finiteConductor : FractionalIdeal (𝓞 K)⁰ K) *
        (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) = (𝔟 : FractionalIdeal (𝓞 K)⁰ K)) :
    ‖gaussSum (heckeFiniteMulChar χ) (traceAddChar χ.finiteConductor (y : K) hy) *
        archChar (heckeRealParity χ) (-heckeComplexFreq χ) (-heckeImagExp χ)
          (mixedEmbedding K (y : K))‖ ^ 2 = (Ideal.absNorm χ.finiteConductor : ℝ) := by
  rw [norm_mul, norm_archChar_neg_mixedEmbedding hχ havg y, mul_one]
  exact norm_gaussSum_traceAddChar_sq χ hy hcop heq

end

end ManinKP.Kai
