module

public import Mathproof.Manin72Full.Kai.GrossenLGaussW
public import Mathproof.Manin72Full.Kai.GrossenLClassFE
public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.RayClassTheta
import all PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.RayClassTheta

import all Mathlib.Data.Real.Basic
import all Mathlib.Data.Complex.Basic
import all PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.UnitaryHeckeWeight
import all PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.GrossencharacterMellin
@[expose] public section

/-!
# Grössencharacter functional equation, step C2: the per-class dual identity  (lane F15)

`heckeDualClassFE`: `HeckeDualClassFE χ hχ` (F16's hypothesis Prop, `GrossenLClassFE.lean`) for
every normalised unitary Hecke character (`χ.shift = 0`, `heckeAvgImShift χ = 0`).

Route (F16 HANDOFF, steps 1-4).  For a class representative `J` prime to `𝔣` and `n ≠ 0` with
`n ∈ J𝔣𝔡`, let `J' = n (J𝔣𝔡)⁻¹`.  Then `(J𝔣)^∨ = n⁻¹ J'`, so F9's dual unfolding applies with
`r = 1/n`; F15's G3 turns each summand into `heckeGaussW χ · conj χ(𝔟)` with `(b) = J' 𝔟`; the
sum over `b ∈ J'` modulo units is `w · N(J')^{-s} · conj L_{[J']⁻¹}(conj s)` (the unfolding blocks
of F16's `heckeClass_unfold`, i.e. PaperLib's, with conjugated weights); and
`N(J) N(J') N𝔣 |d_K| = n^{[K:ℚ]}`, `archNorm = 16^{r₂} n^{-2[K:ℚ]}`, `covol σ(J𝔣) = N(J) N𝔣 2^{-r₂} √|d_K|`
give the base `(|d_K| N𝔣)^s 4^{-r₂ s}`.  One `n` is used for all classes, so the constant
`heckeDualConst χ n` is class independent.  The permutation is `σ c = c⁻¹ [𝔣][𝔡]`.
-/

open Complex Filter IsDedekindDomain MeasureTheory NumberField NumberField.InfinitePlace
  NumberField.InfinitePlace.Completion NumberField.mixedEmbedding
  NumberField.mixedEmbedding.fundamentalCone NumberField.Units Set Submodule
  TauCeti TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
  TauCeti.NumberField.mixedEmbedding TauCeti.LFunctions Topology
open scoped BigOperators ComplexConjugate NumberField Pointwise nonZeroDivisors

namespace ManinKP.Kai

noncomputable section

attribute [local instance] Classical.propDecidable

variable {K : Type*} [Field K] [NumberField K]

/-! ### Complex power bookkeeping -/

theorem ofReal_cpow_eq_exp {x : ℝ} (hx : 0 < x) (z : ℂ) :
    (x : ℂ) ^ z = Complex.exp ((Real.log x : ℂ) * z) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'), Complex.ofReal_log hx.le]

theorem cpow_bookkeeping {a b C t q : ℝ} (r : ℕ) (ha : 0 < a) (hb : 0 < b) (hC : 0 < C)
    (ht : 0 < t) (hq : 0 < q) (habC : a * b * C = t) (hqt : q * t ^ 2 = 16 ^ r) (s : ℂ) :
    (a : ℂ) ^ (-s) * (b : ℂ) ^ (-s) * (q : ℂ) ^ (-(s / 2)) =
      (C : ℂ) ^ s * (2 : ℂ) ^ (-(2 * (r : ℂ) * s)) := by
  have hl1 : Real.log a + Real.log b + Real.log C = Real.log t := by
    rw [← habC, Real.log_mul (mul_pos ha hb).ne' hC.ne', Real.log_mul ha.ne' hb.ne']
  have h16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    norm_num
  have hl2 : Real.log q + 2 * Real.log t = 4 * r * Real.log 2 := by
    have h := congrArg Real.log hqt
    rw [Real.log_mul hq.ne' (pow_pos ht 2).ne', Real.log_pow, Real.log_pow, h16] at h
    push_cast at h
    linear_combination h
  have h2c : ((2 : ℝ) : ℂ) = 2 := by norm_num
  have h2 := ofReal_cpow_eq_exp (x := 2) two_pos (-(2 * (r : ℂ) * s))
  rw [h2c] at h2
  rw [h2, ofReal_cpow_eq_exp ha, ofReal_cpow_eq_exp hb, ofReal_cpow_eq_exp hq,
    ofReal_cpow_eq_exp hC, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have e1 : (Real.log a : ℂ) + Real.log b + Real.log C = Real.log t := by exact_mod_cast hl1
  have e2 : (Real.log q : ℂ) + 2 * Real.log t = 4 * r * Real.log 2 := by exact_mod_cast hl2
  linear_combination (-s) * e1 - (s / 2) * e2

theorem inv_aux {a b : ℂ} (ha : a ≠ 0) : a * (a * b)⁻¹ = b⁻¹ := by
  rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]

theorem assemble_aux {k NJ1 NJ NJs covInv I' dT aN γ Sg W w NJ's cL A₀inv B : ℂ}
    (hSig : k * Sg = W * w * NJ's * cL) (hN1 : NJ1 = NJ * NJs) (hcov : NJ * covInv = A₀inv)
    (hbk : NJs * NJ's * aN = B) :
    k * NJ1 * (covInv * I' * (dT * aN) * (γ * Sg)) = W * I' * dT * A₀inv * B * (w * γ * cL) := by
  rw [hN1, ← hbk, ← hcov]
  linear_combination (NJ * NJs * covInv * I' * dT * aN * γ) * hSig

/-! ### The dual of `I` when `J' · I𝔡 = (n)` -/

theorem dual_eq_of_mul_eq {I J' : Ideal (𝓞 K)} (hI : I ≠ ⊥) {n : ℕ} (hn : n ≠ 0)
    (h : J' * (I * differentIdeal ℤ (𝓞 K)) = Ideal.span {(n : 𝓞 K)}) :
    ((J' : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 ∧
      (J' : FractionalIdeal (𝓞 K)⁰ K) * ((I : FractionalIdeal (𝓞 K)⁰ K) *
        (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K)) =
          FractionalIdeal.spanSingleton (𝓞 K)⁰ (n : K) ∧
      FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 K)⁰ K) =
        (J' : FractionalIdeal (𝓞 K)⁰ K) * FractionalIdeal.spanSingleton (𝓞 K)⁰ ((n : K)⁻¹) := by
  have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hA : ((I : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr hI
  have hD : ((differentIdeal ℤ (𝓞 K) : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 K))
  have hfrac : (J' : FractionalIdeal (𝓞 K)⁰ K) * ((I : FractionalIdeal (𝓞 K)⁰ K) *
      (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K)) =
        FractionalIdeal.spanSingleton (𝓞 K)⁰ (n : K) := by
    rw [← FractionalIdeal.coeIdeal_mul, ← FractionalIdeal.coeIdeal_mul, h,
      FractionalIdeal.coeIdeal_span_singleton, map_natCast]
  have hJf : ((J' : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := fun h0 ↦
    FractionalIdeal.spanSingleton_ne_zero_iff.mpr hnK (by rw [← hfrac, h0, zero_mul])
  refine ⟨hJf, hfrac, ?_⟩
  have hd1 : FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) =
      ((differentIdeal ℤ (𝓞 K) : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)⁻¹ := by
    rw [coeIdeal_differentIdeal ℤ ℚ K (𝓞 K), inv_inv]
  rw [FractionalIdeal.dual_eq_mul_inv ℤ ℚ (I : FractionalIdeal (𝓞 K)⁰ K), hd1, map_inv₀, ← hfrac,
    eq_comm, mul_inv_eq_iff_eq_mul₀ (mul_ne_zero hJf (mul_ne_zero hA hD))]
  have hring : ((differentIdeal ℤ (𝓞 K) : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)⁻¹ *
      ((I : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)⁻¹ *
      ((J' : FractionalIdeal (𝓞 K)⁰ K) * ((I : FractionalIdeal (𝓞 K)⁰ K) *
        (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K))) =
      (J' : FractionalIdeal (𝓞 K)⁰ K) *
        (((I : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) *
          ((I : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)⁻¹) *
        (((differentIdeal ℤ (𝓞 K) : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) *
          ((differentIdeal ℤ (𝓞 K) : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)⁻¹) := by
    ring
  rw [hring, mul_inv_cancel₀ hA, mul_inv_cancel₀ hD, mul_one, mul_one]

/-- If `J' · I𝔡 = (n)` then `I^∨ = n⁻¹ J'`. -/
theorem mem_dual_iff_of_mul_eq {I J' : Ideal (𝓞 K)} (hI : I ≠ ⊥) {n : ℕ} (hn : n ≠ 0)
    (h : J' * (I * differentIdeal ℤ (𝓞 K)) = Ideal.span {(n : 𝓞 K)}) (y : K) :
    y ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 K)⁰ K) ↔
      ∃ b ∈ J', (b : K) = (n : K) * y := by
  have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [(dual_eq_of_mul_eq hI hn h).2.2]
  constructor
  · intro hy
    have h1 := FractionalIdeal.mul_mem_mul hy (FractionalIdeal.mem_spanSingleton_self (𝓞 K)⁰ (n : K))
    rw [mul_assoc, ← map_mul, inv_mul_cancel₀ hnK, map_one, mul_one] at h1
    obtain ⟨b, hb, hbe⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 K)⁰).mp h1
    exact ⟨b, hb, hbe.trans (mul_comm _ _)⟩
  · rintro ⟨b, hb, hbe⟩
    have h1 := FractionalIdeal.mul_mem_mul ((FractionalIdeal.mem_coeIdeal (𝓞 K)⁰).mpr ⟨b, hb, rfl⟩)
      (FractionalIdeal.mem_spanSingleton_self (𝓞 K)⁰ ((n : K)⁻¹))
    have hy : y = algebraMap (𝓞 K) K b * (n : K)⁻¹ := by
      rw [show algebraMap (𝓞 K) K b = (n : K) * y from hbe]
      field_simp
    rw [hy]
    exact h1

/-- If `J' · I𝔡 = (n)` and `(b) = J' 𝔟` then `(b/n) · I𝔡 = 𝔟`. -/
theorem spanSingleton_div_mul_eq {I J' 𝔟 : Ideal (𝓞 K)} (hI : I ≠ ⊥) {n : ℕ} (hn : n ≠ 0)
    (h : J' * (I * differentIdeal ℤ (𝓞 K)) = Ideal.span {(n : 𝓞 K)}) {b : 𝓞 K}
    (hb : Ideal.span {b} = J' * 𝔟) :
    FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K b / (n : K)) *
        (I : FractionalIdeal (𝓞 K)⁰ K) *
        (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) = (𝔟 : FractionalIdeal (𝓞 K)⁰ K) := by
  have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn
  obtain ⟨hJf, hfrac, -⟩ := dual_eq_of_mul_eq hI hn h
  refine mul_left_cancel₀ hJf ?_
  calc (J' : FractionalIdeal (𝓞 K)⁰ K) *
        (FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K b / (n : K)) *
          (I : FractionalIdeal (𝓞 K)⁰ K) *
          (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K))
      = FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K b / (n : K)) *
          ((J' : FractionalIdeal (𝓞 K)⁰ K) * ((I : FractionalIdeal (𝓞 K)⁰ K) *
            (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K))) := by ring
    _ = FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K b) := by
        rw [hfrac, ← map_mul, div_mul_cancel₀ _ hnK]
    _ = (J' : FractionalIdeal (𝓞 K)⁰ K) * (𝔟 : FractionalIdeal (𝓞 K)⁰ K) := by
        rw [← FractionalIdeal.coeIdeal_span_singleton, hb, FractionalIdeal.coeIdeal_mul]

/-! ### The sum over `J'` modulo units with conjugated weights -/

/-- If every summand `T a`, `a ↔ b ∈ J'` with `(b) = J' 𝔟`, is `W · conj χ(𝔟)`, then
`Σ_a T a · N(a)^{-s} = W · w · N(J')^{-s} · conj L_{c'}(conj s)`, `c' = [J']⁻¹`.
(The unfolding blocks of `heckeClass_unfold`, with conjugated weights.) -/
theorem tsum_idealSet_conj_weight {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (J' : (Ideal (𝓞 K))⁰) (c' : ClassGroup (𝓞 K)) (hc' : ClassGroup.mk0 J' = c'⁻¹) {s : ℂ}
    (hs : 1 < s.re) (T : idealSet K J' → ℂ) (W : ℂ)
    (hT : ∀ (a : idealSet K J') (b : 𝓞 K) (𝔟 : Ideal (𝓞 K)),
      mixedEmbedding K (b : K) = a.1 → b ≠ 0 → Ideal.span {b} = (J' : Ideal (𝓞 K)) * 𝔟 →
      T a = W * conj (heckeMultiplicativeWeight χ 𝔟)) :
    (∑' a : idealSet K J', T a * ((mixedEmbedding.norm a.1 : ℝ) : ℂ) ^ (-s)) =
      W * (torsionOrder K : ℂ) * (Ideal.absNorm (J' : Ideal (𝓞 K)) : ℂ) ^ (-s) *
        conj (heckeClassL χ hχ c' (conj s)) := by
  have hclass_iff (𝔟 : (Ideal (𝓞 K))⁰) :
      ClassGroup.mk0 𝔟 = c' ↔ IsPrincipal ((𝔟 : Ideal (𝓞 K)) * (J' : Ideal (𝓞 K))) := by
    have h1 : ClassGroup.mk0 𝔟 = c' ↔ ClassGroup.mk0 (𝔟 * J') = 1 := by
      rw [map_mul, hc', mul_inv_eq_one]
    rw [h1, ClassGroup.mk0_eq_one_iff]
    rfl
  let e_dvd : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c'} ≃
      {I : (Ideal (𝓞 K))⁰ // (J' : Ideal (𝓞 K)) ∣ I ∧ IsPrincipal (I : Ideal (𝓞 K))} :=
    (Equiv.subtypeEquivRight hclass_iff).trans <|
      ((Equiv.dvd J').subtypeEquiv (q := fun I ↦ IsPrincipal (I.1 : Ideal (𝓞 K)))
        fun 𝔟 ↦ by rw [Equiv.dvd_apply, Submonoid.coe_mul, mul_comm]).trans <|
      (Equiv.subtypeSubtypeEquivSubtypeInter (fun I ↦ J' ∣ I)
        fun I : (Ideal (𝓞 K))⁰ ↦ IsPrincipal (I : Ideal (𝓞 K))).trans <|
      Equiv.subtypeEquivRight fun _ ↦ by rw [nonZeroDivisors_dvd_iff_dvd_coe]
  have he_val (𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c'}) :
      ((e_dvd 𝔟).1 : Ideal (𝓞 K)) = (J' : Ideal (𝓞 K)) * (𝔟 : Ideal (𝓞 K)) := rfl
  set G_I : {I : (Ideal (𝓞 K))⁰ // (J' : Ideal (𝓞 K)) ∣ I ∧ IsPrincipal (I : Ideal (𝓞 K))} →
      ℂ := fun I ↦
        conj ((unitaryHeckeWeight χ hχ).1
          (((e_dvd.symm I).1 : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K))) *
        (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-s)
  have hG (𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c'}) :
      G_I (e_dvd 𝔟) = (Ideal.absNorm (J' : Ideal (𝓞 K)) : ℂ) ^ (-s) *
        (conj ((unitaryHeckeWeight χ hχ).1 (𝔟 : Ideal (𝓞 K))) *
          (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s)) := by
    simp only [G_I, Equiv.symm_apply_apply, he_val, map_mul, Nat.cast_mul,
      Complex.natCast_mul_natCast_cpow]
    ring
  have hFn : Summable fun I ↦ ‖G_I I‖ := by
    refine (e_dvd.summable_iff).mp ?_
    have hbase :=
      ((summable_idealTerm_of_unitary_of_one_lt_re (unitaryHeckeWeight χ hχ) hs).norm).subtype
        (fun 𝔟 : (Ideal (𝓞 K))⁰ ↦ ClassGroup.mk0 𝔟 = c')
    have hbase' : Summable fun 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c'} ↦
        ‖(unitaryHeckeWeight χ hχ).1 (𝔟 : Ideal (𝓞 K)) *
          (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s)‖ := by
      refine hbase.congr fun 𝔟 ↦ ?_
      simp only [Function.comp_apply, idealTerm_def,
        UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
        MultiplicativeIdealWeight.toIdealArithmeticFunction_apply, Complex.cpow_neg,
        div_eq_mul_inv]
    refine (hbase'.mul_left ‖(Ideal.absNorm (J' : Ideal (𝓞 K)) : ℂ) ^ (-s)‖).congr fun 𝔟 ↦ ?_
    simp only [Function.comp_apply, hG, norm_mul, RCLike.norm_conj]
  have h1_sum : Summable fun _ : torsion K ↦ ‖(1 : ℂ)‖ := Summable.of_finite
  have hconj : conj (heckeClassL χ hχ c' (conj s)) =
      ∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = c'},
        conj ((unitaryHeckeWeight χ hχ).1 (𝔟 : Ideal (𝓞 K))) *
          (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s) := by
    rw [heckeClassL, ← Complex.conjCLE_apply, ContinuousLinearEquiv.map_tsum]
    refine tsum_congr fun 𝔟 ↦ ?_
    rw [Complex.conjCLE_apply, map_mul]
    congr 1
    have h := conj_natCast_cpow_conj (Ideal.absNorm (𝔟 : Ideal (𝓞 K))) (-s)
    rw [map_neg] at h
    exact h
  have htsum_dvd : (∑' I, G_I I) =
      (Ideal.absNorm (J' : Ideal (𝓞 K)) : ℂ) ^ (-s) * conj (heckeClassL χ hχ c' (conj s)) := by
    rw [hconj, ← e_dvd.tsum_eq, ← tsum_mul_left]
    exact tsum_congr fun 𝔟 ↦ hG 𝔟
  have hcongr : (∑' a : idealSet K J', T a * ((mixedEmbedding.norm a.1 : ℝ) : ℂ) ^ (-s)) =
      ∑' a : idealSet K J', W * (G_I (idealSetEquivPrincipal K J' a).1 * 1) := by
    refine tsum_congr fun a ↦ ?_
    set x0 : 𝓞 K := idealLatticePreimage J' ⟨a.1, a.2.2⟩
    have hx0 := idealLatticePreimage_spec J' ⟨a.1, a.2.2⟩
    have hI_eq : ((idealSetEquivPrincipal K J' a).1 : Ideal (𝓞 K)) = Ideal.span {x0} :=
      idealSetEquivPrincipal_apply_fst a hx0.2
    have hx0_ne : x0 ≠ 0 := by
      intro h0
      have hbot : ((idealSetEquivPrincipal K J' a).1 : Ideal (𝓞 K)) = ⊥ := by
        rw [hI_eq, h0, Ideal.span_singleton_eq_bot]
      exact nonZeroDivisors.ne_zero (idealSetEquivPrincipal K J' a).1.1.2 hbot
    have hsplit : ((idealSetEquivPrincipal K J' a).1 : Ideal (𝓞 K)) =
        (J' : Ideal (𝓞 K)) *
          (((e_dvd.symm (idealSetEquivPrincipal K J' a).1).1 : (Ideal (𝓞 K))⁰) :
            Ideal (𝓞 K)) := by
      have h := he_val (e_dvd.symm (idealSetEquivPrincipal K J' a).1)
      rwa [Equiv.apply_symm_apply] at h
    have hTa := hT a x0 _ hx0.2 hx0_ne (hI_eq.symm.trans hsplit)
    have hnorm : ((mixedEmbedding.norm a.1 : ℝ) : ℂ) =
        (Ideal.absNorm ((idealSetEquivPrincipal K J' a).1 : Ideal (𝓞 K)) : ℂ) := by
      rw [← absNorm_idealSetEquivPrincipal_fst a, Complex.ofReal_natCast]
    rw [hTa, hnorm, mul_assoc]
    exact congrArg (W * ·) (mul_one _).symm
  have htsum : (∑' a : idealSet K J', G_I (idealSetEquivPrincipal K J' a).1 * 1) =
      (torsionOrder K : ℂ) * ∑' I, G_I I := by
    rw [(idealSetEquivPrincipal K J').tsum_eq
      (fun q ↦ G_I q.1 * (1 : ℂ)), ← tsum_mul_tsum_of_summable_norm hFn h1_sum]
    rw [tsum_const, torsionOrder, nsmul_eq_mul, mul_one, mul_comm]
  rw [hcongr, tsum_mul_left, htsum, htsum_dvd]
  ring

/-! ### The per-class dual identity -/

/-- The class-independent constant of the dual identity (for the auxiliary integer `n`). -/
def heckeDualConst (χ : HeckeCharacter K) (n : ℕ) : ℂ :=
  heckeGaussW χ * (-Complex.I) ^ harmonicDeg (heckeRealParity χ) (heckeComplexFreq χ) *
    dualTwist (heckeRealParity χ) (heckeComplexFreq χ) (-heckeImagExp χ) (n : ℝ)⁻¹ *
    (((Ideal.absNorm χ.finiteConductor : ℝ) * (2⁻¹) ^ nrComplexPlaces K *
      √|(discr K : ℝ)| : ℝ) : ℂ)⁻¹

/-- **Per-class dual identity** for an arbitrary representative `J` prime to the conductor and
`J' = n (J𝔣𝔡)⁻¹`, `c' = [J']⁻¹`. -/
theorem heckeDualClass_unfold {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (havg : heckeAvgImShift χ = 0) (J : (Ideal (𝓞 K))⁰)
    (hJ : (finiteConductorModulus χ).IsCoprimeTo (J : Ideal (𝓞 K))) {n : ℕ} (hn : n ≠ 0)
    (J' : (Ideal (𝓞 K))⁰)
    (hJ'T : (J' : Ideal (𝓞 K)) * (((J : Ideal (𝓞 K)) * χ.finiteConductor) *
      differentIdeal ℤ (𝓞 K)) = Ideal.span {(n : 𝓞 K)})
    (c' : ClassGroup (𝓞 K)) (hc' : ClassGroup.mk0 J' = c'⁻¹) {s : ℂ} (hs : 1 < s.re) :
    heckeClassCoeff χ J hJ * ((Ideal.absNorm (J : Ideal (𝓞 K)) : ℂ) ^ (1 - s)) *
        mellin (fun u : ℝ ↦ (heckeFEPair χ J hJ).g u - (heckeFEPair χ J hJ).g₀) (s / 2) =
      heckeDualConst χ n * ((((heckeCondNat χ : ℕ+) : ℕ) : ℂ) ^ s *
          (2 : ℂ) ^ (-(2 * (Fintype.card {w : InfinitePlace K // w.IsComplex} : ℂ) * s))) *
        ((torsionOrder K : ℂ) *
          conj (heckeGammaFactor (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
            (conj s)) *
          conj (heckeClassL χ hχ c' (conj s))) := by
  let _ := heckeQuotFintype χ J hJ
  have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hJ𝔣 : (J : Ideal (𝓞 K)) * χ.finiteConductor ≠ ⊥ :=
    mul_ne_zero (nonZeroDivisors.ne_zero J.2) χ.finiteConductor_ne_bot
  have hv_sum : ∑ w : InfinitePlace K, (mult w : ℝ) * heckeImagExp χ w = 0 :=
    sum_mult_heckeImagExp_eq_zero χ
  have hD : IsUnitFundamentalDomain K (unitFundamentalDomain K) :=
    isUnitFundamentalDomain_unitFundamentalDomain
  have hcoe : ((FractionalIdeal.mk0 K (J * heckeCond0 χ) : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
      FractionalIdeal (𝓞 K)⁰ K) =
      (((J : Ideal (𝓞 K)) * χ.finiteConductor : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [FractionalIdeal.coe_mk0]
    rfl
  have hdual := mixedDual_idealLattice_eq_map_scaleTrace
    (I := FractionalIdeal.mk0 K (J * heckeCond0 χ))
    (Id := Units.mk0 (FractionalIdeal.dual ℤ ℚ
      ((FractionalIdeal.mk0 K (J * heckeCond0 χ) : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
        FractionalIdeal (𝓞 K)⁰ K)) (FractionalIdeal.dual_ne_zero ℤ ℚ (Units.ne_zero _))) rfl J' hn
    (fun y ↦ by
      rw [Units.val_mk0, hcoe]
      exact mem_dual_iff_of_mul_eq hJ𝔣 hn hJ'T y)
  have hmem : ∀ b : 𝓞 K, b ∈ (J' : Ideal (𝓞 K)) →
      algebraMap (𝓞 K) K b / (n : K) ∈ FractionalIdeal.dual ℤ ℚ
        (((J : Ideal (𝓞 K)) * χ.finiteConductor : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) :=
    fun b hb ↦ (mem_dual_iff_of_mul_eq hJ𝔣 hn hJ'T _).mpr ⟨b, hb, by
      show algebraMap (𝓞 K) K b = _
      field_simp⟩
  have hmell := mellin_weightedDualMellinKernel_sub_const (heckeRealParity χ)
    (heckeComplexFreq χ) (heckeImagExp χ) hv_sum hD
    (idealLattice K (FractionalIdeal.mk0 K (J * heckeCond0 χ)))
    (idealLattice K (FractionalIdeal.mk0 K J)) (finiteCondLatticeWeight χ J) J'
    (r := (n : ℝ)⁻¹) (inv_pos.mpr hnR) hdual
    (fun u x ↦ cosetDualWeight_finiteCond_unit_compat hχ havg J hJ J' hn hmem u x) hs
  have hfe_g : (fun u : ℝ ↦ (heckeFEPair χ J hJ).g u - (heckeFEPair χ J hJ).g₀) =
      fun u : ℝ ↦ weightedDualMellinKernel (heckeRealParity χ) (heckeComplexFreq χ)
          (heckeImagExp χ) (unitFundamentalDomain K)
          (idealLattice K (FractionalIdeal.mk0 K (J * heckeCond0 χ)))
          (idealLattice K (FractionalIdeal.mk0 K J)) (finiteCondLatticeWeight χ J) u -
        weightedDualMellinConst (heckeRealParity χ) (heckeComplexFreq χ)
          (heckeImagExp χ) (unitFundamentalDomain K)
          (idealLattice K (FractionalIdeal.mk0 K (J * heckeCond0 χ)))
          (idealLattice K (FractionalIdeal.mk0 K J)) (finiteCondLatticeWeight χ J) := rfl
  rw [hfe_g, hmell]
  -- the Gauss sum and the sum over `J'`
  have hsum := tsum_idealSet_conj_weight hχ J' c' hc' hs
    (fun a ↦ heckeClassCoeff χ J hJ *
      (cosetDualWeight (idealLattice K (FractionalIdeal.mk0 K (J * heckeCond0 χ)))
          (idealLattice K (FractionalIdeal.mk0 K J)) (finiteCondLatticeWeight χ J)
          (scaleTrace K (n : ℝ)⁻¹ a.1) *
        archChar (heckeRealParity χ) (-heckeComplexFreq χ) (-heckeImagExp χ) a.1))
    (heckeGaussW χ)
    (fun a b 𝔟 hb hb0 hspan ↦ by
      have hbJ' : b ∈ (J' : Ideal (𝓞 K)) := by
        have h1 : b ∈ Ideal.span ({b} : Set (𝓞 K)) := Ideal.mem_span_singleton_self b
        rw [hspan] at h1
        exact Ideal.mul_le_left h1
      have hrel := spanSingleton_div_mul_eq hJ𝔣 hn hJ'T hspan
      rw [FractionalIdeal.coeIdeal_mul, ← mul_assoc] at hrel
      rw [← hb, ← mul_assoc]
      exact heckeClassCoeff_mul_cosetDualWeight_mul_archChar hχ havg J hJ hn hb0 (hmem b hbJ')
        hrel)
  have hSig : heckeClassCoeff χ J hJ *
      (∑' b : idealSet K J',
        cosetDualWeight (idealLattice K (FractionalIdeal.mk0 K (J * heckeCond0 χ)))
            (idealLattice K (FractionalIdeal.mk0 K J)) (finiteCondLatticeWeight χ J)
            (scaleTrace K (n : ℝ)⁻¹ b.1) *
          archChar (heckeRealParity χ) (-heckeComplexFreq χ) (-heckeImagExp χ) b.1 *
          ((mixedEmbedding.norm b.1 : ℝ) : ℂ) ^ (-s)) =
      heckeGaussW χ * (torsionOrder K : ℂ) * (Ideal.absNorm (J' : Ideal (𝓞 K)) : ℂ) ^ (-s) *
        conj (heckeClassL χ hχ c' (conj s)) := by
    rw [← hsum, ← tsum_mul_left]
    exact tsum_congr fun a ↦ by ring
  -- constants
  have hNJpos : 0 < Ideal.absNorm (J : Ideal (𝓞 K)) := absNorm_pos_nzd J
  have hNJ'pos : 0 < Ideal.absNorm (J' : Ideal (𝓞 K)) := absNorm_pos_nzd J'
  have hNJ0 : (Ideal.absNorm (J : Ideal (𝓞 K)) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hNJpos.ne'
  have hN1 : (Ideal.absNorm (J : Ideal (𝓞 K)) : ℂ) ^ (1 - s) =
      (Ideal.absNorm (J : Ideal (𝓞 K)) : ℂ) * (Ideal.absNorm (J : Ideal (𝓞 K)) : ℂ) ^ (-s) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ hNJ0, Complex.cpow_one]
  have hI2 : ((J * heckeCond0 χ : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) =
      (J : Ideal (𝓞 K)) * χ.finiteConductor := rfl
  have hcovR : ZLattice.covolume (idealLattice K (FractionalIdeal.mk0 K (J * heckeCond0 χ))) =
      (Ideal.absNorm (J : Ideal (𝓞 K)) : ℝ) *
        ((Ideal.absNorm χ.finiteConductor : ℝ) * (2⁻¹) ^ nrComplexPlaces K *
          √|(discr K : ℝ)|) := by
    rw [NumberField.mixedEmbedding.covolume_idealLattice, FractionalIdeal.coe_mk0,
      FractionalIdeal.coeIdeal_absNorm, hI2, map_mul]
    push_cast
    ring
  have hcov : (Ideal.absNorm (J : Ideal (𝓞 K)) : ℂ) *
      ((ZLattice.covolume (idealLattice K (FractionalIdeal.mk0 K (J * heckeCond0 χ))) : ℝ) :
        ℂ)⁻¹ =
      (((Ideal.absNorm χ.finiteConductor : ℝ) * (2⁻¹) ^ nrComplexPlaces K *
        √|(discr K : ℝ)| : ℝ) : ℂ)⁻¹ := by
    rw [hcovR, Complex.ofReal_mul, Complex.ofReal_natCast]
    exact inv_aux hNJ0
  have hr2 : nrComplexPlaces K = Fintype.card {w : InfinitePlace K // w.IsComplex} := by
    unfold nrComplexPlaces
    rfl
  have hnat : Ideal.absNorm (J' : Ideal (𝓞 K)) *
      (Ideal.absNorm (J : Ideal (𝓞 K)) * Ideal.absNorm χ.finiteConductor *
        (discr K).natAbs) = n ^ Module.finrank ℚ K := by
    have h := congrArg Ideal.absNorm hJ'T
    rwa [map_mul, map_mul, map_mul, NumberField.absNorm_differentIdeal K (𝓞 K),
      Ideal.absNorm_span_natCast, RingOfIntegers.rank K] at h
  have ht0 : (0 : ℝ) < (n : ℝ) ^ Module.finrank ℚ K := pow_pos hnR _
  have hcond : ((heckeCondNat χ : ℕ+) : ℕ) =
      (discr K).natAbs * Ideal.absNorm χ.finiteConductor := rfl
  have habC : (Ideal.absNorm (J : Ideal (𝓞 K)) : ℝ) * (Ideal.absNorm (J' : Ideal (𝓞 K)) : ℝ) *
      (((heckeCondNat χ : ℕ+) : ℕ) : ℝ) = (n : ℝ) ^ Module.finrank ℚ K := by
    have h2 := congrArg (Nat.cast : ℕ → ℝ) hnat
    rw [hcond]
    push_cast at h2 ⊢
    linear_combination h2
  have hscale : scaleTraceSq K (n : ℝ)⁻¹ =
      dualPlaceMultiplier (Units.mk0 ((n : K)⁻¹) (inv_ne_zero hnK)) := by
    funext w
    have hw : w ((n : K)⁻¹) = (n : ℝ)⁻¹ := by
      rw [map_inv₀, ← InfinitePlace.norm_embedding_eq w, map_natCast, Complex.norm_natCast]
    show ((n : ℝ)⁻¹ * (mult w : ℝ)) ^ 2 =
      ((mult w : ℝ) * w ((Units.mk0 ((n : K)⁻¹) (inv_ne_zero hnK) : Kˣ) : K)) ^ 2
    rw [Units.val_mk0, hw, mul_comm]
  have hnorm : |((Algebra.norm ℚ ((n : K)⁻¹) : ℚ) : ℝ)| =
      ((n : ℝ) ^ Module.finrank ℚ K)⁻¹ := by
    rw [show ((n : K)⁻¹) = algebraMap ℚ K ((n : ℚ)⁻¹) by rw [map_inv₀, map_natCast],
      Algebra.norm_algebraMap]
    simp only [Rat.cast_pow, Rat.cast_inv, Rat.cast_natCast]
    rw [inv_pow, abs_of_pos (inv_pos.mpr ht0)]
  have hq : archNorm (scaleTraceSq K (n : ℝ)⁻¹) =
      (16 : ℝ) ^ Fintype.card {w : InfinitePlace K // w.IsComplex} *
        (((n : ℝ) ^ Module.finrank ℚ K)⁻¹) ^ 2 := by
    rw [hscale, archNorm_dualPlaceMultiplier, Units.val_mk0, hnorm, hr2]
  have hqpos : 0 < archNorm (scaleTraceSq K (n : ℝ)⁻¹) := by
    rw [hq]
    positivity
  have hqt : archNorm (scaleTraceSq K (n : ℝ)⁻¹) * ((n : ℝ) ^ Module.finrank ℚ K) ^ 2 =
      16 ^ Fintype.card {w : InfinitePlace K // w.IsComplex} := by
    rw [hq, mul_assoc, ← mul_pow, inv_mul_cancel₀ ht0.ne', one_pow, mul_one]
  have hbk := cpow_bookkeeping (Fintype.card {w : InfinitePlace K // w.IsComplex})
    (Nat.cast_pos.mpr hNJpos) (Nat.cast_pos.mpr hNJ'pos)
    (Nat.cast_pos.mpr (heckeCondNat χ).pos) ht0 hqpos habC hqt s
  simp only [Complex.ofReal_natCast] at hbk
  unfold heckeDualConst
  rw [conj_heckeGammaFactor]
  exact assemble_aux hSig hN1 hcov hbk

/-! ### C2 -/

/-- **C2: the per-class dual identity `HeckeDualClassFE`** for a normalised unitary Hecke
character, with `κ = heckeDualConst χ n` and `σ c = c⁻¹ · [𝔣] · [𝔡]`. -/
theorem heckeDualClassFE {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (havg : heckeAvgImShift χ = 0) : HeckeDualClassFE χ hχ := by
  have h𝔡 : differentIdeal ℤ (𝓞 K) ≠ ⊥ := differentIdeal_ne_bot (A := ℤ) (B := 𝓞 K)
  have hT0 : ∀ c : ClassGroup (𝓞 K),
      ((heckeClassRep χ c : Ideal (𝓞 K)) * χ.finiteConductor) * differentIdeal ℤ (𝓞 K) ≠ ⊥ :=
    fun c ↦ mul_ne_zero (mul_ne_zero (nonZeroDivisors.ne_zero (heckeClassRep χ c).2)
      χ.finiteConductor_ne_bot) h𝔡
  have hn : (∏ c : ClassGroup (𝓞 K), Ideal.absNorm
      (((heckeClassRep χ c : Ideal (𝓞 K)) * χ.finiteConductor) * differentIdeal ℤ (𝓞 K))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun c _ ↦ Ideal.absNorm_eq_zero_iff.not.mpr (hT0 c)
  have hmem : ∀ c : ClassGroup (𝓞 K),
      (((∏ c : ClassGroup (𝓞 K), Ideal.absNorm
        (((heckeClassRep χ c : Ideal (𝓞 K)) * χ.finiteConductor) *
          differentIdeal ℤ (𝓞 K)) : ℕ)) : 𝓞 K) ∈
        ((heckeClassRep χ c : Ideal (𝓞 K)) * χ.finiteConductor) * differentIdeal ℤ (𝓞 K) :=
    fun c ↦ by
      obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun c : ClassGroup (𝓞 K) ↦ Ideal.absNorm
        (((heckeClassRep χ c : Ideal (𝓞 K)) * χ.finiteConductor) * differentIdeal ℤ (𝓞 K)))
        (Finset.mem_univ c)
      rw [hk, Nat.cast_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)
  refine ⟨heckeDualConst χ (∏ c : ClassGroup (𝓞 K), Ideal.absNorm
      (((heckeClassRep χ c : Ideal (𝓞 K)) * χ.finiteConductor) * differentIdeal ℤ (𝓞 K))),
    (Equiv.inv (ClassGroup (𝓞 K))).trans (Equiv.mulRight (ClassGroup.mk0 (heckeCond0 χ) *
      ClassGroup.mk0 ⟨differentIdeal ℤ (𝓞 K), mem_nonZeroDivisors_of_ne_zero h𝔡⟩)),
    fun c s hs ↦ ?_⟩
  obtain ⟨J', hJ'⟩ := Ideal.dvd_span_singleton.mpr (hmem c)
  have hJ'T : J' * (((heckeClassRep χ c : Ideal (𝓞 K)) * χ.finiteConductor) *
      differentIdeal ℤ (𝓞 K)) = Ideal.span {((∏ c : ClassGroup (𝓞 K), Ideal.absNorm
        (((heckeClassRep χ c : Ideal (𝓞 K)) * χ.finiteConductor) *
          differentIdeal ℤ (𝓞 K)) : ℕ) : 𝓞 K)} := by
    rw [hJ', mul_comm]
  have hJ'0 : J' ≠ ⊥ := by
    intro h
    rw [h, Ideal.bot_mul] at hJ'T
    exact hn (by exact_mod_cast Ideal.span_singleton_eq_bot.mp hJ'T.symm)
  have hc' : ClassGroup.mk0 (⟨J', mem_nonZeroDivisors_of_ne_zero hJ'0⟩ : (Ideal (𝓞 K))⁰) =
      (c⁻¹ * (ClassGroup.mk0 (heckeCond0 χ) *
        ClassGroup.mk0 ⟨differentIdeal ℤ (𝓞 K), mem_nonZeroDivisors_of_ne_zero h𝔡⟩))⁻¹ := by
    have h1 : ClassGroup.mk0 ((⟨J', mem_nonZeroDivisors_of_ne_zero hJ'0⟩ : (Ideal (𝓞 K))⁰) *
        (heckeClassRep χ c * heckeCond0 χ *
          ⟨differentIdeal ℤ (𝓞 K), mem_nonZeroDivisors_of_ne_zero h𝔡⟩)) = 1 := by
      rw [ClassGroup.mk0_eq_one_iff]
      exact ⟨⟨_, hJ'T⟩⟩
    rw [map_mul, map_mul, map_mul, heckeClassRep_class] at h1
    rw [eq_inv_iff_mul_eq_one, ← mul_assoc c⁻¹]
    exact h1
  exact heckeDualClass_unfold hχ havg (heckeClassRep χ c) (heckeClassRep_coprime χ c) hn
    ⟨J', mem_nonZeroDivisors_of_ne_zero hJ'0⟩ hJ'T _ hc' hs

/-- `HeckeXiFE` for every normalised unitary Hecke character. -/
theorem heckeXiFE {χ : HeckeCharacter K} (hχ : χ.shift = 0) (havg : heckeAvgImShift χ = 0) :
    HeckeXiFE χ :=
  heckeXiFE_of_dualClassFE hχ havg (heckeDualClassFE hχ havg)

/-- **`StandardL` for the card of every unitary Hecke character that is not a norm power**,
unconditionally (C2 discharged). -/
theorem standardL_heckeCard_of_ne_normPow {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (hnt : ∀ t : ℝ, χ ≠ HeckeCharacter.normPow K (Complex.I * t)) :
    StandardL (heckeCard χ hχ) :=
  standardL_heckeCard_of_dualClassFE hχ hnt
    (heckeDualClassFE (shift_heckeNormalize hχ) (heckeAvgImShift_heckeNormalize χ))

end

end ManinKP.Kai
