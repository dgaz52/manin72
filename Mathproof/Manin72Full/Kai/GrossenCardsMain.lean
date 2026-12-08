module

public import Mathproof.Manin72Full.Kai.GrossenCardsHeight
public import Mathproof.Manin72Full.Kai.GrossenPNTMain
public import Mathproof.Manin72Full.Kai.GrossenCardsSelfDual
public import Mathproof.Manin72Full.Kai.GrossenCardsMultOne
public import Mathproof.Manin72Full.Kai.GrossenLGaussCard

import all TauCeti.NumberTheory.ArithmeticDirichletSeries.Weight
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.NormCoeff
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.Regroup
import all PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.UnitaryHeckeWeight
import all PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.GrossencharacterTheta
@[expose] public section

/-!
# Lane F20, part 2: `GrossenCards` from the Grössencharacter card

`grossenCards_of_zetaCard_siegel : (∀ K, ∃ D w₀ d₀, ZetaCard w₀ d₀ D) → HeckeCardSiegel → GrossenCards`.

Everything is done on the idelic character `χ = ψ.heckeChar`:
* (A) `χ = ‖·‖^{It}` gives `IsPrincipalTw ψ`;
* (B) otherwise, `χ² = ‖·‖^{It}` gives `RealAlt` with the quadratic `χ' = χ ‖·‖^{-It/2}`;
* (C) otherwise `GenericAlt` with the cards of `χ` and `χ²`.

Inputs: F15 `standardL_heckeCard_of_ne_normPow` (unconditional card), `GrossenCardsSelfDual`
(`d.dual = d`), `GrossenCardsMultOne` (`IsPrincipalTw ψ → ψ.heckeChar` is a norm power).
The two remaining hypotheses are classical theorems:
* a card of `ζ_K` (lane F21);
* `HeckeCardSiegel` : Siegel's bound for the real zeros of the card of a quadratic character.
-/

open Complex NumberField NumberField.InfinitePlace IsDedekindDomain
  TauCeti TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter TauCeti.LFunctions
open scoped BigOperators NumberField

namespace ManinKP.Kai

noncomputable section

attribute [local instance] Classical.propDecidable

/-! ### The hypotheses -/

/-- **Siegel's theorem at card level**: for a nontrivial quadratic Hecke character of conductor
dividing `(q)`, every real zero `β` of the completed card has `β ≤ 1 - sg(ε) q^{-ε}`. -/
def HeckeCardSiegel : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ sg : ℝ → ℝ, (∀ ε : ℝ, 0 < ε → 0 < sg ε) ∧
    ∀ (χ : HeckeCharacter K) (hχ : χ.shift = 0), χ * χ = 1 → χ ≠ 1 →
      ∀ (q : ℕ) [NeZero q], χ.finiteConductor ∣ Ideal.span {((q : ℕ) : 𝓞 K)} →
        ∀ ε : ℝ, 0 < ε → ∀ β : ℝ, (heckeCard χ hχ).entireCompletion (β : ℂ) = 0 →
          β ≤ 1 - sg ε * (q : ℝ) ^ (-ε)

variable {K : Type*} [Field K] [NumberField K]

/-! ### Small lemmas -/

theorem ShiftBound.mono {d : AnalyticLFunctionData} {H H' : ℝ} (h : ShiftBound d H)
    (hH : H ≤ H') : ShiftBound d H' :=
  ⟨fun μ hμ ↦ ⟨(h.1 μ hμ).1, (h.1 μ hμ).2.trans hH⟩,
    fun ν hν ↦ ⟨(h.2 ν hν).1, (h.2 ν hν).2.trans hH⟩⟩

theorem InfType.abs_k_le_size (T : InfType K) (w : InfinitePlace K) : |(T.k w : ℝ)| ≤ T.size := by
  have h := Finset.single_le_sum (f := fun w : InfinitePlace K ↦ |(T.k w : ℝ)| + |T.t w|)
    (fun w _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ w)
  exact le_trans (le_add_of_nonneg_right (abs_nonneg _)) h

theorem InfType.abs_t_le_size (T : InfType K) (w : InfinitePlace K) : |T.t w| ≤ T.size := by
  have h := Finset.single_le_sum (f := fun w : InfinitePlace K ↦ |(T.k w : ℝ)| + |T.t w|)
    (fun w _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ w)
  exact le_trans (le_add_of_nonneg_left (abs_nonneg _)) h

theorem InfType.size_nonneg_gc (T : InfType K) : 0 ≤ T.size :=
  Finset.sum_nonneg fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)

/-- The weight of `normPow (I t)` at any nonzero ideal. -/
theorem unitaryHeckeWeight_ideal_of_eq_normPow {χ : HeckeCharacter K} (hχ : χ.shift = 0) {t : ℝ}
    (h : χ = HeckeCharacter.normPow K (Complex.I * t)) {J : Ideal (𝓞 K)} (hJ : J ≠ ⊥) :
    (unitaryHeckeWeight χ hχ).1 J = ((Ideal.absNorm J : ℕ) : ℂ) ^ (-(Complex.I * (t : ℂ))) := by
  have e : χ = (1 : HeckeCharacter K) * HeckeCharacter.normPow K (Complex.I * t) := by
    rw [hecke_one_mul]; exact h
  rw [unitaryHeckeWeight_congr e hχ (shift_mul_normPow_I_mul HeckeCharacter.shift_one t),
    unitaryHeckeWeight_mul_normPow 1 HeckeCharacter.shift_one t, UnitaryIdealWeight.val_normTwist,
    MultiplicativeIdealWeight.normTwist_apply, unitaryHeckeWeight_one, UnitaryIdealWeight.val_one,
    MultiplicativeIdealWeight.one_apply, if_neg hJ, one_mul]

/-- **The card of a non-principal unitary Hecke character of conductor dividing `(q)`.** -/
theorem cardFor_heckeCard
    {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (hnt : ∀ t : ℝ, χ ≠ HeckeCharacter.normPow K (Complex.I * t))
    {q : ℕ} [NeZero q] (hcond : χ.finiteConductor ∣ Ideal.span {((q : ℕ) : 𝓞 K)})
    {H D : ℝ} (hH : heckeHeight χ ≤ H)
    (hD : ((discr K).natAbs : ℝ) + (Module.finrank ℚ K : ℝ) ≤ D) :
    CardFor (unitaryHeckeWeight χ hχ) (heckeCard χ hχ) H D q := by
  have hdn : (0 : ℝ) ≤ ((discr K).natAbs : ℝ) := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := Nat.cast_nonneg _
  refine ⟨rfl, standardL_heckeCard_of_ne_normPow hχ hnt,
    (shiftBound_heckeCard χ hχ).mono hH, ?_, ?_⟩
  · rw [heckeCard_degree]
    linarith
  · have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
    have hN : Ideal.absNorm χ.finiteConductor ≤ q ^ Module.finrank ℚ K := by
      have h1 := absNorm_le_of_dvd_gc (J := Ideal.span {((q : ℕ) : 𝓞 K)})
        (by rw [Ne, Ideal.span_singleton_eq_bot, Nat.cast_eq_zero]; exact NeZero.ne q) hcond
      rwa [Ideal.absNorm_span_natCast, RingOfIntegers.rank] at h1
    have hN' : (Ideal.absNorm χ.finiteConductor : ℝ) ≤ (q : ℝ) ^ (Module.finrank ℚ K) := by
      exact_mod_cast hN
    rw [heckeCard_conductor, Nat.cast_mul]
    calc ((discr K).natAbs : ℝ) * (Ideal.absNorm χ.finiteConductor : ℝ)
        ≤ ((discr K).natAbs : ℝ) * (q : ℝ) ^ (Module.finrank ℚ K) :=
          mul_le_mul_of_nonneg_left hN' hdn
      _ = ((discr K).natAbs : ℝ) * (q : ℝ) ^ ((Module.finrank ℚ K : ℕ) : ℝ) := by
          rw [Real.rpow_natCast]
      _ ≤ D * (q : ℝ) ^ D :=
          mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_le hq1 (by linarith))
            (Real.rpow_nonneg (by linarith) _) (by linarith)

/-! ### The trichotomy for an abstract idelic lift -/

section Tri

variable {q : ℕ} [NeZero q] {T : InfType K}

/-- `IsPrincipalTw ψ` forces the idelic lift to be a norm power (via strong multiplicity one). -/
theorem exists_eq_normPow_of_isPrincipalTw
    (ψ : GrossenChar (qMod K q) T) (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    (hval : ∀ J : Ideal (𝓞 K), J ∈ integralIdealsPrimeTo (qMod K q) →
      (unitaryHeckeWeight χ hχ).1 J = ψ.val J)
    (hP : IsPrincipalTw ψ) : ∃ t : ℝ, χ = HeckeCharacter.normPow K (Complex.I * t) := by
  obtain ⟨t, -, hv⟩ := hP
  obtain ⟨u, h1⟩ : ∃ u : ℝ, χ * HeckeCharacter.normPow K (Complex.I * t) =
      HeckeCharacter.normPow K (Complex.I * u) := by
    refine exists_eq_normPow_of_weight_eq_one (shift_mul_normPow_I_mul hχ t)
      (qMod K q).support fun v hvS ↦ ?_
    have hmem : v.asIdeal ∈ integralIdealsPrimeTo (qMod K q) :=
      NumberFieldArithmetic.mem_integralIdealsAway_iff_isPrimeTo.mpr
        (Ideal.isPrimeTo_asIdeal_iff.mpr fun h ↦ hvS (Finset.mem_coe.mp h))
    have hN0 : ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot)
    rw [unitaryHeckeWeight_mul_normPow χ hχ t, UnitaryIdealWeight.val_normTwist,
      MultiplicativeIdealWeight.normTwist_apply, hval _ hmem, hv _ hmem, Complex.ofReal_natCast,
      ← Complex.cpow_add _ _ hN0,
      show (t : ℂ) * Complex.I + -(Complex.I * (t : ℂ)) = 0 by ring, Complex.cpow_zero]
  refine ⟨u - t, ?_⟩
  rw [eq_normPow_of_mul_normPow h1]
  congr 1
  push_cast
  ring

/-- If the idelic lift is a norm power, `ψ` is a principal twist. -/
theorem isPrincipalTw_of_eq_normPow
    (ψ : GrossenChar (qMod K q) T) (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    (hval : ∀ J : Ideal (𝓞 K), J ∈ integralIdealsPrimeTo (qMod K q) →
      (unitaryHeckeWeight χ hχ).1 J = ψ.val J)
    (hraw : ∀ w : InfinitePlace K,
      heckeRawIm χ w = if w.IsReal then -T.t w else -T.t w / 2)
    (hfreq : ∀ w : {w : InfinitePlace K // w.IsComplex}, heckeComplexFreq χ w = T.k w.1)
    (hpar : ∀ w : {w : InfinitePlace K // w.IsReal}, heckeRealParity χ w = true ↔ Odd (T.k w.1))
    {t : ℝ} (h : χ = HeckeCharacter.normPow K (Complex.I * t)) : IsPrincipalTw ψ := by
  have e : χ = (1 : HeckeCharacter K) * HeckeCharacter.normPow K (Complex.I * t) := by
    rw [hecke_one_mul]; exact h
  have hraw' : ∀ w : InfinitePlace K, heckeRawIm χ w = t := by
    intro w
    rw [e, heckeRawIm_mul_normPow_I_mul, heckeRawIm_one, zero_add]
  refine ⟨-t, fun w ↦ ⟨?_, fun hw ↦ ?_, fun hw ↦ ?_⟩, fun J hJ ↦ ?_⟩
  · have h1 := hraw w
    rw [hraw' w] at h1
    by_cases hw : w.IsReal
    · rw [if_pos hw] at h1
      have hm : (mult w : ℝ) = 1 := by simp [mult, hw]
      rw [hm]; linarith
    · rw [if_neg hw] at h1
      have hm : (mult w : ℝ) = 2 := by simp [mult, hw]
      rw [hm]; linarith
  · have h1 : heckeRealParity χ ⟨w, hw⟩ = false := by
      rw [e, heckeRealParity_mul_normPow]
      simp [heckeRealParity]
    have h2 : ¬ Odd (T.k w) := fun ho ↦ by
      have := (hpar ⟨w, hw⟩).mpr ho
      rw [h1] at this
      exact Bool.false_ne_true this
    exact Int.not_odd_iff_even.mp h2
  · have h1 := hfreq ⟨w, hw⟩
    rw [e, heckeComplexFreq_mul_normPow, heckeComplexFreq_one] at h1
    exact h1.symm
  · have hJ0 : J ≠ ⊥ := fun e0 ↦ ne_bot_of_mem_integralIdealsPrimeTo ⟨J, hJ⟩ e0
    rw [← hval J hJ, unitaryHeckeWeight_ideal_of_eq_normPow hχ h hJ0, Complex.ofReal_natCast]
    congr 1
    push_cast
    ring

/-- **Trichotomy**, for any idelic lift `χ` of `ψ` with the read-outs of F3-4/F3-5. -/
theorem grossen_trichotomy_aux
    {sg : ℝ → ℝ}
    (hSG : ∀ (χ : HeckeCharacter K) (hχ : χ.shift = 0), χ * χ = 1 → χ ≠ 1 →
      ∀ (q : ℕ) [NeZero q], χ.finiteConductor ∣ Ideal.span {((q : ℕ) : 𝓞 K)} →
        ∀ ε : ℝ, 0 < ε → ∀ β : ℝ, (heckeCard χ hχ).entireCompletion (β : ℂ) = 0 →
          β ≤ 1 - sg ε * (q : ℝ) ^ (-ε))
    {D : ℝ} (hD : ((discr K).natAbs : ℝ) + 6 * (Module.finrank ℚ K : ℝ) + 2 ≤ D)
    (ψ : GrossenChar (qMod K q) T) (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    (hval : ∀ J : Ideal (𝓞 K), J ∈ integralIdealsPrimeTo (qMod K q) →
      (unitaryHeckeWeight χ hχ).1 J = ψ.val J)
    (hraw : ∀ w : InfinitePlace K,
      heckeRawIm χ w = if w.IsReal then -T.t w else -T.t w / 2)
    (hfreq : ∀ w : {w : InfinitePlace K // w.IsComplex}, heckeComplexFreq χ w = T.k w.1)
    (hpar : ∀ w : {w : InfinitePlace K // w.IsReal}, heckeRealParity χ w = true ↔ Odd (T.k w.1))
    (hcond : χ.finiteConductor ∣ Ideal.span {((q : ℕ) : 𝓞 K)}) :
    GenericAlt D ψ ∨ RealAlt D sg ψ ∨ IsPrincipalTw ψ := by
  have hdn : (0 : ℝ) ≤ ((discr K).natAbs : ℝ) := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := Nat.cast_nonneg _
  have hS0 := InfType.size_nonneg_gc T
  have hD' : ((discr K).natAbs : ℝ) + (Module.finrank ℚ K : ℝ) ≤ D := by linarith
  by_cases hA : ∃ t : ℝ, χ = HeckeCharacter.normPow K (Complex.I * t)
  · obtain ⟨t, ht⟩ := hA
    exact Or.inr (Or.inr (isPrincipalTw_of_eq_normPow ψ χ hχ hval hraw hfreq hpar ht))
  have hnotP : ¬ IsPrincipalTw ψ := fun hP ↦
    hA (exists_eq_normPow_of_isPrincipalTw ψ χ hχ hval hP)
  have hnt : ∀ t : ℝ, χ ≠ HeckeCharacter.normPow K (Complex.I * t) := fun t h ↦ hA ⟨t, h⟩
  have hrawle : ∀ w : InfinitePlace K, |heckeRawIm χ w| ≤ T.size := by
    intro w
    rw [hraw w]
    have h := T.abs_t_le_size w
    split_ifs
    · rw [abs_neg]; exact h
    · rw [abs_div, abs_neg, abs_two]; linarith [abs_nonneg (T.t w)]
  have hfreqle : ∀ w : {w : InfinitePlace K // w.IsComplex},
      |(heckeComplexFreq χ w : ℝ)| ≤ T.size := by
    intro w
    rw [hfreq w]
    exact T.abs_k_le_size w.1
  by_cases hB : ∃ t : ℝ, χ * χ = HeckeCharacter.normPow K (Complex.I * t)
  · -- real twist
    obtain ⟨t, ht⟩ := hB
    have hsq := mul_normPow_mul_self_eq_one ht
    have hχ' := shift_mul_normPow_I_mul hχ (-t / 2)
    have hne : χ * HeckeCharacter.normPow K (Complex.I * ((-t / 2 : ℝ) : ℂ)) ≠ 1 := by
      intro h1
      apply hA
      refine ⟨t / 2, ?_⟩
      rw [eq_normPow_of_mul_normPow_eq_one h1]
      congr 1
      push_cast
      ring
    have hnt' : ∀ u : ℝ, χ * HeckeCharacter.normPow K (Complex.I * ((-t / 2 : ℝ) : ℂ)) ≠
        HeckeCharacter.normPow K (Complex.I * u) := by
      intro u h1
      apply hA
      refine ⟨u + t / 2, ?_⟩
      rw [eq_normPow_of_mul_normPow h1]
      congr 1
      push_cast
      ring
    have hcond' : (χ * HeckeCharacter.normPow K
        (Complex.I * ((-t / 2 : ℝ) : ℂ))).finiteConductor ∣ Ideal.span {((q : ℕ) : 𝓞 K)} := by
      rw [finiteConductor_mul_normPow]; exact hcond
    refine Or.inr (Or.inl ⟨hnotP, -t / 2, unitaryHeckeWeight _ hχ', heckeCard _ hχ',
      ?_, ?_, ?_, ?_, rfl, heckeCard_dual_eq_of_mul_self hχ' hsq, hSG _ hχ' hsq hne q hcond'⟩)
    · obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
      have h0 := heckeRawIm_eq_zero_of_mul_self hsq w
      rw [heckeRawIm_mul_normPow_I_mul] at h0
      have h1 : -t / 2 = -heckeRawIm χ w := by linarith
      rw [h1, abs_neg]
      exact hrawle w
    · intro v hv
      have hN0 : ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot)
      rw [unitaryHeckeWeight_mul_normPow χ hχ (-t / 2), UnitaryIdealWeight.val_normTwist,
        MultiplicativeIdealWeight.normTwist_apply, hval _ hv, Complex.ofReal_natCast, mul_assoc,
        ← Complex.cpow_add _ _ hN0,
        show -(Complex.I * ((-t / 2 : ℝ) : ℂ)) + ((-t / 2 : ℝ) : ℂ) * Complex.I = 0 by ring,
        Complex.cpow_zero, mul_one]
    · intro P hP
      have h := congrArg (fun W : UnitaryIdealWeight K ↦ W.1 P.asIdeal)
        (unitaryHeckeWeight_sq_eq_restrictAway _ hχ')
      simp only [UnitaryIdealWeight.val_pow, UnitaryIdealWeight.val_restrictAway,
        MultiplicativeIdealWeight.restrictAway_apply] at h
      rw [MultiplicativeIdealWeight.pow_apply _ two_ne_zero] at h
      split_ifs at h with hp
      · rw [h, unitaryHeckeWeight_congr ((sq _).trans hsq) _ HeckeCharacter.shift_one,
          unitaryHeckeWeight_one, UnitaryIdealWeight.val_one, MultiplicativeIdealWeight.one_apply,
          if_neg P.ne_bot]
      · exact absurd ((pow_eq_zero_iff two_ne_zero).mp h) hP
    · refine cardFor_heckeCard hχ' hnt' hcond' ?_ hD'
      have := heckeHeight_le_of_mul_self_eq_one hsq
      linarith
  · -- generic
    have hχ2 : (χ ^ 2).shift = 0 := by rw [sq, HeckeCharacter.shift_mul, hχ, add_zero]
    have hnt2 : ∀ t : ℝ, χ ^ 2 ≠ HeckeCharacter.normPow K (Complex.I * t) := fun t h ↦
      hB ⟨t, (sq χ).symm.trans h⟩
    have hcond2 : (χ ^ 2).finiteConductor ∣ Ideal.span {((q : ℕ) : 𝓞 K)} := by
      rw [sq]; exact (finiteConductor_mul_self_dvd χ).trans hcond
    have hnS : 0 ≤ (Module.finrank ℚ K : ℝ) * T.size := mul_nonneg hn0 hS0
    have hDS : (6 * (Module.finrank ℚ K : ℝ) + 2) * (T.size + 1) ≤ D * (T.size + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have hH1 : heckeHeight χ ≤ D * (T.size + 1) := by
      have h := heckeHeight_le χ hS0 hrawle hfreqle
      nlinarith
    have hH2 : heckeHeight (χ ^ 2) ≤ D * (T.size + 1) := by
      have h := heckeHeight_le (χ ^ 2) (R := 2 * T.size) (Kc := 2 * T.size) (by linarith)
        (fun w ↦ by
          rw [sq, heckeRawIm_mul_self, abs_mul, abs_two]
          linarith [hrawle w])
        (fun w ↦ by
          rw [sq, heckeComplexFreq_mul_self, Int.cast_mul, abs_mul, Int.cast_ofNat, abs_two]
          linarith [hfreqle w])
      nlinarith
    refine Or.inl ⟨hnotP, unitaryHeckeWeight χ hχ, unitaryHeckeWeight (χ ^ 2) hχ2,
      heckeCard χ hχ, heckeCard (χ ^ 2) hχ2, ?_, ?_,
      cardFor_heckeCard hχ hnt hcond hH1 hD', cardFor_heckeCard hχ2 hnt2 hcond2 hH2 hD',
      rfl, rfl⟩
    · intro v hv
      rw [hval _ hv]
      simp
    · intro P hP
      have h := congrArg (fun W : UnitaryIdealWeight K ↦ W.1 P.asIdeal)
        (unitaryHeckeWeight_sq_eq_restrictAway χ hχ)
      simp only [UnitaryIdealWeight.val_pow, UnitaryIdealWeight.val_restrictAway,
        MultiplicativeIdealWeight.restrictAway_apply] at h
      rw [MultiplicativeIdealWeight.pow_apply _ two_ne_zero] at h
      split_ifs at h with hp
      · exact h.symm
      · exact absurd ((pow_eq_zero_iff two_ne_zero).mp h) hP

/-- **Trichotomy for `ψ`**, with the idelic lift `ψ.heckeChar` of F3-4. -/
theorem grossen_trichotomy
    {sg : ℝ → ℝ}
    (hSG : ∀ (χ : HeckeCharacter K) (hχ : χ.shift = 0), χ * χ = 1 → χ ≠ 1 →
      ∀ (q : ℕ) [NeZero q], χ.finiteConductor ∣ Ideal.span {((q : ℕ) : 𝓞 K)} →
        ∀ ε : ℝ, 0 < ε → ∀ β : ℝ, (heckeCard χ hχ).entireCompletion (β : ℂ) = 0 →
          β ≤ 1 - sg ε * (q : ℝ) ^ (-ε))
    {D : ℝ} (hD : ((discr K).natAbs : ℝ) + 6 * (Module.finrank ℚ K : ℝ) + 2 ≤ D)
    (ψ : GrossenChar (qMod K q) T) :
    GenericAlt D ψ ∨ RealAlt D sg ψ ∨ IsPrincipalTw ψ :=
  grossen_trichotomy_aux hSG hD ψ (ψ.heckeChar (qMod_infinitePart q))
    (ψ.shift_heckeChar _) (ψ.unitaryHeckeWeight_heckeChar_apply _)
    (ψ.heckeRawIm_heckeChar _) (ψ.heckeComplexFreq_heckeChar _) (ψ.heckeRealParity_heckeChar _)
    (ψ.finiteConductor_heckeChar_dvd _)

end Tri

/-- **`GrossenCards`** from the Grössencharacter card. -/
theorem grossenCards_of_zetaCard_siegel (hZ : ∀ (K : Type) [Field K] [NumberField K],
      ∃ (D : ℝ) (w₀ : UnitaryIdealWeight K) (d₀ : AnalyticLFunctionData), ZetaCard w₀ d₀ D)
    (hSG : HeckeCardSiegel) :
    GrossenCards := by
  intro K _ _
  obtain ⟨D₀, w₀, d₀, hZ0⟩ := hZ K
  obtain ⟨sg, hsg, hS⟩ := hSG K
  have hdn : (0 : ℝ) ≤ ((discr K).natAbs : ℝ) := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := Nat.cast_nonneg _
  have ha := abs_nonneg D₀
  have hle := le_abs_self D₀
  refine ⟨|D₀| + ((discr K).natAbs : ℝ) + 6 * (Module.finrank ℚ K : ℝ) + 2, w₀, d₀, sg,
    by linarith, hsg,
    ⟨hZ0.one, hZ0.coeff, hZ0.std, hZ0.shift.mono (by linarith), hZ0.poles⟩, ?_⟩
  intro q _ T ψ
  exact grossen_trichotomy hS (by linarith) ψ

end

end ManinKP.Kai
