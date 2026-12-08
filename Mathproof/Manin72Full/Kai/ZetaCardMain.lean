module

public import Mathproof.Manin72Full.Kai.GrossenPNTBase
public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.ConvexityBound
import all PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.ConvexityBound
public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.RayClassAnalytic
import all PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.RayClassAnalytic
public import PaperLib.NumberTheory.ClassFieldHecke.ArtinLFunction
import all PaperLib.NumberTheory.ClassFieldHecke.ArtinLFunction
public import TauCeti.NumberTheory.NumberField.DedekindZeta
import all TauCeti.NumberTheory.NumberField.DedekindZeta

@[expose] public section

/-!
# F21: a `ZetaCard` for the Dedekind zeta function of every number field

PaperLib's `rayClassLFunctionData (1 : PrimitiveRayClassCharacter K)` is the completed Dedekind
zeta function `Λ_K(s) = |d_K|^{s/2} Γ_ℝ(s)^{r₁} Γ_ℂ(s)^{r₂} ζ_K(s)` as an
`AnalyticLFunctionData` record with polar divisor `[0] + [1]`, and PaperLib proves its Dirichlet
agreement, meromorphic continuation with exact poles, functional equation and finite order. This
file supplies what `StandardL` asks beyond that:

* `orderLE_zetaCardData` : the entire completion `s(s-1)Λ_K(s)` has order `≤ 1`
  (PaperLib `orderLE_entireCompletion_one`, with `‖ζ_K(s)‖` bounded on `Re s ≥ 2`);
* `zetaCardData_entireCompletion_ne_zero` : it has no zero on `Re s ≥ 1` (Euler product on
  `Re s > 1`; TauCeti `ne_zero_of_eqOn_dedekindZeta` on `Re s = 1`, `s ≠ 1`; the cleared pole at
  `s = 1`);

and assembles `zetaCard K : ZetaCard 1 (zetaCardData K) 1` and
`zetaCard_exists : ∀ K, ∃ D w₀ d₀, ZetaCard w₀ d₀ D`, the hypothesis of F19's
`dedekindPsi_of_zetaCards` and F20's `ZetaCardExists`.
-/

open Complex Filter Topology
open TauCeti TauCeti.GlobalNumberFields TauCeti.LFunctions IsDedekindDomain PaperLib.LSeries
open scoped NumberField

namespace ManinKP.Kai

variable {K : Type} [Field K] [NumberField K]

/-- The completed Dedekind zeta function of `K` as an analytic card: PaperLib's record of the
trivial primitive ray class character. -/
noncomputable def zetaCardData (K : Type) [Field K] [NumberField K] : AnalyticLFunctionData :=
  rayClassLFunctionData (1 : PrimitiveRayClassCharacter K)

theorem zetaCardData_def :
    zetaCardData K = rayClassLFunctionData (1 : PrimitiveRayClassCharacter K) := rfl

/-- The weight of the trivial primitive ray class character is the trivial unitary weight. -/
theorem toUnitaryIdealWeight_primitive_one :
    (1 : PrimitiveRayClassCharacter K).character.toUnitaryIdealWeight =
      (1 : UnitaryIdealWeight K) := by
  rw [PrimitiveRayClassCharacter.character_one]
  exact RayClassCharacter.toUnitaryIdealWeight_one_modulus_one

/-- The coefficients are the ideal counts, in the shape `ZetaCard.coeff` asks. -/
theorem zetaCardData_coeff :
    (zetaCardData K).coeff =
      normCoeff K (1 : UnitaryIdealWeight K).1.toIdealArithmeticFunction := by
  rw [zetaCardData_def, rayClassLFunctionData_coeff, toUnitaryIdealWeight_primitive_one,
    UnitaryIdealWeight.toIdealArithmeticFunction_eq_val]

/-- The polar divisor is `[0] + [1]`. -/
theorem zetaCardData_polarOrder :
    (zetaCardData K).polarOrder = Finsupp.single 0 1 + Finsupp.single 1 1 := by
  rw [zetaCardData_def, rayClassLFunctionData_polarOrder, if_pos rfl]

theorem zetaCardData_polarOrder_zero : (zetaCardData K).polarOrder 0 = 1 := by
  rw [zetaCardData_polarOrder]
  simp [Finsupp.single_apply]

theorem zetaCardData_polarOrder_one : (zetaCardData K).polarOrder 1 = 1 := by
  rw [zetaCardData_polarOrder]
  simp [Finsupp.single_apply]

theorem zetaCardData_polarOrder_of_ne {p : ℂ} (h0 : p ≠ 0) (h1 : p ≠ 1) :
    (zetaCardData K).polarOrder p = 0 := by
  rw [zetaCardData_polarOrder]
  simp [Finsupp.single_apply, Ne.symm h0, Ne.symm h1]

theorem zetaCardData_pole_iff {p : ℂ} (hp : (zetaCardData K).polarOrder p ≠ 0) :
    p = 0 ∨ p = 1 := by
  by_contra h
  push_neg at h
  exact hp (zetaCardData_polarOrder_of_ne h.1 h.2)

theorem zetaCardData_degree : (zetaCardData K).degree = Module.finrank ℚ K :=
  rayClassLFunctionData_degree _

theorem zetaCardData_conductor :
    ((zetaCardData K).conductor : ℕ) =
      (NumberField.discr K).natAbs *
        Ideal.absNorm (1 : PrimitiveRayClassCharacter K).conductor.finitePart :=
  rayClassLFunctionData_conductor _

theorem zetaCardData_gammaR_mem {μ : ℂ} (hμ : μ ∈ (zetaCardData K).gammaR) : μ = 0 ∨ μ = 1 := by
  rw [zetaCardData_def, rayClassLFunctionData_gammaR] at hμ
  rcases Multiset.mem_add.mp hμ with h | h
  · exact Or.inl (Multiset.eq_of_mem_replicate h)
  · exact Or.inr (Multiset.eq_of_mem_replicate h)

theorem zetaCardData_gammaC_mem {ν : ℂ} (hν : ν ∈ (zetaCardData K).gammaC) : ν = 0 := by
  rw [zetaCardData_def, rayClassLFunctionData_gammaC] at hν
  exact Multiset.eq_of_mem_replicate hν

theorem zetaCardData_dir : (zetaCardData K).HasDirichletAgreement :=
  rayClassLFunctionData_hasDirichletAgreement _

theorem zetaCardData_mero : (zetaCardData K).HasMeromorphicContinuation :=
  rayClassLFunctionData_hasMeromorphicContinuation _

theorem zetaCardData_fe : (zetaCardData K).HasFunctionalEquation :=
  rayClassLFunctionData_hasFunctionalEquation _

/-- **Order `≤ 1`** of `s(s-1)Λ_K(s)`. -/
theorem orderLE_zetaCardData : TauCeti.OrderLE (zetaCardData K).entireCompletion 1 := by
  obtain ⟨C₁, -, hL⟩ := norm_LSeries_unitary_le_exp_finrank
  refine orderLE_entireCompletion_one (fun μ hμ ↦ zetaCardData_gammaR_mem hμ)
    (fun ν hν ↦ zetaCardData_gammaC_mem hν) zetaCardData_dir zetaCardData_mero zetaCardData_fe
    (rayClassLFunctionData_isFiniteOrder _) (fun s hs ↦ ?_)
    ⟨Real.exp (C₁ * (Module.finrank ℚ K : ℝ)), fun s hs ↦ ?_⟩
  · have h0 : s ≠ 0 := by rintro rfl; norm_num at hs
    have h1 : s ≠ 1 := by rintro rfl; norm_num at hs
    exact zetaCardData_polarOrder_of_ne h0 h1
  · rw [zetaCardData_def, rayClassLFunctionData_coeff]
    exact hL K _ (by linarith)

/-- The uncompleted L-function of the card is `ζ_K` on `Re s > 1`. -/
theorem lFunction_zetaCardData_eq {s : ℂ} (hs : 1 < s.re) :
    lFunction (zetaCardData K) s = NumberField.dedekindZeta K s := by
  have h0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have h1 : s ≠ 1 := by rintro rfl; norm_num at hs
  have hγ : (zetaCardData K).gammaFactor s ≠ 0 :=
    rayClassLFunctionData_gammaFactor_ne_zero _ (zero_lt_one.trans hs)
  rw [HasDirichletAgreement.lFunction_eq_LSeries zetaCardData_dir zetaCardData_mero hs
      (zetaCardData_polarOrder_of_ne h0 h1) hγ, zetaCardData_coeff,
    ← UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
    UnitaryIdealWeight.toIdealArithmeticFunction_one, dedekindZeta_eq_LSeries_normCoeff_one]

/-- The uncompleted L-function of the card has no zero on `Re s ≥ 1`, `s ≠ 1`. -/
theorem lFunction_zetaCardData_ne_zero {s : ℂ} (hs : 1 ≤ s.re) (h1 : s ≠ 1) :
    lFunction (zetaCardData K) s ≠ 0 := by
  rcases lt_or_eq_of_le hs with hlt | heq
  · have h0 : s ≠ 0 := by rintro rfl; norm_num at hs
    have hγ : (zetaCardData K).gammaFactor s ≠ 0 :=
      rayClassLFunctionData_gammaFactor_ne_zero _ (zero_lt_one.trans hlt)
    rw [HasDirichletAgreement.lFunction_eq_LSeries zetaCardData_dir zetaCardData_mero hlt
      (zetaCardData_polarOrder_of_ne h0 h1) hγ, zetaCardData_coeff]
    refine (1 : UnitaryIdealWeight K).1.LSeries_ne_zero_of_summable_idealTerm ?_
    rw [← UnitaryIdealWeight.toIdealArithmeticFunction_eq_val]
    exact summable_idealTerm_of_unitary_of_one_lt_re (1 : UnitaryIdealWeight K) hlt
  · exact ne_zero_of_eqOn_dedekindZeta heq.symm h1
      (analyticAt_rayClassLFunctionData_lFunction_one h1).differentiableAt
      (fun z hz ↦ lFunction_zetaCardData_eq hz)

/-- **No zero of `s(s-1)Λ_K(s)` on `Re s ≥ 1`.** -/
theorem zetaCardData_entireCompletion_ne_zero {z : ℂ} (hz : 1 ≤ z.re) :
    (zetaCardData K).entireCompletion z ≠ 0 := by
  by_cases h1 : z = 1
  · subst h1
    refine zetaCardData_mero.entireCompletion_ne_zero_of_pole ?_
    rw [zetaCardData_polarOrder_one]
    exact one_ne_zero
  · have h0 : z ≠ 0 := by rintro rfl; norm_num at hz
    have hp : (zetaCardData K).polarOrder z = 0 := zetaCardData_polarOrder_of_ne h0 h1
    have hγ : (zetaCardData K).gammaFactor z ≠ 0 :=
      rayClassLFunctionData_gammaFactor_ne_zero _ (lt_of_lt_of_le zero_lt_one hz)
    have hP : (zetaCardData K).polarPolynomial.eval z ≠ 0 := by
      rw [Ne, AnalyticLFunctionData.polarPolynomial_eval_eq_zero_iff]
      exact not_not.mpr hp
    have hN : (((zetaCardData K).conductor : ℕ) : ℂ) ^ (z / 2) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (zetaCardData K).conductor.ne_zero)]
      exact Complex.exp_ne_zero _
    rw [zetaCardData_mero.entireCompletion_eq hp,
      HasMeromorphicContinuation.completed_eq_mul_lFunction zetaCardData_mero hp hγ]
    exact mul_ne_zero hP (mul_ne_zero (mul_ne_zero hN hγ) (lFunction_zetaCardData_ne_zero hz h1))

/-- **The completed Dedekind zeta function is a `StandardL` card.** -/
theorem standardL_zetaCardData : StandardL (zetaCardData K) where
  dir := zetaCardData_dir
  mero := zetaCardData_mero
  fe := zetaCardData_fe
  order := orderLE_zetaCardData
  ne_zero _ hz := zetaCardData_entireCompletion_ne_zero hz
  pole_re p hp := by
    rcases zetaCardData_pole_iff hp with h | h <;> simp [h]

theorem shiftBound_zetaCardData : ShiftBound (zetaCardData K) 1 := by
  refine ⟨fun μ hμ ↦ ?_, fun ν hν ↦ ?_⟩
  · rcases zetaCardData_gammaR_mem hμ with h | h <;> simp [h]
  · simp [zetaCardData_gammaC_mem hν]

theorem polesInZeroOne_zetaCardData : PolesInZeroOne (zetaCardData K) :=
  ⟨fun _ hp ↦ zetaCardData_pole_iff hp, zetaCardData_polarOrder_zero.le,
    zetaCardData_polarOrder_one.le⟩

/-- **The `ZetaCard` of `K`**: trivial weight, PaperLib's completed Dedekind zeta record, shift
height `1`. -/
theorem zetaCard (K : Type) [Field K] [NumberField K] :
    ZetaCard (1 : UnitaryIdealWeight K) (zetaCardData K) 1 where
  one P := by
    rw [UnitaryIdealWeight.val_one, MultiplicativeIdealWeight.one_apply, if_neg P.ne_bot]
  coeff := zetaCardData_coeff
  std := standardL_zetaCardData
  shift := shiftBound_zetaCardData
  poles := polesInZeroOne_zetaCardData

/-- **Every number field has a `ZetaCard`** (the hypothesis of `dedekindPsi_of_zetaCards` and of
`ZetaCardExists`). -/
theorem zetaCard_exists (K : Type) [Field K] [NumberField K] :
    ∃ (D : ℝ) (w₀ : UnitaryIdealWeight K) (d₀ : AnalyticLFunctionData), ZetaCard w₀ d₀ D :=
  ⟨1, 1, zetaCardData K, zetaCard K⟩

end ManinKP.Kai
