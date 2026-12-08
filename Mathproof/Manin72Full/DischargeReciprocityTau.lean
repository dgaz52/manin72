module

public import Mathproof.Manin72Full.DischargeReciprocity
public import TauCeti.NumberTheory.HilbertSymbol.Basic
import all TauCeti.NumberTheory.HilbertSymbol.Basic
public import TauCeti.NumberTheory.QuadraticForm.Global.Localization
import all TauCeti.NumberTheory.QuadraticForm.Global.Localization
public import TauCeti.NumberTheory.QuadraticForm.Global.CohomologicalSymbol
import all TauCeti.NumberTheory.QuadraticForm.Global.CohomologicalSymbol
public import TauCeti.NumberTheory.QuadraticForm.Global.HilbertSymbol
import all TauCeti.NumberTheory.QuadraticForm.Global.HilbertSymbol
public import TauCeti.NumberTheory.ClassFieldTheory.Global.Hilbert.Reciprocity
import all TauCeti.NumberTheory.ClassFieldTheory.Global.Hilbert.Reciprocity

@[expose] public section

/-!
# Hilbert reciprocity for number fields, discharged (lane P2-UP, Lean v4.36, native TauCeti)

TauCeti @d91980b (Apache-2.0) is imported natively; nothing here is ported.
* `TauCeti.ClassFieldTheory.hilbertProductFormula` proves Hilbert's product formula cohomologically:
  the local invariants of the Kummer cup class sum to zero.
* `TauCeti.finprod_hilbertSymbol_mul_prod_hilbertSymbol_eq_hilbertSign` identifies those local
  invariants with the norm-equation symbols at the completions `v.adicCompletion K` and at the real
  places.
* `TauCeti.hasFiniteMulSupport_hilbertSymbol_unitAtFinitePlace` gives finite support.

Together these are `NormSymbolProductFormula`, hence `ZywinaSelmer.QuadraticReciprocityK`.
-/

namespace ManinKP.DischargeReciprocity

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField TauCeti

theorem hilbertSymbol_eq_normSym {F : Type*} [Field F] (a b : Fˣ) :
    TauCeti.hilbertSymbol a b = normSym (a : F) (b : F) := by
  classical
  by_cases h : ∃ x y : F, (b : F) = x ^ 2 - a * y ^ 2
  · rw [(TauCeti.hilbertSymbol_eq_one_iff a b).mpr h, (normSym_eq_one_iff _ _).mpr h]
  · rw [(TauCeti.hilbertSymbol_eq_neg_one_iff a b).mpr h,
      normSym_ne_one (fun h1 => h ((normSym_eq_one_iff _ _).mp h1))]

open scoped Classical in
theorem normSymbolProductFormula_proved : NormSymbolProductFormula := by
  intro K _ _ a b ha hb
  let a' : Kˣ := Units.mk0 a ha
  let b' : Kˣ := Units.mk0 b hb
  have hfin := TauCeti.hasFiniteMulSupport_hilbertSymbol_unitAtFinitePlace a' b'
  have hprod : (∏ᶠ v : HeightOneSpectrum (𝓞 K),
        hilbertSymbol (v.unitAtFinitePlace a') (v.unitAtFinitePlace b')) *
      ∏ w : {w : InfinitePlace K // w.IsReal},
        hilbertSymbol (unitAtRealPlace w a') (unitAtRealPlace w b') = 1 := by
    rw [finprod_hilbertSymbol_mul_prod_hilbertSymbol_eq_hilbertSign,
      ClassFieldTheory.hilbertProductFormula a' b', hilbertSign_zero]
  have hf : (fun v : HeightOneSpectrum (𝓞 K) =>
      hilbertSymbol (v.unitAtFinitePlace a') (v.unitAtFinitePlace b')) =
      fun v => normSym (algebraMap K (v.adicCompletion K) a)
        (algebraMap K (v.adicCompletion K) b) := by
    funext v
    rw [hilbertSymbol_eq_normSym, unitAtFinitePlace_apply, unitAtFinitePlace_apply]
    simp [a', b']
  have hr : ∀ w : {w : InfinitePlace K // w.IsReal},
      hilbertSymbol (unitAtRealPlace w a') (unitAtRealPlace w b') =
      normSym (InfinitePlace.embedding_of_isReal w.2 a)
        (InfinitePlace.embedding_of_isReal w.2 b) := by
    intro w
    rw [hilbertSymbol_eq_normSym, unitAtRealPlace_apply, unitAtRealPlace_apply]
    simp [a', b']
  refine ⟨?_, ?_⟩
  · rw [← hf]; exact hfin
  · rw [← hf, ← Fintype.prod_congr _ _ hr]
    convert hprod

/-- **Hilbert reciprocity for number fields** (`ZywinaSelmer.QuadraticReciprocityK`), proved. -/
theorem quadraticReciprocityK_proved : ZywinaSelmer.QuadraticReciprocityK :=
  quadraticReciprocityK_of_productFormula normSymbolProductFormula_proved

end ManinKP.DischargeReciprocity
