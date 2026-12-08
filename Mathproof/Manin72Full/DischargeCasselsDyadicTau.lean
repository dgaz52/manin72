module

public import Mathproof.Manin72Full.DischargeCasselsLocal
public import TauCeti.NumberTheory.LocalField.QuadraticForm.Bimultiplicativity
import all TauCeti.NumberTheory.LocalField.QuadraticForm.Bimultiplicativity
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import all TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

@[expose] public section

/-! # Lane P3c (v4.36 only): `DyadicQuadraticNormIndex` from native TauCeti

TauCeti (d91980b) proves the local norm-index theorem for quadratic extensions over any
nonarchimedean local field with `2 ≠ 0`, in every residue characteristic:
`TauCeti.quadraticNormSubgroup_index_eq_two_of_not_isSquare`
(`TauCeti/NumberTheory/LocalField/QuadraticForm/Bimultiplicativity.lean`; O'Meara §63A,
Serre *A Course in Arithmetic* III.1 Thm 2), and it supplies
`IsDedekindDomain.HeightOneSpectrum.isNonarchimedeanLocalField_adicCompletion`
(`TauCeti/RingTheory/DedekindDomain/AdicValuation/ValuativeRel.lean`) given a finite residue ring.

The bridge: our `normSub h2 a ha ⊆ F^×/F^×²` pulls back along `F^× → F^×/F^×²` to
`TauCeti.quadraticNormSubgroup a` (`HilbertSolvable F a b ↔ b = x² − a y²`), and the index is
preserved under a surjective comap.
-/

namespace ManinKP.DischargeCasselsTau

open IsDedekindDomain NumberField ManinKP.ZywinaPhiHat ManinKP.ZywinaSelmer
open ManinKP.DischargeCassels

theorem sqClass_units {F : Type*} [Field F] (b : Fˣ) :
    sqClass (b : F) = (QuotientGroup.mk b : SqCl F) := by
  unfold sqClass
  rw [dif_neg b.ne_zero, Units.mk0_val]

theorem hilbertSolvable_iff_mem_quadraticNormSubgroup {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (a b : Fˣ) : HilbertSolvable F a b ↔ b ∈ TauCeti.quadraticNormSubgroup (a : F) := by
  rw [← TauCeti.hilbertSymbol_eq_one_iff_mem_quadraticNormSubgroup,
    TauCeti.hilbertSymbol_eq_one_iff,
    DischargeReciprocity.hilbertSolvable_iff_exists h2 a.ne_zero]

/-- Any field with `2 ≠ 0` whose TauCeti quadratic norm subgroups of nonsquares have index `2`
satisfies our `QuadraticNormIndex`. -/
theorem quadraticNormIndex_of_index_two {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (hT : ∀ a : Fˣ, ¬ IsSquare a → (TauCeti.quadraticNormSubgroup (a : F)).index = 2) :
    QuadraticNormIndex F := by
  refine ⟨h2, fun a ha hsq => ?_⟩
  set u : Fˣ := Units.mk0 a ha with hu_def
  have hu : ¬ IsSquare u := by
    rintro ⟨r, hr⟩
    exact hsq ⟨(r : F), by simpa [hu_def] using congrArg Units.val hr⟩
  have hcomap : (normSub h2 a ha).comap (QuotientGroup.mk' _) =
      TauCeti.quadraticNormSubgroup (u : F) := by
    ext b
    rw [Subgroup.mem_comap, QuotientGroup.mk'_apply, ← sqClass_units,
      mem_normSub h2 ha b.ne_zero]
    exact hilbertSolvable_iff_mem_quadraticNormSubgroup h2 u b
  rw [← Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective _), hcomap]
  exact hT u hu

/-- The quadratic norm index at EVERY finite place (dyadic included), from TauCeti. -/
theorem quadraticNormIndex_adic {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) : QuadraticNormIndex (v.adicCompletion K) := by
  haveI : Finite (𝓞 K ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  have h2 : (2 : v.adicCompletion K) ≠ 0 := DischargeReciprocity.two_ne_zero_of_algebra (K := K)
  exact quadraticNormIndex_of_index_two h2 fun a ha =>
    TauCeti.quadraticNormSubgroup_index_eq_two_of_not_isSquare h2 ha

/-- **`DyadicQuadraticNormIndex` PROVED** (v4.36, native TauCeti). -/
theorem dyadicQuadraticNormIndex_proved : DyadicQuadraticNormIndex :=
  fun _ _ _ v _ => quadraticNormIndex_adic v

/-- Cassels' Selmer ratio from QR, MF and local Kummer duality at finite and real places. -/
theorem casselsSelmerRatio_of_kummer (hQR : QuadraticReciprocityK)
    (hMF : MultiquadraticFrobenius) (hK : KummerDualityFiniteReal) : CasselsSelmerRatio :=
  casselsSelmerRatio_of_reduced hQR hMF dyadicQuadraticNormIndex_proved hK

end ManinKP.DischargeCasselsTau

