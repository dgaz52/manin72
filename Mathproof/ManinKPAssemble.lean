module

public import Mathproof.ManinKPTransitivity
public import Mathproof.ManinKPDescent
public import Mathproof.ManinKPSystemGates
public import Mathproof.ManinKPSpan
public import Mathproof.ManinKPFinal
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section

namespace ManinKP

open NumberField IntermediateField
open scoped NumberField

/-- The classical totally real base case in finite polynomial-system syntax. -/
def TotallyRealIntegerSystems : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsTotallyReal K],
    SystemDiophantine.{0,0} (integerImage (𝓞 K))

/-- The relative definition needed by the quadratic descent in a Galois closure. -/
def QuadraticIntegerRingSystems : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (L : IntermediateField ℚ K), Module.finrank L K = 2 →
    SystemDiophantine.{0,0} (Set.range (RingOfIntegers.mapRingHom L.val.toRingHom))

theorem integerSystems_of_galois (hreal : TotallyRealIntegerSystems)
    (hquad : QuadraticIntegerRingSystems)
    (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    SystemDiophantine.{0,0} (integerImage (𝓞 K)) := by
  let E := maximalRealSubfield K
  let f : 𝓞 E →+* 𝓞 K := RingOfIntegers.mapRingHom E.subtype
  have hf : Function.Injective f := by
    intro x y h
    apply RingOfIntegers.ext
    apply E.subtype.injective
    exact congrArg (fun a : 𝓞 K => (a : K)) h
  exact systemDiophantine_integerImage_of_range f hf
    (systemDiophantine_realRing_of_quadratic K (hquad K)) (hreal E)

theorem integerSystems_of_real_and_quadratic (hreal : TotallyRealIntegerSystems)
    (hquad : QuadraticIntegerRingSystems)
    (K : Type) [Field K] [NumberField K] :
    SystemDiophantine.{0,0} (integerImage (𝓞 K)) := by
  let : Algebra.IsAlgebraic ℚ K := NumberField.isAlgebraic K
  let : IsAlgClosure ℚ (AlgebraicClosure K) :=
    ⟨AlgebraicClosure.isAlgClosed K, Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)⟩
  let : IsGalois ℚ (AlgebraicClosure K) := IsAlgClosure.isGalois ℚ (AlgebraicClosure K)
  let L := ↥(normalClosure ℚ K (AlgebraicClosure K))
  let : FiniteDimensional ℚ L := normalClosure.is_finiteDimensional ℚ K (AlgebraicClosure K)
  let : NumberField L := {}
  let : IsGalois ℚ L := IsGalois.normalClosure ℚ K (AlgebraicClosure K)
  let f : K →+* L := algebraMap K L
  let g : 𝓞 K →+* 𝓞 L := RingOfIntegers.mapRingHom f
  have hg : Function.Injective g := by
    intro x y h
    apply RingOfIntegers.ext
    apply f.injective
    exact congrArg (fun a : 𝓞 L => (a : L)) h
  have h := systemDiophantine_ringOfIntegers_preimage K L f
    (integerSystems_of_galois hreal hquad L)
  have he : g ⁻¹' integerImage (𝓞 L) = integerImage (𝓞 K) := by
    ext x
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨z, hg ?_⟩
      exact (map_intCast g z).trans hz
    · rintro ⟨z, rfl⟩
      exact ⟨z, (map_intCast g z).symm⟩
  exact he ▸ h


theorem koymansPaganoFiniteFree_of_real_and_quadratic (hreal : TotallyRealIntegerSystems)
    (hquad : QuadraticIntegerRingSystems) : ManinBilinear.KoymansPaganoFiniteFree := by
  apply ManinBilinear.koymansPaganoFiniteFree_iff_numberRings.mpr
  intro K _ _ n b
  have h := integerSystems_of_real_and_quadratic hreal hquad K
  exact ManinBilinear.KPDPRM.not_computablePred_gateSat_of_intGateDefinable b
    ManinBilinear.KPDPRM.not_computablePred_integerGateSat
    (ManinBilinear.KPDPRM.intGateDefinable_of_systemDiophantine _
      (ManinBilinear.basisDecode_surjective b) h)

theorem manin_bilinear_of_real_and_quadratic {m n p : ℕ}
    (B : (Fin m → ℤ) →ₗ[ℤ] (Fin n → ℤ) →ₗ[ℤ] (Fin p → ℤ)) (hB : B ≠ 0)
    (hreal : TotallyRealIntegerSystems) (hquad : QuadraticIntegerRingSystems) :
    ¬ ComputablePred (ManinBilinear.rawSat B) :=
  ManinBilinear.manin_bilinear_of_koymans_pagano B hB
    (koymansPaganoFiniteFree_of_real_and_quadratic hreal hquad)

/-- A quadratic Diophantine sandwich suffices by finite spanning over the integers. -/
def QuadraticIntegerSandwichSystems : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (L : IntermediateField ℚ K), Module.finrank L K = 2 →
    ∃ S : Set (𝓞 K), SystemDiophantine.{0,0} S ∧ integerImage (𝓞 K) ⊆ S ∧
      S ⊆ Set.range (RingOfIntegers.mapRingHom L.val.toRingHom)

theorem quadraticIntegerRingSystems_of_sandwich (h : QuadraticIntegerSandwichSystems) :
    QuadraticIntegerRingSystems := by
  intro K _ _ _ L hL
  obtain ⟨S, hS, hInt, hSub⟩ := h K L hL
  exact systemDiophantine_ringOfIntegers_of_integer_subset
    L.val.toRingHom hS hInt hSub

theorem manin_bilinear_of_real_and_quadratic_sandwich {m n p : ℕ}
    (B : (Fin m → ℤ) →ₗ[ℤ] (Fin n → ℤ) →ₗ[ℤ] (Fin p → ℤ)) (hB : B ≠ 0)
    (hreal : TotallyRealIntegerSystems) (hquad : QuadraticIntegerSandwichSystems) :
    ¬ ComputablePred (ManinBilinear.rawSat B) :=
  manin_bilinear_of_real_and_quadratic B hB hreal
    (quadraticIntegerRingSystems_of_sandwich hquad)

end ManinKP




