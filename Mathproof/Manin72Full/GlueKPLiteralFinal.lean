module

public import Mathproof.Manin72Full.GlueKPLiteral

@[expose] public section

/-! # Theorem 2.6 of Koymans–Pagano in the tree, and Manin 7.2 from their Corollary 2.5

For a number field `F` we pass to the Galois closure `L` of `F(i, √5, …, √19)` inside an algebraic
closure, run the descent of `GlueKPLiteral` there, and come back down to `F`. -/

namespace ManinKP

open NumberField IntermediateField
open scoped NumberField

theorem integerSystems_kp (hreal : TotallyRealIntegerSystems)
    (hq : KPQuadraticIntegerRingSystems) (F : Type) [Field F] [NumberField F] :
    SystemDiophantine.{0,0} (integerImage (𝓞 F)) := by
  classical
  let Ω := AlgebraicClosure F
  let : Algebra.IsAlgebraic ℚ F := NumberField.isAlgebraic F
  let : IsAlgClosure ℚ Ω :=
    ⟨AlgebraicClosure.isAlgClosed F, Algebra.IsAlgebraic.trans ℚ F Ω⟩
  let : IsGalois ℚ Ω := IsAlgClosure.isGalois ℚ Ω
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : Ω) two_pos
  have hs : ∀ p : ℕ, ∃ s : Ω, s ^ 2 = (p : Ω) :=
    fun p => IsAlgClosed.exists_pow_nat_eq _ two_pos
  choose s hs using hs
  let T : Set Ω := insert i (s '' (kpPrimes : Set ℕ))
  have hT : Finite T := ((kpPrimes.finite_toSet.image s).insert i).to_subtype
  let E : IntermediateField F Ω := IntermediateField.adjoin F T
  have : FiniteDimensional F E := IntermediateField.finiteDimensional_adjoin
    fun x _ => Algebra.IsIntegral.isIntegral x
  have : FiniteDimensional ℚ E := Module.Finite.trans F E
  let N := normalClosure ℚ E Ω
  let L := ↥N
  let : FiniteDimensional ℚ L := normalClosure.is_finiteDimensional ℚ E Ω
  let : NumberField L := {}
  let : IsGalois ℚ L := IsGalois.normalClosure ℚ E Ω
  have hmem (x : Ω) (hx : x ∈ E) : x ∈ N := by
    apply AlgHom.fieldRange_le_normalClosure ((E.val).restrictScalars ℚ)
    exact ⟨⟨x, hx⟩, rfl⟩
  have hFE (x : F) : algebraMap F Ω x ∈ E := E.algebraMap_mem x
  let f : F →+* L :=
    { toFun := fun x => ⟨algebraMap F Ω x, hmem _ (hFE x)⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y => Subtype.ext (map_mul _ x y)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add _ x y) }
  have hiL : ∃ j : L, j ^ 2 = -1 :=
    ⟨⟨i, hmem _ (IntermediateField.subset_adjoin F T (Set.mem_insert i _))⟩,
      Subtype.ext (by first | exact_mod_cast hi | (push_cast; exact hi))⟩
  have hsL : ∀ p ∈ kpPrimes, ∃ x : L, x ^ 2 = (p : L) := fun p hp =>
    ⟨⟨s p, hmem _ (IntermediateField.subset_adjoin F T
      (Set.mem_insert_of_mem i ⟨p, hp, rfl⟩))⟩, Subtype.ext (by first | exact_mod_cast hs p | (push_cast; exact hs p))⟩
  let g : 𝓞 F →+* 𝓞 L := RingOfIntegers.mapRingHom f
  have hg : Function.Injective g := by
    intro x y h
    apply RingOfIntegers.ext
    apply f.injective
    exact congrArg (fun a : 𝓞 L => (a : L)) h
  have h := systemDiophantine_ringOfIntegers_preimage F L f
    (integerSystems_of_galois_kp hreal hq L hiL hsL)
  have he : g ⁻¹' integerImage (𝓞 L) = integerImage (𝓞 F) := by
    ext x
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨z, hg ?_⟩
      exact (map_intCast g z).trans hz
    · rintro ⟨z, rfl⟩
      exact ⟨z, (map_intCast g z).symm⟩
  exact he ▸ h

/-- KP Corollary 2.5 + Mordell–Weil + the Poonen set give the restricted relative definitions. -/
theorem kpQuadraticIntegerRingSystems_of (hMW : MordellWeilNumberField)
    (hKP : KoymansPaganoCorollary25) (hP : PoonenSetProperties) :
    KPQuadraticIntegerRingSystems := by
  intro K _ _ _ hi hsq L hL hw hmax
  classical
  have : IsGalois L K := IsGalois.tower_top_of_isGalois ℚ L K
  have hsqL : ∀ p ∈ kpPrimes, ∃ x : L, x ^ 2 = (p : L) := by
    intro p hp
    obtain ⟨y, hy⟩ := hsq p hp
    have hyL : y ∈ L := hmax y (mem_maximalRealSubfield_of_sq_eq y p
      (by exact_mod_cast (show 0 < p by
        simp only [kpPrimes, Finset.mem_insert, Finset.mem_singleton] at hp
        omega)) (by simpa using hy))
    exact ⟨⟨y, hyL⟩, Subtype.ext (by simpa using hy)⟩
  have hcurve : RankStableCurve L K := hKP L K hL hi inferInstance hw hsqL
  obtain ⟨D⟩ := exists_rankStableData_of_curve hMW L K hcurve
  obtain ⟨S, hS, hsub, happ⟩ := hP L K hL D
  exact systemDiophantine_ringOfIntegers_of_fractionApproximation S hS hsub
    (fractionApproximation_of_coprimeFractionApproximation happ)

/-- Manin 7.2 from the literal Koymans–Pagano Corollary 2.5 (modulo the lane inputs). -/
theorem manin72_of_poonen_kp25 (hreal : TotallyRealIntegerSystems)
    (hMW : MordellWeilNumberField) (hP : PoonenSetProperties)
    (hKP : KoymansPaganoCorollary25) {m n p : ℕ}
    (B : (Fin m → ℤ) →ₗ[ℤ] (Fin n → ℤ) →ₗ[ℤ] (Fin p → ℤ)) (hB : B ≠ 0) :
    ¬ ComputablePred (ManinBilinear.rawSat B) := by
  apply ManinBilinear.manin_bilinear_of_koymans_pagano B hB
  apply ManinBilinear.koymansPaganoFiniteFree_iff_numberRings.mpr
  intro K _ _ n b
  have h := integerSystems_kp hreal (kpQuadraticIntegerRingSystems_of hMW hKP hP) K
  exact ManinBilinear.KPDPRM.not_computablePred_gateSat_of_intGateDefinable b
    ManinBilinear.KPDPRM.not_computablePred_integerGateSat
    (ManinBilinear.KPDPRM.intGateDefinable_of_systemDiophantine _
      (ManinBilinear.basisDecode_surjective b) h)

end ManinKP

