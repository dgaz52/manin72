module

public import Mathproof.Manin72Full.GlueKPStatement
public import Mathproof.Manin72Arithmetic

@[expose] public section

/-! # Assembly of Manin 7.2 from rank stability (lane 4)

`PoonenSetProperties` is the combined output of lanes 2 and 3: from the rank-stable data of a
quadratic Galois extension, a subset `S ⊆ L` that is a fraction system, lies in `K`, and has
coprime fraction approximation. Once lanes 2/3 land it is discharged in `GlueFinal`. -/

namespace ManinKP

open scoped NumberField

/-- The output of lanes 2 (`FractionSystem S`, `S ⊆ K`) and 3 (`CoprimeFractionApproximation S`). -/
def PoonenSetProperties : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] [DecidableEq K] [DecidableEq L],
    Module.finrank K L = 2 → RankStableData K L →
    ∃ S : Set L, FractionSystem S ∧ S ⊆ Set.range (algebraMap K L) ∧
      CoprimeFractionApproximation S

theorem quadraticCoprimeFractionSystems_of_rankStability_of_poonen
    (hMW : MordellWeilNumberField) (hKP : KoymansPaganoRankStability)
    (hP : PoonenSetProperties) : QuadraticCoprimeFractionSystems := by
  intro L _ _ _ K hK
  classical
  have : IsGalois K L := IsGalois.tower_top_of_isGalois ℚ K L
  obtain ⟨D⟩ := exists_rankStableData hMW hKP K L hK
  exact hP K L hK D

theorem manin72_of_poonen (hreal : TotallyRealIntegerSystems)
    (hMW : MordellWeilNumberField) (hP : PoonenSetProperties)
    (hKP : KoymansPaganoRankStability) {m n p : ℕ}
    (B : (Fin m → ℤ) →ₗ[ℤ] (Fin n → ℤ) →ₗ[ℤ] (Fin p → ℤ)) (hB : B ≠ 0) :
    ¬ ComputablePred (ManinBilinear.rawSat B) :=
  manin_bilinear_of_real_and_coprimeFractionSystems B hB hreal
    (quadraticCoprimeFractionSystems_of_rankStability_of_poonen hMW hKP hP)

end ManinKP

