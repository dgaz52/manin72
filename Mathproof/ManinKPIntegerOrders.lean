module

public import Mathproof.ManinBilinearArithmetic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Algebraic.Integral

@[expose] public section

open scoped nonZeroDivisors
open scoped BigOperators

namespace ManinBilinear

/-- The fraction field of a finite integral domain over the integers is a number field. -/
theorem finiteOrder_numberField (A : Type) [CommRing A] [IsDomain A]
    [CharZero A] [Module.Finite ℤ A] : NumberField (FractionRing A) := by
  let : CharZero (FractionRing A) :=
    charZero_of_injective_algebraMap (IsFractionRing.injective A (FractionRing A))
  let : Algebra.IsAlgebraic ℤ A := Algebra.IsAlgebraic.of_finite ℤ A
  letI : Algebra ℤ (FractionRing A) := Ring.toIntAlgebra _
  let : IsScalarTower ℤ A (FractionRing A) :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let : IsScalarTower ℤ ℚ (FractionRing A) :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have hfin : Module.Finite ℚ (FractionRing A) := by
    rw [← Module.rank_lt_aleph0_iff, Algebra.IsAlgebraic.rank_of_isFractionRing ℤ ℚ A
      (FractionRing A), Module.rank_lt_aleph0_iff]
    infer_instance
  exact { to_charZero := inferInstance, to_finiteDimensional := hfin }

/-- The canonical embedding of an order into the ring of integers of its fraction field. -/
noncomputable def orderToIntegers (A : Type) [CommRing A] [IsDomain A]
    [Module.Finite ℤ A] : A →+* NumberField.RingOfIntegers (FractionRing A) where
  toFun x := by
    letI : Algebra ℤ (FractionRing A) := Ring.toIntAlgebra _
    refine ⟨algebraMap A (FractionRing A) x, ?_⟩
    obtain ⟨P, hm, he⟩ := IsIntegral.of_finite ℤ x
    refine ⟨P, hm, ?_⟩
    change P.eval₂ (algebraMap ℤ (FractionRing A)) (algebraMap A (FractionRing A) x) = 0
    have h : (algebraMap A (FractionRing A)).comp (algebraMap ℤ A) =
        algebraMap ℤ (FractionRing A) := Subsingleton.elim _ _
    rw [← h, ← Polynomial.hom_eval₂, he, map_zero]
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul _ x y)
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ x y)

theorem orderToIntegers_injective (A : Type) [CommRing A] [IsDomain A]
    [Module.Finite ℤ A] : Function.Injective (orderToIntegers A) :=
  fun _ _ h => IsFractionRing.injective A (FractionRing A) (congrArg Subtype.val h)

/-- Common denominator and numerators for any fixed finite list of integral elements. -/
theorem order_clear_denominators (A : Type) [CommRing A] [IsDomain A] [Module.Finite ℤ A]
    {n : ℕ} (x : Fin n → NumberField.RingOfIntegers (FractionRing A)) :
    ∃ (s : A) (num : Fin n → A), s ≠ 0 ∧
      ∀ i, orderToIntegers A (num i) = orderToIntegers A s * x i := by
  classical
  let F := FractionRing A
  let y : Fin n → F := fun i => algebraMap (NumberField.RingOfIntegers F) F (x i)
  let s := IsLocalization.commonDenom A⁰ Finset.univ y
  let num (i : Fin n) := IsLocalization.integerMultiple A⁰ Finset.univ y ⟨i, Finset.mem_univ i⟩
  refine ⟨s, num, ?_, fun i => ?_⟩
  · exact mem_nonZeroDivisors_iff_ne_zero.mp s.property
  · apply Subtype.ext
    change algebraMap A F (num i) = algebraMap A F (s : A) * y i
    simpa only [Submonoid.smul_def, Algebra.smul_def] using
      IsLocalization.map_integerMultiple A⁰ Finset.univ y ⟨i, Finset.mem_univ i⟩

end ManinBilinear

