module

public import Mathproof.ManinBilinearInput
public import Mathlib.Algebra.Module.Torsion.Pi
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib

@[expose] public section

/-! The radical quotients in Manin's reduction are finite free integer lattices. -/

namespace ManinBilinear

theorem quotientFinite {M : Type*} [AddCommGroup M] [Module ℤ M]
    [Module.Free ℤ M] [Module.Finite ℤ M] (S : Submodule ℤ M) :
    Module.Finite ℤ (M ⧸ S) := by
  let e := Module.finBasis ℤ M
  let q := S.mkQ.toAddMonoidHom.comp e.equivFun.symm.toAddEquiv.toAddMonoidHom
  apply Module.Finite.of_surjective q.toIntLinearMap
  exact (Submodule.Quotient.mk_surjective S).comp e.equivFun.symm.surjective

theorem torsionFree_of_injective_bilinear
    {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {p : ℕ} (C : M →ₗ[ℤ] N →ₗ[ℤ] (Fin p → ℤ)) (hC : Function.Injective C) :
    Module.IsTorsionFree ℤ M := by
  let q : M →+ (N → Fin p → ℤ) :=
    { toFun := fun x y => C x y
      map_zero' := by funext y; simp
      map_add' := by intro x x'; funext y; simp [LinearMap.add_apply] }
  have hq : Function.Injective q := by
    intro a b h
    apply hC
    exact LinearMap.ext (fun y => congrFun h y)
  let f := q.toIntLinearMap
  exact Function.Injective.moduleIsTorsionFree f hq (fun r x => map_smul f r x)

section ReducedLattices

variable {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    [Module ℤ U] [Module ℤ V] {p : ℕ}
    (B : U →ₗ[ℤ] V →ₗ[ℤ] (Fin p → ℤ))

instance leftReducedFinite [Module.Free ℤ U] [Module.Finite ℤ U] :
    Module.Finite ℤ (LeftReduced B) := quotientFinite B.ker

instance rightReducedFinite [Module.Free ℤ V] [Module.Finite ℤ V] :
    Module.Finite ℤ (RightReduced B) := quotientFinite B.flip.ker

instance leftReducedTorsionFree : Module.IsTorsionFree ℤ (LeftReduced B) :=
  torsionFree_of_injective_bilinear (reduced B) (reduced_left_injective B)

instance rightReducedTorsionFree : Module.IsTorsionFree ℤ (RightReduced B) :=
  torsionFree_of_injective_bilinear (reduced B).flip (reduced_right_injective B)

noncomputable def reducedBasis [Module.Free ℤ U] [Module.Finite ℤ U]
    [Module.Free ℤ V] [Module.Finite ℤ V] :
    (Σ n, Module.Basis (Fin n) ℤ (LeftReduced B)) ×
    (Σ n, Module.Basis (Fin n) ℤ (RightReduced B)) :=
  ⟨Module.basisOfFiniteTypeTorsionFree', Module.basisOfFiniteTypeTorsionFree'⟩

theorem leftReduced_nontrivial (h : B ≠ 0) : Nontrivial (LeftReduced B) := by
  by_contra hn
  letI : Subsingleton (LeftReduced B) := not_nontrivial_iff_subsingleton.mp hn
  apply reduced_ne_zero B h
  apply LinearMap.ext
  intro u
  rw [Subsingleton.elim u 0, map_zero]
  rfl


end ReducedLattices
end ManinBilinear
