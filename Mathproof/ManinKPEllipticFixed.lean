module

public import Mathproof.ManinKPInvolutionRank
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.FieldTheory.Galois.Basic

@[expose] public section

namespace ManinKP

open WeierstrassCurve.Affine
open scoped WeierstrassCurve.Affine

section QuadraticPoints

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [DecidableEq K] [DecidableEq L]
variable (W : WeierstrassCurve.Affine K)

/-- The Galois action on points of a base-changed Weierstrass curve. -/
noncomputable def ellipticGaloisAction (s : L ≃ₐ[K] L) :
    (W⁄L).Point →ₗ[ℤ] (W⁄L).Point :=
  (Point.map (W' := W) s.toAlgHom).toIntLinearMap

/-- The inclusion of base-field points. -/
noncomputable def ellipticBasePoints :
    (W⁄K).Point →ₗ[ℤ] (W⁄L).Point :=
  (Point.baseChange (W' := W) K L).toIntLinearMap

theorem ellipticBasePoints_injective : Function.Injective (ellipticBasePoints W (L := L)) :=
  Point.map_injective (W' := W) (Algebra.ofId K L)

omit [DecidableEq K] in
theorem ellipticGaloisAction_involutive (s : L ≃ₐ[K] L) (hs : Function.Involutive s) :
    Function.Involutive (ellipticGaloisAction W s) := by
  intro P
  change Point.map s.toAlgHom (Point.map s.toAlgHom P) = P
  rw [Point.map_map]
  have h : s.toAlgHom.comp s.toAlgHom = AlgHom.id K L := by
    ext x
    exact hs x
  rw [h]
  cases P <;> rfl

omit [DecidableEq K] [DecidableEq L] in
/-- A scalar fixed by the nontrivial automorphism of a quadratic Galois
extension comes from the base field. -/
theorem mem_range_of_quadraticAut_fixed [FiniteDimensional K L] [IsGalois K L]
    (hd : Module.finrank K L = 2) (s : L ≃ₐ[K] L) (hs : s ≠ 1)
    (x : L) (hx : s x = x) : x ∈ Set.range (algebraMap K L) := by
  have hc := (IsGalois.card_aut_eq_finrank K L).trans hd
  have hu := (Nat.card_eq_two_iff' (1 : L ≃ₐ[K] L)).mp hc
  apply (IsGalois.mem_range_algebraMap_iff_fixed x).mpr
  intro t
  by_cases ht : t = 1
  · simp [ht]
  · rwa [ExistsUnique.unique hu ht hs]


/-- For the nontrivial automorphism of a quadratic Galois extension, the
fixed points of the curve are exactly its base-field points. -/
theorem ellipticBasePoints_range_eq_fixed [FiniteDimensional K L] [IsGalois K L]
    (hd : Module.finrank K L = 2) (s : L ≃ₐ[K] L) (hs : s ≠ 1) :
    LinearMap.range (ellipticBasePoints W (L := L)) =
      involutionFixed (ellipticGaloisAction W s) := by
  have hcoord := mem_range_of_quadraticAut_fixed hd s hs
  ext P
  change (∃ Q, ellipticBasePoints W (L := L) Q = P) ↔ ellipticGaloisAction W s P - P = 0
  rw [sub_eq_zero]
  constructor
  · rintro ⟨Q, rfl⟩
    exact Point.map_baseChange s.toAlgHom Q
  · intro hP
    cases P with
    | zero => exact ⟨0, rfl⟩
    | some x y hxy =>
      change Point.map s.toAlgHom (Point.some x y hxy) = Point.some x y hxy at hP
      have hxy' : s.toAlgHom x = x ∧ s.toAlgHom y = y := by
        simpa only [Point.map_some, Point.some.injEq] using hP
      obtain ⟨a, rfl⟩ := hcoord x hxy'.1
      obtain ⟨b, rfl⟩ := hcoord y hxy'.2
      have hab := (W.baseChange_nonsingular (Algebra.ofId K L).injective a b).mp hxy
      exact ⟨Point.some a b hab, rfl⟩

/-- The rank of a Weierstrass curve after a quadratic extension is the sum
of the base rank and the anti-invariant rank. The finite-generation input
can be supplied by Mordell–Weil over the larger field. -/
theorem elliptic_finrank_quadratic [FiniteDimensional K L] [IsGalois K L]
    [Module.Finite ℤ (W⁄L).Point]
    (hd : Module.finrank K L = 2) (s : L ≃ₐ[K] L) (hs : s ≠ 1) :
    Module.finrank ℤ (W⁄K).Point +
        Module.finrank ℤ (involutionAnti (ellipticGaloisAction W s)) =
      Module.finrank ℤ (W⁄L).Point := by
  have hc := (IsGalois.card_aut_eq_finrank K L).trans hd
  have hs2 : s ^ 2 = 1 := hc ▸ (pow_card_eq_one' (x := s))
  have hi : Function.Involutive s := by
    intro x
    simpa only [pow_two, AlgEquiv.mul_apply, AlgEquiv.one_apply] using
      congrArg (fun e : L ≃ₐ[K] L => e x) hs2
  have h := finrank_involution_fixed_add_anti _ (ellipticGaloisAction_involutive W s hi)
  rw [← ellipticBasePoints_range_eq_fixed W hd s hs,
    ← (LinearEquiv.ofInjective _ (ellipticBasePoints_injective W (L := L))).finrank_eq] at h
  exact h

/-- Rank stability holds precisely when all anti-invariant points are torsion. -/
theorem elliptic_finrank_quadratic_eq_iff [FiniteDimensional K L] [IsGalois K L]
    [Module.Finite ℤ (W⁄L).Point]
    (hd : Module.finrank K L = 2) (s : L ≃ₐ[K] L) (hs : s ≠ 1) :
    Module.finrank ℤ (W⁄K).Point = Module.finrank ℤ (W⁄L).Point ↔
      Module.IsTorsion ℤ (involutionAnti (ellipticGaloisAction W s)) := by
  have h := elliptic_finrank_quadratic W hd s hs
  rw [← Module.finrank_eq_zero_iff_isTorsion]
  omega

end QuadraticPoints

end ManinKP


