module

public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.LinearAlgebra.Dimension.Torsion.Finite

@[expose] public section

namespace ManinKP

section QuadraticRank

variable {M : Type*} [AddCommGroup M]

/-- The subgroup fixed by an endomorphism, written as an integer submodule. -/
def involutionFixed (s : M →ₗ[ℤ] M) : Submodule ℤ M :=
  LinearMap.ker (s - LinearMap.id)

/-- The subgroup on which an endomorphism acts as negation. -/
def involutionAnti (s : M →ₗ[ℤ] M) : Submodule ℤ M :=
  LinearMap.ker (s + LinearMap.id)

/-- The range of `s - 1` is contained in the anti-invariants. -/
theorem range_sub_id_le_involutionAnti (s : M →ₗ[ℤ] M) (hs : Function.Involutive s) :
    LinearMap.range (s - LinearMap.id) ≤ involutionAnti s := by
  rintro _ ⟨x, rfl⟩
  change s (s x - x) + (s x - x) = 0
  rw [map_sub, hs x]
  abel

theorem neg_double_mem_involutionRange (s : M →ₗ[ℤ] M)
    (x : involutionAnti s) :
    (-2 : ℤ) • (x : M) ∈ LinearMap.range (s - LinearMap.id) := by
  refine ⟨x, ?_⟩
  have hx : s (x : M) + (x : M) = 0 := x.property
  have he : s (x : M) = -(x : M) := eq_neg_of_add_eq_zero_left hx
  change s (x : M) - (x : M) = (-2 : ℤ) • (x : M)
  rw [he]
  abel

/-- The image of `s - 1` has full rank in the anti-invariants because the
remaining quotient is killed by two. This does not discard torsion in
the original group. -/
theorem finrank_range_sub_id_eq_involutionAnti [Module.Finite ℤ M]
    (s : M →ₗ[ℤ] M) (hs : Function.Involutive s) :
    Module.finrank ℤ (LinearMap.range (s - LinearMap.id)) =
      Module.finrank ℤ (involutionAnti s) := by
  let A := involutionAnti s
  let R := LinearMap.range (s - LinearMap.id)
  have hle : R ≤ A := range_sub_id_le_involutionAnti s hs
  let T : Submodule ℤ A := R.comap A.subtype
  have ht : Module.IsTorsion ℤ (A ⧸ T) := by
    intro y
    refine ⟨⟨-2, mem_nonZeroDivisors_of_ne_zero (by decide)⟩, ?_⟩
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective T y
    change (-2 : ℤ) • T.mkQ x = 0
    rw [← map_smul]
    apply (Submodule.Quotient.mk_eq_zero T).2
    change (-2 : ℤ) • (x : M) ∈ R
    exact neg_double_mem_involutionRange s x
  have he := T.finrank_quotient_add_finrank
  rw [ht.finrank_eq_zero, zero_add] at he
  exact (Submodule.comapSubtypeEquivOfLe hle).finrank_eq.symm.trans he

/-- Rank decomposes as fixed rank plus anti-invariant rank for an involution
on a finitely generated abelian group. -/
theorem finrank_involution_fixed_add_anti [Module.Finite ℤ M]
    (s : M →ₗ[ℤ] M) (hs : Function.Involutive s) :
    Module.finrank ℤ (involutionFixed s) + Module.finrank ℤ (involutionAnti s) =
      Module.finrank ℤ M := by
  let f : M →ₗ[ℤ] M := s - LinearMap.id
  have h := (LinearMap.ker f).finrank_quotient_add_finrank
  rw [f.quotKerEquivRange.finrank_eq] at h
  rw [← finrank_range_sub_id_eq_involutionAnti s hs]
  change Module.finrank ℤ (LinearMap.ker f) + Module.finrank ℤ (LinearMap.range f) = _
  exact (add_comm _ _).trans h

/-- An exact rank-stability criterion using the anti-invariant group. -/
theorem finrank_involution_fixed_eq_iff_anti_torsion [Module.Finite ℤ M]
    (s : M →ₗ[ℤ] M) (hs : Function.Involutive s) :
    Module.finrank ℤ (involutionFixed s) = Module.finrank ℤ M ↔
      Module.IsTorsion ℤ (involutionAnti s) := by
  have h := finrank_involution_fixed_add_anti s hs
  rw [← Module.finrank_eq_zero_iff_isTorsion]
  omega

/-- Quadratic twist interface: if the base points and twisted points identify
with the fixed and anti-fixed subgroups, respectively, their ranks add to
the ambient rank. -/
theorem finrank_eq_add_of_involution_ranges
    {P Q : Type*} [AddCommGroup P] [AddCommGroup Q] [Module.Finite ℤ M]
    (s : M →ₗ[ℤ] M) (hs : Function.Involutive s)
    (f : P →ₗ[ℤ] M) (g : Q →ₗ[ℤ] M)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hF : LinearMap.range f = involutionFixed s)
    (hA : LinearMap.range g = involutionAnti s) :
    Module.finrank ℤ P + Module.finrank ℤ Q = Module.finrank ℤ M := by
  have h := finrank_involution_fixed_add_anti s hs
  rw [← hF, ← hA, ← (LinearEquiv.ofInjective f hf).finrank_eq,
    ← (LinearEquiv.ofInjective g hg).finrank_eq] at h
  exact h

end QuadraticRank

end ManinKP


