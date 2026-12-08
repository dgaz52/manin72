module

public import Mathlib.LinearAlgebra.Basis.Bilinear
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.Algebra.Module.Torsion.Pi

@[expose] public section

/-! Integral adjoints and their central multiplication encoding for Manin's conjecture. -/

namespace ManinBilinear

set_option linter.style.haveILetI false

variable {U V W : Type*}
  [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
  [Module ℤ U] [Module ℤ V] [Module ℤ W]

abbrev EndPair (U V : Type*) [AddCommGroup U] [AddCommGroup V] [Module ℤ U] [Module ℤ V] :=
  Module.End ℤ U × (Module.End ℤ V)ᵐᵒᵖ

def IsAdjoint (β : U →ₗ[ℤ] V →ₗ[ℤ] W) (a : EndPair U V) : Prop :=
  ∀ u v, β (a.1 u) v = β u (MulOpposite.unop a.2 v)

def adjointRing (β : U →ₗ[ℤ] V →ₗ[ℤ] W) : Subring (EndPair U V) where
  carrier := { a | IsAdjoint β a }
  zero_mem' := by
    intro u v
    change β 0 v = β u 0
    simp
  one_mem' := fun _ _ => rfl
  add_mem' {a b} ha hb := by
    intro u v
    change β (a.1 u + b.1 u) v = β u (MulOpposite.unop a.2 v + MulOpposite.unop b.2 v)
    simp only [map_add, LinearMap.add_apply]
    rw [ha u v, hb u v]
  neg_mem' {a} ha := by
    intro u v
    change β (-a.1 u) v = β u (-MulOpposite.unop a.2 v)
    simp only [map_neg, LinearMap.neg_apply]
    rw [ha u v]
  mul_mem' {a b} ha hb := by
    intro u v
    change β (a.1 (b.1 u)) v = β u (MulOpposite.unop b.2 (MulOpposite.unop a.2 v))
    rw [ha (b.1 u) v, hb u (MulOpposite.unop a.2 v)]

abbrev Adjoint (β : U →ₗ[ℤ] V →ₗ[ℤ] W) := ↥(adjointRing β)

abbrev centerRing (β : U →ₗ[ℤ] V →ₗ[ℤ] W) : Subring (Adjoint β) :=
  Subring.center (Adjoint β)

abbrev Center (β : U →ₗ[ℤ] V →ₗ[ℤ] W) := ↥(centerRing β)

variable {β : U →ₗ[ℤ] V →ₗ[ℤ] W}

def left (a : Adjoint β) : Module.End ℤ U := a.val.1

def right (a : Adjoint β) : Module.End ℤ V := MulOpposite.unop a.val.2

theorem adjoint_spec (a : Adjoint β) (u : U) (v : V) : β (left a u) v = β u (right a v) :=
  a.property u v

@[simp] theorem left_add (a b : Adjoint β) : left (a+b) = left a + left b := rfl
@[simp] theorem left_mul (a b : Adjoint β) : left (a*b) = left a * left b := rfl
@[simp] theorem left_zero : left (0 : Adjoint β) = 0 := rfl

theorem left_injective (hβ : ∀ v : V, (∀ u : U, β u v = 0) → v = 0) :
    Function.Injective (left (β := β)) := by
  intro a b h
  have hright : right a = right b := by
    ext v
    apply sub_eq_zero.mp
    apply hβ
    intro u
    rw [map_sub, ← adjoint_spec a, ← adjoint_spec b, h, sub_self]
  apply Subtype.ext
  exact Prod.ext h (MulOpposite.unop_injective hright)

theorem isAdjoint_iff_basis {ι κ : Type*} (e : Module.Basis ι ℤ U)
    (f : Module.Basis κ ℤ V) (a : EndPair U V) :
    IsAdjoint β a ↔ ∀ i j, β (a.1 (e i)) (f j) = β (e i) (MulOpposite.unop a.2 (f j)) := by
  refine ⟨fun h i j => h (e i) (f j), fun h => ?_⟩
  let g : U →ₗ[ℤ] V →ₗ[ℤ] W := β.comp a.1
  let precomp : (V →ₗ[ℤ] W) →+ (V →ₗ[ℤ] W) :=
    { toFun := fun T => T.comp (MulOpposite.unop a.2)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let k : U →ₗ[ℤ] V →ₗ[ℤ] W := precomp.toIntLinearMap.comp β
  have eq : g = k := e.ext (fun i => f.ext (fun j => h i j))
  intro u v
  exact congrArg (fun b : U →ₗ[ℤ] V →ₗ[ℤ] W => b u v) eq

theorem left_eq_iff_basis {ι κ : Type*} (e : Module.Basis ι ℤ U)
    (f : Module.Basis κ ℤ V) (hβ : ∀ u : U, (∀ v : V, β u v = 0) → u = 0)
    (A B : Module.End ℤ U) :
    A = B ↔ ∀ i j, β (A (e i)) (f j) = β (B (e i)) (f j) := by
  refine ⟨fun h i j => h ▸ rfl, fun h => e.ext fun i => ?_⟩
  apply sub_eq_zero.mp
  apply hβ
  intro v
  have eq : β (A (e i)) = β (B (e i)) := f.ext (h i)
  have hval := LinearMap.congr_fun eq v
  simp only [map_sub, LinearMap.sub_apply, hval, sub_self]

theorem adjoint_eq_iff_basis {ι κ : Type*} (e : Module.Basis ι ℤ U)
    (f : Module.Basis κ ℤ V) (hl : ∀ u : U, (∀ v : V, β u v = 0) → u = 0)
    (hr : ∀ v : V, (∀ u : U, β u v = 0) → v = 0) (a b : Adjoint β) :
    a = b ↔ ∀ i j, β (left a (e i)) (f j) = β (left b (e i)) (f j) :=
  (left_injective (β := β) hr).eq_iff.symm.trans (left_eq_iff_basis e f hl _ _)

theorem mul_eq_iff_basis {ι κ : Type*} (e : Module.Basis ι ℤ U)
    (f : Module.Basis κ ℤ V) (hl : ∀ u : U, (∀ v : V, β u v = 0) → u = 0)
    (hr : ∀ v : V, (∀ u : U, β u v = 0) → v = 0) (a b c : Adjoint β) :
    a * b = c ↔ ∀ i j, β (left b (e i)) (right a (f j)) = β (left c (e i)) (f j) := by
  rw [adjoint_eq_iff_basis e f hl hr]
  simp only [left_mul, Module.End.mul_apply, adjoint_spec]

theorem add_eq_iff_basis {ι κ : Type*} (e : Module.Basis ι ℤ U)
    (f : Module.Basis κ ℤ V) (hl : ∀ u : U, (∀ v : V, β u v = 0) → u = 0)
    (hr : ∀ v : V, (∀ u : U, β u v = 0) → v = 0) (a b c : Adjoint β) :
    a + b = c ↔ ∀ i j, β (left a (e i)) (f j) + β (left b (e i)) (f j) =
      β (left c (e i)) (f j) := by
  rw [adjoint_eq_iff_basis e f hl hr]
  simp only [left_add, LinearMap.add_apply, map_add]

theorem commute_iff_basis {ι κ : Type*} (e : Module.Basis ι ℤ U)
    (f : Module.Basis κ ℤ V) (hl : ∀ u : U, (∀ v : V, β u v = 0) → u = 0)
    (hr : ∀ v : V, (∀ u : U, β u v = 0) → v = 0) (a b : Adjoint β) :
    b * a = a * b ↔ ∀ i j, β (left a (e i)) (right b (f j)) =
      β (left b (e i)) (right a (f j)) := by
  rw [← (left_injective (β := β) hr).eq_iff, left_eq_iff_basis e f hl]
  simp only [left_mul, Module.End.mul_apply, adjoint_spec]

noncomputable def adjointEmbedding (β : U →ₗ[ℤ] V →ₗ[ℤ] W) :
    Adjoint β →ₗ[ℤ] EndPair U V :=
  (adjointRing β).subtype.toAddMonoidHom.toIntLinearMap

noncomputable def endCoordinates {ι : Type*} (e : Module.Basis ι ℤ U) :
    Module.End ℤ U →+ (ι → ι → ℤ) where
  toFun A i j := e.repr (A (e i)) j
  map_zero' := by
    funext i j
    simp
  map_add' A B := by
    funext i j
    simp

theorem endCoordinates_injective {ι : Type*} (e : Module.Basis ι ℤ U) :
    Function.Injective (endCoordinates e) := by
  intro A B eq
  apply e.ext
  intro i
  apply e.repr.injective
  exact Finsupp.ext fun j => congrFun (congrFun eq i) j

theorem endFinite [Module.Free ℤ U] [Module.Finite ℤ U] :
    Module.Finite ℤ (Module.End ℤ U) :=
  Module.Finite.of_injective (endCoordinates (Module.finBasis ℤ U)).toIntLinearMap
    (endCoordinates_injective (Module.finBasis ℤ U))

theorem adjointFinite [Module.Free ℤ U] [Module.Finite ℤ U]
    [Module.Free ℤ V] [Module.Finite ℤ V] : Module.Finite ℤ (Adjoint β) := by
  haveI : Module.Finite ℤ (Module.End ℤ U) := endFinite
  haveI : Module.Finite ℤ (Module.End ℤ V) := endFinite
  haveI : IsNoetherian ℤ ((Module.End ℤ V)ᵐᵒᵖ) :=
    isNoetherian_of_linearEquiv (MulOpposite.opLinearEquiv ℤ)
  haveI : IsNoetherian ℤ (EndPair U V) := isNoetherian_prod
  exact Module.Finite.of_injective (adjointEmbedding β) Subtype.val_injective

theorem centerFinite [Module.Free ℤ U] [Module.Finite ℤ U]
    [Module.Free ℤ V] [Module.Finite ℤ V] : Module.Finite ℤ (Center β) := by
  haveI := adjointFinite (β := β)
  exact Module.Finite.of_injective
    (centerRing β).subtype.toAddMonoidHom.toIntLinearMap Subtype.val_injective

theorem adjointGenerators [Module.Free ℤ U] [Module.Finite ℤ U]
    [Module.Free ℤ V] [Module.Finite ℤ V] :
    ∃ d, ∃ g : Fin d → Adjoint β, Submodule.span ℤ (Set.range g) = ⊤ := by
  haveI := adjointFinite (β := β)
  exact Module.Finite.exists_fin

theorem centerFiniteType [Module.Free ℤ U] [Module.Finite ℤ U]
    [Module.Free ℤ V] [Module.Finite ℤ V] : Algebra.FiniteType ℤ (Center β) := by
  haveI := centerFinite (β := β)
  infer_instance

theorem centerCharZero [Nontrivial U] [Module.IsTorsionFree ℤ U] : CharZero (Center β) := by
  refine ⟨fun m n h => ?_⟩
  obtain ⟨u, hu⟩ := exists_ne (0 : U)
  let φ : Adjoint β →+* Module.End ℤ U :=
    (RingHom.fst _ _).comp (adjointRing β).subtype
  have eq := congrArg (fun a : Center β => φ ((centerRing β).subtype a) u) h
  have hs : (m : ℤ) • u = (n : ℤ) • u := by
    simpa only [map_natCast, Module.End.natCast_apply, natCast_zsmul] using eq
  have he : (m : ℤ) = (n : ℤ) := by
    apply smul_left_injective ℤ hu
    change (inferInstance : Module ℤ U).smul (m : ℤ) u =
      (inferInstance : Module ℤ U).smul (n : ℤ) u
    simpa only [int_smul_eq_zsmul] using hs
  exact Int.natCast_inj.mp he

theorem center_mem_iff_generators {ι : Type*} (g : ι → Adjoint β)
    (hg : Submodule.span ℤ (Set.range g) = ⊤) (a : Adjoint β) :
    a ∈ centerRing β ↔ ∀ i, g i * a = a * g i := by
  rw [centerRing, Subring.mem_center_iff]
  refine ⟨fun h i => h (g i), fun h b => ?_⟩
  have hb : b ∈ Submodule.span ℤ (Set.range g) := by rw [hg]; exact Submodule.mem_top
  exact Submodule.span_induction (s := Set.range g) (p := fun b _ => b * a = a * b)
    (fun b hb => by obtain ⟨i, rfl⟩ := hb; exact h i)
    (by simp)
    (fun b c _ _ hb hc => by simp only [add_mul, mul_add, hb, hc])
    (fun z b _ hb => by
      change AddMonoidHom.mulRight a (z • b) = AddMonoidHom.mulLeft a (z • b)
      rw [map_zsmul, map_zsmul]
      exact congrArg (z • ·) hb)
    hb

theorem center_mem_iff_generator_equations {ι κ σ : Type*}
    (e : Module.Basis ι ℤ U) (f : Module.Basis κ ℤ V)
    (hl : ∀ u : U, (∀ v : V, β u v = 0) → u = 0)
    (hr : ∀ v : V, (∀ u : U, β u v = 0) → v = 0)
    (g : σ → Adjoint β) (hg : Submodule.span ℤ (Set.range g) = ⊤) (a : Adjoint β) :
    a ∈ centerRing β ↔ ∀ s i j, β (left a (e i)) (right (g s) (f j)) =
      β (left (g s) (e i)) (right a (f j)) := by
  simp only [center_mem_iff_generators g hg, commute_iff_basis e f hl hr]

noncomputable def centerBasis [Module.Free ℤ U] [Module.Finite ℤ U]
    [Module.Free ℤ V] [Module.Finite ℤ V]
    (hr : ∀ v : V, (∀ u : U, β u v = 0) → v = 0) :
    Σ n, Module.Basis (Fin n) ℤ (Center β) := by
  haveI := centerFinite (β := β)
  let φ : Adjoint β →+* Module.End ℤ U :=
    (RingHom.fst _ _).comp (adjointRing β).subtype
  let ψ : Center β →ₗ[ℤ] Module.End ℤ U :=
    (φ.comp (centerRing β).subtype).toAddMonoidHom.toIntLinearMap
  have hψ : Function.Injective ψ := by
    intro a b hab
    exact Subtype.val_injective (left_injective (β := β) hr hab)
  let e := Module.finBasis ℤ U
  let coord := (endCoordinates e).toIntLinearMap.comp ψ
  have hcoord : Function.Injective coord := (endCoordinates_injective e).comp hψ
  letI : Module.IsTorsionFree ℤ (Center β) :=
    Function.Injective.moduleIsTorsionFree coord hcoord (fun r a => map_smul coord r a)
  exact Module.basisOfFiniteTypeTorsionFree'

theorem center_eq_iff_basis {ι κ : Type*} (e : Module.Basis ι ℤ U)
    (f : Module.Basis κ ℤ V) (hl : ∀ u : U, (∀ v : V, β u v = 0) → u = 0)
    (hr : ∀ v : V, (∀ u : U, β u v = 0) → v = 0) (a b : Center β) :
    a = b ↔ ∀ i j, β (left a.val (e i)) (f j) = β (left b.val (e i)) (f j) :=
  Subtype.val_injective.eq_iff.symm.trans (adjoint_eq_iff_basis e f hl hr _ _)

theorem center_mul_eq_iff_basis {ι κ : Type*} (e : Module.Basis ι ℤ U)
    (f : Module.Basis κ ℤ V) (hl : ∀ u : U, (∀ v : V, β u v = 0) → u = 0)
    (hr : ∀ v : V, (∀ u : U, β u v = 0) → v = 0) (a b c : Center β) :
    a * b = c ↔ ∀ i j, β (left b.val (e i)) (right a.val (f j)) = β (left c.val (e i)) (f j) :=
  Subtype.val_injective.eq_iff.symm.trans (mul_eq_iff_basis e f hl hr _ _ _)

theorem center_add_eq_iff_basis {ι κ : Type*} (e : Module.Basis ι ℤ U)
    (f : Module.Basis κ ℤ V) (hl : ∀ u : U, (∀ v : V, β u v = 0) → u = 0)
    (hr : ∀ v : V, (∀ u : U, β u v = 0) → v = 0) (a b c : Center β) :
    a + b = c ↔ ∀ i j, β (left a.val (e i)) (f j) + β (left b.val (e i)) (f j) =
      β (left c.val (e i)) (f j) :=
  Subtype.val_injective.eq_iff.symm.trans (add_eq_iff_basis e f hl hr _ _ _)

theorem exists_center_of_columns_iff {ι κ σ : Type*}
    (e : Module.Basis ι ℤ U) (f : Module.Basis κ ℤ V)
    (hl : ∀ u : U, (∀ v : V, β u v = 0) → u = 0)
    (hr : ∀ v : V, (∀ u : U, β u v = 0) → v = 0)
    (g : σ → Adjoint β) (hg : Submodule.span ℤ (Set.range g) = ⊤)
    (x : ι → U) (y : κ → V) :
    (∃ a : Center β, (∀ i, left a.val (e i) = x i) ∧ (∀ j, right a.val (f j) = y j)) ↔
    (∀ i j, β (x i) (f j) = β (e i) (y j)) ∧
      (∀ s i j, β (x i) (right (g s) (f j)) = β (left (g s) (e i)) (y j)) := by
  constructor
  · rintro ⟨a, hx, hy⟩
    refine ⟨?_, ?_⟩
    · intro i j
      rw [← hx i, ← hy j]
      exact adjoint_spec a.val _ _
    · intro s i j
      rw [← hx i, ← hy j]
      exact (center_mem_iff_generator_equations e f hl hr g hg a.val).mp a.property s i j
  · rintro ⟨hm, hc⟩
    classical
    let L : Module.End ℤ U := (Finsupp.linearCombination ℤ x).comp e.repr.toLinearMap
    let R : Module.End ℤ V := (Finsupp.linearCombination ℤ y).comp f.repr.toLinearMap
    have hL (i : ι) : L (e i) = x i := by
      simp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.repr_self,
        Finsupp.linearCombination_single]
      exact (inferInstance : Module ℤ U).one_smul _
    have hR (j : κ) : R (f j) = y j := by
      simp only [R, LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.repr_self,
        Finsupp.linearCombination_single]
      exact (inferInstance : Module ℤ V).one_smul _
    have hp : IsAdjoint β (L, MulOpposite.op R) := by
      apply (isAdjoint_iff_basis e f _).mpr
      intro i j
      change β (L (e i)) (f j) = β (e i) (R (f j))
      rw [hL, hR]
      exact hm i j
    let a : Adjoint β := ⟨(L, MulOpposite.op R), hp⟩
    have hx : ∀ i, left a (e i) = x i := hL
    have hy : ∀ j, right a (f j) = y j := hR
    have ha : a ∈ centerRing β := by
      apply (center_mem_iff_generator_equations e f hl hr g hg a).mpr
      intro s i j
      rw [hx, hy]
      exact hc s i j
    exact ⟨⟨a, ha⟩, hx, hy⟩


end ManinBilinear
