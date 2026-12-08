module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.RingTheory.Noetherian.Orzech
public import Mathlib.RingTheory.Int.Basic

@[expose] public section

namespace ManinBilinear

section Frames

variable {R U H : Type*} [Ring R] [AddCommGroup U] [Module R U]
  [AddCommGroup H] [Module R H] [IsNoetherian R H]

/-- A left inverse realized by an endomorphism of a Noetherian ambient module
forces an endomorphism of the embedded module to be bijective. -/
theorem bijective_of_ambient_left_inverse (e : U →ₗ[R] H) (A : U →ₗ[R] U)
    (T : H →ₗ[R] H) (he : Function.Injective e) (h : ∀ x, T (e (A x)) = e x) :
    Function.Bijective A := by
  let chain : ℕ → Submodule R H :=
    Nat.rec (LinearMap.range e) (fun _ S => S.map T)
  have mono : Monotone chain := monotone_nat_of_le_succ (by
    intro n
    induction n with
    | zero =>
      rintro _ ⟨x, rfl⟩
      exact ⟨e (A x), ⟨A x, rfl⟩, h x⟩
    | succ n ih =>
      exact Submodule.map_mono ih)
  obtain ⟨N, stable⟩ := (monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian R H)) ⟨chain, mono⟩
  have hstable : chain N = (chain N).map T := stable (N + 1) (Nat.le_succ N)
  let T' := T.restrict (p := chain N) (q := chain N) (fun x hx =>
    hstable.symm ▸ Submodule.mem_map_of_mem hx)
  have Tsurj : Function.Surjective T' := by
    intro x
    have hx : (x : H) ∈ (chain N).map T := hstable ▸ x.property
    obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp hx
    exact ⟨⟨y, hy⟩, Subtype.ext hyx⟩
  have Tinj := @IsNoetherian.injective_of_surjective_endomorphism R ↥(chain N)
    ‹Ring R› (Submodule.addCommGroup (chain N)) (Submodule.module (chain N))
    (isNoetherian_submodule' (chain N)) T' Tsurj
  have cancel (x y : H) (hx : x ∈ chain N) (hy : y ∈ chain N)
      (hxy : T x = T y) : x = y :=
    congrArg Subtype.val (Tinj (show T' ⟨x, hx⟩ = T' ⟨y, hy⟩ from Subtype.ext hxy))
  have descend (n : ℕ) (hn : n ≤ N) (hs : chain n = chain (n + 1)) :
      chain 0 = chain 1 := by
    induction n with
    | zero => exact hs
    | succ n ih =>
      apply ih (Nat.le_trans (Nat.le_succ n) hn)
      refine le_antisymm (mono (Nat.le_succ n)) ?_
      intro x hx
      have htx : T x ∈ chain (n + 1) := hs.symm ▸ Submodule.mem_map_of_mem hx
      obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp htx
      exact cancel y x (mono (Nat.le_trans (Nat.le_succ n) hn) hy) (mono hn hx) hyx ▸ hy
  have eq₀ := descend N le_rfl hstable
  constructor
  · intro x y hxy
    exact he ((h x).symm.trans ((congrArg (fun z => T (e z)) hxy).trans (h y)))
  · intro x
    have hx : T (e x) ∈ chain 1 := Submodule.mem_map_of_mem (show e x ∈ chain 0 from ⟨x, rfl⟩)
    have hx' : T (e x) ∈ chain 0 := eq₀.symm ▸ hx
    obtain ⟨y, hy⟩ := hx'
    refine ⟨y, he (cancel (e (A y)) (e x) ?_ ?_ ((h y).trans hy))⟩
    · exact mono (Nat.zero_le N) ⟨A y, rfl⟩
    · exact mono (Nat.zero_le N) ⟨x, rfl⟩

end Frames

section Bilinear

variable {R U V W : Type*} [CommRing R] [AddCommGroup U] [Module R U]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- A pair of endomorphisms preserving a bilinear map with zero radicals is a
pair of automorphisms, provided the two ambient Hom modules are Noetherian. -/
theorem frame_bijective [IsNoetherian R (U →ₗ[R] W)] [IsNoetherian R (V →ₗ[R] W)]
    (B : U →ₗ[R] V →ₗ[R] W) (A : U →ₗ[R] U) (D : V →ₗ[R] V)
    (hleft : Function.Injective B) (hright : Function.Injective B.flip)
    (h : ∀ x y, B (A x) (D y) = B x y) :
    Function.Bijective A ∧ Function.Bijective D := by
  constructor
  · exact bijective_of_ambient_left_inverse B A (LinearMap.lcomp R _ D) hleft
      (fun x => LinearMap.ext (h x))
  · exact bijective_of_ambient_left_inverse B.flip D (LinearMap.lcomp R _ A) hright
      (fun y => LinearMap.ext (fun x => h x y))

/-- Frames satisfying only their pairwise equations arise from integral
linear equivalences. Applying their inverse normalizes the frame without
changing any pairing. -/
theorem frame_normalization [IsNoetherian R (U →ₗ[R] W)] [IsNoetherian R (V →ₗ[R] W)]
    {ι κ : Type*} (B : U →ₗ[R] V →ₗ[R] W) (e : Module.Basis ι R U)
    (f : Module.Basis κ R V) (a : ι → U) (b : κ → V)
    (hleft : Function.Injective B) (hright : Function.Injective B.flip)
    (h : ∀ i j, B (a i) (b j) = B (e i) (f j)) :
    ∃ A : U ≃ₗ[R] U, ∃ D : V ≃ₗ[R] V,
      (∀ i, A.symm (a i) = e i) ∧ (∀ j, D.symm (b j) = f j) ∧
      (∀ x y, B (A.symm x) (D.symm y) = B x y) := by
  let A := e.constr R a
  let D := f.constr R b
  have hm : (B.compl₂ D).comp A = B := by
    apply e.ext
    intro i
    apply f.ext
    intro j
    simpa only [LinearMap.comp_apply, LinearMap.compl₂_apply, A, D, Module.Basis.constr_basis]
      using h i j
  have hp (x : U) (y : V) : B (A x) (D y) = B x y :=
    DFunLike.congr_fun (DFunLike.congr_fun hm x) y
  obtain ⟨ha, hd⟩ := frame_bijective B A D hleft hright hp
  let A' := LinearEquiv.ofBijective A ha
  let D' := LinearEquiv.ofBijective D hd
  refine ⟨A', D', ?_, ?_, ?_⟩
  · intro i
    apply A'.injective
    rw [LinearEquiv.apply_symm_apply]
    exact (e.constr_basis R a i).symm
  · intro j
    apply D'.injective
    rw [LinearEquiv.apply_symm_apply]
    exact (f.constr_basis R b j).symm
  · intro x y
    have hv := (hp (A'.symm x) (D'.symm y)).symm
    change B (A'.symm x) (D'.symm y) = B (A' (A'.symm x)) (D' (D'.symm y)) at hv
    simpa only [LinearEquiv.apply_symm_apply] using hv

end Bilinear


end ManinBilinear
