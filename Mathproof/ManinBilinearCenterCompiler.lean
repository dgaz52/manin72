module

public import Mathproof.ManinBilinearNormalization
public import Mathproof.ManinBilinearAdjoints
public import Mathproof.ManinBilinearArithmetic

@[expose] public section

namespace ManinBilinear

section Assembly

variable {U V : Type*} [AddCommGroup U] [AddCommGroup V]
  [Module ℤ U] [Module ℤ V] [Module.Finite ℤ U] [Module.Finite ℤ V]
  {p m n s d : ℕ}
  (B : U →ₗ[ℤ] V →ₗ[ℤ] (Fin p → ℤ))
  (e : Module.Basis (Fin m) ℤ U) (f : Module.Basis (Fin n) ℤ V)
  (g : Fin s → Adjoint B) (b : Module.Basis (Fin d) ℤ (Center B))

def equationGrid (F : Fin m → Fin n → RawEquation) : RawSystem :=
  (List.finRange m).flatMap fun i => (List.finRange n).map (F i)

theorem allGrid {P : RawEquation → Prop} {F : Fin m → Fin n → RawEquation} :
    (∀ q ∈ equationGrid F, P q) ↔ ∀ i j, P (F i j) := by
  constructor
  · intro h i j
    exact h _ (List.mem_flatMap.mpr ⟨i, by simp, List.mem_map.mpr ⟨j, by simp, rfl⟩⟩)
  · intro h q hq
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hq
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
    exact h i j

def gateRegisters : Gate κ → List ℕ
  | .inl (x,y,z) => [x,y,z]
  | .inr (.inl (x,y,z)) => [x,y,z]
  | .inr (.inr (x,_)) => [x]

noncomputable def centerConstraints (x : ℕ) : RawSystem :=
  equationGrid (fun (i : Fin m) (j : Fin n) => adjointEquation x i j) ++
  (List.finRange s).flatMap fun k => equationGrid fun i j =>
    pairEq (single (gateIndex x i)) (anchorExpr f (right (g k) (f j)))
      (anchorExpr e (left (g k) (e i))) (single (gateIndex x j))

noncomputable def gateConstraint (t : Gate (List ℤ)) (i : Fin m) (j : Fin n) : RawEquation :=
  match t with
  | .inl (x,y,z) => additionEquation x y z i j
  | .inr (.inl (x,y,z)) => multiplicationEquation x y z i j
  | .inr (.inr (x,c)) =>
      pairEq (single (gateIndex x i)) (single (frameIndex j))
        (anchorExpr e (left (basisDecode b c).val (e i))) (single (frameIndex j))

noncomputable def compileCenterSystem (gs : List (Gate (List ℤ))) : RawSystem :=
  frameEquations (fun i j => B (e i) (f j)) ++
    gs.flatMap fun t =>
      (gateRegisters t).flatMap (centerConstraints B e f g) ++
        equationGrid (gateConstraint (n := n) B e b t)

def matchesColumns (u : ℕ → U) (v : ℕ → V) (x : ℕ) (c : Center B) : Prop :=
  (∀ i : Fin m, left c.val (e i) = u (gateIndex x i)) ∧
  (∀ j : Fin n, right c.val (f j) = v (gateIndex x j))

theorem centerConstraints_iff (hl : ∀ u : U, (∀ v : V, B u v = 0) → u = 0)
    (hr : ∀ v : V, (∀ u : U, B u v = 0) → v = 0)
    (hg : Submodule.span ℤ (Set.range g) = ⊤) (u : ℕ → U) (v : ℕ → V)
    (hu : ∀ i : Fin m, u (frameIndex i) = e i)
    (hv : ∀ j : Fin n, v (frameIndex j) = f j) (x : ℕ) :
    (∀ q ∈ centerConstraints B e f g x, holdsEquation B u v q) ↔
      ∃ c : Center B, matchesColumns B e f u v x c := by
  let L : Module.End ℤ U :=
    (Finsupp.linearCombination ℤ fun i : Fin m => u (gateIndex x i)).comp e.repr.toLinearMap
  let R : Module.End ℤ V :=
    (Finsupp.linearCombination ℤ fun j : Fin n => v (gateIndex x j)).comp f.repr.toLinearMap
  have hL (i : Fin m) : L (e i) = u (gateIndex x i) := by
    simp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.repr_self, Finsupp.linearCombination_single]
    exact (inferInstance : Module ℤ U).one_smul _
  have hR (j : Fin n) : R (f j) = v (gateIndex x j) := by
    simp only [R, LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.repr_self, Finsupp.linearCombination_single]
    exact (inferInstance : Module ℤ V).one_smul _
  have cEval (k : Fin s) (i : Fin m) (j : Fin n) :
      holdsEquation B u v
          (pairEq (single (gateIndex x i)) (anchorExpr f (right (g k) (f j)))
            (anchorExpr e (left (g k) (e i))) (single (gateIndex x j))) ↔
        B (u (gateIndex x i)) (right (g k) (f j)) =
          B (left (g k) (e i)) (v (gateIndex x j)) := by
    rw [holds_pairEq, evalLinear_anchorExpr f _ v hv, evalLinear_anchorExpr e _ u hu]
    simp [single, evalLinear]
  constructor
  · intro h
    have h₀ := allGrid.mp fun q hq => h q (List.mem_append_left _ hq)
    have hPair : IsAdjoint B (L, MulOpposite.op R) := by
      apply (isAdjoint_iff_basis e f _).mpr
      intro i j
      simpa [hL, hR, hu, hv] using (holds_adjointEquation B u v x i j).mp (h₀ i j)
    let a : Adjoint B := ⟨(L, MulOpposite.op R), hPair⟩
    have ha : a ∈ centerRing B := by
      apply (center_mem_iff_generator_equations e f hl hr g hg a).mpr
      intro k i j
      have h₁ := allGrid.mp fun q hq =>
        h q (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, by simp, hq⟩))
      simpa [a, left, right, hL, hR] using (cEval k i j).mp (h₁ i j)
    exact ⟨⟨a, ha⟩, hL, hR⟩
  · rintro ⟨c, hcl, hcr⟩ q hq
    rcases List.mem_append.mp hq with hq | hq
    · apply ((allGrid (P := holdsEquation B u v)).mpr ?_) q hq
      intro i j
      exact (holds_adjointEquation B u v x i j).mpr (by
        rw [hu, hv, ← hcl, ← hcr]
        exact adjoint_spec c.val (e i) (f j))
    · obtain ⟨k, _, hq⟩ := List.mem_flatMap.mp hq
      apply ((allGrid (P := holdsEquation B u v)).mpr ?_) q hq
      intro i j
      exact (cEval k i j).mpr (by
        rw [← hcl, ← hcr]
        exact (center_mem_iff_generator_equations e f hl hr g hg c.val).mp c.property k i j)

omit [Module.Finite ℤ U] [Module.Finite ℤ V] in
theorem gateConstraint_iff (hl : ∀ u : U, (∀ v : V, B u v = 0) → u = 0)
    (hr : ∀ v : V, (∀ u : U, B u v = 0) → v = 0)
    (u : ℕ → U) (v : ℕ → V)
    (hu : ∀ i : Fin m, u (frameIndex i) = e i)
    (hv : ∀ j : Fin n, v (frameIndex j) = f j)
    (z : ℕ → Center B) (t : Gate (List ℤ))
    (hz : ∀ x ∈ gateRegisters t, matchesColumns B e f u v x (z x)) :
    (∀ (i : Fin m) (j : Fin n), holdsEquation B u v (gateConstraint (n := n) B e b t i j)) ↔
      t.Holds (basisDecode b) z := by
  rcases t with ⟨x,y,w⟩ | ⟨x,y,w⟩ | ⟨x,c⟩
  · obtain ⟨hx,_⟩ := hz x (by simp [gateRegisters])
    obtain ⟨hy,_⟩ := hz y (by simp [gateRegisters])
    obtain ⟨hw,_⟩ := hz w (by simp [gateRegisters])
    change (∀ (i : Fin m) (j : Fin n), holdsEquation B u v (additionEquation x y w i j)) ↔ z x + z y = z w
    rw [center_add_eq_iff_basis e f hl hr]
    simp only [holds_additionEquation, hv, ← hx, ← hy, ← hw, map_add, LinearMap.add_apply]
  · obtain ⟨_,hx⟩ := hz x (by simp [gateRegisters])
    obtain ⟨hy,_⟩ := hz y (by simp [gateRegisters])
    obtain ⟨hw,_⟩ := hz w (by simp [gateRegisters])
    change (∀ (i : Fin m) (j : Fin n), holdsEquation B u v (multiplicationEquation x y w i j)) ↔ z x * z y = z w
    rw [center_mul_eq_iff_basis e f hl hr]
    simp only [holds_multiplicationEquation, hv, ← hx, ← hy, ← hw]
  · obtain ⟨hx,_⟩ := hz x (by simp [gateRegisters])
    change _ ↔ z x = basisDecode b c
    rw [center_eq_iff_basis e f hl hr]
    apply forall_congr'
    intro i
    apply forall_congr'
    intro j
    rw [gateConstraint, holds_pairEq, evalLinear_anchorExpr e _ u hu]
    simp [single, evalLinear, hv, ← hx]

theorem compileCenterSystem_correct (hleft : Function.Injective B)
    (hright : Function.Injective B.flip)
    (hg : Submodule.span ℤ (Set.range g) = ⊤) (gs : List (Gate (List ℤ))) :
    rawSat B (compileCenterSystem B e f g b gs) ↔ gateSat (basisDecode b) gs := by
  classical
  have hl (u : U) (h : ∀ v : V, B u v = 0) : u = 0 := by
    apply hleft
    ext v : 1
    simpa using h v
  have hr (v : V) (h : ∀ u : U, B u v = 0) : v = 0 := by
    apply hright
    ext u : 1
    simpa using h u
  unfold compileCenterSystem
  rw [rawSat_frameEquations_iff B e f hleft hright]
  constructor
  · rintro ⟨u,v,hu,hv,h⟩
    let z (x : ℕ) : Center B :=
      if q : ∃ c : Center B, matchesColumns B e f u v x c then Classical.choose q else 0
    refine ⟨z, fun t ht => ?_⟩
    have ht' q (hq : q ∈ (gateRegisters t).flatMap (centerConstraints B e f g) ++
        equationGrid (gateConstraint (n := n) B e b t)) := h q (List.mem_flatMap.mpr ⟨t,ht,hq⟩)
    have hmatch x (hx : x ∈ gateRegisters t) : matchesColumns B e f u v x (z x) := by
      have h₀ := (centerConstraints_iff B e f g hl hr hg u v hu hv x).mp
        (fun q hq => ht' q (List.mem_append_left _ (List.mem_flatMap.mpr ⟨x,hx,hq⟩)))
      unfold z
      rw [dif_pos h₀]
      exact Classical.choose_spec h₀
    apply (gateConstraint_iff B e f b hl hr u v hu hv z t hmatch).mp
    exact allGrid.mp (fun q hq => ht' q (List.mem_append_right _ hq))
  · rintro ⟨z,hz⟩
    let u := installColumns e (fun x i => left (z x).val (e i))
    let v := installColumns f (fun x j => right (z x).val (f j))
    have hu (i : Fin m) : u (frameIndex i) = e i := by simp [u]
    have hv (j : Fin n) : v (frameIndex j) = f j := by simp [v]
    have hm (x : ℕ) : matchesColumns B e f u v x (z x) := by
      constructor <;> intro i <;> simp [u,v]
    refine ⟨u,v,hu,hv,fun q hq => ?_⟩
    obtain ⟨t,ht,hq⟩ := List.mem_flatMap.mp hq
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨x,_,hq⟩ := List.mem_flatMap.mp hq
      exact (centerConstraints_iff B e f g hl hr hg u v hu hv x).mpr ⟨z x,hm x⟩ q hq
    · apply (allGrid (P := holdsEquation B u v)).mpr ?_ q hq
      exact (gateConstraint_iff B e f b hl hr u v hu hv z t (fun x _ => hm x)).mpr (hz t ht)


end Assembly

end ManinBilinear

