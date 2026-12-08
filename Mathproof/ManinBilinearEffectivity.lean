module

public import Mathproof.ManinBilinearCenterCompiler

@[expose] public section

namespace ManinBilinear

section Effective

variable {A X Y : Type*} [Primcodable A] [Primcodable X]

theorem pr_map_fixed (l : List Y) (f : Y → A → X)
    (hf : ∀ y, Primrec (f y)) : Primrec (fun a => l.map (fun y => f y a)) := by
  induction l with
  | nil => exact Primrec.const []
  | cons y l ih => exact Primrec.list_cons.comp (hf y) ih

theorem pr_flatMap_fixed (l : List Y) (f : Y → A → List X)
    (hf : ∀ y, Primrec (f y)) : Primrec (fun a => l.flatMap (fun y => f y a)) := by
  induction l with
  | nil => exact Primrec.const []
  | cons y l ih => exact Primrec.list_append.comp (hf y) ih

theorem pr_pairTerms (mul : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ))
    {a b : A → LinExpr} (ha : Primrec a) (hb : Primrec b) :
    Primrec (fun x => pairTerms (a x) (b x)) := by
  unfold pairTerms
  apply Primrec.list_flatMap ha
  change Primrec (fun q : A × (ℤ × ℕ) =>
    (b q.1).map (fun c => (q.2.1 * c.1, q.2.2, c.2)))
  apply Primrec.list_map (hb.comp Primrec.fst)
  change Primrec (fun q : (A × (ℤ × ℕ)) × (ℤ × ℕ) =>
    (q.1.2.1 * q.2.1, q.1.2.2, q.2.2))
  exact (mul.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
    (Primrec.fst.comp Primrec.snd)).pair
    ((Primrec.snd.comp (Primrec.snd.comp Primrec.fst)).pair (Primrec.snd.comp Primrec.snd))

theorem pr_negTerms (neg : Primrec (fun x : ℤ => -x)) {a : A → List RawTerm}
    (ha : Primrec a) : Primrec (fun x => negTerms (a x)) := by
  unfold negTerms
  apply Primrec.list_map ha
  exact ((neg.comp Primrec.fst).pair Primrec.snd).comp₂ Primrec₂.right

theorem pr_pairEq (mul : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ))
    (neg : Primrec (fun x : ℤ => -x)) {a b c d : A → LinExpr}
    (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) (hd : Primrec d) :
    Primrec (fun x => pairEq (a x) (b x) (c x) (d x)) :=
  (Primrec.list_append.comp (pr_pairTerms mul ha hb)
    (pr_negTerms neg (pr_pairTerms mul hc hd))).pair (Primrec.const [])

theorem pr_single {f : A → ℕ} (hf : Primrec f) :
    Primrec (fun x => single (f x)) :=
  Primrec.list_cons.comp ((Primrec.const (1 : ℤ)).pair hf) (Primrec.const [])

theorem pr_gateIndex (i : ℕ) : Primrec (fun x => gateIndex x i) :=
  Primrec.nat_double_succ.comp (Primrec₂.natPair.comp Primrec.id (Primrec.const i))

theorem pr_grid {m n : ℕ} {f : Fin m → Fin n → A → RawEquation}
    (hf : ∀ i j, Primrec (f i j)) :
    Primrec (fun a => equationGrid (fun i j => f i j a)) :=
  pr_flatMap_fixed (List.finRange m) _ fun i =>
    pr_map_fixed (List.finRange n) _ (hf i)

theorem pr_sum {L R S : Type*} [Primcodable L] [Primcodable R] [Primcodable S]
    {f : L → S} {g : R → S} (hf : Primrec f) (hg : Primrec g) :
    Primrec (Sum.elim f g) :=
  (Primrec.sumCasesOn Primrec.id (hf.comp₂ Primrec₂.right)
    (hg.comp₂ Primrec₂.right)).of_eq (fun a => by cases a <;> rfl)

theorem pr_ofFn {k : ℕ} {f : Fin k → A → X} (hf : ∀ i, Primrec (f i)) :
    Primrec (fun a => List.ofFn fun i => f i a) := by
  induction k with
  | zero => simpa using (Primrec.const ([] : List X) : Primrec (fun _ : A => []))
  | succ k ih =>
    simp only [List.ofFn_succ]
    exact Primrec.list_cons.comp (hf 0) (ih (fun i => hf i.succ))

theorem pr_intFinSum (add : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ))
    {k : ℕ} {f : Fin k → A → ℤ} (hf : ∀ i, Primrec (f i)) :
    Primrec (fun a => ∑ i, f i a) := by
  induction k with
  | zero => simpa using (Primrec.const (0 : ℤ) : Primrec (fun _ : A => (0 : ℤ)))
  | succ k ih =>
    simp only [Fin.sum_univ_succ]
    exact add.comp (hf 0) (ih (fun i => hf i.succ))

theorem pr_anchorDecode
    (add : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ))
    (mul : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ))
    {U V : Type*} [AddCommGroup U] [AddCommGroup V] [Module ℤ U] [Module ℤ V]
    {p m d : ℕ} (B : U →ₗ[ℤ] V →ₗ[ℤ] (Fin p → ℤ))
    (e : Module.Basis (Fin m) ℤ U) (b : Module.Basis (Fin d) ℤ (Center B)) (i : Fin m) :
    Primrec (fun c => anchorExpr e (left (basisDecode b c).val (e i))) := by
  unfold anchorExpr
  apply pr_ofFn
  intro j
  apply Primrec.pair _ (Primrec.const _)
  let coord : Center B →+ ℤ :=
    { toFun := fun x => e.repr (left x.val (e i)) j
      map_zero' := by simp [left]
      map_add' := fun x y => by simp [left_add, LinearMap.add_apply, Finsupp.add_apply] }
  have h (c : List ℤ) :
      coord (basisDecode b c) = ∑ k : Fin d, c[k.val]?.getD 0 * coord (b k) := by
    unfold basisDecode
    simp only [map_sum, map_zsmul, Int.zsmul_eq_mul]
  apply Primrec.of_eq (pr_intFinSum add (f := fun k c => c[k.val]?.getD 0 * coord (b k)) ?_)
  · intro c
    exact (h c).symm
  · intro k
    exact mul.comp ((Primrec.list_getD (0 : ℤ)).comp Primrec.id (Primrec.const k.val))
      (Primrec.const (coord (b k)))

theorem pr_addEquation {x y z : A → ℕ} (hx : Primrec x) (hy : Primrec y)
    (hz : Primrec z) (i j : ℕ) :
    Primrec (fun a => additionEquation (x a) (y a) (z a) i j) := by
  refine (Primrec.list_cons.comp ?_ (Primrec.list_cons.comp ?_
    (Primrec.list_cons.comp ?_ (Primrec.const [])))).pair (Primrec.const [])
  · exact (Primrec.const (1 : ℤ)).pair (((pr_gateIndex i).comp hx).pair (Primrec.const (frameIndex j)))
  · exact (Primrec.const (1 : ℤ)).pair (((pr_gateIndex i).comp hy).pair (Primrec.const (frameIndex j)))
  · exact (Primrec.const (-1 : ℤ)).pair (((pr_gateIndex i).comp hz).pair (Primrec.const (frameIndex j)))

theorem compileCenterSystem_primrec_of_int
    (add : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ))
    (mul : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ))
    (neg : Primrec (fun x : ℤ => -x))
    {U V : Type*} [AddCommGroup U] [AddCommGroup V] [Module ℤ U] [Module ℤ V]
    {p m n s d : ℕ} (B : U →ₗ[ℤ] V →ₗ[ℤ] (Fin p → ℤ))
    (e : Module.Basis (Fin m) ℤ U) (f : Module.Basis (Fin n) ℤ V)
    (g : Fin s → Adjoint B) (b : Module.Basis (Fin d) ℤ (Center B)) :
    Primrec (compileCenterSystem B e f g b) := by
  have sanity : Primrec (centerConstraints B e f g) := by
    unfold centerConstraints
    apply Primrec.list_append.comp
    · apply pr_grid
      intro i j
      exact pr_pairEq mul neg (pr_single (pr_gateIndex i)) (Primrec.const _)
        (Primrec.const _) (pr_single (pr_gateIndex j))
    · apply pr_flatMap_fixed
      intro k
      apply pr_grid
      intro i j
      exact pr_pairEq mul neg (pr_single (pr_gateIndex i)) (Primrec.const _)
        (Primrec.const _) (pr_single (pr_gateIndex j))
  have regs : Primrec (gateRegisters (κ := List ℤ)) := by
    have three : Primrec (fun t : ℕ × ℕ × ℕ => [t.1,t.2.1,t.2.2]) :=
      Primrec.list_cons.comp Primrec.fst (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.list_cons.comp (Primrec.snd.comp Primrec.snd) (Primrec.const [])))
    have one : Primrec (fun t : ℕ × List ℤ => [t.1]) :=
      Primrec.list_cons.comp Primrec.fst (Primrec.const [])
    exact (pr_sum three (pr_sum three one)).of_eq (fun t => by
      rcases t with ⟨x,y,z⟩ | ⟨x,y,z⟩ | ⟨x,c⟩ <;> rfl)
  have gate (i : Fin m) (j : Fin n) : Primrec (fun t => gateConstraint B e b t i j) := by
    have hAdd : Primrec (fun t : ℕ × ℕ × ℕ => additionEquation t.1 t.2.1 t.2.2 i j) :=
      pr_addEquation Primrec.fst (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd) i j
    have hMul : Primrec (fun t : ℕ × ℕ × ℕ => multiplicationEquation t.1 t.2.1 t.2.2 i j) :=
      pr_pairEq mul neg
        (pr_single ((pr_gateIndex i).comp (Primrec.fst.comp Primrec.snd)))
        (pr_single ((pr_gateIndex j).comp Primrec.fst))
        (pr_single ((pr_gateIndex i).comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.const _)
    have hConst : Primrec (fun t : ℕ × List ℤ =>
      pairEq (single (gateIndex t.1 i)) (single (frameIndex j))
        (anchorExpr e (left (basisDecode b t.2).val (e i))) (single (frameIndex j))) :=
      pr_pairEq mul neg (pr_single ((pr_gateIndex i).comp Primrec.fst))
        (Primrec.const _) ((pr_anchorDecode add mul B e b i).comp Primrec.snd) (Primrec.const _)
    exact (pr_sum hAdd (pr_sum hMul hConst)).of_eq (fun t => by
      rcases t with ⟨x,y,z⟩ | ⟨x,y,z⟩ | ⟨x,c⟩ <;> rfl)

  unfold compileCenterSystem
  refine Primrec.list_append.comp (Primrec.const _) (Primrec.list_flatMap Primrec.id ?_)
  apply (Primrec.list_append.comp (Primrec.list_flatMap regs (sanity.comp₂ Primrec₂.right))
    (pr_grid gate)).comp₂ Primrec₂.right


end Effective

end ManinBilinear
