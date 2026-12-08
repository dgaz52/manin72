module

public import Mathlib.Computability.Reduce
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Quotient.Bilinear

@[expose] public section

namespace ManinBilinear

abbrev RawTerm := ℤ × ℕ × ℕ
abbrev RawEquation := List RawTerm × List ℤ
abbrev RawSystem := List RawEquation

def rhsVector {p : ℕ} (c : List ℤ) : Fin p → ℤ :=
  fun i => c[i.val]?.getD 0

def evalTerms {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    [Module ℤ U] [Module ℤ V] {p : ℕ}
    (B : U →ₗ[ℤ] V →ₗ[ℤ] (Fin p → ℤ)) (u : ℕ → U) (v : ℕ → V)
    (ts : List RawTerm) : Fin p → ℤ :=
  (ts.map fun t => t.1 • B (u t.2.1) (v t.2.2)).sum

def rawSat {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    [Module ℤ U] [Module ℤ V] {p : ℕ}
    (B : U →ₗ[ℤ] V →ₗ[ℤ] (Fin p → ℤ)) (S : RawSystem) : Prop :=
  ∃ (u : ℕ → U) (v : ℕ → V),
    ∀ e ∈ S, evalTerms B u v e.1 = rhsVector e.2

section Transport

variable {U V U' V' : Type*}
  [AddCommGroup U] [AddCommGroup V] [AddCommGroup U'] [AddCommGroup V']
  [Module ℤ U] [Module ℤ V] [Module ℤ U'] [Module ℤ V'] {p : ℕ}

theorem rawSat_iff_of_surjective
    (B : U →ₗ[ℤ] V →ₗ[ℤ] (Fin p → ℤ))
    (B' : U' →ₗ[ℤ] V' →ₗ[ℤ] (Fin p → ℤ))
    (f : U → U') (g : V → V') (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : ∀ x y, B' (f x) (g y) = B x y) (S : RawSystem) :
    rawSat B S ↔ rawSat B' S := by
  have evalEq (u : ℕ → U) (v : ℕ → V) (ts : List RawTerm) :
      evalTerms B' (f ∘ u) (g ∘ v) ts = evalTerms B u v ts := by
    simp [evalTerms, h]
  constructor
  · rintro ⟨u,v,huv⟩
    exact ⟨f ∘ u, g ∘ v, fun e he => (evalEq u v e.1).trans (huv e he)⟩
  · rintro ⟨u,v,huv⟩
    obtain ⟨f',hf'⟩ := hf.hasRightInverse
    obtain ⟨g',hg'⟩ := hg.hasRightInverse
    refine ⟨f' ∘ u, g' ∘ v, fun e he => ?_⟩
    rw [← evalEq]
    have hu : f ∘ (f' ∘ u) = u := funext fun i => hf' (u i)
    have hv : g ∘ (g' ∘ v) = v := funext fun i => hg' (v i)
    rw [hu, hv]
    exact huv e he

variable (B : U →ₗ[ℤ] V →ₗ[ℤ] (Fin p → ℤ))

abbrev LeftReduced := U ⧸ B.ker
abbrev RightReduced := V ⧸ B.flip.ker

def reduced : LeftReduced B →ₗ[ℤ] RightReduced B →ₗ[ℤ] (Fin p → ℤ) :=
  let L := B.liftQ₂ B.ker B.flip.ker le_rfl le_rfl
  AddMonoidHom.toIntLinearMap
    { toFun := fun x => (L x).toAddMonoidHom.toIntLinearMap
      map_zero' := by
        ext y : 1
        change L 0 y = 0
        exact congrArg (fun g => g.toFun y) L.toAddMonoidHom.map_zero
      map_add' := by
        intro x x'
        ext y : 1
        change L (x + x') y = L x y + L x' y
        exact congrArg (fun g => g.toFun y) (L.toAddMonoidHom.map_add x x') }

@[simp] theorem reduced_mk (u : U) (v : V) :
    reduced B (Submodule.Quotient.mk u) (Submodule.Quotient.mk v) = B u v :=
  rfl

theorem reduced_left_injective : Function.Injective (reduced B) := by
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro x hx
  obtain ⟨u, rfl⟩ := (Submodule.Quotient.mk_surjective B.ker) x
  rw [Submodule.Quotient.mk_eq_zero]
  apply LinearMap.mem_ker.mpr
  ext v : 1
  have he := LinearMap.congr_fun (LinearMap.mem_ker.mp hx)
    (Submodule.Quotient.mk v : RightReduced B)
  simpa using he

theorem reduced_right_injective : Function.Injective (reduced B).flip := by
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro y hy
  obtain ⟨v, rfl⟩ := (Submodule.Quotient.mk_surjective B.flip.ker) y
  rw [Submodule.Quotient.mk_eq_zero]
  apply LinearMap.mem_ker.mpr
  ext u : 1
  have he := LinearMap.congr_fun (LinearMap.mem_ker.mp hy)
    (Submodule.Quotient.mk u : LeftReduced B)
  simpa using he

theorem reduced_ne_zero (h : B ≠ 0) : reduced B ≠ 0 := by
  intro he
  apply h
  ext u v : 2
  have hz := LinearMap.congr_fun
    (LinearMap.congr_fun he (Submodule.Quotient.mk u : LeftReduced B))
    (Submodule.Quotient.mk v : RightReduced B)
  simpa using hz

theorem rawSat_reduced (S : RawSystem) : rawSat B S ↔ rawSat (reduced B) S :=
  rawSat_iff_of_surjective B (reduced B) Submodule.Quotient.mk Submodule.Quotient.mk
    (Submodule.Quotient.mk_surjective _) (Submodule.Quotient.mk_surjective _)
    (reduced_mk B) S

theorem rawSat_reduced_undecidable
    (h : ¬ ComputablePred (rawSat (reduced B))) : ¬ ComputablePred (rawSat B) := by
  intro hd
  exact h (hd.of_eq fun S => rawSat_reduced B S)

end Transport

section FiniteVariables

variable {U V : Type*} [AddCommGroup U] [AddCommGroup V]
  [Module ℤ U] [Module ℤ V] {p : ℕ}

def usedVariables (S : RawSystem) : List ℕ :=
  S.flatMap fun e => e.1.flatMap fun t => [t.2.1, t.2.2]

def variableBound (S : RawSystem) : ℕ :=
  (usedVariables S).foldr max 0 + 1

theorem le_foldr_max_of_mem (x : ℕ) {xs : List ℕ} (h : x ∈ xs) :
    x ≤ xs.foldr max 0 := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    rw [List.mem_cons] at h
    change x ≤ max a (xs.foldr max 0)
    rcases h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem term_lt_variableBound {S : RawSystem} {e : RawEquation} {t : RawTerm}
    (he : e ∈ S) (ht : t ∈ e.1) :
    t.2.1 < variableBound S ∧ t.2.2 < variableBound S := by
  unfold variableBound
  constructor <;> apply Nat.lt_succ_of_le <;> apply le_foldr_max_of_mem
  · exact List.mem_flatMap.mpr ⟨e, he, List.mem_flatMap.mpr ⟨t, ht, by simp⟩⟩
  · exact List.mem_flatMap.mpr ⟨e, he, List.mem_flatMap.mpr ⟨t, ht, by simp⟩⟩

def extendAssignment {M : Type*} [Zero M] {k : ℕ} (a : Fin k → M) (i : ℕ) : M :=
  if h : i < k then a ⟨i, h⟩ else 0

theorem rawSat_iff_finiteAssignment
    (B : U →ₗ[ℤ] V →ₗ[ℤ] (Fin p → ℤ)) (S : RawSystem) :
    rawSat B S ↔
      ∃ (u : Fin (variableBound S) → U) (v : Fin (variableBound S) → V),
        ∀ e ∈ S, evalTerms B (extendAssignment u) (extendAssignment v) e.1 = rhsVector e.2 := by
  constructor
  · rintro ⟨u, v, h⟩
    refine ⟨fun i => u i, fun j => v j, fun e he => ?_⟩
    rw [← h e he]
    unfold evalTerms
    congr 1
    apply List.map_congr_left
    intro t ht
    obtain ⟨hi,hj⟩ := term_lt_variableBound he ht
    simp [extendAssignment, hi, hj]
  · rintro ⟨u, v, h⟩
    exact ⟨extendAssignment u, extendAssignment v, h⟩

end FiniteVariables


section LinearExpressions

variable {U V : Type*} [AddCommGroup U] [AddCommGroup V]
  [Module ℤ U] [Module ℤ V] {p : ℕ}

abbrev LinExpr := List (ℤ × ℕ)

def evalLinear {M : Type*} [AddCommGroup M] [Module ℤ M]
    (x : ℕ → M) (e : LinExpr) : M :=
  (e.map fun t => t.1 • x t.2).sum

def pairTerms (e f : LinExpr) : List RawTerm :=
  e.flatMap fun a => f.map fun b => (a.1 * b.1, a.2, b.2)

theorem evalTerms_append
    (B : U →ₗ[ℤ] V →ₗ[ℤ] (Fin p → ℤ)) (u : ℕ → U) (v : ℕ → V)
    (a b : List RawTerm) :
    evalTerms B u v (a ++ b) = evalTerms B u v a + evalTerms B u v b := by
  simp [evalTerms]

theorem evalTerms_pairTerms
    (B : U →ₗ[ℤ] V →ₗ[ℤ] (Fin p → ℤ)) (u : ℕ → U) (v : ℕ → V)
    (e f : LinExpr) :
    evalTerms B u v (pairTerms e f) = B (evalLinear u e) (evalLinear v f) := by
  have one (a : ℤ × ℕ) (fs : LinExpr) :
      evalTerms B u v (fs.map fun b => (a.1 * b.1, a.2, b.2)) =
        B (a.1 • u a.2) (evalLinear v fs) := by
    induction fs with
    | nil => simp [evalTerms, evalLinear]
    | cons b bs ih =>
      change (a.1 * b.1) • B (u a.2) (v b.2) +
          evalTerms B u v (bs.map fun t => (a.1 * t.1, a.2, t.2)) =
        B (a.1 • u a.2) (b.1 • v b.2 + evalLinear v bs)
      rw [ih, map_add]
      congr 1
      rw [map_zsmul, map_zsmul]
      change (a.1 * b.1) • B (u a.2) (v b.2) =
        b.1 • (a.1 • B (u a.2) (v b.2))
      rw [← mul_zsmul, mul_comm]
  induction e with
  | nil => simp [pairTerms, evalTerms, evalLinear]
  | cons a as ih =>
    rw [show pairTerms (a :: as) f =
      (f.map fun b => (a.1 * b.1, a.2, b.2)) ++ pairTerms as f from rfl]
    rw [evalTerms_append, one, ih]
    simp [evalLinear, LinearMap.add_apply]

end LinearExpressions

section GateCompiler

/-- Reserved even IDs are frame columns. Odd IDs encode gate variable and column. -/
def frameIndex (i : ℕ) : ℕ := 2 * i
def gateIndex (x i : ℕ) : ℕ := 2 * Nat.pair x i + 1

def single (i : ℕ) : LinExpr := [(1, i)]

def negTerms (ts : List RawTerm) : List RawTerm :=
  ts.map fun t => (-t.1, t.2)

def pairEq (a b c d : LinExpr) : RawEquation :=
  (pairTerms a b ++ negTerms (pairTerms c d), [])

def adjointEquation (x i j : ℕ) : RawEquation :=
  pairEq (single (gateIndex x i)) (single (frameIndex j))
    (single (frameIndex i)) (single (gateIndex x j))

def additionEquation (x y z i j : ℕ) : RawEquation :=
  ([(1, gateIndex x i, frameIndex j), (1, gateIndex y i, frameIndex j),
    (-1, gateIndex z i, frameIndex j)], [])

def multiplicationEquation (x y z i j : ℕ) : RawEquation :=
  pairEq (single (gateIndex y i)) (single (gateIndex x j))
    (single (gateIndex z i)) (single (frameIndex j))

end GateCompiler

section CompilerSemantics

variable {U V : Type*} [AddCommGroup U] [AddCommGroup V]
  [Module ℤ U] [Module ℤ V] {p : ℕ}
  (B : U →ₗ[ℤ] V →ₗ[ℤ] (Fin p → ℤ))

@[simp] theorem rhsVector_ofFn (w : Fin p → ℤ) : rhsVector (List.ofFn w) = w := by
  funext i
  simp [rhsVector]

@[simp] theorem rhsVector_nil : (rhsVector ([] : List ℤ) : Fin p → ℤ) = 0 := by
  funext i
  simp [rhsVector]

theorem evalTerms_negTerms (u : ℕ → U) (v : ℕ → V) (ts : List RawTerm) :
    evalTerms B u v (negTerms ts) = -evalTerms B u v ts := by
  induction ts with
  | nil => simp [evalTerms, negTerms]
  | cons t ts ih =>
    change (-t.1) • B (u t.2.1) (v t.2.2) + evalTerms B u v (negTerms ts) =
      -(t.1 • B (u t.2.1) (v t.2.2) + evalTerms B u v ts)
    rw [ih, neg_smul, neg_add]

def holdsEquation (u : ℕ → U) (v : ℕ → V) (e : RawEquation) : Prop :=
  evalTerms B u v e.1 = rhsVector e.2

theorem holds_pairEq (u : ℕ → U) (v : ℕ → V) (a b c d : LinExpr) :
    holdsEquation B u v (pairEq a b c d) ↔
      B (evalLinear u a) (evalLinear v b) = B (evalLinear u c) (evalLinear v d) := by
  simp [holdsEquation, pairEq, evalTerms_append, evalTerms_negTerms, evalTerms_pairTerms,
    ← sub_eq_add_neg, sub_eq_zero]

theorem holds_adjointEquation (u : ℕ → U) (v : ℕ → V) (x i j : ℕ) :
    holdsEquation B u v (adjointEquation x i j) ↔
      B (u (gateIndex x i)) (v (frameIndex j)) =
        B (u (frameIndex i)) (v (gateIndex x j)) := by
  rw [adjointEquation, holds_pairEq]
  simp [single, evalLinear]

theorem holds_multiplicationEquation (u : ℕ → U) (v : ℕ → V) (x y z i j : ℕ) :
    holdsEquation B u v (multiplicationEquation x y z i j) ↔
      B (u (gateIndex y i)) (v (gateIndex x j)) =
        B (u (gateIndex z i)) (v (frameIndex j)) := by
  rw [multiplicationEquation, holds_pairEq]
  simp [single, evalLinear]

theorem holds_additionEquation (u : ℕ → U) (v : ℕ → V) (x y z i j : ℕ) :
    holdsEquation B u v (additionEquation x y z i j) ↔
      B (u (gateIndex x i) + u (gateIndex y i)) (v (frameIndex j)) =
        B (u (gateIndex z i)) (v (frameIndex j)) := by
  simp [holdsEquation, additionEquation, evalTerms, LinearMap.add_apply,
    ← sub_eq_add_neg]
  rw [← add_sub_assoc, sub_eq_zero]

def frameEquations {m n : ℕ} (c : Fin m → Fin n → Fin p → ℤ) : RawSystem :=
  (List.finRange m).flatMap fun (i : Fin m) => (List.finRange n).map fun (j : Fin n) =>
    ([(1, frameIndex i, frameIndex j)], List.ofFn (c i j))

theorem holds_frameEquations {m n : ℕ} (c : Fin m → Fin n → Fin p → ℤ)
    (u : ℕ → U) (v : ℕ → V) :
    (∀ e ∈ frameEquations c, holdsEquation B u v e) ↔
      ∀ (i : Fin m) (j : Fin n), B (u (frameIndex i)) (v (frameIndex j)) = c i j := by
  constructor
  · intro h i j
    have hmem : ([(1, frameIndex i, frameIndex j)], List.ofFn (c i j)) ∈ frameEquations c :=
      List.mem_flatMap.mpr ⟨i, by simp, List.mem_map.mpr ⟨j, by simp, rfl⟩⟩
    simpa [holdsEquation, evalTerms] using h _ hmem
  · intro h q hq
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hq
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
    simpa [holdsEquation, evalTerms] using h i j

end CompilerSemantics


end ManinBilinear

