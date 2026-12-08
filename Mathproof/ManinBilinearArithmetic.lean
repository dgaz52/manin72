module

public import Mathlib.Computability.RE
public import Mathlib.Computability.Primrec.List
public import Mathlib.LinearAlgebra.Basis.Basic

@[expose] public section

namespace ManinBilinear

/-- The effective source syntax. Variable identifiers are natural numbers. -/
abbrev Gate (κ : Type*) :=
  (ℕ × ℕ × ℕ) ⊕ ((ℕ × ℕ × ℕ) ⊕ (ℕ × κ))

namespace Gate

def add (i j k : ℕ) : Gate κ := Sum.inl (i, j, k)
def mul (i j k : ℕ) : Gate κ := Sum.inr (Sum.inl (i, j, k))
def const (i : ℕ) (c : κ) : Gate κ := Sum.inr (Sum.inr (i, c))

/-- A gate is a single equation in the assigned ring values. -/
def Holds {R : Type*} [Ring R] (decode : κ → R) (x : ℕ → R) : Gate κ → Prop
  | .inl (i, j, k) => x i + x j = x k
  | .inr (.inl (i, j, k)) => x i * x j = x k
  | .inr (.inr (i, c)) => x i = decode c

end Gate

/-- Solvability of a finite list of addition, multiplication and constant gates. -/
def gateSat {R : Type*} [Ring R] (decode : κ → R) (gs : List (Gate κ)) : Prop :=
  ∃ x : ℕ → R, ∀ g ∈ gs, g.Holds decode x

/-- A finite list stores the coordinates in the fixed integral basis. -/
noncomputable def basisDecode {R : Type*} [Ring R] {d : ℕ}
    (b : Module.Basis (Fin d) ℤ R) (cs : List ℤ) : R :=
  ∑ i : Fin d, cs[i.val]?.getD 0 • b i

theorem basisDecode_surjective {R : Type*} [Ring R] {d : ℕ}
    (b : Module.Basis (Fin d) ℤ R) : Function.Surjective (basisDecode b) := by
  intro r
  refine ⟨List.ofFn (fun i : Fin d => b.repr r i), ?_⟩
  simpa [basisDecode, List.getElem?_ofFn] using b.sum_repr r

/-- The finite-free characteristic-zero instance of the arithmetic dependency,
stated in the finite gate presentation. This is a proposition, not an axiom. -/
def KoymansPaganoFiniteFree : Prop :=
  ∀ (R : Type) [CommRing R] [Nontrivial R] (d : ℕ) (b : Module.Basis (Fin d) ℤ R),
    ¬ ComputablePred (gateSat (basisDecode b))

/-- Pull back a computable decision procedure along an effective reduction. -/
theorem computablePred_pullback {A B : Type*} [Primcodable A] [Primcodable B]
    {p : A → Prop} {q : B → Prop} {f : A → B}
    (hf : Computable f) (h : ∀ x, p x ↔ q (f x)) :
    ComputablePred q → ComputablePred p := by
  intro hq
  obtain ⟨g, hg, rfl⟩ := ComputablePred.computable_iff.mp hq
  exact (ComputablePred.computable_iff.mpr ⟨g ∘ f, hg.comp hf, rfl⟩).of_eq (fun x => (h x).symm)



/- The fresh-variable tape interface is inspired by Cameron Freer, Hilbert10/QuadraticGates.lean (Apache-2.0). The gate encoding and proofs below are self-contained. -/
namespace Gate

/-- Variable written by the gate when it is used as a circuit instruction. -/
def output : Gate κ → ℕ
  | .inl (_, _, k) => k
  | .inr (.inl (_, _, k)) => k
  | .inr (.inr (k, _)) => k

/-- Variables read by a gate used as a circuit instruction. -/
def reads : Gate κ → List ℕ
  | .inl (i, j, _) => [i, j]
  | .inr (.inl (i, j, _)) => [i, j]
  | .inr (.inr _) => []

/-- Evaluate the right-hand side of an instruction before its output is assigned. -/
def value {R : Type*} [Ring R] (decode : κ → R) (x : ℕ → R) : Gate κ → R
  | .inl (i, j, _) => x i + x j
  | .inr (.inl (i, j, _)) => x i * x j
  | .inr (.inr (_, c)) => decode c

theorem holds_iff_value {R : Type*} [Ring R] (decode : κ → R) (x : ℕ → R)
    (g : Gate κ) : g.Holds decode x ↔ g.value decode x = x g.output := by
  rcases g with ⟨i, j, k⟩ | (⟨i, j, k⟩ | ⟨k, c⟩)
  · rfl
  · rfl
  · exact eq_comm

theorem value_congr {R : Type*} [Ring R] (decode : κ → R)
    {x y : ℕ → R} (g : Gate κ) (h : ∀ i ∈ g.reads, x i = y i) :
    g.value decode x = g.value decode y := by
  rcases g with ⟨i, j, k⟩ | (⟨i, j, k⟩ | ⟨k, c⟩)
  · exact congrArg₂ (· + ·) (h i (by simp [reads])) (h j (by simp [reads]))
  · exact congrArg₂ (· * ·) (h i (by simp [reads])) (h j (by simp [reads]))
  · rfl

end Gate

/-- Each instruction writes the next unused index, and reads only earlier indices. -/
def WellOrdered : ℕ → List (Gate κ) → Prop
  | _, [] => True
  | n, g :: gs =>
      g.output = n ∧ (∀ i ∈ g.reads, i < n) ∧ WellOrdered (n + 1) gs

/-- Evaluate a straight-line polynomial tape. Inputs are the variables below the start index. -/
def evalTape {R : Type*} [Ring R] (decode : κ → R) :
    List (Gate κ) → (ℕ → R) → ℕ → R
  | [], x => x
  | g :: gs, x => evalTape decode gs (Function.update x g.output (g.value decode x))

theorem evalTape_agrees {R : Type*} [Ring R] (decode : κ → R)
    (gs : List (Gate κ)) (n : ℕ) (hw : WellOrdered n gs) (x : ℕ → R) :
    ∀ i < n, evalTape decode gs x i = x i := by
  induction gs generalizing n x with
  | nil => simp [evalTape]
  | cons g gs ih =>
    obtain ⟨ho, _, ht⟩ := hw
    intro i hi
    rw [evalTape, ih (n + 1) ht _ i (Nat.lt_succ_of_lt hi)]
    simp [Function.update, ho, Nat.ne_of_lt hi]

theorem evalTape_holds {R : Type*} [Ring R] (decode : κ → R)
    (gs : List (Gate κ)) (n : ℕ) (hw : WellOrdered n gs) (x : ℕ → R) :
    ∀ g ∈ gs, g.Holds decode (evalTape decode gs x) := by
  induction gs generalizing n x with
  | nil => simp
  | cons g gs ih =>
    obtain ⟨ho, hr, ht⟩ := hw
    rw [evalTape, List.forall_mem_cons]
    set y := Function.update x g.output (g.value decode x)
    refine ⟨?_, ih (n + 1) ht y⟩
    have hval : g.value decode (evalTape decode gs y) = g.value decode x := by
      apply Gate.value_congr
      intro i hi
      rw [evalTape_agrees decode gs (n + 1) ht y i (Nat.lt_succ_of_lt (hr i hi))]
      simp [y, ho, Nat.ne_of_lt (hr i hi)]
    rw [Gate.holds_iff_value, hval, evalTape_agrees decode gs (n + 1) ht y _ (by omega)]
    simp [y]

theorem evalTape_eq_of_holds {R : Type*} [Ring R] (decode : κ → R)
    (gs : List (Gate κ)) (x : ℕ → R) (h : ∀ g ∈ gs, g.Holds decode x) :
    evalTape decode gs x = x := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have hg := (g.holds_iff_value decode x).mp (h g (by simp))
    rw [evalTape, hg, Function.update_eq_self]
    exact ih (fun a ha => h a (by simp [ha]))

/-- Add output-to-zero equations to a tape to obtain the finite gate system. -/
def compileTape (zero : κ) (gs : List (Gate κ)) (outputs : List ℕ) : List (Gate κ) :=
  gs ++ outputs.map (fun i => Gate.const i zero)

/-- The compiled equations have exactly the solvability of the polynomial tape. -/
theorem gateSat_compileTape_iff {R : Type*} [Ring R] (decode : κ → R)
    (gs : List (Gate κ)) (outputs : List ℕ) (zero : κ) (hz : decode zero = 0)
    (n : ℕ) (hw : WellOrdered n gs) :
    gateSat decode (compileTape zero gs outputs) ↔
      ∃ x : ℕ → R, ∀ i ∈ outputs, evalTape decode gs x i = 0 := by
  simp only [gateSat, compileTape, List.mem_append, List.mem_map]
  constructor
  · rintro ⟨x, hx⟩
    have heq := evalTape_eq_of_holds decode gs x (fun g hg => hx g (Or.inl hg))
    refine ⟨x, fun i hi => ?_⟩
    rw [heq, ← hz]
    exact hx (Gate.const i zero) (Or.inr ⟨i, hi, rfl⟩)
  · rintro ⟨x, hx⟩
    refine ⟨evalTape decode gs x, ?_⟩
    rintro g (hg | ⟨i, hi, rfl⟩)
    · exact evalTape_holds decode gs n hw x g hg
    · change evalTape decode gs x i = decode zero
      rw [hx i hi, hz]


/-- The tape-to-equations transformation is executable on the finite encoding. -/
theorem primrec_compileTape [Primcodable κ] (zero : κ) :
    Primrec (fun p : List (Gate κ) × List ℕ => compileTape zero p.1 p.2) := by
  unfold compileTape
  apply Primrec.list_append.comp Primrec.fst
  apply Primrec.list_map Primrec.snd
  change Primrec (fun p : (List (Gate κ) × List ℕ) × ℕ => Gate.const p.2 zero)
  exact Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.snd.pair (Primrec.const zero)))


end ManinBilinear
