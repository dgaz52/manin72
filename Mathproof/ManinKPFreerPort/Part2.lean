/-
Adapted from Cameron Freer, Hilbert10 v2.3.0, revision
082fc231a330aa44958d7f6ecf384c8971263d84.
https://github.com/cameronfreer/hilbert10

Apache-2.0. Original module notices are retained below.
The dependency closure is combined into one source. A search lemma uses
the current spelling of Nat.mem_rfind, and one private lemma was renamed
to distinguish it from an identically named lemma in another module.
Part 2 of 3 (the combined source exceeded the 10,000-line file limit).
-/
module

public import Mathlib.Computability.Reduce
public import Mathlib.Computability.RE
public import Mathlib.Data.List.Basic
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Data.PFun
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Computability.PartrecCode
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.NumberTheory.Dioph
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.Data.List.GetD
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Computability.Primrec.List
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Computability.Primrec.Basic
public import Mathlib.Computability.Partrec
public import Mathlib.Tactic.Push
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.NumberTheory.SumFourSquares
public import Mathlib.Computability.Halting
public import Mathproof.ManinKPFreerPort.Part1

@[expose] public section


/- Source: Hilbert10.Internal.CodeMachine, Hilbert10 v2.3.0, Apache-2.0. -/
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/

/-!
# Every code has a machine

Issue #44. The constructor library is complete, so this is a structural induction that selects
the right closure theorem in each case.

## Proposition-valued on purpose

`exists_cleanMachine` is an existential, not a `Code → Program` compiler with a correctness
certificate. Nothing downstream needs the machine as *data*: #21 arithmetises a fixed machine's
trace relation, and fixing it is existential elimination in a `Prop`. Producing a dependent
compiler object would be the verified-DSL project (#29) arriving through the side door — the same
argument that made DPRM a semantic theorem in the first place.

## The graph relation

`Accepts` (in `CleanScratch`) is trace-level: it says the machine takes the clean configuration
for `x` to the clean configuration for `y`, with no mention of the function computed.
`accepts_iff` is the only place the two meet, and `exists_machine_graph` is what #21 consumes.
-/

namespace Hilbert10

namespace RegisterMachine

open Nat.Partrec (Code)

/-- **Every code is computed by a clean machine.** -/
theorem exists_cleanMachine (c : Code) :
    ∃ (k : ℕ) (P : Program (k + 1)), CleanPartComputesUnary P c.eval := by
  induction c with
  | zero =>
    exact ⟨0, zeroMachine 0, computesUnary_zeroMachine.toPart.toClean.congr fun x => rfl⟩
  | succ =>
    exact ⟨0, succMachine 0, computesUnary_succMachine.toPart.toClean.congr fun x => rfl⟩
  | left => exact ⟨5, leftMachine, cleanPartComputesUnary_leftMachine.congr fun x => rfl⟩
  | right => exact ⟨5, rightMachine, cleanPartComputesUnary_rightMachine.congr fun x => rfl⟩
  | pair cf cg ihf ihg =>
    obtain ⟨kf, Pf, hf⟩ := ihf
    obtain ⟨kg, Pg, hg⟩ := ihg
    exact ⟨kf + kg + 12, _, hf.codePair hg⟩
  | comp cf cg ihf ihg =>
    obtain ⟨kf, Pf, hf⟩ := ihf
    obtain ⟨kg, Pg, hg⟩ := ihg
    have hf' := hf.widen (k' := max kf kg)
      (σ := Fin.castLE (by omega)) (Fin.castLE_injective _) (by simp)
    have hg' := hg.widen (k' := max kf kg)
      (σ := Fin.castLE (by omega)) (Fin.castLE_injective _) (by simp)
    exact ⟨max kf kg, _, (hg'.comp hf').congr fun x => rfl⟩
  | prec cf cg ihf ihg =>
    obtain ⟨kf, Pf, hf⟩ := ihf
    obtain ⟨kg, Pg, hg⟩ := ihg
    exact ⟨kf + kg + 31, _, CleanPartComputesUnary.codePrec (k := kf) (k' := kg) Pf Pg hf hg⟩
  | rfind' cf ihf =>
    obtain ⟨kf, Pf, hf⟩ := ihf
    exact ⟨kf + 19, _, CleanPartComputesUnary.codeRfind hf⟩

/-- **The graph endpoint.** A fixed machine whose trace relation is exactly the code's graph —
which is what #21 arithmetises. -/
theorem exists_machine_graph (c : Code) :
    ∃ (k : ℕ) (P : Program (k + 1)), ∀ x y, Accepts P x y ↔ y ∈ c.eval x := by
  obtain ⟨k, P, h⟩ := exists_cleanMachine c
  exact ⟨k, P, fun x y => h.accepts_iff x y⟩

end RegisterMachine

end Hilbert10


/- Source: Hilbert10.PolyBridge, Hilbert10 v2.3.0, Apache-2.0. -/
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/

/-!
# The `Poly` / `MvPolynomial` bridge

Issues #3, #4 and #5. `Mathlib.NumberTheory.Dioph` carries the TODO "Connect `Poly` to
`MvPolynomial`"; this is that connection, in the form the Diophantine normal form (#6)
needs.

## Main declarations

* `MvPolynomial.toDiophPoly`: the ring homomorphism `MvPolynomial α ℤ →+* Poly α`.
* `exists_mvPolynomial`: conversely, every `Poly` agrees with some `MvPolynomial` at
  natural-number valuations. This is an *existence* statement, not a function: `Poly` is an
  extensional subtype whose induction principle eliminates into `Prop` only, so no
  computable extraction is available or attempted.
* `MvPolynomial.RepresentsNat`: the specification relation saying that a polynomial in
  input variables `α` and witness variables `β` represents a relation on `α`-tuples.

## Implementation notes

`Poly α` is a `CommRing` (`Mathlib/NumberTheory/Dioph.lean`), so the forward direction is
`eval₂Hom` rather than a bare function. Everything downstream then commutes with `+`, `*`
and `C` by `map_add` / `map_mul` / `map_intCast` instead of bespoke induction.
-/

namespace Hilbert10

open MvPolynomial

variable {α β : Type*}

/-! ### From `MvPolynomial` to `Poly` -/

/-- The ring homomorphism sending a multivariate integer polynomial to the corresponding
`Poly`, i.e. to its evaluation function on natural-number valuations. -/
def toDiophPoly : MvPolynomial α ℤ →+* Poly α :=
  eval₂Hom (Int.castRingHom (Poly α)) Poly.proj

@[simp]
theorem toDiophPoly_X (i : α) : toDiophPoly (X i : MvPolynomial α ℤ) = Poly.proj i := by
  simp [toDiophPoly]

/-- The integer cast into `Poly α` is the constant function. -/
@[simp]
theorem Poly.intCast_apply (n : ℤ) (x : α → ℕ) : ((n : Poly α)) x = n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih => push_cast at ih ⊢; simp [ih]
  | pred k ih => push_cast at ih ⊢; simp [ih]

@[simp]
theorem toDiophPoly_C (n : ℤ) : toDiophPoly (C n : MvPolynomial α ℤ) = Poly.const n := by
  ext x
  simp [toDiophPoly]

/-- Evaluating the `Poly` produced by `toDiophPoly` at a natural-number valuation agrees
with evaluating the original polynomial at the corresponding integer valuation. -/
@[simp]
theorem toDiophPoly_apply (p : MvPolynomial α ℤ) (x : α → ℕ) :
    toDiophPoly p x = eval (fun i => (x i : ℤ)) p := by
  induction p using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-! ### From `Poly` to `MvPolynomial` -/

/-- Every `Poly` agrees, at natural-number valuations, with some multivariate integer
polynomial.

This is an existence statement rather than a function: `Poly.induction` eliminates into
`Prop` only, so nothing here extracts syntax from a `Poly`. Note also where finiteness
enters — the `MvPolynomial` produced has finite support by construction, whereas the
variable type of the `Poly` may be arbitrary. -/
theorem exists_mvPolynomial (p : Poly α) :
    ∃ q : MvPolynomial α ℤ, ∀ x : α → ℕ, eval (fun i => (x i : ℤ)) q = p x := by
  induction p using Poly.induction with
  | H1 i => exact ⟨X i, fun x => by simp⟩
  | H2 n => exact ⟨C n, fun x => by simp⟩
  | H3 f g hf hg =>
    obtain ⟨qf, hqf⟩ := hf
    obtain ⟨qg, hqg⟩ := hg
    exact ⟨qf - qg, fun x => by simp [hqf, hqg]⟩
  | H4 f g hf hg =>
    obtain ⟨qf, hqf⟩ := hf
    obtain ⟨qg, hqg⟩ := hg
    exact ⟨qf * qg, fun x => by simp [hqf, hqg]⟩

/-! ### The specification relation -/

/-- `p.RepresentsNat R` says that the polynomial `p`, in input variables `α` and witness
variables `β`, represents the relation `R` on `α`-tuples of naturals: `R x` holds exactly
when `p` has a natural-number root extending `x`.

The variable types are deliberately left general; the finite `Fin n ⊕ Fin m` shape belongs
to the normal-form theorem (#6), not to this definition.

Note this lives in the `Hilbert10` namespace rather than `MvPolynomial`: dot
notation on `MvPolynomial` is unreliable anyway, since the type unfolds to
`AddMonoidAlgebra`. It moves to the `MvPolynomial` namespace when upstreamed. -/
def RepresentsNat (p : MvPolynomial (α ⊕ β) ℤ) (R : (α → ℕ) → Prop) : Prop :=
  ∀ x : α → ℕ, R x ↔ ∃ y : β → ℕ,
    eval (Sum.elim (fun i => (x i : ℤ)) (fun j => (y j : ℤ))) p = 0

theorem RepresentsNat.congr {p : MvPolynomial (α ⊕ β) ℤ} {R S : (α → ℕ) → Prop}
    (h : RepresentsNat p R) (hRS : ∀ x, R x ↔ S x) : RepresentsNat p S :=
  fun x => (hRS x).symm.trans (h x)

end Hilbert10


/- Source: Hilbert10.Internal.ForMathlib.RightRename, Hilbert10 v2.3.0, Apache-2.0. -/
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/

/-!
# Compacting only the witness variables

Issue #2, staged here for upstreaming to mathlib.

`MvPolynomial.exists_fin_rename` reindexes the *entire* variable type along an injection
`Fin n → σ`. Applied at `σ = Fin n ⊕ β` it renumbers the input variables together with the
witnesses, which destroys the input/witness partition that the whole Hilbert-tenth
development is built on (issue #6 fixes inputs as the left summand and existential
witnesses as the right one).

What is needed instead is a *right-only* compaction: the `Fin n` block is fixed pointwise
and only `β` is compacted to its finite support.
-/

namespace Hilbert10

open MvPolynomial

variable {β R : Type*} [CommSemiring R]

/-- Every polynomial in `σ ⊕ τ` is a polynomial in all of the variables from `σ` and finitely
many of the variables from `τ`. Mirrors `MvPolynomial.exists_finset_rename`. -/
theorem exists_finset_right_rename {σ : Type*} (p : MvPolynomial (σ ⊕ β) R) :
    ∃ (t : Finset β) (q : MvPolynomial (σ ⊕ { x // x ∈ t }) R),
      p = rename (Sum.map id (↑)) q := by
  classical
  obtain ⟨s, q, rfl⟩ := exists_finset_rename p
  let f : { x // x ∈ s } → σ ⊕ { x // x ∈ s.toRight } := fun x =>
    match h : x.1 with
    | .inl a => .inl a
    | .inr b => .inr ⟨b, Finset.mem_toRight.mpr (h ▸ x.2)⟩
  refine ⟨s.toRight, rename f q, ?_⟩
  rw [rename_rename]
  congr 2
  funext x
  rcases x with ⟨a | b, h⟩
  · rfl
  · simp [f]

/-- Compact only the right summand of the variable type: the variables from `σ` are preserved
pointwise, and the witnesses are reindexed by a finite injection.

Unlike `MvPolynomial.exists_fin_rename`, which reindexes the whole variable type along an
injection `Fin n → σ ⊕ β`, the left summand is left untouched. This is what the Diophantine
normal form needs: renumbering the *input* variables would change the relation represented.

Upstreamed as leanprover-community/mathlib4#42203; delete this file once that merges. -/
theorem exists_fin_right_rename {σ : Type*} (p : MvPolynomial (σ ⊕ β) R) :
    ∃ (m : ℕ) (f : Fin m → β) (_ : Function.Injective f) (q : MvPolynomial (σ ⊕ Fin m) R),
      p = rename (Sum.map id f) q := by
  obtain ⟨t, q, rfl⟩ := exists_finset_right_rename p
  let m := Fintype.card { x // x ∈ t }
  let e := Fintype.equivFin { x // x ∈ t }
  refine ⟨m, (↑) ∘ e.symm, Subtype.val_injective.comp e.symm.injective,
    rename (Sum.map id e) q, ?_⟩
  rw [rename_rename]
  congr 1
  ext x
  obtain a | b := x <;> simp

/-- The evaluation corollary that downstream actually consumes. Stated with assignments in
the coefficient ring; for a different target ring use `eval₂` with a `RingHom R →+* S`
rather than an `S`-valued `eval`, which would not typecheck against `R` coefficients. -/
theorem eval_of_exists_fin_right_rename {σ : Type*} (p : MvPolynomial (σ ⊕ β) R)
    {m : ℕ} {f : Fin m → β} {q : MvPolynomial (σ ⊕ Fin m) R}
    (hq : p = rename (Sum.map id f) q) (x : σ → R) (y : β → R) :
    eval (Sum.elim x y) p = eval (Sum.elim x (y ∘ f)) q := by
  subst hq
  have hassign : Sum.elim x y ∘ Sum.map id f = Sum.elim x (y ∘ f) := by
    funext i
    cases i <;> rfl
  rw [eval_rename, hassign]

end Hilbert10


/- Source: Hilbert10.NormalForm, Hilbert10 v2.3.0, Apache-2.0. -/
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/

/-!
# The finite Diophantine normal form

Issue #6, the headline result of M1. Mathlib's `Dioph` existentially quantifies an
arbitrary witness type `β : Type u` and a bespoke `Poly`. Here we show that for relations
on finite tuples one may always take the witnesses to be `Fin m` and the polynomial to be
an honest `MvPolynomial`.

This fixes the convention every later milestone depends on: **inputs are the left summand
`Fin n`, existentially quantified witnesses are the right summand `Fin m`**.

## Implementation notes

The order of the two steps matters. Finiteness of the witness block is *created* by
`Hilbert10.exists_mvPolynomial` (in `PolyBridge`), whose output has finite support by
construction; the arbitrary `β` in `Dioph` gives no finiteness on its own. Only then can
`exists_fin_right_rename` compact that support to `Fin m`.

Witnesses outside the range of the compacting injection are unused, so the reverse
inclusion extends a `Fin m`-tuple back to a `β`-tuple with `Function.extend`.

## An arbitrary finite input type

`dioph_iff_exists_finite_mvPolynomial` is the same statement for any `Finite` input type,
transported along an equivalence with `Fin n`. Two conventions are forced rather than chosen:

* the hypothesis is `Finite`, not `Fintype` — the proof needs only an equivalence, the conclusion
  is a `Prop`, and mathlib's `unusedFintypeInType` linter rejects a `Fintype` restatement;
* the input type is `Type`, not `Type*` — mathlib's `Dioph.reindex_dioph` keeps source and target
  in one universe, so transporting an arbitrary input type to `Fin n` forces `Type 0`. `Dioph`
  itself is universe-polymorphic; its closure API is not.
-/

namespace Hilbert10

open MvPolynomial

variable {α β : Type*} {n : ℕ}

/-- Casting a `Sum.elim` of natural-valued tuples agrees with `Sum.elim` of the casts. -/
theorem sum_elim_cast (x : α → ℕ) (y : β → ℕ) :
    (Sum.elim (fun i => (x i : ℤ)) fun j => (y j : ℤ)) = fun i => ((Sum.elim x y i : ℕ) : ℤ) := by
  funext i
  cases i <;> rfl

/-- **The finite Diophantine normal form.** A relation on `Fin n`-tuples of naturals is
Diophantine exactly when it is represented by a multivariate integer polynomial in `n`
input variables and finitely many witness variables.

This discharges the "Connect `Poly` to `MvPolynomial`" TODO of `Mathlib.NumberTheory.Dioph`
in the form the rest of the project needs. -/
theorem dioph_iff_exists_fin_mvPolynomial (R : (Fin n → ℕ) → Prop) :
    Dioph {x : Fin n → ℕ | R x} ↔
      ∃ (m : ℕ) (p : MvPolynomial (Fin n ⊕ Fin m) ℤ), RepresentsNat p R := by
  constructor
  · rintro ⟨β, p, hp⟩
    have hp' : ∀ v : Fin n → ℕ, R v ↔ ∃ t : β → ℕ, p (Sum.elim v t) = 0 := hp
    -- Replace the bespoke `Poly` by an `MvPolynomial`: this is where finiteness appears.
    obtain ⟨q, hq⟩ := exists_mvPolynomial p
    -- Compact the witness variables, leaving the inputs alone.
    obtain ⟨m, f, hf, q', rfl⟩ := exists_fin_right_rename (σ := Fin n) q
    -- Evaluating the compacted polynomial at a witness tuple pulled back along `f`.
    have key : ∀ (x : Fin n → ℕ) (t : β → ℕ),
        eval (Sum.elim (fun i => (x i : ℤ)) fun j => ((t (f j) : ℕ) : ℤ)) q' =
          p (Sum.elim x t) := by
      intro x t
      rw [← hq (Sum.elim x t), ← sum_elim_cast]
      exact (eval_of_exists_fin_right_rename _ rfl (fun i => (x i : ℤ)) fun b => (t b : ℤ)).symm
    refine ⟨m, q', fun x => ?_⟩
    rw [hp' x]
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨fun j => t (f j), (key x t).trans ht⟩
    · rintro ⟨y, hy⟩
      classical
      refine ⟨Function.extend f y (fun _ => 0), ?_⟩
      rw [← key x (Function.extend f y fun _ => 0)]
      simpa only [hf.extend_apply] using hy
  · rintro ⟨m, p, hp⟩
    refine ⟨Fin m, toDiophPoly p, fun x => ?_⟩
    change R x ↔ _
    rw [hp x]
    exact exists_congr fun y => by rw [toDiophPoly_apply, ← sum_elim_cast]

/-- **The normal form at any finite input type.** Transport of `dioph_iff_exists_fin_mvPolynomial`
along an equivalence `α ≃ Fin n`, on both the `Dioph` side (by reindexing) and the polynomial side
(by renaming). -/
theorem dioph_iff_exists_finite_mvPolynomial {α : Type} [Finite α] (R : (α → ℕ) → Prop) :
    Dioph {x : α → ℕ | R x} ↔
      ∃ (m : ℕ) (p : MvPolynomial (α ⊕ Fin m) ℤ), RepresentsNat p R := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  have hcomp : ∀ x : α → ℕ, (x ∘ e.symm) ∘ e = x := fun x => funext fun a => by simp
  constructor
  · intro hD
    -- reindex the Diophantine set to `Fin n`, apply the frozen normal form, rename back
    have hFin : Dioph {v : Fin n → ℕ | R (v ∘ e)} :=
      Dioph.reindex_dioph (S := {x : α → ℕ | R x}) (Fin n) e hD
    obtain ⟨m, q, hq⟩ := (dioph_iff_exists_fin_mvPolynomial _).mp hFin
    refine ⟨m, rename (Sum.map e.symm id) q, fun x => ?_⟩
    have hx := hq (x ∘ e.symm)
    dsimp only at hx
    rw [hcomp] at hx
    refine hx.trans (exists_congr fun y => ?_)
    rw [eval_rename]
    have hfun : (Sum.elim (fun i : α => ((x i : ℕ) : ℤ)) fun j : Fin m => ((y j : ℕ) : ℤ))
        ∘ Sum.map e.symm id
        = Sum.elim (fun i : Fin n => (((x ∘ e.symm) i : ℕ) : ℤ))
            fun j : Fin m => ((y j : ℕ) : ℤ) := by
      funext i
      cases i <;> rfl
    rw [hfun]
  · rintro ⟨m, p, hp⟩
    -- rename the polynomial to `Fin n` inputs, apply the frozen normal form, reindex back
    have hFin : Dioph {v : Fin n → ℕ | R (v ∘ e)} := by
      refine (dioph_iff_exists_fin_mvPolynomial _).mpr ⟨m, rename (Sum.map e id) p, fun v => ?_⟩
      refine (hp (v ∘ e)).trans (exists_congr fun y => ?_)
      rw [eval_rename]
      have hfun : (Sum.elim (fun i : Fin n => ((v i : ℕ) : ℤ)) fun j : Fin m => ((y j : ℕ) : ℤ))
          ∘ Sum.map e id
          = Sum.elim (fun i : α => (((v ∘ e) i : ℕ) : ℤ)) fun j : Fin m => ((y j : ℕ) : ℤ) := by
        funext i
        cases i <;> rfl
      rw [hfun]
    have hback := Dioph.reindex_dioph (S := {v : Fin n → ℕ | R (v ∘ e)}) α e.symm hFin
    refine Dioph.ext hback fun x => ?_
    simp only [Set.mem_setOf_eq]
    rw [hcomp]

end Hilbert10


/- Source: Hilbert10.PolynomialCode, Hilbert10 v2.3.0, Apache-2.0. -/
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/

/-!
# A wire format for Hilbert's tenth problem

Issue #8. To state H10 as a decision problem the input must be a finitely encoded object;
this is that encoding, and deliberately nothing more.

## Design

* **Permissive, not canonical.** Duplicate monomials, zero coefficients, trailing zero
  exponents and arbitrary term order are all legal. H10's undecidability must not depend
  on canonicalisation, so there is no quotient, no normal form and no `DecidableEq`
  obligation.
* **Missing variables evaluate to zero.** Evaluation recurses structurally over the
  exponent and assignment lists in parallel; an exhausted assignment is treated as zeros.
  This is what makes zero-extension hold *unconditionally* and keeps the computability
  proof of #9 free of index arithmetic.
* **`arity` is a presentation upper bound**, the maximum exponent-vector length — not the
  minimal semantic arity, which would be false for a permissive format. Every use of it in
  this project is an upper bound. Do not state or rely on any minimality lemma.

Deliberately absent: any `MvPolynomial` connection (that is #10), any `+`/`*` API,
substitution beyond #12, systems of equations, or fresh-variable allocation.
-/

namespace Hilbert10

/-- The exponent vector of a monomial: the `i`-th entry is the exponent of variable `i`. -/
abbrev MonomialCode := List ℕ

/-- A permissive sparse encoding of a multivariate integer polynomial as a list of
`(coefficient, exponent vector)` pairs. -/
structure PolynomialCode where
  /-- The terms of the polynomial, as `(coefficient, exponent vector)` pairs. -/
  terms : List (ℤ × MonomialCode)

namespace PolynomialCode

/-- The value of a monomial at an assignment, by structural recursion on the exponent
vector and the assignment in parallel. Variables past the end of the assignment are taken
to be `0`; note `(0 : ℤ) ^ 0 = 1`, so a zero exponent is harmless there. -/
def evalMonomial : MonomialCode → List ℕ → ℤ
  | [], _ => 1
  | e :: es, [] => (0 : ℤ) ^ e * evalMonomial es []
  | e :: es, v :: vs => (v : ℤ) ^ e * evalMonomial es vs

/-- The value of an encoded polynomial at an assignment. -/
def eval (p : PolynomialCode) (x : List ℕ) : ℤ :=
  (p.terms.map fun t => t.1 * evalMonomial t.2 x).sum

/-- A presentation upper bound on the number of variables: the maximum exponent-vector
length. Trailing zero exponents inflate it, which is harmless — see the module docstring. -/
def arity (p : PolynomialCode) : ℕ :=
  (p.terms.map fun t => t.2.length).foldr max 0

@[simp] theorem evalMonomial_nil (x : List ℕ) : evalMonomial [] x = 1 := rfl

@[simp] theorem eval_mk_nil (x : List ℕ) : eval ⟨[]⟩ x = 0 := rfl

/-! ### Zero-extension

Padding an assignment with zeros never changes a value, with no hypothesis at all: the
variables being supplied were already being read as zero.
-/

theorem evalMonomial_append_zeros (e : MonomialCode) (x z : List ℕ) (hz : ∀ v ∈ z, v = 0) :
    evalMonomial e (x ++ z) = evalMonomial e x := by
  induction e generalizing x z with
  | nil => rfl
  | cons a es ih =>
    cases x with
    | nil =>
      cases z with
      | nil => rfl
      | cons c cs =>
        obtain rfl : c = 0 := hz c (by simp)
        have hrec : evalMonomial es cs = evalMonomial es [] := by
          simpa using ih [] cs fun v hv => hz v (by simp [hv])
        simp [evalMonomial, hrec]
    | cons v vs =>
      simp only [List.cons_append, evalMonomial]
      rw [ih vs z hz]

theorem eval_append_zeros (p : PolynomialCode) (x z : List ℕ) (hz : ∀ v ∈ z, v = 0) :
    p.eval (x ++ z) = p.eval x := by
  simp only [eval]
  congr 1
  exact List.map_congr_left fun t _ => by rw [evalMonomial_append_zeros t.2 x z hz]

/-- Zero-extension: padding an assignment with zeros is invisible. -/
theorem eval_append_replicate_zero (p : PolynomialCode) (x : List ℕ) (k : ℕ) :
    p.eval (x ++ List.replicate k 0) = p.eval x :=
  p.eval_append_zeros x _ fun _ hv => List.eq_of_mem_replicate hv

/-! ### Append-invariance under the arity bound

Once an assignment is at least as long as the arity, appending anything is invisible: the
extra values are never read.
-/

theorem evalMonomial_append_of_length_le {e : MonomialCode} {x : List ℕ} (h : e.length ≤ x.length)
    (y : List ℕ) : evalMonomial e (x ++ y) = evalMonomial e x := by
  induction e generalizing x with
  | nil => rfl
  | cons a es ih =>
    cases x with
    | nil => simp at h
    | cons v vs =>
      simp only [List.cons_append, evalMonomial]
      rw [ih (by simpa using h)]

theorem length_le_foldr_max {l : List (ℤ × MonomialCode)} {t : ℤ × MonomialCode} (ht : t ∈ l) :
    t.2.length ≤ (l.map fun s => s.2.length).foldr max 0 := by
  induction l with
  | nil => cases ht
  | cons s ss ih =>
    rcases List.mem_cons.mp ht with rfl | hts
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hts) (Nat.le_max_right _ _)

theorem length_le_arity {p : PolynomialCode} {t : ℤ × MonomialCode} (ht : t ∈ p.terms) :
    t.2.length ≤ p.arity :=
  length_le_foldr_max ht

theorem eval_append_of_arity_le {p : PolynomialCode} {x : List ℕ} (h : p.arity ≤ x.length)
    (y : List ℕ) : p.eval (x ++ y) = p.eval x := by
  simp only [eval]
  congr 1
  exact List.map_congr_left fun t ht => by
    rw [evalMonomial_append_of_length_le (Nat.le_trans (length_le_arity ht) h)]

/-! ### Sanity checks

Concrete instances of the three conventions, kept as regression tests: the encoding of
`x₀ ^ 2 + x₁ ^ 2 - 25`, a variable read past the end of an assignment, and a trailing zero
exponent inflating `arity` without changing any value.
-/

example : (⟨[(1, [2]), (1, [0, 2]), (-25, [])]⟩ : PolynomialCode).eval [3, 4] = 0 := by decide

example : (⟨[(1, [2]), (1, [0, 2]), (-25, [])]⟩ : PolynomialCode).arity = 2 := by decide

example : (⟨[(1, [0, 1])]⟩ : PolynomialCode).eval [5] = 0 := by decide

example : (⟨[(1, [1, 0, 0])]⟩ : PolynomialCode).arity = 3 := by decide

example : (⟨[(1, [1, 0, 0])]⟩ : PolynomialCode).eval [4] = 4 := by decide

end PolynomialCode

end Hilbert10


/- Source: Hilbert10.PolynomialCodeInt, Hilbert10 v2.3.0, Apache-2.0. -/
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/

/-!
# Evaluating an encoded polynomial at an integer assignment

Issue #28, first piece. The wire format's `eval` takes a *natural* assignment, because that is
what the natural-root problem needs. Hilbert asked about integer solutions, so the same code has
to be readable at an integer assignment too.

## The same recursion, one type up

`evalMonomialInt` and `evalInt` mirror `evalMonomial` and `eval` exactly: same shape, same
out-of-range convention (variables past the end of the assignment are `0`), same permissiveness.
Only the assignment's type changes. That is deliberate — the two evaluations agree on natural
assignments, `evalInt_map_natCast`, which is what lets the two solvability predicates be compared
rather than merely coexist.

## Computability is not proved here

`primrec₂_eval` exists because `NatSolvable`'s recursive enumerability needs it. The integer
analogue has no consumer: `rePred_intSolvable` is proved from `IntSolvable ≤₀ NatSolvable` and
recursive enumerability of the natural version, since recursive enumerability transfers along
many-one reductions (`REPred.of_manyOneReducible`). If some later step does need
`Primrec₂ evalInt`, it should be added then — the sign handling it requires is real work, and
speculative work here is exactly what #28 says to avoid.

## Main results

* `Hilbert10.PolynomialCode.evalInt`
* `Hilbert10.PolynomialCode.evalInt_map_natCast` — the two evaluations agree under the cast
-/

namespace Hilbert10

namespace PolynomialCode

/-- The value of a monomial at an integer assignment, by structural recursion on the exponent
vector and the assignment in parallel. Variables past the end of the assignment are taken to be
`0`, exactly as in `evalMonomial`. -/
def evalMonomialInt : MonomialCode → List ℤ → ℤ
  | [], _ => 1
  | e :: es, [] => (0 : ℤ) ^ e * evalMonomialInt es []
  | e :: es, v :: vs => v ^ e * evalMonomialInt es vs

/-- The value of an encoded polynomial at an integer assignment. -/
def evalInt (p : PolynomialCode) (x : List ℤ) : ℤ :=
  (p.terms.map fun t => t.1 * evalMonomialInt t.2 x).sum

@[simp] theorem evalMonomialInt_nil (x : List ℤ) : evalMonomialInt [] x = 1 := rfl

@[simp] theorem evalInt_mk_nil (x : List ℤ) : evalInt ⟨[]⟩ x = 0 := rfl

@[simp] theorem evalInt_mk_cons (t : ℤ × MonomialCode) (ts : List (ℤ × MonomialCode))
    (x : List ℤ) :
    evalInt ⟨t :: ts⟩ x = t.1 * evalMonomialInt t.2 x + evalInt ⟨ts⟩ x := by
  simp [evalInt]

/-! ### Agreement with the natural evaluation -/

theorem evalMonomialInt_map_natCast :
    ∀ (m : MonomialCode) (x : List ℕ),
      evalMonomialInt m (x.map (Nat.cast : ℕ → ℤ)) = evalMonomial m x
  | [], _ => rfl
  | _ :: es, [] => by
    have ih : evalMonomialInt es [] = evalMonomial es [] := by
      simpa using evalMonomialInt_map_natCast es []
    simp only [List.map_nil, evalMonomialInt, evalMonomial, ih]
  | _ :: es, v :: vs => by
    simp only [List.map_cons, evalMonomialInt, evalMonomial,
      evalMonomialInt_map_natCast es vs]

/-- **The two evaluations agree on natural assignments.** This is what makes the natural and
integer formulations comparable: a natural root is an integer root of the same code. -/
theorem evalInt_map_natCast (p : PolynomialCode) (x : List ℕ) :
    evalInt p (x.map (Nat.cast : ℕ → ℤ)) = eval p x := by
  simp only [evalInt, eval, evalMonomialInt_map_natCast]


/-! ### Normalising an integer assignment

The two solvability predicates quantify over arbitrary-length lists, while a block layout needs a
fixed length. These are the integer analogues of the natural-root padding lemmas, added because
the difference substitution consumes them — nothing more general. -/

theorem evalMonomialInt_append_zeros (e : MonomialCode) (x z : List ℤ) (hz : ∀ v ∈ z, v = 0) :
    evalMonomialInt e (x ++ z) = evalMonomialInt e x := by
  induction e generalizing x z with
  | nil => rfl
  | cons a es ih =>
    cases x with
    | nil =>
      cases z with
      | nil => rfl
      | cons c cs =>
        obtain rfl : c = 0 := hz c (by simp)
        have hrec : evalMonomialInt es cs = evalMonomialInt es [] := by
          simpa using ih [] cs fun v hv => hz v (by simp [hv])
        simp [evalMonomialInt, hrec]
    | cons v vs =>
      simp only [List.cons_append, evalMonomialInt]
      rw [ih vs z hz]

theorem evalInt_append_zeros (p : PolynomialCode) (x z : List ℤ) (hz : ∀ v ∈ z, v = 0) :
    p.evalInt (x ++ z) = p.evalInt x := by
  simp only [evalInt]
  congr 1
  exact List.map_congr_left fun t _ => by rw [evalMonomialInt_append_zeros t.2 x z hz]

theorem evalInt_append_replicate_zero (p : PolynomialCode) (x : List ℤ) (k : ℕ) :
    p.evalInt (x ++ List.replicate k 0) = p.evalInt x :=
  p.evalInt_append_zeros x _ fun _ hv => List.eq_of_mem_replicate hv

theorem evalMonomialInt_append_of_length_le {e : MonomialCode} {x : List ℤ}
    (h : e.length ≤ x.length) (y : List ℤ) :
    evalMonomialInt e (x ++ y) = evalMonomialInt e x := by
  induction e generalizing x with
  | nil => rfl
  | cons a es ih =>
    cases x with
    | nil => simp at h
    | cons v vs =>
      simp only [List.cons_append, evalMonomialInt]
      rw [ih (by simpa using h)]

theorem evalInt_append_of_arity_le {p : PolynomialCode} {x : List ℤ} (h : p.arity ≤ x.length)
    (y : List ℤ) : p.evalInt (x ++ y) = p.evalInt x := by
  simp only [evalInt]
  congr 1
  exact List.map_congr_left fun t ht => by
    rw [evalMonomialInt_append_of_length_le (Nat.le_trans (length_le_arity ht) h)]

/-- **Every integer assignment normalises to any length at least the arity.** Pad with zeros,
then truncate; both steps are invisible to the value. -/
theorem exists_length_eq_evalInt_eq (p : PolynomialCode) (x : List ℤ) {m : ℕ}
    (hm : p.arity ≤ m) : ∃ y : List ℤ, y.length = m ∧ p.evalInt y = p.evalInt x := by
  refine ⟨(x ++ List.replicate m 0).take m, ?_, ?_⟩
  · simp only [List.length_take, List.length_append, List.length_replicate]
    omega
  · have hsplit : (x ++ List.replicate m 0)
        = (x ++ List.replicate m 0).take m ++ (x ++ List.replicate m 0).drop m := by
      simp
    have hlen : p.arity ≤ ((x ++ List.replicate m 0).take m).length := by
      simp only [List.length_take, List.length_append, List.length_replicate]
      omega
    calc p.evalInt ((x ++ List.replicate m 0).take m)
        = p.evalInt ((x ++ List.replicate m 0).take m ++ (x ++ List.replicate m 0).drop m) :=
          (evalInt_append_of_arity_le hlen _).symm
      _ = p.evalInt (x ++ List.replicate m 0) := by rw [← hsplit]
      _ = p.evalInt x := evalInt_append_replicate_zero p x _

/-- The special case used by the difference substitution. -/
theorem exists_length_eq_arity_evalInt_eq (p : PolynomialCode) (x : List ℤ) :
    ∃ y : List ℤ, y.length = p.arity ∧ p.evalInt y = p.evalInt x :=
  exists_length_eq_evalInt_eq p x (Nat.le_refl _)

end PolynomialCode

end Hilbert10


/- Source: Hilbert10.PolynomialCodeDenote, Hilbert10 v2.3.0, Apache-2.0. -/
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/

/-!
# The wire format denotes a multivariate polynomial

Issue #10. This is the semantic anchor for `PolynomialCode`: it is what makes the encoding
a *representation of a polynomial* rather than an arbitrary evaluator, and it is what #11
states its contract against.

## Main results

* `denote`: the `MvPolynomial ℕ ℤ` denoted by a code.
* `evalInt_denote`, `eval_denote`: evaluating the denotation agrees with `evalInt` and with
  `eval`, for **every** assignment list, under the same zero-default convention both use. The
  integer statement is the primary one, since the denotation has integer coefficients; the
  natural one is its restriction along the cast.
* `evalInt_eq_of_denote_eq`, `eval_eq_of_denote_eq`: codes with the same denotation evaluate
  alike, which is what makes the permissive format harmless — duplicate terms and trailing
  zero exponents change the code but not the denotation.
* `denote_singleton`, `denote_append`: #11 needs algebraic equality of denotations, not
  merely agreement of evaluations, so the compositional structure is exposed.
* `vars_denote_subset`: `p.denote.vars ⊆ Finset.range p.arity`, an **upper bound only** —
  `arity` is a presentation bound and no minimality holds for a permissive format.

## Implementation notes

Monomial denotation mirrors `evalMonomial` structurally, threading the variable index
through the recursion. That keeps the evaluation proof a straightforward induction and
makes the treatment of trailing zero exponents visible: a trailing `0` contributes
`X i ^ 0 = 1`, so it changes the denotation not at all while still counting towards
`arity`.

Nothing here normalizes. Duplicate monomials denote as a genuine repeated sum, which is
equal — not merely equivalent — to the combined term, because addition in `MvPolynomial`
does the combining.

No computability results: that is #9, and it deliberately does not depend on this file.
-/

namespace Hilbert10

namespace PolynomialCode

open MvPolynomial

-- `MvPolynomial` is noncomputable, and `PolynomialCode.eval` shadows `MvPolynomial.eval`
-- inside this namespace, so the latter is always written out in full below.
noncomputable section

/-- Denotation of an exponent vector whose first entry refers to variable `i`. -/
def denoteMonomialFrom : ℕ → MonomialCode → MvPolynomial ℕ ℤ
  | _, [] => 1
  | i, e :: es => X i ^ e * denoteMonomialFrom (i + 1) es

/-- The monomial denoted by an exponent vector: the `i`-th entry is the exponent of
variable `i`. -/
def denoteMonomial (e : MonomialCode) : MvPolynomial ℕ ℤ := denoteMonomialFrom 0 e

/-- The multivariate integer polynomial denoted by a code. -/
def denote (p : PolynomialCode) : MvPolynomial ℕ ℤ :=
  (p.terms.map fun t => C t.1 * denoteMonomial t.2).sum

/-! ### Compositional structure

Exposed because #11 needs to prove an equality of denotations, which is done by induction
over the term list rather than by comparing evaluations.
-/

@[simp] theorem denote_nil : (⟨[]⟩ : PolynomialCode).denote = 0 := rfl

theorem denote_singleton (c : ℤ) (e : MonomialCode) :
    (⟨[(c, e)]⟩ : PolynomialCode).denote = C c * denoteMonomial e := by
  simp [denote]

theorem denote_cons (t : ℤ × MonomialCode) (ts : List (ℤ × MonomialCode)) :
    (⟨t :: ts⟩ : PolynomialCode).denote =
      C t.1 * denoteMonomial t.2 + (⟨ts⟩ : PolynomialCode).denote := by
  simp [denote]

theorem denote_append (s t : List (ℤ × MonomialCode)) :
    (⟨s ++ t⟩ : PolynomialCode).denote =
      (⟨s⟩ : PolynomialCode).denote + (⟨t⟩ : PolynomialCode).denote := by
  simp [denote, List.map_append, List.sum_append]

/-! ### No normalization

Two consequences of denoting structurally, stated rather than left implicit: trailing zero
exponents contribute nothing, and duplicate terms denote as a genuine repeated sum whose
value is *equal* to the combined term — addition in `MvPolynomial` does the combining, so
no normalization step is needed anywhere.
-/

theorem denoteMonomialFrom_replicate_zero (i k : ℕ) :
    denoteMonomialFrom i (List.replicate k 0) = 1 := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, denoteMonomialFrom, ih]

theorem denoteMonomialFrom_append_replicate_zero (e : MonomialCode) (i k : ℕ) :
    denoteMonomialFrom i (e ++ List.replicate k 0) = denoteMonomialFrom i e := by
  induction e generalizing i with
  | nil =>
    rw [List.nil_append]
    exact (denoteMonomialFrom_replicate_zero i k).trans rfl
  | cons a es ih => simp [denoteMonomialFrom, ih]

/-- An all-zero exponent vector denotes `1`. -/
@[simp] theorem denoteMonomial_replicate_zero (k : ℕ) :
    denoteMonomial (List.replicate k 0) = 1 :=
  denoteMonomialFrom_replicate_zero 0 k

/-- Trailing zero exponents do not change a denotation, though they do inflate `arity`. -/
theorem denoteMonomial_append_replicate_zero (e : MonomialCode) (k : ℕ) :
    denoteMonomial (e ++ List.replicate k 0) = denoteMonomial e :=
  denoteMonomialFrom_append_replicate_zero e 0 k

/-- Duplicate terms need no normalization: two copies of a term denote the same polynomial
as the single term with the coefficients added. -/
theorem denote_duplicate (c d : ℤ) (e : MonomialCode) :
    (⟨[(c, e), (d, e)]⟩ : PolynomialCode).denote = (⟨[(c + d, e)]⟩ : PolynomialCode).denote := by
  simp only [denote, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, map_add]
  ring

-- Regression tests for the two claims above. Note the trailing-zero lemma applies in the
-- `e ++ List.replicate k 0` form, which is how padding arises; a *literal* exponent list
-- like `[1, 0, 0]` is normalized by the elaborator before any rewrite can match it, so
-- state it as an append.
example : denoteMonomial ([1] ++ List.replicate 2 0) = denoteMonomial [1] :=
  denoteMonomial_append_replicate_zero [1] 2

example (e : MonomialCode) :
    (⟨[(1, e), (1, e)]⟩ : PolynomialCode).denote = (⟨[(2, e)]⟩ : PolynomialCode).denote := by
  simpa using denote_duplicate 1 1 e

/-- Incrementing the exponent at index `k` multiplies the monomial by `X k`. Sound only
when the exponent vector is long enough to reach `k`: `List.set` past the end is silently a
no-op. Used by #11, where every exponent vector is padded to a fixed length. -/
theorem denoteMonomial_set :
    ∀ (e : MonomialCode) (k : ℕ), k < e.length →
      denoteMonomial (e.set k (e.getD k 0 + 1)) = denoteMonomial e * X k := by
  have aux : ∀ (e : MonomialCode) (i k : ℕ), k < e.length →
      denoteMonomialFrom i (e.set k (e.getD k 0 + 1)) =
        denoteMonomialFrom i e * X (i + k) := by
    intro e
    induction e with
    | nil => intro i k hk; simp at hk
    | cons a es ih =>
      intro i k hk
      cases k with
      | zero =>
        simp only [List.set_cons_zero, List.getD_cons_zero, denoteMonomialFrom, Nat.add_zero,
          pow_succ]
        ring
      | succ k =>
        have hk' : k < es.length := by simpa using hk
        simp only [List.set_cons_succ, List.getD_cons_succ, denoteMonomialFrom, ih (i + 1) k hk']
        have hi : i + 1 + k = i + (k + 1) := by omega
        rw [hi]
        ring
  intro e k hk
  simpa [denoteMonomial] using aux e 0 k hk

/-! ### Evaluation

The integer evaluation is the one proved by induction: the denotation has integer coefficients,
so an integer assignment is its natural argument. The natural evaluation then agrees because it
is the integer one restricted along the cast (`evalInt_map_natCast`). -/

theorem evalInt_denoteMonomialFrom (x : List ℤ) :
    ∀ (e : MonomialCode) (i : ℕ),
      MvPolynomial.eval (fun j => x.getD j 0) (denoteMonomialFrom i e) =
        evalMonomialInt e (x.drop i) := by
  intro e
  induction e with
  | nil => intro i; simp [denoteMonomialFrom]
  | cons a es ih =>
    intro i
    simp only [denoteMonomialFrom, map_mul, map_pow, eval_X, ih]
    by_cases hi : i < x.length
    · rw [List.drop_eq_getElem_cons hi]
      simp only [evalMonomialInt, List.getD_eq_getElem _ _ hi]
    · have hnil : x.drop i = [] := List.drop_eq_nil_of_le (le_of_not_gt hi)
      have hnil' : x.drop (i + 1) = [] := List.drop_eq_nil_of_le (by omega)
      rw [hnil, hnil', List.getD_eq_default _ _ (le_of_not_gt hi)]
      simp only [evalMonomialInt]

/-- **Evaluating the denotation agrees with `evalInt`**, for every integer assignment list.
Variables past the end of the list are read as `0` on both sides. -/
theorem evalInt_denote (p : PolynomialCode) (x : List ℤ) :
    MvPolynomial.eval (fun i => x.getD i 0) p.denote = p.evalInt x := by
  simp only [denote, evalInt]
  induction p.terms with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, map_add, map_mul, eval_C, ih]
    rw [denoteMonomial, evalInt_denoteMonomialFrom x t.2 0, List.drop_zero]

/-- **Evaluating the denotation agrees with `eval`**, for every natural assignment list: the
integer statement, restricted along the cast. -/
theorem eval_denote (p : PolynomialCode) (x : List ℕ) :
    MvPolynomial.eval (fun i => ((x.getD i 0 : ℕ) : ℤ)) p.denote = p.eval x := by
  have hx : (fun i => ((x.getD i 0 : ℕ) : ℤ)) = fun i => (x.map (Nat.cast : ℕ → ℤ)).getD i 0 := by
    funext i
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases x[i]? <;> simp
  rw [← evalInt_map_natCast, ← evalInt_denote, hx]

/-! ### Only the denotation matters

The consequence the permissive format is entitled to: two codes that denote the same polynomial
evaluate alike, at every assignment. Duplicate terms (`denote_duplicate`) and trailing zero
exponents (`denoteMonomial_append_replicate_zero`) are the two ways the format lets codes
differ without their denotations differing. -/

/-- Codes with the same denotation take the same integer values. -/
theorem evalInt_eq_of_denote_eq {p q : PolynomialCode} (h : p.denote = q.denote) (x : List ℤ) :
    p.evalInt x = q.evalInt x := by
  rw [← evalInt_denote, ← evalInt_denote, h]

/-- Codes with the same denotation take the same natural values. -/
theorem eval_eq_of_denote_eq {p q : PolynomialCode} (h : p.denote = q.denote) (x : List ℕ) :
    p.eval x = q.eval x := by
  rw [← eval_denote, ← eval_denote, h]

/-! ### Total degree

The sum of a monomial's exponents bounds the total degree of its denotation (with equality, but
the bound is what the degree accounting in `Degree.lean` consumes). -/

theorem totalDegree_denoteMonomialFrom_le (e : MonomialCode) (i : ℕ) :
    (denoteMonomialFrom i e).totalDegree ≤ e.sum := by
  induction e generalizing i with
  | nil => simp [denoteMonomialFrom]
  | cons a es ih =>
    simp only [denoteMonomialFrom, List.sum_cons]
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X_pow]
    exact Nat.add_le_add_left (ih (i + 1)) a

/-- The total degree of a monomial's denotation is at most the sum of its exponents. -/
theorem totalDegree_denoteMonomial_le (e : MonomialCode) :
    (denoteMonomial e).totalDegree ≤ e.sum :=
  totalDegree_denoteMonomialFrom_le e 0

/-! ### Variables

An upper bound only. `arity` is the maximum exponent-vector length, so trailing zero
exponents inflate it; no minimal-arity statement is true for a permissive encoding.
-/

theorem vars_denoteMonomialFrom (e : MonomialCode) (i : ℕ) :
    (denoteMonomialFrom i e).vars ⊆ Finset.range (i + e.length) := by
  induction e generalizing i with
  | nil => simp [denoteMonomialFrom]
  | cons a es ih =>
    classical
    refine (vars_mul _ _).trans ?_
    refine Finset.union_subset ?_ ?_
    · refine (vars_pow _ _).trans ?_
      rw [vars_X]
      intro j hj
      simp only [Finset.mem_singleton] at hj
      simp [hj]
    · refine (ih (i + 1)).trans ?_
      simp only [List.length_cons]
      intro j hj
      simp only [Finset.mem_range] at hj ⊢
      omega

theorem vars_denoteMonomial (e : MonomialCode) :
    (denoteMonomial e).vars ⊆ Finset.range e.length := by
  have h := vars_denoteMonomialFrom e 0
  simpa [denoteMonomial] using h

theorem vars_sum_subset_of_le (n : ℕ) :
    ∀ ts : List (ℤ × MonomialCode), (∀ t ∈ ts, t.2.length ≤ n) →
      (ts.map fun t : ℤ × MonomialCode => C t.1 * denoteMonomial t.2).sum.vars ⊆
        Finset.range n := by
  classical
  intro ts
  induction ts with
  | nil => intro _; simp
  | cons t ts ih =>
    intro hts
    simp only [List.map_cons, List.sum_cons]
    refine (vars_add_subset _ _).trans (Finset.union_subset ?_ ?_)
    · refine (vars_mul _ _).trans (Finset.union_subset ?_ ?_)
      · simp only [vars_C]
        exact Finset.empty_subset _
      · exact (vars_denoteMonomial t.2).trans
          (Finset.range_mono (hts t (List.mem_cons_self ..)))
    · exact ih fun s hs => hts s (List.mem_cons_of_mem _ hs)

/-- The variables of a denotation are bounded by the arity. This is an **upper bound only**:
`arity` counts trailing zero exponents, which contribute no variables. -/
theorem vars_denote_subset (p : PolynomialCode) :
    p.denote.vars ⊆ Finset.range p.arity :=
  vars_sum_subset_of_le p.arity p.terms fun _ ht => length_le_arity ht

end

end PolynomialCode

end Hilbert10


/- Source: Hilbert10.ExistsCode, Hilbert10 v2.3.0, Apache-2.0. -/
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/

/-!
# Every finite-arity polynomial has a code

Issue #11, core half. This module imports only #10, so its independence from the
`Poly`/`MvPolynomial` bridge is a fact about the Lean module graph and not merely a claim
in prose. The `RepresentsNat` corollary, which does need #5, lives in
`Hilbert10/ExistsCodeRepresents.lean`.

## The variable contract

Inputs are variables `0, …, n-1` and witnesses are variables `n, …, n+m-1`, contiguously
and in that order. That is exactly

```lean
Sum.elim (fun i : Fin n => i.val) (fun j : Fin m => n + j.val)
```

which is `varIndex` below. Every later milestone assumes this ordering, so it is stated
once, as a definition, and never re-derived.

## Implementation notes

The contract is an equality of *denotations*, not agreement of evaluations; the evaluation
corollary is derived from it via `eval_denote` and `MvPolynomial.eval_rename`.

Codes are built by induction on the polynomial with every exponent vector of length exactly
`n + m`. The fixed length is what makes multiplication by a variable well defined as
`List.set` at the variable's index: with ragged vectors `List.set` past the end is silently
a no-op, which would be a soundness bug rather than an inconvenience.
-/

namespace Hilbert10

namespace PolynomialCode

open MvPolynomial

variable {n m : ℕ}

/-- The variable-index contract: inputs first, then witnesses, contiguously. -/
def varIndex (n m : ℕ) : Fin n ⊕ Fin m → ℕ :=
  Sum.elim (fun i : Fin n => i.val) (fun j : Fin m => n + j.val)

/-- The contract, expressed through `finSumFinEquiv`. Injectivity and the bound are read
off from the equivalence, but every downstream statement is phrased in terms of `varIndex`
itself. -/
theorem varIndex_eq (n m : ℕ) : varIndex n m = fun v => ((finSumFinEquiv v : Fin (n + m)) : ℕ) := by
  funext v
  cases v <;> simp [varIndex]

theorem varIndex_lt (v : Fin n ⊕ Fin m) : varIndex n m v < n + m := by
  rw [varIndex_eq]
  exact (finSumFinEquiv v).isLt

theorem varIndex_injective : Function.Injective (varIndex n m) := by
  rw [varIndex_eq]
  exact Fin.val_injective.comp finSumFinEquiv.injective

/-! ### Multiplying a code by a variable -/

/-- Multiply a code by the variable `k`, by incrementing the exponent at index `k` in every
term. Sound only when every exponent vector is long enough to reach `k`; see
`denote_mulX`. -/
def mulX (k : ℕ) (q : PolynomialCode) : PolynomialCode :=
  ⟨q.terms.map fun t => (t.1, t.2.set k (t.2.getD k 0 + 1))⟩

theorem denote_mulX_aux (k : ℕ) :
    ∀ ts : List (ℤ × MonomialCode), (∀ t ∈ ts, k < t.2.length) →
      (ts.map fun t : ℤ × MonomialCode =>
          C t.1 * denoteMonomial (t.2.set k (t.2.getD k 0 + 1))).sum =
        (ts.map fun t : ℤ × MonomialCode => C t.1 * denoteMonomial t.2).sum * X k := by
  intro ts
  induction ts with
  | nil => intro _; simp
  | cons t ts ih =>
    intro hts
    simp only [List.map_cons, List.sum_cons]
    rw [ih fun s hs => hts s (List.mem_cons_of_mem _ hs),
      denoteMonomial_set t.2 k (hts t (List.mem_cons_self ..))]
    ring

theorem denote_mulX {k : ℕ} {q : PolynomialCode}
    (hq : ∀ t ∈ q.terms, k < t.2.length) : (mulX k q).denote = q.denote * X k := by
  simp only [mulX, denote, List.map_map]
  exact denote_mulX_aux k q.terms hq

theorem length_mem_mulX {k : ℕ} {q : PolynomialCode} {N : ℕ}
    (hq : ∀ t ∈ q.terms, t.2.length = N) :
    ∀ t ∈ (mulX k q).terms, t.2.length = N := by
  simp only [mulX]
  intro t ht
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
  simpa using hq s hs

/-! ### The coding theorem -/

/-- Every polynomial in `n` input and `m` witness variables has a code, whose denotation is
literally the renaming of that polynomial along the variable contract.

The auxiliary conclusion — that every exponent vector has length exactly `n + m` — is what
makes the induction go through; `arity ≤ n + m` follows. -/
theorem exists_code_aux (p : MvPolynomial (Fin n ⊕ Fin m) ℤ) :
    ∃ q : PolynomialCode, (∀ t ∈ q.terms, t.2.length = n + m) ∧
      q.denote = rename (varIndex n m) p := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    refine ⟨⟨[(r, List.replicate (n + m) 0)]⟩, ?_, ?_⟩
    · intro t ht
      simp only [List.mem_singleton] at ht
      simp [ht]
    · rw [denote_singleton, denoteMonomial_replicate_zero, mul_one, rename_C]
  | add p₁ p₂ h₁ h₂ =>
    obtain ⟨q₁, hlen₁, hden₁⟩ := h₁
    obtain ⟨q₂, hlen₂, hden₂⟩ := h₂
    refine ⟨⟨q₁.terms ++ q₂.terms⟩, ?_, ?_⟩
    · intro t ht
      rcases List.mem_append.mp ht with h | h
      · exact hlen₁ t h
      · exact hlen₂ t h
    · rw [denote_append, map_add, hden₁, hden₂]
  | mul_X p v h =>
    obtain ⟨q, hlen, hden⟩ := h
    refine ⟨mulX (varIndex n m v) q, length_mem_mulX hlen, ?_⟩
    rw [denote_mulX fun t ht => by rw [hlen t ht]; exact varIndex_lt v, hden, map_mul, rename_X]

/-- **Every finite-arity polynomial has a code.** The contract is denotation equality, not
evaluation agreement. -/
theorem exists_code (p : MvPolynomial (Fin n ⊕ Fin m) ℤ) :
    ∃ q : PolynomialCode, q.arity ≤ n + m ∧ q.denote = rename (varIndex n m) p := by
  obtain ⟨q, hlen, hden⟩ := exists_code_aux p
  refine ⟨q, ?_, hden⟩
  simp only [arity]
  have aux : ∀ ts : List (ℤ × MonomialCode), (∀ t ∈ ts, t.2.length = n + m) →
      (ts.map fun t : ℤ × MonomialCode => t.2.length).foldr max 0 ≤ n + m := by
    intro ts
    induction ts with
    | nil => intro _; simp
    | cons t ts ih =>
      intro hts
      simp only [List.map_cons, List.foldr_cons]
      exact max_le (le_of_eq (hts t (List.mem_cons_self ..)))
        (ih fun s hs => hts s (List.mem_cons_of_mem _ hs))
  exact aux q.terms hlen

/-! ### Evaluation

Derived from the denotation contract, rather than proved separately by pointwise reasoning.
-/

theorem getD_ofFn_append (x : Fin n → ℕ) (y : Fin m → ℕ) (v : Fin n ⊕ Fin m) :
    (List.ofFn x ++ List.ofFn y).getD (varIndex n m v) 0 = Sum.elim x y v := by
  cases v with
  | inl i =>
    have hi : varIndex n m (Sum.inl i) = (i : ℕ) := rfl
    rw [hi, List.getD_append _ _ _ _ (by simp)]
    rw [List.getD_eq_getElem _ _ (by simp)]
    simp
  | inr j =>
    have hj : varIndex n m (Sum.inr j) = n + (j : ℕ) := rfl
    rw [hj, List.getD_append_right _ _ _ _ (by simp)]
    rw [List.getD_eq_getElem _ _ (by simp)]
    simp

/-- Evaluating a code at inputs followed by witnesses agrees with evaluating the polynomial
it codes. Derived from the denotation contract via `eval_denote` and `eval_rename`, not by
pointwise reasoning about the code. -/
theorem eval_exists_code {p : MvPolynomial (Fin n ⊕ Fin m) ℤ} {q : PolynomialCode}
    (hq : q.denote = rename (varIndex n m) p) (x : Fin n → ℕ) (y : Fin m → ℕ) :
    q.eval (List.ofFn x ++ List.ofFn y) =
      MvPolynomial.eval (Sum.elim (fun i => (x i : ℤ)) fun j => (y j : ℤ)) p := by
  have hassign :
      (fun i => (((List.ofFn x ++ List.ofFn y).getD i 0 : ℕ) : ℤ)) ∘ varIndex n m =
        Sum.elim (fun i => (x i : ℤ)) fun j => (y j : ℤ) := by
    funext v
    simp only [Function.comp_apply, getD_ofFn_append x y v]
    cases v <;> rfl
  rw [← eval_denote q (List.ofFn x ++ List.ofFn y), hq, eval_rename, hassign]

end PolynomialCode

end Hilbert10


/- Source: Hilbert10.ExistsCodeRepresents, Hilbert10 v2.3.0, Apache-2.0. -/
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/

/-!
# Coding a polynomial that represents a relation

Issue #11, compatibility half: the one statement that needs `RepresentsNat` from #5, kept
in its own module so that `Hilbert10.ExistsCode` genuinely does not depend on the
`Poly`/`MvPolynomial` bridge — a fact about the import graph, not a claim in prose. That
separation is why `ExistsCode` could be promoted (#50) while this module, which needs the
staged `PolyBridge`, could not.
-/

namespace Hilbert10

namespace PolynomialCode

open MvPolynomial

variable {n m : ℕ}

/-- If a polynomial represents a relation, some code has that relation as its natural-root
condition, with inputs in the first `n` slots and witnesses in the next `m`. -/
theorem exists_code_representsNat {R : (Fin n → ℕ) → Prop}
    {p : MvPolynomial (Fin n ⊕ Fin m) ℤ} (hp : RepresentsNat p R) :
    ∃ q : PolynomialCode, q.arity ≤ n + m ∧
      ∀ x : Fin n → ℕ, R x ↔ ∃ y : Fin m → ℕ, q.eval (List.ofFn x ++ List.ofFn y) = 0 := by
  obtain ⟨q, harity, hden⟩ := exists_code p
  refine ⟨q, harity, fun x => ?_⟩
  rw [hp x]
  exact exists_congr fun y => by rw [eval_exists_code hden x y]

end PolynomialCode

end Hilbert10


/- Source: Hilbert10.PolynomialCodePrimcodable, Hilbert10 v2.3.0, Apache-2.0. -/
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/

/-!
# The encoding contract of the wire format

Issue #9, first half. `PolynomialCode` is a one-field structure over `List (ℤ × List ℕ)`, so
its `Primcodable` instance is transported along an explicit equivalence rather than built by
hand. Computability of the constructor, of the `terms` projection and of `arity` follows
immediately, so no later proof ever has to unfold the encoding.

Split out from `PolynomialCodeComp` for a boundary reason. Computability of `eval` needs
`Primrec` lemmas about `ℤ` that the pinned mathlib does not have (#36); the *encoding* needs
none of them, because `Primcodable ℤ` itself is already in mathlib and only the lemmas are
missing. Keeping the two apart means the input type of Hilbert's tenth problem carries its
`Primcodable` contract without depending on a local mathlib shim.
-/

namespace Hilbert10

namespace PolynomialCode

/-- A `PolynomialCode` is exactly its list of terms. -/
def equivTerms : PolynomialCode ≃ List (ℤ × MonomialCode) where
  toFun := terms
  invFun := mk
  left_inv := fun ⟨_⟩ => rfl
  right_inv := fun _ => rfl

instance : Primcodable PolynomialCode := Primcodable.ofEquiv _ equivTerms

/-- The `terms` projection is primitive recursive. Downstream proofs use this rather than
unfolding the encoding. -/
theorem primrec_terms : Primrec terms :=
  Primrec.of_equiv (e := equivTerms)

/-- The constructor is primitive recursive. -/
theorem primrec_mk : Primrec mk :=
  Primrec.of_equiv_symm (e := equivTerms)

/-! ### Arity -/

theorem arity_eq_foldr (p : PolynomialCode) :
    p.arity = p.terms.foldr (fun t acc => max t.2.length acc) 0 := by
  simp only [arity]
  induction p.terms with
  | nil => rfl
  | cons s ss ih => simp [ih]

theorem primrec_arity : Primrec arity := by
  have hstep : Primrec₂ fun (_ : PolynomialCode) (q : (ℤ × MonomialCode) × ℕ) =>
      max q.1.2.length q.2 :=
    Primrec.nat_max.comp
      (Primrec.list_length.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp Primrec.snd)
  have h := Primrec.list_foldr (f := fun p : PolynomialCode => p.terms)
    (g := fun _ : PolynomialCode => (0 : ℕ))
    (h := fun _ q => max q.1.2.length q.2) primrec_terms (Primrec.const 0) hstep
  exact h.of_eq fun p => (arity_eq_foldr p).symm

end PolynomialCode

end Hilbert10


/- Source: Hilbert10.Internal.ForMathlib.PrimrecInt, Hilbert10 v2.3.0, Apache-2.0. -/
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/

/-!
# Integers are primitive recursive

Issue #36, destined for `Mathlib/Computability/Primrec/Int.lean`. At the pinned mathlib
revision the computability library exposes no lemmas about `ℤ` at all — no `Primrec`, no
`Computable`, for any integer operation. `Primcodable ℤ` exists only because
`Denumerable ℤ` does.

## Main results

* `Primrec.intEquivNatSumNat` / `Primrec.intEquivNatSumNat_symm`: the sign-case view
  `ℤ ≃ ℕ ⊕ ℕ` is primitive recursive in both directions.
* `Primrec.int_natAbs`, `Primrec.int_toNat`, `Primrec.int_nonneg`, `Primrec.int_natCast`,
  `Primrec.int_subNat`.

## Implementation notes

`Primcodable ℤ` encodes through `Equiv.intEquivNat = intEquivNatSumNat.trans
natSumNatEquivNat`, and `Equiv.natSumNatEquivNat_apply` is `Sum.elim (2 * ·) (2 * · + 1)`.
`Encodable.encodeSum` is `2 * encode ·` / `2 * encode · + 1`. These are the same function,
so the two encodings agree definitionally and the sign-case view is primitive recursive by
`cases z <;> rfl`. Everything else is a `Primrec.sumCasesOn` over that.

Only what is needed downstream is proved. The full integer ring API — `Int.add`, `Int.mul`
and friends — is each a further sign case analysis, and should be added when something
requires it.
-/

namespace Primrec

/-- Viewing an integer by its sign case is primitive recursive. -/
theorem intEquivNatSumNat : Primrec (Equiv.intEquivNatSumNat) := by
  have h : ∀ z : ℤ, Encodable.encode (Equiv.intEquivNatSumNat z) = Encodable.encode z := by
    intro z
    cases z <;> rfl
  exact Primrec.encode_iff.mp (Primrec.encode.of_eq fun z => (h z).symm)

/-- Rebuilding an integer from its sign case is primitive recursive. -/
theorem intEquivNatSumNat_symm : Primrec (Equiv.intEquivNatSumNat.symm) := by
  have h : ∀ s : ℕ ⊕ ℕ,
      Encodable.encode (Equiv.intEquivNatSumNat.symm s) = Encodable.encode s := by
    rintro (m | n) <;> rfl
  exact Primrec.encode_iff.mp (Primrec.encode.of_eq fun s => (h s).symm)

/-- `Int.natAbs` is primitive recursive. -/
theorem int_natAbs : Primrec Int.natAbs := by
  have h := Primrec.sumCasesOn intEquivNatSumNat
    (g := fun _ (m : ℕ) => m) (h := fun _ (n : ℕ) => n + 1)
    Primrec.snd (Primrec.succ.comp Primrec.snd)
  exact h.of_eq fun z => by cases z <;> rfl

/-- `Int.toNat` is primitive recursive. -/
theorem int_toNat : Primrec Int.toNat := by
  have h := Primrec.sumCasesOn intEquivNatSumNat
    (g := fun _ (m : ℕ) => m) (h := fun _ (_ : ℕ) => 0)
    Primrec.snd (Primrec.const 0)
  exact h.of_eq fun z => by cases z <;> rfl

/-- Nonnegativity of an integer is a primitive recursive predicate. -/
theorem int_nonneg : PrimrecPred fun z : ℤ => 0 ≤ z := by
  refine primrecPred_iff_primrec_decide.mpr ?_
  have h := Primrec.sumCasesOn intEquivNatSumNat
    (g := fun _ (_ : ℕ) => true) (h := fun _ (_ : ℕ) => false)
    (Primrec.const true) (Primrec.const false)
  exact h.of_eq fun z => by cases z <;> rfl

/-- The cast `ℕ → ℤ` is primitive recursive. -/
theorem int_natCast : Primrec ((↑) : ℕ → ℤ) := by
  have h := intEquivNatSumNat_symm.comp (Primrec.sumInl (β := ℕ) (α := ℕ))
  exact h.of_eq fun n => rfl

/-- The difference of two natural numbers, valued in `ℤ`, is primitive recursive. Note the
result is a genuine integer difference, not truncated subtraction. -/
theorem int_subNat : Primrec₂ fun a b : ℕ => ((a : ℤ) - b) := by
  have h : Primrec fun q : ℕ × ℕ =>
      if q.2 ≤ q.1 then Equiv.intEquivNatSumNat.symm (Sum.inl (q.1 - q.2))
      else Equiv.intEquivNatSumNat.symm (Sum.inr (q.2 - q.1 - 1)) := by
    refine Primrec.ite (Primrec.nat_le.comp Primrec.snd Primrec.fst) ?_ ?_
    · exact intEquivNatSumNat_symm.comp
        (Primrec.sumInl.comp (Primrec.nat_sub.comp Primrec.fst Primrec.snd))
    · exact intEquivNatSumNat_symm.comp
        (Primrec.sumInr.comp
          (Primrec.nat_sub.comp (Primrec.nat_sub.comp Primrec.snd Primrec.fst)
            (Primrec.const 1)))
  refine h.of_eq fun q => ?_
  obtain ⟨a, b⟩ := q
  by_cases hba : b ≤ a
  · simp only [hba, if_true]
    change (((a - b : ℕ) : ℤ)) = ((a : ℤ) - b)
    omega
  · simp only [hba, if_false]
    change Int.negSucc (b - a - 1) = ((a : ℤ) - b)
    rw [Int.negSucc_eq]
    omega

/-- Integer negation is primitive recursive. Written through the positive/negative parts, since
the shim's only integer primitive is `int_subNat`. -/
theorem int_neg : Primrec (fun z : ℤ => -z) := by
  have h : Primrec fun z : ℤ => ((z.natAbs - z.toNat : ℕ) : ℤ) - ((z.toNat : ℕ) : ℤ) :=
    Primrec₂.comp (f := fun a b : ℕ => ((a : ℤ) - b)) int_subNat
      (Primrec.nat_sub.comp int_natAbs int_toNat) int_toNat
  exact h.of_eq fun z => by omega

/-- Integer multiplication is primitive recursive. Every integer is `toNat - (natAbs - toNat)`,
so the product expands into four natural products. -/
theorem int_mul : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) := by
  have key : ∀ z w : ℤ, z * w
      = ((z.toNat * w.toNat + (z.natAbs - z.toNat) * (w.natAbs - w.toNat) : ℕ) : ℤ)
        - ((z.toNat * (w.natAbs - w.toNat) + (z.natAbs - z.toNat) * w.toNat : ℕ) : ℤ) := by
    intro z w
    set a := z.toNat with ha
    set b := z.natAbs - z.toNat with hb
    set c := w.toNat with hc
    set d := w.natAbs - w.toNat with hd
    have hz : z = (a : ℤ) - (b : ℤ) := by omega
    have hw : w = (c : ℤ) - (d : ℤ) := by omega
    rw [hz, hw]
    push_cast
    ring
  have h : Primrec fun q : ℤ × ℤ =>
      ((q.1.toNat * q.2.toNat + (q.1.natAbs - q.1.toNat) * (q.2.natAbs - q.2.toNat) : ℕ) : ℤ)
        - ((q.1.toNat * (q.2.natAbs - q.2.toNat)
            + (q.1.natAbs - q.1.toNat) * q.2.toNat : ℕ) : ℤ) := by
    have hpz : Primrec fun q : ℤ × ℤ => q.1.toNat := int_toNat.comp Primrec.fst
    have hmz : Primrec fun q : ℤ × ℤ => q.1.natAbs - q.1.toNat :=
      Primrec.nat_sub.comp (int_natAbs.comp Primrec.fst) (int_toNat.comp Primrec.fst)
    have hpw : Primrec fun q : ℤ × ℤ => q.2.toNat := int_toNat.comp Primrec.snd
    have hmw : Primrec fun q : ℤ × ℤ => q.2.natAbs - q.2.toNat :=
      Primrec.nat_sub.comp (int_natAbs.comp Primrec.snd) (int_toNat.comp Primrec.snd)
    exact Primrec₂.comp (f := fun a b : ℕ => ((a : ℤ) - b)) int_subNat
      (Primrec.nat_add.comp (Primrec.nat_mul.comp hpz hpw) (Primrec.nat_mul.comp hmz hmw))
      (Primrec.nat_add.comp (Primrec.nat_mul.comp hpz hmw) (Primrec.nat_mul.comp hmz hpw))
  exact h.of_eq fun q => (key q.1 q.2).symm

/-- Building a list of zeros is primitive recursive. -/
theorem list_replicate_zero : Primrec fun i : ℕ => List.replicate i (0 : ℕ) := by
  have h := Primrec.nat_rec' (f := fun i : ℕ => i) (g := fun _ : ℕ => ([] : List ℕ))
    (h := fun _ (q : ℕ × List ℕ) => 0 :: q.2) Primrec.id (Primrec.const ([] : List ℕ))
    (Primrec₂.comp Primrec.list_cons (Primrec.const 0) (Primrec.snd.comp Primrec.snd))
  refine h.of_eq fun i => ?_
  induction i with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, ← ih]

end Primrec




/- Source: Hilbert10.Internal.ForMathlib.PrimrecNat, Hilbert10 v2.3.0, Apache-2.0. -/
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/

/-!
# Natural-number exponentiation is primitive recursive

A companion one-liner to issue #36, kept in a separate file so the integer layer stays
exactly what it says it is.

`Mathlib/Computability/Primrec/Basic.lean` lifts `Nat.Primrec.add`, `.sub` and `.mul` to
`Primrec₂` as `Primrec.nat_add`, `Primrec.nat_sub`, `Primrec.nat_mul`, but never lifts
`Nat.Primrec.pow`, which is proved right beside them. This is that missing lemma.
-/

namespace Primrec

/-- Exponentiation of naturals is primitive recursive. -/
theorem nat_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

end Primrec


/- Source: Hilbert10.PolynomialCodeComp, Hilbert10 v2.3.0, Apache-2.0. -/
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/

/-!
# Computability of evaluation

Issue #9, second half. The `Primcodable` contract and the primitive recursiveness of the
projections live in `PolynomialCodePrimcodable`; what remains here is `eval`, which is the
only part that needs anything about `ℤ`.

## Note on integers

`eval` is `ℤ`-valued, and at the pinned mathlib revision the computability library exposes
no lemmas about `ℤ` at all. That layer lives in
`Hilbert10/Internal/ForMathlib/PrimrecInt.lean` (issue #36), deliberately separate: it
is a mathlib gap rather than anything about this wire format, and it must not be allowed to
reshape `PolynomialCode` or `evalMonomial`.
-/

namespace Hilbert10

namespace PolynomialCode

/-! ### Evaluation

`eval` is `ℤ`-valued, but its integer content is thin: each coefficient splits as
`c = c.toNat - negPart c` with both parts natural, so `eval` is a difference of two
natural-valued sums. Computability then needs exactly one integer lemma,
`Primrec.int_subNat`, with the rest of the work over `ℕ`.

`natEvalMonomial`, `evalPos`, `evalNeg` and the decomposition are private: they are proof
scaffolding for `primrec₂_eval`, not API.
-/

/-- `evalMonomial`, valued in `ℕ`. Every monomial value is a product of natural powers, so
nothing is lost. -/
def natEvalMonomial : MonomialCode → List ℕ → ℕ
  | [], _ => 1
  | e :: es, [] => 0 ^ e * natEvalMonomial es []
  | e :: es, v :: vs => v ^ e * natEvalMonomial es vs

theorem evalMonomial_eq_cast (e : MonomialCode) (x : List ℕ) :
    evalMonomial e x = (natEvalMonomial e x : ℤ) := by
  induction e generalizing x with
  | nil => rfl
  | cons a es ih =>
    cases x with
    | nil => simp only [evalMonomial, natEvalMonomial, ih]; push_cast; ring
    | cons v vs => simp only [evalMonomial, natEvalMonomial, ih]; push_cast; ring

/-- The negative part of a coefficient, as a natural number. Written with `natAbs` and
`toNat` rather than `(-c).toNat` so that only lemmas already in `Internal/ForMathlib/PrimrecInt`
are needed. -/
def negPart (c : ℤ) : ℕ := c.natAbs - c.toNat

theorem int_eq_toNat_sub_negPart (c : ℤ) : c = (c.toNat : ℤ) - (negPart c : ℤ) := by
  unfold negPart
  omega

def evalPos (p : PolynomialCode) (x : List ℕ) : ℕ :=
  (p.terms.map fun t => t.1.toNat * natEvalMonomial t.2 x).sum

def evalNeg (p : PolynomialCode) (x : List ℕ) : ℕ :=
  (p.terms.map fun t => negPart t.1 * natEvalMonomial t.2 x).sum

theorem term_eq (c : ℤ) (m : ℕ) :
    c * (m : ℤ) = ((c.toNat * m : ℕ) : ℤ) - ((negPart c * m : ℕ) : ℤ) := by
  push_cast
  conv_lhs => rw [int_eq_toNat_sub_negPart c]
  ring

theorem sum_eq_sub (x : List ℕ) (ts : List (ℤ × MonomialCode)) :
    (ts.map fun t => t.1 * evalMonomial t.2 x).sum =
      ((ts.map fun t => t.1.toNat * natEvalMonomial t.2 x).sum : ℤ) -
        ((ts.map fun t => negPart t.1 * natEvalMonomial t.2 x).sum : ℤ) := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih, evalMonomial_eq_cast, term_eq]
    push_cast
    ring

theorem eval_eq_sub (p : PolynomialCode) (x : List ℕ) :
    p.eval x = (evalPos p x : ℤ) - (evalNeg p x : ℤ) :=
  sum_eq_sub x p.terms

/-! #### Computability of the natural-valued pieces -/

theorem primrec₂_natEvalMonomial : Primrec₂ natEvalMonomial := by
  -- Parallel recursion on the exponent vector and the assignment, as a left fold that
  -- carries the unconsumed assignment in the accumulator.
  have key : ∀ (e : MonomialCode) (x : List ℕ) (a : ℕ),
      (e.foldl (fun q ei => (q.1 * q.2.headI ^ ei, q.2.tail)) (a, x)).1 =
        a * natEvalMonomial e x := by
    intro e
    induction e with
    | nil => intro x a; simp [natEvalMonomial]
    | cons ei es ih =>
      intro x a
      cases x with
      | nil =>
        have hdef : (default : ℕ) = 0 := rfl
        simp only [List.foldl_cons, ih, natEvalMonomial, List.headI_nil, List.tail_nil, hdef]
        ring
      | cons v vs =>
        simp only [List.foldl_cons, ih, natEvalMonomial, List.headI_cons, List.tail_cons]
        ring
  have hstep : Primrec₂ fun (_ : MonomialCode × List ℕ) (q : (ℕ × List ℕ) × ℕ) =>
      (q.1.1 * q.1.2.headI ^ q.2, q.1.2.tail) :=
    Primrec.pair
      (Primrec.nat_mul.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.nat_pow.comp
          (Primrec.list_headI.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
          (Primrec.snd.comp Primrec.snd)))
      (Primrec.list_tail.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
  have h := Primrec.list_foldl (f := fun a : MonomialCode × List ℕ => a.1)
    (g := fun a : MonomialCode × List ℕ => ((1 : ℕ), a.2))
    (h := fun _ q => (q.1.1 * q.1.2.headI ^ q.2, q.1.2.tail))
    Primrec.fst (Primrec.pair (Primrec.const 1) Primrec.snd) hstep
  exact (Primrec.fst.comp h).of_eq fun a => by rw [key a.1 a.2 1, one_mul]

theorem primrec₂_evalPos : Primrec₂ evalPos := by
  have hstep : Primrec₂ fun (a : PolynomialCode × List ℕ) (q : (ℤ × MonomialCode) × ℕ) =>
      q.1.1.toNat * natEvalMonomial q.1.2 a.2 + q.2 :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp
        (Primrec.int_toNat.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
        (primrec₂_natEvalMonomial.comp
          (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
          (Primrec.snd.comp Primrec.fst)))
      (Primrec.snd.comp Primrec.snd)
  have h := Primrec.list_foldr (f := fun a : PolynomialCode × List ℕ => a.1.terms)
    (g := fun _ : PolynomialCode × List ℕ => (0 : ℕ))
    (h := fun a q => q.1.1.toNat * natEvalMonomial q.1.2 a.2 + q.2)
    (primrec_terms.comp Primrec.fst) (Primrec.const 0) hstep
  refine h.of_eq fun a => ?_
  simp only [evalPos]
  induction a.1.terms with
  | nil => rfl
  | cons t ts ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, ih]

theorem primrec₂_evalNeg : Primrec₂ evalNeg := by
  have hnegPart : Primrec negPart :=
    Primrec.nat_sub.comp Primrec.int_natAbs Primrec.int_toNat
  have hstep : Primrec₂ fun (a : PolynomialCode × List ℕ) (q : (ℤ × MonomialCode) × ℕ) =>
      negPart q.1.1 * natEvalMonomial q.1.2 a.2 + q.2 :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp
        (hnegPart.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
        (primrec₂_natEvalMonomial.comp
          (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
          (Primrec.snd.comp Primrec.fst)))
      (Primrec.snd.comp Primrec.snd)
  have h := Primrec.list_foldr (f := fun a : PolynomialCode × List ℕ => a.1.terms)
    (g := fun _ : PolynomialCode × List ℕ => (0 : ℕ))
    (h := fun a q => negPart q.1.1 * natEvalMonomial q.1.2 a.2 + q.2)
    (primrec_terms.comp Primrec.fst) (Primrec.const 0) hstep
  refine h.of_eq fun a => ?_
  simp only [evalNeg]
  induction a.1.terms with
  | nil => rfl
  | cons t ts ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, ih]

/-- Evaluation of an encoded polynomial is primitive recursive in the code and the
assignment jointly. -/
theorem primrec₂_eval : Primrec₂ eval := by
  have h := Primrec.int_subNat.comp primrec₂_evalPos primrec₂_evalNeg
  exact h.of_eq fun a => (eval_eq_sub a.1 a.2).symm

/-- Evaluation of an encoded polynomial is computable in the code and the assignment
jointly. -/
theorem computable₂_eval : Computable₂ eval := primrec₂_eval.to_comp

end PolynomialCode

end Hilbert10


/- Source: Hilbert10.Instantiate, Hilbert10 v2.3.0, Apache-2.0. -/
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/

/-!
# Specializing the initial variables of a code

Issue #12. This is the only substitution-like operation the project ships, and it is
simultaneously the computable step in the nonuniform-specialisation reduction (#35) and the
partial-evaluation primitive a future compiler would want.

## Design

A term is specialized by *evaluating its own initial segment*:

```lean
specializeTerm params t =
  (eval ⟨[(t.1, t.2.take params.length)]⟩ params, t.2.drop params.length)
```

The new coefficient is the old one with the parameter powers folded in, computed by reusing
`eval` itself, so no integer multiplication lemma is needed beyond what #9 already proved.
The variable shift is exactly `List.drop params.length`, term count and order are preserved,
and the encoding stays permissive.

`eval_instantiate` holds unconditionally — in particular for parameter lists longer than a
term's exponent vector, where the vector is entirely consumed and `drop` leaves nothing.
That is a consequence of the zero-extension convention from #8, not an extra hypothesis.
-/

namespace Hilbert10

namespace PolynomialCode

/-- Specialize one term: fold the parameter powers into the coefficient, and drop the
exponents that have been consumed. -/
def specializeTerm (params : List ℕ) (t : ℤ × MonomialCode) : ℤ × MonomialCode :=
  (eval ⟨[(t.1, t.2.take params.length)]⟩ params, t.2.drop params.length)

/-- Substitute `params` for the initial variables, shifting the remaining ones down. -/
def instantiate (p : PolynomialCode) (params : List ℕ) : PolynomialCode :=
  ⟨p.terms.map (specializeTerm params)⟩

@[simp] theorem eval_singleton (c : ℤ) (e : MonomialCode) (x : List ℕ) :
    eval ⟨[(c, e)]⟩ x = c * evalMonomial e x := by
  simp [eval]

/-! ### Evaluation -/

/-- Splitting an assignment splits a monomial's value: the exponents consumed by `params`
contribute a factor computed from `params` alone. Holds for every `e` and `params`, with no
length hypothesis — if `e` is shorter than `params` the second factor is `1`. -/
theorem evalMonomial_append_split (e : MonomialCode) (params w : List ℕ) :
    evalMonomial e (params ++ w) =
      evalMonomial (e.take params.length) params * evalMonomial (e.drop params.length) w := by
  induction params generalizing e with
  | nil => simp
  | cons a rest ih =>
    cases e with
    | nil => simp [evalMonomial]
    | cons ei es =>
      simp only [List.cons_append, List.length_cons, List.take_succ_cons, List.drop_succ_cons,
        evalMonomial, ih es]
      ring

/-- Instantiating and then evaluating is evaluating at the concatenated assignment. No
length hypotheses: the zero-extension convention of #8 makes this hold for every list. -/
theorem eval_instantiate (p : PolynomialCode) (params witnesses : List ℕ) :
    (p.instantiate params).eval witnesses = p.eval (params ++ witnesses) := by
  simp only [instantiate, eval, List.map_map]
  induction p.terms with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp_apply, ih, specializeTerm,
      eval_singleton, evalMonomial_append_split t.2 params witnesses]
    ring

/-! ### Arity -/

theorem foldr_max_drop_le (k : ℕ) :
    ∀ (ts : List (ℤ × MonomialCode)) (N : ℕ), (∀ t ∈ ts, t.2.length ≤ N) →
      (ts.map fun t => ((t.2.drop k).length)).foldr max 0 ≤ N - k := by
  intro ts
  induction ts with
  | nil => intro _ _; simp
  | cons t ts ih =>
    intro N hts
    simp only [List.map_cons, List.foldr_cons]
    refine max_le ?_ (ih N fun s hs => hts s (List.mem_cons_of_mem _ hs))
    have := hts t (List.mem_cons_self ..)
    simp only [List.length_drop]
    omega

/-- Instantiating decreases the arity by the number of parameters supplied. An upper bound,
like every `arity` statement. -/
theorem arity_instantiate (p : PolynomialCode) (params : List ℕ) :
    (p.instantiate params).arity ≤ p.arity - params.length := by
  have h := foldr_max_drop_le params.length p.terms p.arity fun t ht => length_le_arity ht
  calc (p.instantiate params).arity
      = (p.terms.map fun t => (t.2.drop params.length).length).foldr max 0 := by
        simp [instantiate, arity, Function.comp_def, specializeTerm]
    _ ≤ p.arity - params.length := h

/-! ### Computability -/

theorem primrec₂_specializeTerm :
    Primrec₂ fun (params : List ℕ) (t : ℤ × MonomialCode) => specializeTerm params t := by
  have hparams : Primrec fun a : List ℕ × (ℤ × MonomialCode) => a.1 := Primrec.fst
  have hlen : Primrec fun a : List ℕ × (ℤ × MonomialCode) => a.1.length :=
    Primrec.list_length.comp hparams
  have hcoeff : Primrec fun a : List ℕ × (ℤ × MonomialCode) => a.2.1 :=
    Primrec.fst.comp Primrec.snd
  have hexp : Primrec fun a : List ℕ × (ℤ × MonomialCode) => a.2.2 :=
    Primrec.snd.comp Primrec.snd
  have htake : Primrec fun a : List ℕ × (ℤ × MonomialCode) => a.2.2.take a.1.length :=
    Primrec.list_take.comp hlen hexp
  have hcode : Primrec fun a : List ℕ × (ℤ × MonomialCode) =>
      (⟨[(a.2.1, a.2.2.take a.1.length)]⟩ : PolynomialCode) :=
    primrec_mk.comp (Primrec.list_cons.comp (Primrec.pair hcoeff htake) (Primrec.const []))
  exact Primrec.pair (primrec₂_eval.comp hcode hparams)
    (Primrec.list_drop.comp hlen hexp)

theorem primrec₂_instantiate : Primrec₂ instantiate := by
  have hg : Primrec₂ fun (a : PolynomialCode × List ℕ) (t : ℤ × MonomialCode) =>
      specializeTerm a.2 t :=
    primrec₂_specializeTerm.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  have h := Primrec.list_map (primrec_terms.comp Primrec.fst) hg
  exact (primrec_mk.comp h).of_eq fun _ => rfl

theorem computable₂_instantiate : Computable₂ instantiate := primrec₂_instantiate.to_comp

/-! ### Sanity checks

`x₀ ^ 2 + x₁ ^ 2 - 25` specialized at `x₀ := 3` becomes `9 + x₀ ^ 2 - 25`: the term count
and order are preserved, the first term collapses to a constant, and the surviving variable
has shifted down by one. The second example supplies more parameters than the polynomial has
variables, which is legal and leaves nothing.
-/

example :
    ((⟨[(1, [2]), (1, [0, 2]), (-25, [])]⟩ : PolynomialCode).instantiate [3]).terms =
      [(9, []), (1, [2]), (-25, [])] := by decide

example :
    ((⟨[(1, [2]), (1, [0, 2]), (-25, [])]⟩ : PolynomialCode).instantiate [3]).eval [4] = 0 := by
  decide

example :
    ((⟨[(1, [2]), (1, [0, 2]), (-25, [])]⟩ : PolynomialCode).instantiate
      [3, 4, 7, 9]).arity = 0 := by
  decide

end PolynomialCode

end Hilbert10


/- Source: Hilbert10.NatSolvable, Hilbert10 v2.3.0, Apache-2.0. -/
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/

/-!
# Hilbert's tenth problem as a decision problem

Issue #13, the last piece of M2. This is the predicate whose undecidability is the
project's headline (#27), and whose RE-completeness is #35 and #26.

## The missing side condition

`HasNatRoot` places **no** constraint relating the length of the root to the arity:

```lean
def HasNatRoot (p : PolynomialCode) : Prop := ∃ x : List ℕ, p.eval x = 0
```

That is equivalent to demanding a root of length exactly `arity` (`hasNatRoot_iff`), because
zero-extension (#8) lets a short root be padded and the arity bound lets a long one be
truncated. The unconstrained form is what every later proof wants, since it never has to
produce or preserve a length invariant.

The name says `Nat` because the development is over natural-number assignments, matching
`Dioph`. Hilbert's original integer formulation is #28 and gets `IntSolvable`; nothing here
is called `H10` unqualified.

## What this module does not yet claim

`NatSolvable` is a predicate on `PolynomialCode`, which carries a `Primcodable` instance, so
it is a decision problem in the sense the computability library expects. That instance is
imported here rather than merely referenced, so this module alone supplies what it advertises
instead of relying on the root bundle to pull it in.

But `REPred NatSolvable` is *not* provable from this module's imports: it needs computability
of `eval`, which needs `Primrec` lemmas about `ℤ` that the pinned mathlib lacks (#36).

So the definition and its semantics are settled here, and the statement that it is
recursively enumerable is a separate theorem with a separate dependency. Do not read the
public `NatSolvable` as already carrying that content.
-/

namespace Hilbert10

namespace PolynomialCode

/-- An encoded polynomial has a natural root. No length side condition — see
`hasNatRoot_iff`. -/
def HasNatRoot (p : PolynomialCode) : Prop := ∃ x : List ℕ, p.eval x = 0

/-- A root may always be taken to have length exactly `arity`.

The witness is uniform in both directions: pad with zeros and truncate to `arity`, which is
correct whether the original root was short or long, so no case split on lengths is
needed. -/
theorem hasNatRoot_iff (p : PolynomialCode) :
    p.HasNatRoot ↔ ∃ x : List ℕ, x.length = p.arity ∧ p.eval x = 0 := by
  constructor
  · rintro ⟨x, hx⟩
    set L := x ++ List.replicate p.arity 0 with hL
    refine ⟨L.take p.arity, ?_, ?_⟩
    · simp [hL]
    · have hlen : (L.take p.arity).length = p.arity := by simp [hL]
      have hsplit : p.eval L = p.eval (L.take p.arity) := by
        conv_lhs => rw [← List.take_append_drop p.arity L]
        exact eval_append_of_arity_le (Nat.le_of_eq hlen.symm) _
      rw [← hsplit, hL, eval_append_replicate_zero]
      exact hx
  · rintro ⟨x, _, hx⟩
    exact ⟨x, hx⟩

end PolynomialCode

/-- **Hilbert's tenth problem over the naturals**: does an encoded polynomial have a natural
root? Definitionally `PolynomialCode.HasNatRoot`, so no second semantics exists to drift. -/
def NatSolvable : PolynomialCode → Prop := PolynomialCode.HasNatRoot

theorem natSolvable_iff (p : PolynomialCode) :
    NatSolvable p ↔ ∃ x : List ℕ, p.eval x = 0 := Iff.rfl

theorem natSolvable_iff_arity (p : PolynomialCode) :
    NatSolvable p ↔ ∃ x : List ℕ, x.length = p.arity ∧ p.eval x = 0 :=
  PolynomialCode.hasNatRoot_iff p

/-- **Solvability depends only on the denoted polynomial.** This is the promise the permissive
wire format makes: duplicate terms, trailing zero exponents and any other presentation choice
that leaves `denote` unchanged cannot change whether a root exists. -/
theorem natSolvable_iff_of_denote_eq {p q : PolynomialCode} (h : p.denote = q.denote) :
    NatSolvable p ↔ NatSolvable q :=
  exists_congr fun x => by rw [PolynomialCode.eval_eq_of_denote_eq h]

/-! ### Sanity checks -/

/-- The tie to `HasNatRoot` is definitional, not an equivalence to be maintained. -/
example (p : PolynomialCode) : NatSolvable p ↔ p.HasNatRoot := Iff.rfl

/-- A solvable instance: `x₀ ^ 2 + x₁ ^ 2 - 25` has the root `[3, 4]`. -/
example : NatSolvable ⟨[(1, [2]), (1, [0, 2]), (-25, [])]⟩ := ⟨[3, 4], by decide⟩

/-- Duplicate terms do not affect solvability: they denote the combined term. -/
example (c d : ℤ) (e : MonomialCode) :
    NatSolvable ⟨[(c, e), (d, e)]⟩ ↔ NatSolvable ⟨[(c + d, e)]⟩ :=
  natSolvable_iff_of_denote_eq (PolynomialCode.denote_duplicate c d e)

/-- Trailing zero exponents do not affect solvability, though they inflate `arity`. -/
example (c : ℤ) (e : MonomialCode) (k : ℕ) :
    NatSolvable ⟨[(c, e ++ List.replicate k 0)]⟩ ↔ NatSolvable ⟨[(c, e)]⟩ :=
  natSolvable_iff_of_denote_eq (by
    simp [PolynomialCode.denote, PolynomialCode.denoteMonomial_append_replicate_zero])

end Hilbert10


/- Source: Hilbert10.Specialization, Hilbert10 v2.3.0, Apache-2.0. -/
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/

/-!
# From a representation to a reduction

Issue #35, the computational centrepiece — and the whole scope argument of the project in
one theorem. A relation with *any* polynomial representation many-one reduces to
`NatSolvable`, with **no DPRM content whatsoever**.

## Why the nonuniformity is fine

The target `R ≤₀ NatSolvable` is a proposition, so existential elimination may fix the
representing polynomial locally. **No uniform data-valued extractor is produced**: there is
deliberately no function from representations to codes here, and in particular nothing of
the shape `Nat.Partrec.Code → PolynomialCode` (see #29).

The reduction is `fun x => q.instantiate (List.ofFn x)`. It is computable in `x` because `q`
is a *constant* — chosen once, outside the reduction — and only `instantiate` has to be
computable. Note that fixing `q` needs no choice principle at all: eliminating an
existential into a `Prop` is constructive.

## Test rather than argument

The final example compiles a hand-written representation of "is a sum of two squares" all
the way to a many-one reduction, exercising #5, #10, #11, #12 and #13 end to end before any
of M4's cost is incurred.
-/

namespace Hilbert10

namespace PolynomialCode

/-- A list of known length is `List.ofFn` of the corresponding function. -/
theorem ofFn_getD_of_length_eq {l : List ℕ} {m : ℕ} (hl : l.length = m) :
    List.ofFn (fun i : Fin m => l.getD i 0) = l := by
  subst hl
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp

/-- Roots may be taken in `List.ofFn` form at any length at least the arity. This is the one
place the conversion between root lists and `Fin`-indexed witnesses happens. -/
theorem hasNatRoot_iff_fin_of_arity_le {p : PolynomialCode} {m : ℕ} (h : p.arity ≤ m) :
    p.HasNatRoot ↔ ∃ y : Fin m → ℕ, p.eval (List.ofFn y) = 0 := by
  constructor
  · intro hp
    obtain ⟨x, hlen, hx⟩ := (hasNatRoot_iff p).mp hp
    have hll : (x ++ List.replicate (m - p.arity) 0).length = m := by
      simp only [List.length_append, List.length_replicate, hlen]
      omega
    refine ⟨fun i => (x ++ List.replicate (m - p.arity) 0).getD i 0, ?_⟩
    rw [ofFn_getD_of_length_eq hll, eval_append_replicate_zero]
    exact hx
  · rintro ⟨y, hy⟩
    exact ⟨List.ofFn y, hy⟩

/-- Assembling a `List.ofFn` from a `Fin`-indexed tuple is primitive recursive. -/
theorem primrec_ofFn {n : ℕ} : Primrec fun x : Fin n → ℕ => List.ofFn x :=
  Primrec.list_ofFn fun i => Primrec.fin_app.comp Primrec.id (Primrec.const i)

end PolynomialCode

open PolynomialCode MvPolynomial

/-- **Representation to reduction, general arity.** A relation on `Fin n`-tuples that is
represented by *some* polynomial many-one reduces to `NatSolvable`.

The representation is an existential and stays one; nothing is extracted from it. -/
theorem representsNat_manyOneReducible_natSolvable' {n : ℕ} {R : (Fin n → ℕ) → Prop}
    (h : ∃ (m : ℕ) (p : MvPolynomial (Fin n ⊕ Fin m) ℤ), RepresentsNat p R) :
    R ≤₀ NatSolvable := by
  obtain ⟨m, p, hp⟩ := h
  obtain ⟨q, harity, hq⟩ := exists_code_representsNat hp
  refine ⟨fun x => q.instantiate (List.ofFn x),
    computable₂_instantiate.comp (Computable.const q) primrec_ofFn.to_comp, fun x => ?_⟩
  have harity' : (q.instantiate (List.ofFn x)).arity ≤ m := by
    refine le_trans (arity_instantiate q (List.ofFn x)) ?_
    simp only [List.length_ofFn]
    omega
  rw [hq x]
  rw [show NatSolvable (q.instantiate (List.ofFn x)) =
      (q.instantiate (List.ofFn x)).HasNatRoot from rfl,
    hasNatRoot_iff_fin_of_arity_le harity']
  exact exists_congr fun y => by rw [eval_instantiate]

/-- **Representation to reduction, unary.** Derived from the general form by supplying the
constant tuple; no auxiliary predicate on lists is introduced. -/
theorem representsNat_manyOneReducible_natSolvable {R : ℕ → Prop}
    (h : ∃ (m : ℕ) (p : MvPolynomial (Fin 1 ⊕ Fin m) ℤ),
      RepresentsNat p fun v : Fin 1 → ℕ => R (v 0)) :
    R ≤₀ NatSolvable := by
  obtain ⟨f, hf, hfR⟩ := representsNat_manyOneReducible_natSolvable' h
  have hconst : Primrec fun a : ℕ => (fun _ : Fin 1 => a) :=
    Primrec.fin_curry.mpr (show Primrec₂ fun (a : ℕ) (_ : Fin 1) => a from Primrec.fst)
  exact ⟨fun a => f fun _ => a, hf.comp hconst.to_comp, fun a => hfR fun _ => a⟩

/-! ### End-to-end test

A hand-written representation, compiled to a reduction. This exercises the whole M1–M2
pipeline — `RepresentsNat`, `exists_code`, `denote`, `instantiate`, `NatSolvable` — with no
DPRM content, which is the point of doing it now rather than after M4.
-/

/-- Being a sum of two squares is represented by `x₀ - y₀² - y₁²`. -/
theorem representsNat_sumTwoSquares :
    RepresentsNat (X (Sum.inl 0) - X (Sum.inr 0) ^ 2 - X (Sum.inr 1) ^ 2 :
        MvPolynomial (Fin 1 ⊕ Fin 2) ℤ)
      (fun v : Fin 1 → ℕ => ∃ a b : ℕ, v 0 = a ^ 2 + b ^ 2) := by
  intro v
  simp only [map_sub, map_pow, eval_X]
  constructor
  · rintro ⟨a, b, hab⟩
    refine ⟨![a, b], ?_⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Sum.elim_inl,
      Sum.elim_inr, hab]
    push_cast
    ring
  · rintro ⟨y, hy⟩
    refine ⟨y 0, y 1, ?_⟩
    simp only [Sum.elim_inl, Sum.elim_inr] at hy
    have : ((v 0 : ℕ) : ℤ) = ((y 0 ^ 2 + y 1 ^ 2 : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast this

/-- The compiled reduction: "is a sum of two squares" many-one reduces to Hilbert's tenth
problem over the naturals. -/
theorem sumTwoSquares_manyOneReducible_natSolvable :
    (fun n : ℕ => ∃ a b : ℕ, n = a ^ 2 + b ^ 2) ≤₀ NatSolvable :=
  representsNat_manyOneReducible_natSolvable ⟨2, _, representsNat_sumTwoSquares⟩

end Hilbert10


/- Source: Hilbert10.DiophToRE, Hilbert10 v2.3.0, Apache-2.0. -/
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/

/-!
# Diophantine implies recursively enumerable

Issue #14, the cheap half of the eventual `Dioph ↔ REPred` characterisation, and the
integration test for M1 and M2 together: it is the first result that needs the finite
normal form (#6), the wire format (#8), its computability (#9) and the coding theorem (#11)
to fit together.

## Architecture

Both endpoints are specializations of one closure lemma,

```lean
ComputablePred.rePred_exists : ComputablePred P → REPred fun a => ∃ b, P (a, b)
```

which is independently useful and has nothing to do with polynomials: projecting a
decidable predicate along an existential over any `Primcodable` type gives an RE predicate.
It is proved by searching the *encodings* of witnesses with `Nat.rfindOpt`, so the search
enumerates encoded witness tuples directly rather than boxes of naturals, and invalid codes
map to `none` rather than to some default.

## Why `decode` and not `decode₂`

The search needs a computable surjection onto candidate witnesses, and rechecks `P` on every
one, so canonicality of codes is irrelevant. `decode₂` additionally rejects non-canonical
codes — what an *injective* enumeration needs — which would add machinery without
strengthening soundness or completeness. Completeness here is exactly
`Encodable.encodek : decode (encode b) = some b`.
-/

namespace Hilbert10

open MvPolynomial PolynomialCode

/-- Projecting a decidable predicate along an existential over a `Primcodable` type yields a
recursively enumerable predicate.

The search runs over encodings of witnesses: at stage `n` it decodes `n`, and succeeds if it
decodes to a witness satisfying `P`. Completeness comes from `Encodable.encodek`, since the
witness `b` is found at stage `encode b`. -/
theorem ComputablePred.rePred_exists {α β : Type*} [Primcodable α] [Primcodable β]
    {P : α × β → Prop} (hP : ComputablePred P) : REPred fun a => ∃ b, P (a, b) := by
  obtain ⟨_inst, hPc⟩ := hP
  classical
  have hg : Computable₂ fun (a : α) (n : ℕ) =>
      (Encodable.decode (α := β) n).bind fun b => if P (a, b) then some b else none := by
    refine Computable.option_bind (Computable.decode.comp Computable.snd) ?_
    have hdec : Computable fun z : (α × ℕ) × β => decide (P (z.1.1, z.2)) :=
      hPc.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)
    exact (Computable.cond hdec (Computable.option_some.comp Computable.snd)
      (Computable.const none)).of_eq fun z => by by_cases h : P (z.1.1, z.2) <;> simp [h]
  refine ((Partrec.rfindOpt hg).dom_re).of_eq fun a => ?_
  simp only [Nat.rfindOpt_dom]
  constructor
  · rintro ⟨n, b, hb⟩
    cases hd : Encodable.decode (α := β) n with
    | none =>
      rw [hd] at hb
      simp at hb
    | some c =>
      rw [hd] at hb
      by_cases hP : P (a, c)
      · exact ⟨c, hP⟩
      · simp only [Option.bind, if_neg hP] at hb
        simp at hb
  · rintro ⟨b, hb⟩
    exact ⟨Encodable.encode b, b, by simp [Encodable.encodek, hb]⟩

/-- Evaluating a fixed code at a pair of `Fin`-indexed tuples is a computable predicate. -/
theorem computablePred_eval_ofFn (q : PolynomialCode) (n m : ℕ) :
    ComputablePred fun z : (Fin n → ℕ) × (Fin m → ℕ) =>
      q.eval (List.ofFn z.1 ++ List.ofFn z.2) = 0 := by
  have hlist : Primrec fun z : (Fin n → ℕ) × (Fin m → ℕ) => List.ofFn z.1 ++ List.ofFn z.2 :=
    Primrec.list_append.comp (primrec_ofFn.comp Primrec.fst) (primrec_ofFn.comp Primrec.snd)
  exact PrimrecPred.computablePred
    (PrimrecRel.comp Primrec.eq (primrec₂_eval.comp (Primrec.const q) hlist) (Primrec.const 0))

/-- **Diophantine implies recursively enumerable.** -/
theorem Dioph.rePred {n : ℕ} {R : (Fin n → ℕ) → Prop} (h : Dioph {x : Fin n → ℕ | R x}) :
    REPred R := by
  obtain ⟨m, p, hp⟩ := (dioph_iff_exists_fin_mvPolynomial R).mp h
  obtain ⟨q, _, hq⟩ := exists_code_representsNat hp
  refine (ComputablePred.rePred_exists (computablePred_eval_ofFn q n m)).of_eq fun x => ?_
  exact (hq x).symm

/-- Evaluating a code at an assignment is a computable predicate, jointly in both. -/
theorem computablePred_eval : ComputablePred fun z : PolynomialCode × List ℕ =>
    z.1.eval z.2 = 0 :=
  PrimrecPred.computablePred
    (PrimrecRel.comp Primrec.eq (primrec₂_eval.comp Primrec.fst Primrec.snd) (Primrec.const 0))

/-- **Hilbert's tenth problem over the naturals is recursively enumerable.** -/
theorem rePred_natSolvable : REPred NatSolvable :=
  (ComputablePred.rePred_exists computablePred_eval).of_eq fun _ => Iff.rfl

end Hilbert10


/- Source: Hilbert10.Internal.ExpDioph, Hilbert10 v2.3.0, Apache-2.0. -/
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/

/-!
# Exponential Diophantine relations

Issue #16, and the first piece of M4. This layer is **route-independent**: both the machine
route and the direct route arithmetise into exponential Diophantine relations, and #15's
spike must produce one, so it is a prerequisite for the route decision rather than a
consequence of it.

## Why ℕ-valued

`ExpTerm` is valued in `ℕ`, and `ExpDioph` is *equality of two ℕ-valued terms* under ℕ
witnesses. An `ℤ`-valued exponential term would leave `s ^ t` ill-specified when the
exponent evaluates negatively, and `Dioph.pow_dioph` supplies only the graph of **natural**
exponentiation. So there is no negation, and equations are `s = t` rather than `p = 0`.

The payoff is that the bridge to `Dioph` is a structural induction over combinators mathlib
already has. `DiophFn` is itself ℕ-valued, and every term constructor here is backed by a
`DiophFn`-valued lemma:

| constructor | mathlib |
|---|---|
| `var`, `const` | `Dioph.proj_dioph`, `Dioph.const_dioph` |
| `add`, `mul`, `pow` | `Dioph.add_dioph`, `Dioph.mul_dioph`, `Dioph.pow_dioph` |
| `div`, `mod` | `Dioph.div_dioph`, `Dioph.mod_dioph` |
| `sub` (truncated) | `Dioph.sub_dioph` |

`div` and `mod` are constructors for a concrete reason: base-`u` digit extraction (#33) needs
them at the `ExpDioph` level, and `ExpDioph.dioph` is one-directional, so a `Dioph`-level
lemma could not be pulled back. Relations that are *not* `DiophFn`-valued in mathlib —
`≤`, `<`, `∣` — appear instead as closure lemmas below.

`sub` is truncated subtraction, and it earns its place by making **conjunction** available.
Over `ℤ` a system of equations is combined by sum of squares (`Poly.sumsq`); over `ℕ` that is
unavailable, but

```
s₁ = t₁ ∧ s₂ = t₂  ↔  (s₁ ∸ t₁) + (t₁ ∸ s₁) + (s₂ ∸ t₂) + (t₂ ∸ s₂) = 0
```

does the same job, since a sum of naturals vanishes iff every summand does. Without it
`ExpDioph` could express only single equations, which is not enough for any real
arithmetisation — a packed machine run is a *system* whose constraints share witnesses.

## Universes

Everything here lives at `Type 0`. That is forced: `Dioph` itself is universe-polymorphic,
but mathlib states the entire `DiophFn` combinator API — `add_dioph`, `mul_dioph`,
`pow_dioph`, `div_dioph`, `mod_dioph`, `eq_dioph` — inside a section fixing
`variable {α : Type}`. No loss here, since every variable type in this project is `Fin n`,
but it is a real restriction on the API and worth generalising upstream some day.

This syntax stays internal to the DPRM core; it is not the DSL of #29, having no
fresh-variable discipline, no gadget calls and no extraction.
-/

namespace Hilbert10

variable {α β : Type}

/-- Syntax of exponential polynomials over `ℕ`. -/
inductive ExpTerm (α : Type) : Type
  | var : α → ExpTerm α
  | const : ℕ → ExpTerm α
  | add : ExpTerm α → ExpTerm α → ExpTerm α
  | mul : ExpTerm α → ExpTerm α → ExpTerm α
  | pow : ExpTerm α → ExpTerm α → ExpTerm α
  | div : ExpTerm α → ExpTerm α → ExpTerm α
  | mod : ExpTerm α → ExpTerm α → ExpTerm α
  | sub : ExpTerm α → ExpTerm α → ExpTerm α

namespace ExpTerm

/-- Value of an exponential term at an assignment. -/
def eval : ExpTerm α → (α → ℕ) → ℕ
  | var i, x => x i
  | const n, _ => n
  | add s t, x => s.eval x + t.eval x
  | mul s t, x => s.eval x * t.eval x
  | pow s t, x => s.eval x ^ t.eval x
  | div s t, x => s.eval x / t.eval x
  | mod s t, x => s.eval x % t.eval x
  | sub s t, x => s.eval x - t.eval x

/-- **The bridge.** Every exponential term denotes a Diophantine function.

One structural induction, each case a mathlib combinator; `pow` is where
`Pell.eq_pow_of_pell` enters, through `Dioph.pow_dioph`. -/
theorem diophFn (t : ExpTerm α) : Dioph.DiophFn fun x => t.eval x := by
  induction t with
  | var i => exact Dioph.proj_dioph i
  | const n => exact Dioph.const_dioph n
  | add s t hs ht => exact Dioph.add_dioph hs ht
  | mul s t hs ht => exact Dioph.mul_dioph hs ht
  | pow s t hs ht => exact Dioph.pow_dioph hs ht
  | div s t hs ht => exact Dioph.div_dioph hs ht
  | mod s t hs ht => exact Dioph.mod_dioph hs ht
  | sub s t hs ht => exact Dioph.sub_dioph hs ht

/-- Reindex the variables of a term. -/
def map (f : α → β) : ExpTerm α → ExpTerm β
  | var i => var (f i)
  | const n => const n
  | add s t => add (s.map f) (t.map f)
  | mul s t => mul (s.map f) (t.map f)
  | pow s t => pow (s.map f) (t.map f)
  | div s t => div (s.map f) (t.map f)
  | mod s t => mod (s.map f) (t.map f)
  | sub s t => sub (s.map f) (t.map f)

@[simp] theorem eval_map (f : α → β) (t : ExpTerm α) (x : β → ℕ) :
    (t.map f).eval x = t.eval (x ∘ f) := by
  induction t <;> simp_all [map, eval]

/-- Substitute a term for each variable. Unlike `map`, which only renames variables, this
replaces them by arbitrary terms — which is what an arithmetisation needs when a local
witness variable has to become a lookup into a coded sequence. -/
def subst (f : α → ExpTerm β) : ExpTerm α → ExpTerm β
  | var i => f i
  | const n => const n
  | add s t => add (s.subst f) (t.subst f)
  | mul s t => mul (s.subst f) (t.subst f)
  | pow s t => pow (s.subst f) (t.subst f)
  | div s t => div (s.subst f) (t.subst f)
  | mod s t => mod (s.subst f) (t.subst f)
  | sub s t => sub (s.subst f) (t.subst f)

@[simp] theorem eval_subst (f : α → ExpTerm β) (t : ExpTerm α) (v : β → ℕ) :
    (t.subst f).eval v = t.eval fun i => (f i).eval v := by
  induction t <;> simp_all [subst, eval]

end ExpTerm

/-- A set is exponential Diophantine when it is the projection of an equality between two
exponential terms. -/
def ExpDioph (S : Set (α → ℕ)) : Prop :=
  ∃ (β : Type) (s t : ExpTerm (α ⊕ β)),
    ∀ v, v ∈ S ↔ ∃ w : β → ℕ, s.eval (Sum.elim v w) = t.eval (Sum.elim v w)

namespace ExpDioph

/-- **Exponential Diophantine implies Diophantine.** The witnesses are projected away by
`Dioph.ex_dioph`, and the equation is `Dioph` by `Dioph.eq_dioph` applied to the two
`DiophFn`s from `ExpTerm.diophFn`. -/
theorem dioph {S : Set (α → ℕ)} (h : ExpDioph S) : Dioph S := by
  obtain ⟨β, s, t, hst⟩ := h
  have heq : Dioph {z : α ⊕ β → ℕ | s.eval z = t.eval z} :=
    Dioph.eq_dioph s.diophFn t.diophFn
  exact (Dioph.ex_dioph heq).ext fun v => (hst v).symm

/-- Two natural numbers are equal iff their two truncated differences both vanish. This is
the ℕ substitute for the sum-of-squares trick that combines a system of equations over `ℤ`. -/
theorem eq_iff_sub_add_sub {a b : ℕ} : a = b ↔ (a - b) + (b - a) = 0 := by omega

/-- `ExpDioph` is closed under conjunction, with the two witness blocks combined. This is
what makes a *system* of constraints expressible, which every arithmetisation needs. -/
theorem and {S T : Set (α → ℕ)} (hS : ExpDioph S) (hT : ExpDioph T) : ExpDioph (S ∩ T) := by
  obtain ⟨β, s₁, t₁, h₁⟩ := hS
  obtain ⟨γ, s₂, t₂, h₂⟩ := hT
  -- Reindex each equation into the combined witness block `β ⊕ γ`.
  let f₁ : α ⊕ β → α ⊕ (β ⊕ γ) := Sum.elim Sum.inl (fun b => Sum.inr (Sum.inl b))
  let f₂ : α ⊕ γ → α ⊕ (β ⊕ γ) := Sum.elim Sum.inl (fun c => Sum.inr (Sum.inr c))
  refine ⟨β ⊕ γ,
    .add (.add (.sub (s₁.map f₁) (t₁.map f₁)) (.sub (t₁.map f₁) (s₁.map f₁)))
      (.add (.sub (s₂.map f₂) (t₂.map f₂)) (.sub (t₂.map f₂) (s₂.map f₂))),
    .const 0, fun v => ?_⟩
  have key : ∀ (w : (β ⊕ γ) → ℕ),
      (Sum.elim v w ∘ f₁ = Sum.elim v (w ∘ Sum.inl)) ∧
        (Sum.elim v w ∘ f₂ = Sum.elim v (w ∘ Sum.inr)) := by
    intro w
    constructor <;> (funext z; cases z <;> rfl)
  constructor
  · rintro ⟨hv₁, hv₂⟩
    obtain ⟨w₁, hw₁⟩ := (h₁ v).mp hv₁
    obtain ⟨w₂, hw₂⟩ := (h₂ v).mp hv₂
    refine ⟨Sum.elim w₁ w₂, ?_⟩
    have e := key (Sum.elim w₁ w₂)
    simp only [ExpTerm.eval, ExpTerm.eval_map, e.1, e.2, Sum.elim_comp_inl, Sum.elim_comp_inr]
    omega
  · rintro ⟨w, hw⟩
    have e := key w
    simp only [ExpTerm.eval, ExpTerm.eval_map, e.1, e.2] at hw
    refine ⟨(h₁ v).mpr ⟨w ∘ Sum.inl, by omega⟩, (h₂ v).mpr ⟨w ∘ Sum.inr, by omega⟩⟩

/-- `ExpDioph` is closed under disjunction, via the *product* of the two symmetric equality
gaps: a product of naturals vanishes exactly when one factor does. Finite dispatch over a fixed
program's instruction list (#45) is repeated use of this, which is why it is worth having
alongside `and` rather than routing through complements. -/
theorem or {S T : Set (α → ℕ)} (hS : ExpDioph S) (hT : ExpDioph T) : ExpDioph (S ∪ T) := by
  obtain ⟨β, s₁, t₁, h₁⟩ := hS
  obtain ⟨γ, s₂, t₂, h₂⟩ := hT
  let f₁ : α ⊕ β → α ⊕ (β ⊕ γ) := Sum.elim Sum.inl (fun b => Sum.inr (Sum.inl b))
  let f₂ : α ⊕ γ → α ⊕ (β ⊕ γ) := Sum.elim Sum.inl (fun c => Sum.inr (Sum.inr c))
  refine ⟨β ⊕ γ,
    .mul (.add (.sub (s₁.map f₁) (t₁.map f₁)) (.sub (t₁.map f₁) (s₁.map f₁)))
      (.add (.sub (s₂.map f₂) (t₂.map f₂)) (.sub (t₂.map f₂) (s₂.map f₂))),
    .const 0, fun v => ?_⟩
  have key : ∀ (w : (β ⊕ γ) → ℕ),
      (Sum.elim v w ∘ f₁ = Sum.elim v (w ∘ Sum.inl)) ∧
        (Sum.elim v w ∘ f₂ = Sum.elim v (w ∘ Sum.inr)) := by
    intro w
    constructor <;> (funext z; cases z <;> rfl)
  constructor
  · rintro (hv | hv)
    · obtain ⟨w₁, hw₁⟩ := (h₁ v).mp hv
      refine ⟨Sum.elim w₁ (fun _ => 0), ?_⟩
      have e := key (Sum.elim w₁ (fun _ => 0))
      simp only [ExpTerm.eval, ExpTerm.eval_map, e.1, e.2, Sum.elim_comp_inl, Sum.elim_comp_inr]
      exact Nat.mul_eq_zero.mpr (Or.inl (by omega))
    · obtain ⟨w₂, hw₂⟩ := (h₂ v).mp hv
      refine ⟨Sum.elim (fun _ => 0) w₂, ?_⟩
      have e := key (Sum.elim (fun _ => 0) w₂)
      simp only [ExpTerm.eval, ExpTerm.eval_map, e.1, e.2, Sum.elim_comp_inl, Sum.elim_comp_inr]
      exact Nat.mul_eq_zero.mpr (Or.inr (by omega))
  · rintro ⟨w, hw⟩
    have e := key w
    simp only [ExpTerm.eval, ExpTerm.eval_map, e.1, e.2] at hw
    rcases Nat.mul_eq_zero.mp hw with h | h
    · exact Or.inl ((h₁ v).mpr ⟨w ∘ Sum.inl, by omega⟩)
    · exact Or.inr ((h₂ v).mpr ⟨w ∘ Sum.inr, by omega⟩)

/-- The empty relation. The base case of a finite disjunction. -/
theorem of_false : ExpDioph (∅ : Set (α → ℕ)) :=
  ⟨Empty, .const 0, .const 1, fun v => by simp [ExpTerm.eval]⟩

/-- `ExpDioph` respects extensional equality of relations. -/
theorem congr {S T : Set (α → ℕ)} (h : ExpDioph S) (hST : ∀ v, v ∈ S ↔ v ∈ T) :
    ExpDioph T := by
  obtain ⟨β, s, t, hst⟩ := h
  exact ⟨β, s, t, fun v => (hST v).symm.trans (hst v)⟩

/-- Reindexing the variables of an exponential Diophantine set. -/
theorem reindex {S : Set (α → ℕ)} (h : ExpDioph S) (f : α → β) :
    ExpDioph {v : β → ℕ | (v ∘ f) ∈ S} := by
  obtain ⟨γ, s, t, hst⟩ := h
  refine ⟨γ, s.map (Sum.map f id), t.map (Sum.map f id), fun v => ?_⟩
  have e : ∀ w : γ → ℕ,
      Sum.elim v w ∘ Sum.map f id = Sum.elim (v ∘ f) w := by
    intro w
    funext z
    cases z <;> rfl
  simp only [Set.mem_setOf_eq, ExpTerm.eval_map, e]
  exact hst (v ∘ f)

/-- Projecting away the last block of variables. Mirrors `Dioph.ex_dioph`; this is the
primary projection operation, not a variant of another lemma. -/
theorem ex {S : Set (α ⊕ β → ℕ)} (h : ExpDioph S) :
    ExpDioph {v : α → ℕ | ∃ w : β → ℕ, Sum.elim v w ∈ S} := by
  obtain ⟨γ, s, t, hst⟩ := h
  -- Combine the projected block with the existing witnesses.
  let f : (α ⊕ β) ⊕ γ → α ⊕ (β ⊕ γ) :=
    Sum.elim (Sum.elim Sum.inl (fun b => Sum.inr (Sum.inl b))) (fun c => Sum.inr (Sum.inr c))
  refine ⟨β ⊕ γ, s.map f, t.map f, fun v => ?_⟩
  have e : ∀ (w : β → ℕ) (u : γ → ℕ),
      Sum.elim v (Sum.elim w u) ∘ f = Sum.elim (Sum.elim v w) u := by
    intro w u
    funext z
    rcases z with (a | b) | c <;> rfl
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨u, hu⟩ := (hst (Sum.elim v w)).mp hw
    exact ⟨Sum.elim w u, by simpa only [ExpTerm.eval_map, e w u] using hu⟩
  · rintro ⟨wu, hwu⟩
    refine ⟨wu ∘ Sum.inl, (hst _).mpr ⟨wu ∘ Sum.inr, ?_⟩⟩
    have := hwu
    simp only [ExpTerm.eval_map] at this
    rwa [show Sum.elim v wu ∘ f
        = Sum.elim (Sum.elim v (wu ∘ Sum.inl)) (wu ∘ Sum.inr) by
      funext z; rcases z with (a | b) | c <;> rfl] at this

/-- `≤` between exponential terms, via a slack witness. -/
theorem of_le {s t : ExpTerm α} : ExpDioph {v | s.eval v ≤ t.eval v} := by
  refine ⟨Unit, .add (s.map Sum.inl) (.var (Sum.inr ())), t.map Sum.inl, fun v => ?_⟩
  simp only [Set.mem_setOf_eq, ExpTerm.eval, ExpTerm.eval_map, Sum.elim_comp_inl]
  constructor
  · intro h
    exact ⟨fun _ => t.eval v - s.eval v, by simp [Sum.elim_inr]; omega⟩
  · rintro ⟨w, hw⟩
    simp only [Sum.elim_inr] at hw
    omega

/-- `<` between exponential terms, via a slack witness. -/
theorem of_lt {s t : ExpTerm α} : ExpDioph {v | s.eval v < t.eval v} := by
  refine ⟨Unit, .add (.add (s.map Sum.inl) (.var (Sum.inr ()))) (.const 1),
    t.map Sum.inl, fun v => ?_⟩
  simp only [Set.mem_setOf_eq, ExpTerm.eval, ExpTerm.eval_map, Sum.elim_comp_inl]
  constructor
  · intro h
    exact ⟨fun _ => t.eval v - s.eval v - 1, by simp [Sum.elim_inr]; omega⟩
  · rintro ⟨w, hw⟩
    simp only [Sum.elim_inr] at hw
    omega

/-- Divisibility between exponential terms, via a cofactor witness. -/
theorem of_dvd {s t : ExpTerm α} : ExpDioph {v | s.eval v ∣ t.eval v} := by
  refine ⟨Unit, .mul (s.map Sum.inl) (.var (Sum.inr ())), t.map Sum.inl, fun v => ?_⟩
  simp only [Set.mem_setOf_eq, ExpTerm.eval, ExpTerm.eval_map, Sum.elim_comp_inl]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨fun _ => c, by simp [Sum.elim_inr, hc]⟩
  · rintro ⟨w, hw⟩
    simp only [Sum.elim_inr] at hw
    exact ⟨w (), hw.symm⟩

/-- Any equation between exponential terms with no witnesses is exponential Diophantine. -/
theorem of_eq {s t : ExpTerm α} : ExpDioph {v | s.eval v = t.eval v} := by
  refine ⟨PEmpty, s.map Sum.inl, t.map Sum.inl, fun v => ?_⟩
  simp only [Set.mem_setOf_eq, ExpTerm.eval_map]
  exact ⟨fun h => ⟨PEmpty.elim, by simpa using h⟩, fun ⟨_, hw⟩ => by simpa using hw⟩

/-- The trivial condition. Needed as the base case of a finite conjunction, and as the branch
a statically false side condition collapses to. -/
theorem of_true : ExpDioph (Set.univ : Set (α → ℕ)) :=
  (of_eq (s := (.const 0 : ExpTerm α)) (t := .const 0)).congr fun _ => by simp

/-- A conjunction indexed by a list. Distinct from `ex`, whose quantifier ranges over an input
of the problem: the length here is fixed when the condition is written down. -/
theorem list_and {ι : Type} {S : ι → Set (α → ℕ)} (h : ∀ i, ExpDioph (S i)) :
    ∀ l : List ι, ExpDioph {v | ∀ i ∈ l, v ∈ S i}
  | [] => of_true.congr fun _ => by simp
  | i :: l => (((h i).and (list_and h l)).congr fun v => by
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq, List.mem_cons]
      constructor
      · rintro ⟨hi, hl⟩ j (rfl | hj)
        · exact hi
        · exact hl j hj
      · intro hall
        exact ⟨hall i (Or.inl rfl), fun j hj => hall j (Or.inr hj)⟩)

/-- **A finite conjunction over a fixed index type.** The number of conjuncts is determined by
the problem, not by its input, so this adds no quantifier: it unfolds to nested `and`. -/
theorem fin_and {ι : Type} [Finite ι] {S : ι → Set (α → ℕ)} (h : ∀ i, ExpDioph (S i)) :
    ExpDioph {v | ∀ i, v ∈ S i} := by
  have : Fintype ι := Fintype.ofFinite ι
  exact (list_and h (Finset.univ : Finset ι).toList).congr fun v => by
    simp [Finset.mem_toList]

end ExpDioph

/-! ### Finite sums of terms

A coefficient-weighted sum over a fixed index type is a term, built by folding: again the
length is fixed when the term is written down. -/

namespace ExpTerm

/-- The sum of a finite family of terms. -/
noncomputable def sumTerm {ι : Type} [Fintype ι] (t : ι → ExpTerm α) : ExpTerm α :=
  (((Finset.univ : Finset ι).toList).map t).foldr ExpTerm.add (ExpTerm.const 0)

theorem eval_foldr_add (v : α → ℕ) :
    ∀ l : List (ExpTerm α),
      (l.foldr ExpTerm.add (ExpTerm.const 0)).eval v = (l.map (fun t => t.eval v)).sum
  | [] => rfl
  | t :: l => by
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, eval]
    rw [eval_foldr_add v l]

@[simp] theorem eval_sumTerm {ι : Type} [Fintype ι] (t : ι → ExpTerm α) (v : α → ℕ) :
    (sumTerm t).eval v = ∑ i, (t i).eval v := by
  rw [sumTerm, eval_foldr_add, List.map_map]
  exact Finset.sum_map_toList Finset.univ fun i => (t i).eval v

end ExpTerm

/-! ### Acceptance tests

Nested powers are the case a representation that does not really compose fails on, so the
layer is exercised on one before anything is built above it.
-/

/-- A nested power: `2 ^ (2 ^ x₀) = x₁` is exponential Diophantine, and hence Diophantine. -/
theorem expDioph_two_pow_two_pow {α : Type} (i j : α) :
    ExpDioph {v : α → ℕ | 2 ^ (2 ^ v i) = v j} :=
  ExpDioph.of_eq (s := .pow (.const 2) (.pow (.const 2) (.var i))) (t := .var j)

theorem dioph_two_pow_two_pow {α : Type} (i j : α) :
    Dioph {v : α → ℕ | 2 ^ (2 ^ v i) = v j} :=
  (expDioph_two_pow_two_pow i j).dioph

/-- A term mixing every constructor, to check the induction covers them together. -/
theorem dioph_mixed {α : Type} (i j : α) :
    Dioph {v : α → ℕ | (v i ^ v j + v i * v j) / (v j % 3 + 1) = v i} :=
  (ExpDioph.of_eq
    (s := .div (.add (.pow (.var i) (.var j)) (.mul (.var i) (.var j)))
      (.add (.mod (.var j) (.const 3)) (.const 1)))
    (t := .var i)).dioph

end Hilbert10


/- Source: Hilbert10.Internal.TupleCoding, Hilbert10 v2.3.0, Apache-2.0. -/
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/

/-!
# Coding a finite tuple as one natural number

Issue #23, second part, and nothing more: a machine consumes one natural number, while an
`n`-ary predicate receives a `Fin n → ℕ`. Bridging that needs an encoding which is at once
computable to invert and Diophantine to impose.

## Why it is written out rather than imported

`Primcodable (Fin n → ℕ)` already provides an encoding, but an opaque one: its graph is not
known to be Diophantine, and assuming it were would beg the question. The temptation to reach
for "`Dioph` is closed under computable preimages" is worse — that statement *is* DPRM, so using
it here would be circular. So the encoding is an explicit right-associated `Nat.pair`, whose
graph is Diophantine because `Nat.pair` is piecewise polynomial.

Only two properties are needed, and they point in opposite directions:

* `tupleDecode_tupleCode` with `computable_tupleDecode` — the decoder is computable, which is
  what transports a recursively enumerable predicate on tuples to one on `ℕ`;
* `expDioph_tupleCode_graph` — the encoder's graph is exponential Diophantine, which is what
  transports the resulting Diophantine condition back to tuples.

This is deliberately not a coded-sequence library: there is no lookup, no length, no
concatenation, and `n` is fixed in every statement.

## Main results

* `Hilbert10.tupleDecode_tupleCode`, `Hilbert10.computable_tupleDecode`
* `Hilbert10.expDioph_tupleCode_graph`
-/

namespace Hilbert10

variable {α : Type}

/-! ### The encoding -/

/-- A tuple as one number, pairing to the right. -/
def tupleCode : {n : ℕ} → (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, v => Nat.pair (v 0) (tupleCode fun i => v i.succ)

/-- Drop the first `i` components of a code. -/
def tupleDrop : ℕ → ℕ → ℕ
  | 0, z => z
  | i + 1, z => tupleDrop i z.unpair.2

/-- The decoder: component `i` is the first half of what is left after dropping `i`. -/
def tupleDecode (n : ℕ) (z : ℕ) : Fin n → ℕ := fun i => (tupleDrop i z).unpair.1

@[simp] theorem tupleCode_zero (v : Fin 0 → ℕ) : tupleCode v = 0 := rfl

theorem tupleCode_succ {n : ℕ} (v : Fin (n + 1) → ℕ) :
    tupleCode v = Nat.pair (v 0) (tupleCode fun i => v i.succ) := rfl

/-- **The round trip.** -/
theorem tupleDecode_tupleCode : ∀ {n : ℕ} (v : Fin n → ℕ), tupleDecode n (tupleCode v) = v
  | 0, v => funext fun i => i.elim0
  | n + 1, v => by
    funext i
    refine Fin.cases ?_ ?_ i
    · change (tupleDrop 0 (tupleCode v)).unpair.1 = v 0
      rw [tupleCode_succ]
      simp [tupleDrop]
    · intro j
      change (tupleDrop ((j : ℕ) + 1) (tupleCode v)).unpair.1 = v j.succ
      rw [tupleCode_succ]
      have : tupleDrop ((j : ℕ) + 1) (Nat.pair (v 0) (tupleCode fun i => v i.succ))
          = tupleDrop (j : ℕ) (tupleCode fun i => v i.succ) := by
        simp [tupleDrop]
      rw [this]
      exact congrFun (tupleDecode_tupleCode (fun i => v i.succ)) j

/-! ### The decoder is computable -/

theorem computable_tupleDrop (i : ℕ) : Computable (tupleDrop i) := by
  induction i with
  | zero => exact Computable.id
  | succ i ih =>
    have h : Computable fun z : ℕ => z.unpair.2 :=
      Computable.snd.comp (Primrec.unpair.to_comp)
    exact (ih.comp h).of_eq fun z => rfl

/-- The decoder at a fixed arity is computable. Transferred through the `List.Vector`
equivalence that `Primcodable (Fin n → ℕ)` is built from. -/
theorem computable_tupleDecode (n : ℕ) : Computable (tupleDecode n) := by
  have h1 : Computable fun z : ℕ =>
      List.Vector.ofFn (fun i : Fin n => (tupleDrop i z).unpair.1) :=
    Computable.vector_ofFn fun i => Computable.fst.comp
      (Primrec.unpair.to_comp.comp (computable_tupleDrop i))
  have h2 := (Primrec.of_equiv_symm (e := (Equiv.vectorEquivFin ℕ n).symm)).to_comp.comp h1
  refine h2.of_eq fun z => ?_
  funext i
  simp [Equiv.vectorEquivFin, tupleDecode]

/-! ### The encoder's graph is exponential Diophantine -/

/-- `Nat.pair` is piecewise polynomial, so its graph is a union of two polynomial conditions. -/
theorem expDioph_pair (a b c : ExpTerm α) :
    ExpDioph {v : α → ℕ | Nat.pair (a.eval v) (b.eval v) = c.eval v} := by
  refine (ExpDioph.or
    (ExpDioph.and (ExpDioph.of_lt (s := a) (t := b))
      (ExpDioph.of_eq (s := c) (t := .add (.mul b b) a)))
    (ExpDioph.and (ExpDioph.of_le (s := b) (t := a))
      (ExpDioph.of_eq (s := c) (t := .add (.add (.mul a a) a) b)))).congr fun v => ?_
  simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_setOf_eq, ExpTerm.eval, Nat.pair]
  by_cases h : a.eval v < b.eval v
  · rw [if_pos h]
    constructor
    · rintro (⟨-, hc⟩ | ⟨hle, -⟩)
      · exact hc.symm
      · omega
    · intro hc
      exact Or.inl ⟨h, hc.symm⟩
  · rw [if_neg h]
    constructor
    · rintro (⟨hlt, -⟩ | ⟨-, hc⟩)
      · omega
      · exact hc.symm
    · intro hc
      exact Or.inr ⟨by omega, hc.symm⟩

/-- **The encoder's graph.** The tuple sits on `Fin n` variables and its code on the extra one;
the induction adds one existential per component, which is `finite existential composition` and
not a quantifier over anything the problem supplies. -/
theorem expDioph_tupleCode_graph :
    ∀ n : ℕ, ExpDioph {u : (Fin n ⊕ Unit) → ℕ |
      tupleCode (fun i => u (.inl i)) = u (.inr ())}
  | 0 => by
    refine (ExpDioph.of_eq (s := .const 0) (t := .var (.inr ()))).congr fun u => ?_
    simp [Set.mem_setOf_eq, ExpTerm.eval]
  | n + 1 => by
    -- `f` places the induction hypothesis' variables inside the larger block
    let f : Fin n ⊕ Unit → (Fin (n + 1) ⊕ Unit) ⊕ Unit :=
      Sum.elim (fun i => .inl (.inl i.succ)) (fun _ => .inr ())
    refine (ExpDioph.congr (ExpDioph.ex (ExpDioph.and
      (ExpDioph.reindex (expDioph_tupleCode_graph n) f)
      (expDioph_pair (.var (.inl (.inl 0))) (.var (.inr ())) (.var (.inl (.inr ()))))))
      fun u => ?_)
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Function.comp, ExpTerm.eval, f,
      Sum.elim_inl, Sum.elim_inr, tupleCode_succ]
    constructor
    · rintro ⟨w, h1, h2⟩
      rw [← h2, h1]
    · intro h
      exact ⟨fun _ => tupleCode (fun i : Fin n => u (.inl i.succ)), rfl, by rw [← h]⟩

end Hilbert10


/- Source: Hilbert10.Internal.ConfigCoding, Hilbert10 v2.3.0, Apache-2.0. -/
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/

/-!
# Configurations as numbers, and one step as arithmetic

Issue #45, the first child of #21. A configuration of a `k`-register machine becomes a single
natural number written in base `2 ^ w`:

```
digit 0     = pc
digit i + 1 = register i
```

and one step of a *fixed* program becomes a relation between two such numbers.

## What is deliberately absent

There is no encoding of `Instr` or of `Program`, no universal interpreter, and no computable
lookup into an encoded program. #20's endpoint is `exists_machine_graph`, so the program is
obtained by existential elimination and is fixed from then on; its instruction list is finite,
and `EncodedStep` is a finite disjunction over it, built nonuniformly by recursion on the list.
An encoding of the program itself would be a universal machine, which nothing here needs.

## Total, permissive semantics

`configField` and `setField` are total: every natural number has fields, and every field can be
overwritten. Bounds are not part of the definitions but hypotheses on the theorems, saying when
a number *represents* the configuration one has in mind. This is the same discipline as
`Function.extend` in `CleanScratch`: no partiality, no well-formedness predicate threaded
through every statement.

## Composition with `BlockPacking`

`FitsConfig` gives `configCode w c < (2 ^ w) ^ (k + 1) = 2 ^ (w * (k + 1))`, so a run of these
configurations packs into `BlockPacking`'s already-proved one-guard-bit layout at data width
`w * (k + 1)`. That is what #47 and #48 consume; choosing `w` large enough is #46's job.

## Main definitions

* `RegisterMachine.configField`, `setField` — reading and writing one base-`2 ^ w` field
* `RegisterMachine.configCode`, `FitsConfig` — a configuration as a number, and when it fits
* `RegisterMachine.decodeConfig` — and back, totally
* `RegisterMachine.EncodedStep` — one step of a fixed program, as a relation on codes

## Main results

* `RegisterMachine.field_configCode_zero`, `field_configCode_succ` — the fields of a code
* `RegisterMachine.configCode_lt`, `configCode_injective`
* `RegisterMachine.encodedStep_iff` — the headline: for an in-range fitting configuration,
  `EncodedStep` holds of exactly one successor, and it is the code of `step P c`
* `RegisterMachine.configCode_decodeConfig`, `decodeConfig_configCode` — the inverse pair
* `RegisterMachine.decodeConfig_step_of_encodedStep` — the decoded step relation, needing only
  a bound on the *predecessor*; this is why #48 does no carry reasoning
-/

namespace Hilbert10

namespace RegisterMachine

variable {k : ℕ}

/-! ### Reading a field

`configField w code i` is digit `i` of `code` in base `2 ^ w`. Total: no bounds are assumed. -/

/-- Digit `i` of `code`, reading `code` in base `2 ^ w`. -/
def configField (w code i : ℕ) : ℕ := code / (2 ^ w) ^ i % 2 ^ w

theorem configField_zero (w x : ℕ) : configField w x 0 = x % 2 ^ w := by
  simp [configField]

theorem configField_succ (w x i : ℕ) : configField w x (i + 1) = configField w (x / 2 ^ w) i := by
  rw [configField, configField, Nat.div_div_eq_div_mul,
    show (2 ^ w) ^ (i + 1) = 2 ^ w * (2 ^ w) ^ i by ring]

theorem configField_lt (w x i : ℕ) : configField w x i < 2 ^ w :=
  Nat.mod_lt _ (Nat.two_pow_pos w)

/-- Fields below `i` depend only on `code % (2 ^ w) ^ i`. -/
theorem configField_of_mod {w x i j : ℕ} (hj : j < i) :
    configField w (x % (2 ^ w) ^ i) j = configField w x j := by
  have key : ∀ y : ℕ, configField w y j = y % (2 ^ w) ^ (j + 1) / (2 ^ w) ^ j := by
    intro y
    rw [configField, show (2 ^ w) ^ (j + 1) = (2 ^ w) ^ j * 2 ^ w by ring,
      Nat.mod_mul_right_div_self]
  rw [key, key, Nat.mod_mod_of_dvd _ (pow_dvd_pow _ hj)]

/-- Fields above `i` depend only on `code / (2 ^ w) ^ (i + 1)`. -/
theorem configField_div {w x i j : ℕ} (h : i < j) :
    configField w (x / (2 ^ w) ^ (i + 1)) (j - (i + 1)) = configField w x j := by
  rw [configField, configField, Nat.div_div_eq_div_mul, ← pow_add,
    show i + 1 + (j - (i + 1)) = j by omega]

/-! ### Writing a field -/

/-- Overwrite digit `i` of `code` with `value`, in base `2 ^ w`. Total: the low part is kept,
the old digit dropped, and the high part shifted back into place. -/
def setField (w code i value : ℕ) : ℕ :=
  code % (2 ^ w) ^ i + value * (2 ^ w) ^ i + code / (2 ^ w) ^ (i + 1) * (2 ^ w) ^ (i + 1)

/-- `setField` regrouped so that everything above digit `i` is a single multiple of
`(2 ^ w) ^ i`. Every lemma below is a division or a modulus applied to this form. -/
theorem setField_eq (w code i value : ℕ) :
    setField w code i value
      = code % (2 ^ w) ^ i + (value + code / (2 ^ w) ^ (i + 1) * 2 ^ w) * (2 ^ w) ^ i := by
  rw [setField, show (2 ^ w) ^ (i + 1) = (2 ^ w) ^ i * 2 ^ w by ring]
  ring

theorem setField_mod (w code i value : ℕ) :
    setField w code i value % (2 ^ w) ^ i = code % (2 ^ w) ^ i := by
  rw [setField_eq, Nat.add_mul_mod_self_right, Nat.mod_mod_of_dvd _ dvd_rfl]

/-- The written value is bounded, so the high part is untouched. -/
theorem setField_div {w code i value : ℕ} (hv : value < 2 ^ w) :
    setField w code i value / (2 ^ w) ^ (i + 1) = code / (2 ^ w) ^ (i + 1) := by
  have hlow : code % (2 ^ w) ^ i + value * (2 ^ w) ^ i < (2 ^ w) ^ (i + 1) := by
    calc code % (2 ^ w) ^ i + value * (2 ^ w) ^ i
        < (2 ^ w) ^ i + value * (2 ^ w) ^ i :=
          by have := Nat.mod_lt code (y := (2 ^ w) ^ i) (pow_pos (Nat.two_pow_pos w) i); omega
      _ = (value + 1) * (2 ^ w) ^ i := by ring
      _ ≤ 2 ^ w * (2 ^ w) ^ i := Nat.mul_le_mul_right _ hv
      _ = (2 ^ w) ^ (i + 1) := by ring
  rw [show setField w code i value
      = code % (2 ^ w) ^ i + value * (2 ^ w) ^ i
        + code / (2 ^ w) ^ (i + 1) * (2 ^ w) ^ (i + 1) from rfl,
    Nat.add_mul_div_right _ _ (pow_pos (Nat.two_pow_pos w) (i + 1)), Nat.div_eq_of_lt hlow,
    Nat.zero_add]

/-- **Read after write.** -/
theorem configField_setField_self {w code i value : ℕ} (hv : value < 2 ^ w) :
    configField w (setField w code i value) i = value := by
  rw [configField, setField_eq,
    Nat.add_mul_div_right _ _ (pow_pos (Nat.two_pow_pos w) i),
    Nat.div_eq_of_lt (Nat.mod_lt code (y := (2 ^ w) ^ i) (pow_pos (Nat.two_pow_pos w) i)),
    Nat.zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]

/-- **Read another field.** -/
theorem configField_setField_of_ne {w code i value j : ℕ} (hv : value < 2 ^ w) (hj : j ≠ i) :
    configField w (setField w code i value) j = configField w code j := by
  rcases Nat.lt_or_ge j i with h | h
  · rw [← configField_of_mod h, setField_mod, configField_of_mod h]
  · have h : i < j := by omega
    rw [← configField_div h, setField_div hv, configField_div h]

/-- Writing a field inside range keeps the number inside range. -/
theorem setField_lt {w n code i value : ℕ} (hc : code < (2 ^ w) ^ n) (hi : i < n)
    (hv : value < 2 ^ w) : setField w code i value < (2 ^ w) ^ n := by
  have hlow : code % (2 ^ w) ^ i + value * (2 ^ w) ^ i < (2 ^ w) ^ (i + 1) := by
    calc code % (2 ^ w) ^ i + value * (2 ^ w) ^ i
        < (2 ^ w) ^ i + value * (2 ^ w) ^ i :=
          by have := Nat.mod_lt code (y := (2 ^ w) ^ i) (pow_pos (Nat.two_pow_pos w) i); omega
      _ = (value + 1) * (2 ^ w) ^ i := by ring
      _ ≤ 2 ^ w * (2 ^ w) ^ i := Nat.mul_le_mul_right _ hv
      _ = (2 ^ w) ^ (i + 1) := by ring
  have hhigh : code / (2 ^ w) ^ (i + 1) < (2 ^ w) ^ (n - (i + 1)) := by
    refine Nat.div_lt_of_lt_mul ?_
    calc code < (2 ^ w) ^ n := hc
      _ = (2 ^ w) ^ (i + 1) * (2 ^ w) ^ (n - (i + 1)) := by
          rw [← pow_add]; congr 1; omega
  calc setField w code i value
      = code % (2 ^ w) ^ i + value * (2 ^ w) ^ i
        + code / (2 ^ w) ^ (i + 1) * (2 ^ w) ^ (i + 1) := rfl
    _ < (2 ^ w) ^ (i + 1) + code / (2 ^ w) ^ (i + 1) * (2 ^ w) ^ (i + 1) := by omega
    _ = (code / (2 ^ w) ^ (i + 1) + 1) * (2 ^ w) ^ (i + 1) := by ring
    _ ≤ (2 ^ w) ^ (n - (i + 1)) * (2 ^ w) ^ (i + 1) := Nat.mul_le_mul_right _ hhigh
    _ = (2 ^ w) ^ n := by rw [← pow_add]; congr 1; omega

/-! ### Codes of field vectors -/

/-- The base-`2 ^ w` code of a field vector: `f i` in place `i`. -/
def fieldsCode (w : ℕ) : {n : ℕ} → (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, f => f 0 + 2 ^ w * fieldsCode w (f ∘ Fin.succ)

theorem fieldsCode_succ (w n : ℕ) (f : Fin (n + 1) → ℕ) :
    fieldsCode w f = f 0 + 2 ^ w * fieldsCode w (f ∘ Fin.succ) := rfl

theorem fieldsCode_lt {w : ℕ} : ∀ {n : ℕ} {f : Fin n → ℕ}, (∀ i, f i < 2 ^ w) →
    fieldsCode w f < (2 ^ w) ^ n := by
  intro n
  induction n with
  | zero => intro f _; simp [fieldsCode]
  | succ n ih =>
    intro f hf
    have hrest : fieldsCode w (f ∘ Fin.succ) < (2 ^ w) ^ n := ih fun i => hf i.succ
    calc fieldsCode w f = f 0 + 2 ^ w * fieldsCode w (f ∘ Fin.succ) := rfl
      _ < 2 ^ w + 2 ^ w * fieldsCode w (f ∘ Fin.succ) := by have := hf 0; omega
      _ = 2 ^ w * (fieldsCode w (f ∘ Fin.succ) + 1) := by ring
      _ ≤ 2 ^ w * (2 ^ w) ^ n := Nat.mul_le_mul_left _ hrest
      _ = (2 ^ w) ^ (n + 1) := by ring

@[simp] theorem fieldsCode_const_zero (w : ℕ) : ∀ {n : ℕ}, fieldsCode w (fun _ : Fin n => 0) = 0
  | 0 => rfl
  | n + 1 => by
    rw [fieldsCode_succ, show ((fun _ : Fin (n + 1) => 0) ∘ Fin.succ) = fun _ : Fin n => 0 from rfl,
      fieldsCode_const_zero w]
    simp

theorem field_fieldsCode {w : ℕ} : ∀ {n : ℕ} {f : Fin n → ℕ}, (∀ i, f i < 2 ^ w) →
    ∀ i : Fin n, configField w (fieldsCode w f) i = f i := by
  intro n
  induction n with
  | zero => intro f _ i; exact i.elim0
  | succ n ih =>
    intro f hf i
    refine Fin.cases ?_ ?_ i
    · rw [show ((0 : Fin (n + 1)) : ℕ) = 0 from rfl, fieldsCode_succ, configField_zero,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0)]
    · intro j
      rw [Fin.val_succ, configField_succ, fieldsCode_succ,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos w), Nat.div_eq_of_lt (hf 0), Nat.zero_add]
      exact ih (fun i => hf i.succ) j

/-- Every number below `(2 ^ w) ^ n` is the code of its own first `n` fields. -/
theorem fieldsCode_configField {w : ℕ} : ∀ {n z : ℕ}, z < (2 ^ w) ^ n →
    fieldsCode w (fun i : Fin n => configField w z i) = z := by
  intro n
  induction n with
  | zero => intro z hz; simp only [pow_zero] at hz; simpa [fieldsCode] using (by omega : 0 = z)
  | succ n ih =>
    intro z hz
    have hz' : z / 2 ^ w < (2 ^ w) ^ n := by
      refine Nat.div_lt_of_lt_mul ?_
      calc z < (2 ^ w) ^ (n + 1) := hz
        _ = 2 ^ w * (2 ^ w) ^ n := by ring
    rw [fieldsCode_succ,
      show ((fun i : Fin (n + 1) => configField w z i) ∘ Fin.succ)
          = fun i : Fin n => configField w (z / 2 ^ w) i from by
        funext i; simp only [Function.comp_apply, Fin.val_succ]; exact configField_succ w z i,
      ih hz', show ((0 : Fin (n + 1)) : ℕ) = 0 from rfl, configField_zero]
    exact Nat.mod_add_div z (2 ^ w)

/-- Two numbers below `(2 ^ w) ^ n` with the same first `n` fields are equal. This is the
extensionality principle every `configCode` computation below goes through. -/
theorem eq_of_configField_eq {w n x y : ℕ} (hx : x < (2 ^ w) ^ n) (hy : y < (2 ^ w) ^ n)
    (h : ∀ i < n, configField w x i = configField w y i) : x = y := by
  rw [← fieldsCode_configField hx, ← fieldsCode_configField hy]
  exact congrArg _ (funext fun i => h i i.isLt)

/-! ### Configurations -/

/-- A configuration as a number: the program counter in digit `0`, register `i` in digit
`i + 1`, base `2 ^ w`. -/
def configCode (w : ℕ) (c : Config k) : ℕ := fieldsCode w (@Fin.cons k (fun _ => ℕ) c.pc c.regs)

/-- `c` fits in width `w` when its program counter and every register are below `2 ^ w`. -/
def FitsConfig (w : ℕ) (c : Config k) : Prop := c.pc < 2 ^ w ∧ ∀ r, c.regs r < 2 ^ w

theorem configFields_lt {w : ℕ} {c : Config k} (h : FitsConfig w c) :
    ∀ i : Fin (k + 1), @Fin.cons k (fun _ => ℕ) c.pc c.regs i < 2 ^ w := by
  intro i
  refine Fin.cases ?_ ?_ i
  · simpa using h.1
  · intro r; simpa using h.2 r

theorem field_configCode_zero {w : ℕ} {c : Config k} (h : FitsConfig w c) :
    configField w (configCode w c) 0 = c.pc := by
  have := field_fieldsCode (configFields_lt h) 0
  simpa [configCode] using this

theorem field_configCode_succ {w : ℕ} {c : Config k} (h : FitsConfig w c) (r : Fin k) :
    configField w (configCode w c) ((r : ℕ) + 1) = c.regs r := by
  have := field_fieldsCode (configFields_lt h) r.succ
  simpa [configCode] using this

theorem configCode_lt {w : ℕ} {c : Config k} (h : FitsConfig w c) :
    configCode w c < (2 ^ w) ^ (k + 1) :=
  fieldsCode_lt (configFields_lt h)

/-- The bound in the shape `BlockPacking` wants: a configuration is a datum of width
`w * (k + 1)`. -/
theorem configCode_lt_two_pow {w : ℕ} {c : Config k} (h : FitsConfig w c) :
    configCode w c < 2 ^ (w * (k + 1)) := by
  rw [pow_mul]; exact configCode_lt h

theorem configCode_injective {w : ℕ} {c₁ c₂ : Config k} (h₁ : FitsConfig w c₁)
    (h₂ : FitsConfig w c₂) (h : configCode w c₁ = configCode w c₂) : c₁ = c₂ := by
  have hpc : c₁.pc = c₂.pc := by
    rw [← field_configCode_zero h₁, ← field_configCode_zero h₂, h]
  have hregs : c₁.regs = c₂.regs := by
    funext r
    rw [← field_configCode_succ h₁ r, ← field_configCode_succ h₂ r, h]
  obtain ⟨p₁, r₁⟩ := c₁
  obtain ⟨p₂, r₂⟩ := c₂
  simp only [Config.mk.injEq]
  exact ⟨hpc, hregs⟩

/-- The exhaustive partition of a field index: the program counter, or one register. -/
theorem index_cases {i : ℕ} (hi : i < k + 1) : i = 0 ∨ ∃ r : Fin k, (r : ℕ) + 1 = i := by
  cases i with
  | zero => exact Or.inl rfl
  | succ n => exact Or.inr ⟨⟨n, by omega⟩, rfl⟩

/-- Jumping: writing the program counter field is exactly the code of the jumped-to
configuration. -/
theorem configCode_setPc {w : ℕ} {c : Config k} (h : FitsConfig w c) {j : ℕ} (hj : j < 2 ^ w) :
    configCode w (⟨j, c.regs⟩ : Config k) = setField w (configCode w c) 0 j := by
  have hfit : FitsConfig w (⟨j, c.regs⟩ : Config k) := ⟨hj, h.2⟩
  refine eq_of_configField_eq (configCode_lt hfit)
    (setField_lt (configCode_lt h) (Nat.succ_pos k) hj) ?_
  intro i hi
  rcases index_cases hi with rfl | ⟨r, rfl⟩
  · rw [field_configCode_zero hfit, configField_setField_self hj]
  · rw [field_configCode_succ hfit r, configField_setField_of_ne hj (by omega),
      field_configCode_succ h r]

/-- Jumping and updating one register at once. Both machine instructions have this shape, and
this is the only place `configCode` is computed field by field. -/
theorem configCode_update {w : ℕ} {c : Config k} (h : FitsConfig w c) {j : ℕ} (hj : j < 2 ^ w)
    (r : Fin k) {v : ℕ} (hv : v < 2 ^ w) :
    configCode w (⟨j, Function.update c.regs r v⟩ : Config k)
      = setField w (setField w (configCode w c) 0 j) ((r : ℕ) + 1) v := by
  have hfit : FitsConfig w (⟨j, Function.update c.regs r v⟩ : Config k) := by
    refine ⟨hj, fun s => ?_⟩
    rcases eq_or_ne s r with rfl | hs
    · simpa using hv
    · simpa [Function.update_of_ne hs] using h.2 s
  have hr : (r : ℕ) + 1 < k + 1 := by have := r.isLt; omega
  refine eq_of_configField_eq (configCode_lt hfit)
    (setField_lt (setField_lt (configCode_lt h) (Nat.succ_pos k) hj) hr hv) ?_
  intro i hi
  rcases index_cases hi with rfl | ⟨s, rfl⟩
  · rw [field_configCode_zero hfit, configField_setField_of_ne hv (by omega),
      configField_setField_self hj]
  · rw [field_configCode_succ hfit s]
    rcases eq_or_ne s r with rfl | hs
    · rw [configField_setField_self hv]
      simp
    · have hsr : (s : ℕ) ≠ (r : ℕ) := fun hh => hs (Fin.ext hh)
      rw [configField_setField_of_ne hv (by omega), configField_setField_of_ne hj (by omega),
        field_configCode_succ h s]
      simp [Function.update_of_ne hs]

/-! ### Decoding

The inverse of `configCode`, total like everything else here. #48 runs it on every block of a
packed run, so it must not carry a fitting hypothesis. -/

/-- The configuration a number codes, read field by field. -/
def decodeConfig (w z : ℕ) : Config k :=
  ⟨configField w z 0, fun r => configField w z ((r : ℕ) + 1)⟩

/-- Unconditional: every extracted field is a remainder modulo `2 ^ w`. -/
theorem fits_decodeConfig {w z : ℕ} : FitsConfig w (decodeConfig (k := k) w z) :=
  ⟨configField_lt w z 0, fun r => configField_lt w z ((r : ℕ) + 1)⟩

theorem configCode_decodeConfig {w z : ℕ} (hz : z < 2 ^ (w * (k + 1))) :
    configCode w (decodeConfig (k := k) w z) = z := by
  rw [pow_mul] at hz
  rw [configCode,
    show @Fin.cons k (fun _ => ℕ) (decodeConfig (k := k) w z).pc (decodeConfig (k := k) w z).regs
        = fun i : Fin (k + 1) => configField w z i from by
      funext i
      refine Fin.cases ?_ ?_ i
      · rfl
      · intro r; rw [Fin.cons_succ, Fin.val_succ]; rfl]
  exact fieldsCode_configField hz

theorem decodeConfig_configCode {w : ℕ} {c : Config k} (hc : FitsConfig w c) :
    decodeConfig w (configCode w c) = c := by
  obtain ⟨p, r⟩ := c
  simp only [decodeConfig, Config.mk.injEq]
  exact ⟨field_configCode_zero hc, funext fun s => field_configCode_succ hc s⟩

/-! ### One step, as a relation on codes

The program is *fixed*. `EncodedStep` is a finite disjunction over its instruction list, built by
recursion on that list: nothing here encodes a program or looks an instruction up. -/

/-- The encoded effect of the single instruction `I` sitting at index `p`. The first conjunct
pins the program counter, which is what makes the disjunction below exclusive. -/
def Instr.EncodedStep (w p : ℕ) : Instr k → ℕ → ℕ → Prop
  | .inc r j => fun b a =>
      configField w b 0 = p ∧ j < 2 ^ w ∧ configField w b ((r : ℕ) + 1) + 1 < 2 ^ w ∧
        a = setField w (setField w b 0 j) ((r : ℕ) + 1) (configField w b ((r : ℕ) + 1) + 1)
  | .dec r jpos jzero => fun b a =>
      configField w b 0 = p ∧
        ((configField w b ((r : ℕ) + 1) = 0 ∧ jzero < 2 ^ w ∧ a = setField w b 0 jzero) ∨
          (0 < configField w b ((r : ℕ) + 1) ∧ jpos < 2 ^ w ∧
            a = setField w (setField w b 0 jpos) ((r : ℕ) + 1)
              (configField w b ((r : ℕ) + 1) - 1)))

/-- The disjunction over a suffix of the program whose first instruction sits at index `p`. -/
def encodedStepFrom (w : ℕ) : ℕ → Program k → ℕ → ℕ → Prop
  | _, [], _, _ => False
  | p, I :: rest, b, a => I.EncodedStep w p b a ∨ encodedStepFrom w (p + 1) rest b a

/-- **One step of a fixed program, as a relation between two codes.** -/
def EncodedStep (P : Program k) (w b a : ℕ) : Prop := encodedStepFrom w 0 P b a

/-- The disjunction, read as a bounded existential over instruction indices. -/
theorem encodedStepFrom_iff (w : ℕ) : ∀ (L : Program k) (p b a : ℕ),
    encodedStepFrom w p L b a ↔ ∃ q, ∃ _ : q < L.length, (L[q]).EncodedStep w (p + q) b a := by
  intro L
  induction L with
  | nil => intro p b a; simp [encodedStepFrom]
  | cons I rest ih =>
    intro p b a
    rw [show encodedStepFrom w p (I :: rest) b a
        = (I.EncodedStep w p b a ∨ encodedStepFrom w (p + 1) rest b a) from rfl, ih]
    constructor
    · rintro (hI | ⟨q, hq, hstep⟩)
      · exact ⟨0, by simp, by simpa using hI⟩
      · exact ⟨q + 1, by simpa using hq, by simpa [Nat.add_assoc, Nat.add_comm 1 q] using hstep⟩
    · rintro ⟨q, hq, hstep⟩
      cases q with
      | zero => exact Or.inl (by simpa using hstep)
      | succ q =>
        refine Or.inr ⟨q, by simpa using hq, ?_⟩
        simpa [Nat.add_assoc, Nat.add_comm 1 q] using hstep

theorem encodedStep_iff_exists {P : Program k} {w b a : ℕ} :
    EncodedStep P w b a ↔ ∃ q, ∃ _ : q < P.length, (P[q]).EncodedStep w q b a := by
  rw [EncodedStep]
  simpa using encodedStepFrom_iff w P 0 b a

/-- The instruction at the current program counter, encoded, is satisfied by exactly the code of
the successor configuration — and only when that successor fits. -/
theorem instr_encodedStep_iff {P : Program k} {w : ℕ} {c : Config k} {z : ℕ}
    (hc : FitsConfig w c) (hpc : c.pc < P.length) :
    (P[c.pc]'hpc).EncodedStep w c.pc (configCode w c) z ↔
      FitsConfig w (step P c) ∧ z = configCode w (step P c) := by
  have hstep : step P c = (P[c.pc]'hpc).exec c.regs :=
    step_of_getElem? (List.getElem?_eq_getElem hpc)
  have hpc0 : configField w (configCode w c) 0 = c.pc := field_configCode_zero hc
  rcases hI : (P[c.pc]'hpc) with ⟨r, j⟩ | ⟨r, jpos, jzero⟩
  · -- `inc r j`
    have hexec : step P c = ⟨j, Function.update c.regs r (c.regs r + 1)⟩ := by
      rw [hstep, hI]; rfl
    have hreg : configField w (configCode w c) ((r : ℕ) + 1) = c.regs r :=
      field_configCode_succ hc r
    have hE : Instr.EncodedStep w c.pc (Instr.inc r j) (configCode w c) z ↔
        (j < 2 ^ w ∧ c.regs r + 1 < 2 ^ w ∧
          z = setField w (setField w (configCode w c) 0 j) ((r : ℕ) + 1) (c.regs r + 1)) := by
      rw [show Instr.EncodedStep w c.pc (Instr.inc r j) (configCode w c) z
          = (configField w (configCode w c) 0 = c.pc ∧ j < 2 ^ w ∧
              configField w (configCode w c) ((r : ℕ) + 1) + 1 < 2 ^ w ∧
              z = setField w (setField w (configCode w c) 0 j) ((r : ℕ) + 1)
                (configField w (configCode w c) ((r : ℕ) + 1) + 1)) from rfl, hreg]
      exact and_iff_right hpc0
    rw [hE, hexec]
    constructor
    · rintro ⟨hj, hv, hz⟩
      refine ⟨⟨hj, fun s => ?_⟩, by rw [hz, configCode_update hc hj r hv]⟩
      rcases eq_or_ne s r with rfl | hs
      · simpa using hv
      · simpa [Function.update_of_ne hs] using hc.2 s
    · rintro ⟨hfit, hz⟩
      have hj : j < 2 ^ w := hfit.1
      have hv : c.regs r + 1 < 2 ^ w := by simpa using hfit.2 r
      exact ⟨hj, hv, by rw [hz, configCode_update hc hj r hv]⟩
  · -- `dec r jpos jzero`
    have hreg : configField w (configCode w c) ((r : ℕ) + 1) = c.regs r :=
      field_configCode_succ hc r
    have hE : Instr.EncodedStep w c.pc (Instr.dec r jpos jzero) (configCode w c) z ↔
        ((c.regs r = 0 ∧ jzero < 2 ^ w ∧ z = setField w (configCode w c) 0 jzero) ∨
          (0 < c.regs r ∧ jpos < 2 ^ w ∧
            z = setField w (setField w (configCode w c) 0 jpos) ((r : ℕ) + 1)
              (c.regs r - 1))) := by
      rw [show Instr.EncodedStep w c.pc (Instr.dec r jpos jzero) (configCode w c) z
          = (configField w (configCode w c) 0 = c.pc ∧
              ((configField w (configCode w c) ((r : ℕ) + 1) = 0 ∧ jzero < 2 ^ w ∧
                  z = setField w (configCode w c) 0 jzero) ∨
                (0 < configField w (configCode w c) ((r : ℕ) + 1) ∧ jpos < 2 ^ w ∧
                  z = setField w (setField w (configCode w c) 0 jpos) ((r : ℕ) + 1)
                    (configField w (configCode w c) ((r : ℕ) + 1) - 1)))) from rfl,
        hreg]
      exact and_iff_right hpc0
    rw [hE]
    rcases Nat.eq_zero_or_pos (c.regs r) with hz | hz
    · have hexec : step P c = ⟨jzero, c.regs⟩ := by rw [hstep, hI]; simp [Instr.exec, hz]
      rw [hexec]
      constructor
      · rintro (⟨-, hj, h⟩ | ⟨h, -, -⟩)
        · exact ⟨⟨hj, hc.2⟩, by rw [h, configCode_setPc hc hj]⟩
        · omega
      · rintro ⟨hfit, h⟩
        exact Or.inl ⟨hz, hfit.1, by rw [h, configCode_setPc hc hfit.1]⟩
    · have hexec : step P c = ⟨jpos, Function.update c.regs r (c.regs r - 1)⟩ := by
        rw [hstep, hI]; simp [Instr.exec, Nat.ne_of_gt hz]
      have hv : c.regs r - 1 < 2 ^ w := by have := hc.2 r; omega
      rw [hexec]
      constructor
      · rintro (⟨h, -, -⟩ | ⟨-, hj, h⟩)
        · omega
        · refine ⟨⟨hj, fun s => ?_⟩, by rw [h, configCode_update hc hj r hv]⟩
          rcases eq_or_ne s r with rfl | hs
          · simpa using hv
          · simpa [Function.update_of_ne hs] using hc.2 s
      · rintro ⟨hfit, h⟩
        exact Or.inr ⟨hz, hfit.1, by rw [h, configCode_update hc hfit.1 r hv]⟩

/-- **The headline theorem.** For an in-range configuration that fits, the encoded step relation
holds of exactly one number, and only when the real successor fits too.

The successor-fit conjunct is not decoration. `setField` is permissive, so an out-of-range
written value carries into the next field and the resulting code is still bounded: with `w = 2`,
`[inc 0 1, dec 1 2 2]` from `⟨0, ![3, 0]⟩` would encode `⟨1, ![4, 0]⟩` as `17`, whose digits are
`(1, 0, 1)`, and the encoded run would then decrement the carried `1` and terminate at `0` where
the machine terminates at `4`. Every code stays below the bound throughout, so no outer block
constraint catches it. The per-instruction bound conjuncts are what rule it out, and #48 needs
them because the successor-fit hypothesis is not available during soundness.

Only in-range configurations get a case. `Accepts` never steps its terminal configuration, so
there is no out-of-range branch to add — and adding one would cost a disequality guard in every
disjunct downstream. -/
theorem encodedStep_iff {P : Program k} {w : ℕ} {c : Config k} {z : ℕ}
    (hc : FitsConfig w c) (hpc : c.pc < P.length) :
    EncodedStep P w (configCode w c) z ↔
      FitsConfig w (step P c) ∧ z = configCode w (step P c) := by
  rw [encodedStep_iff_exists]
  constructor
  · rintro ⟨q, hq, hstep⟩
    have hqc : q = c.pc := by
      rcases hI : (P[q]'hq) with ⟨r, j⟩ | ⟨r, jpos, jzero⟩ <;>
        · rw [hI] at hstep
          have := hstep.1
          rw [field_configCode_zero hc] at this
          omega
    subst hqc
    exact (instr_encodedStep_iff hc hpc).mp hstep
  · intro h
    exact ⟨c.pc, hpc, (instr_encodedStep_iff hc hpc).mpr h⟩

/-- Widening the field width preserves fitting. #46 chooses one width large enough for every
configuration of a run; this is what lets a per-configuration bound be promoted to it. -/
theorem FitsConfig.mono {w w' : ℕ} {c : Config k} (h : FitsConfig w c) (hw : w ≤ w') :
    FitsConfig w' c :=
  ⟨lt_of_lt_of_le h.1 (Nat.pow_le_pow_right (by norm_num) hw),
    fun r => lt_of_lt_of_le (h.2 r) (Nat.pow_le_pow_right (by norm_num) hw)⟩

/-- Soundness, in the form #48 uses: a related successor code *is* the code of the real
successor, and the real successor fits. No fit hypothesis about the successor is needed. -/
theorem eq_configCode_step_of_encodedStep {P : Program k} {w : ℕ} {c : Config k} {z : ℕ}
    (hc : FitsConfig w c) (hpc : c.pc < P.length) (h : EncodedStep P w (configCode w c) z) :
    FitsConfig w (step P c) ∧ z = configCode w (step P c) :=
  (encodedStep_iff hc hpc).mp h

/-- Completeness, in the form #47 uses: the intended successor is related. -/
theorem encodedStep_configCode {P : Program k} {w : ℕ} {c : Config k} (hc : FitsConfig w c)
    (hs : FitsConfig w (step P c)) (hpc : c.pc < P.length) :
    EncodedStep P w (configCode w c) (configCode w (step P c)) :=
  (encodedStep_iff hc hpc).mpr ⟨hs, rfl⟩

/-- Determinism. -/
theorem encodedStep_unique {P : Program k} {w : ℕ} {c : Config k} {z₁ z₂ : ℕ}
    (hc : FitsConfig w c) (hpc : c.pc < P.length)
    (h₁ : EncodedStep P w (configCode w c) z₁) (h₂ : EncodedStep P w (configCode w c) z₂) :
    z₁ = z₂ :=
  ((encodedStep_iff hc hpc).mp h₁).2.trans ((encodedStep_iff hc hpc).mp h₂).2.symm

/-- Nothing at all is related when the real successor overflows the width. This is the whole
content of the correction: an overflowing step is *unrepresentable* at that width rather than
represented wrongly, and #46's job is to choose a width where it never happens. -/
theorem not_encodedStep_of_not_fits {P : Program k} {w : ℕ} {c : Config k}
    (hc : FitsConfig w c) (hpc : c.pc < P.length) (hs : ¬ FitsConfig w (step P c)) (z : ℕ) :
    ¬ EncodedStep P w (configCode w c) z :=
  fun h => hs ((encodedStep_iff hc hpc).mp h).1

/-- The counterexample above, kept as a regression: at width `2` the machine's first step
overflows register `0`, and the strengthened relation has no successor for it. -/
example (z : ℕ) :
    ¬ EncodedStep ([.inc 0 1, .dec 1 2 2] : Program 2) 2
      (configCode 2 ⟨0, fun i : Fin 2 => if i = 0 then 3 else 0⟩) z := by
  refine not_encodedStep_of_not_fits ⟨by norm_num, fun r => ?_⟩ (by norm_num) (fun h => ?_) z
  · dsimp only; split <;> norm_num
  · have := h.2 0
    rw [show step ([.inc 0 1, .dec 1 2 2] : Program 2) ⟨0, fun i : Fin 2 => if i = 0 then 3 else 0⟩
        = ⟨1, Function.update (fun i : Fin 2 => if i = 0 then 3 else 0) 0 4⟩ from rfl] at this
    norm_num at this

/-! ### The seams #48 consumes

Both directions of the step relation, packaged so that all carry reasoning stays here. -/

/-- The program counter of a related code is in range. #48 needs this before it can apply
`encodedStep_iff`, and the relation already contains it: every disjunct pins the field. -/
theorem configField_zero_lt_of_encodedStep {P : Program k} {w b a : ℕ}
    (h : EncodedStep P w b a) : configField w b 0 < P.length := by
  obtain ⟨q, hq, hstep⟩ := encodedStep_iff_exists.mp h
  rcases hI : (P[q]'hq) with ⟨r, j⟩ | ⟨r, jpos, jzero⟩ <;>
    · rw [hI] at hstep
      rw [hstep.1]
      exact hq

/-- **Soundness of one step, decoded.** Only the bound on `b` is needed: the strengthened
`encodedStep_iff` already proves that the real successor fits and that `a` is its exact code. -/
theorem decodeConfig_step_of_encodedStep {P : Program k} {w b a : ℕ}
    (hb : b < 2 ^ (w * (k + 1))) (h : EncodedStep P w b a) :
    decodeConfig w a = step P (decodeConfig (k := k) w b) := by
  have hc : FitsConfig w (decodeConfig (k := k) w b) := fits_decodeConfig
  have hcode : configCode w (decodeConfig (k := k) w b) = b := configCode_decodeConfig hb
  have hpc : (decodeConfig (k := k) w b).pc < P.length :=
    configField_zero_lt_of_encodedStep h
  rw [← hcode] at h
  obtain ⟨hfit, ha⟩ := (encodedStep_iff hc hpc).mp h
  rw [ha, decodeConfig_configCode hfit]

end RegisterMachine

end Hilbert10


/- Source: Hilbert10.Internal.ConfigCodingDioph, Hilbert10 v2.3.0, Apache-2.0. -/
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/

/-!
# The encoded step relation is exponential Diophantine

The second half of #45. `ConfigCoding` proves that `EncodedStep` says exactly the right thing;
this file proves it is expressible.

The width is a *term*, not a numeral. Register values and run lengths grow with the input, so
`w` cannot be fixed in advance — choosing it is #46's job, and by then it has to be a variable of
the formula being built. Likewise `before` and `after` are arbitrary terms, because #49 instantiates
them with two block lookups into a single packed run.

Field indices, by contrast, *are* numerals: the program is fixed by the time this is used, so
each register index appearing in it is a concrete number.

## Main results

* `RegisterMachine.expDioph_encodedStep`
-/

namespace Hilbert10

namespace RegisterMachine

variable {α : Type} {k : ℕ}

/-! ### Terms for the field operations -/

/-- The base, `2 ^ w`, given a term for `w`. -/
def widthTerm (W : ExpTerm α) : ExpTerm α := .pow (.const 2) W

/-- Reading field `i`. -/
def fieldTerm (W t : ExpTerm α) (i : ℕ) : ExpTerm α :=
  .mod (.div t (.pow (widthTerm W) (.const i))) (widthTerm W)

@[simp] theorem eval_fieldTerm (W t : ExpTerm α) (i : ℕ) (v : α → ℕ) :
    (fieldTerm W t i).eval v = configField (W.eval v) (t.eval v) i := rfl

/-- Writing `u` into field `i`. -/
def setFieldTerm (W t : ExpTerm α) (i : ℕ) (u : ExpTerm α) : ExpTerm α :=
  .add (.add (.mod t (.pow (widthTerm W) (.const i))) (.mul u (.pow (widthTerm W) (.const i))))
    (.mul (.div t (.pow (widthTerm W) (.const (i + 1)))) (.pow (widthTerm W) (.const (i + 1))))

@[simp] theorem eval_setFieldTerm (W t : ExpTerm α) (i : ℕ) (u : ExpTerm α) (v : α → ℕ) :
    (setFieldTerm W t i u).eval v = setField (W.eval v) (t.eval v) i (u.eval v) := rfl

/-! ### Representability -/

/-- A single instruction's encoded effect is exponential Diophantine. -/
theorem expDioph_instrEncodedStep (W b a : ExpTerm α) (p : ℕ) (I : Instr k) :
    ExpDioph {v : α → ℕ | I.EncodedStep (W.eval v) p (b.eval v) (a.eval v)} := by
  cases I with
  | inc r j =>
    refine ExpDioph.congr
      (ExpDioph.and (ExpDioph.of_eq (s := fieldTerm W b 0) (t := .const p))
        (ExpDioph.and (ExpDioph.of_lt (s := .const j) (t := widthTerm W))
          (ExpDioph.and
            (ExpDioph.of_lt (s := .add (fieldTerm W b ((r : ℕ) + 1)) (.const 1))
              (t := widthTerm W))
            (ExpDioph.of_eq (s := a)
              (t := setFieldTerm W (setFieldTerm W b 0 (.const j)) ((r : ℕ) + 1)
                (.add (fieldTerm W b ((r : ℕ) + 1)) (.const 1))))))) ?_
    intro v
    simp [Instr.EncodedStep, ExpTerm.eval, widthTerm]
  | dec r jpos jzero =>
    refine ExpDioph.congr
      (ExpDioph.and (ExpDioph.of_eq (s := fieldTerm W b 0) (t := .const p))
        (ExpDioph.or
          (ExpDioph.and (ExpDioph.of_eq (s := fieldTerm W b ((r : ℕ) + 1)) (t := .const 0))
            (ExpDioph.and (ExpDioph.of_lt (s := .const jzero) (t := widthTerm W))
              (ExpDioph.of_eq (s := a) (t := setFieldTerm W b 0 (.const jzero)))))
          (ExpDioph.and (ExpDioph.of_lt (s := .const 0) (t := fieldTerm W b ((r : ℕ) + 1)))
            (ExpDioph.and (ExpDioph.of_lt (s := .const jpos) (t := widthTerm W))
              (ExpDioph.of_eq (s := a)
                (t := setFieldTerm W (setFieldTerm W b 0 (.const jpos)) ((r : ℕ) + 1)
                  (.sub (fieldTerm W b ((r : ℕ) + 1)) (.const 1)))))))) ?_
    intro v
    simp [Instr.EncodedStep, ExpTerm.eval, widthTerm]

/-- The disjunction over a suffix of the program. Recursion on the instruction list; each `::`
is one use of `ExpDioph.or`. -/
theorem expDioph_encodedStepFrom (W b a : ExpTerm α) : ∀ (L : Program k) (p : ℕ),
    ExpDioph {v : α → ℕ | encodedStepFrom (W.eval v) p L (b.eval v) (a.eval v)} := by
  intro L
  induction L with
  | nil =>
    intro p
    exact ExpDioph.congr ExpDioph.of_false fun v => by simp [encodedStepFrom]
  | cons I rest ih =>
    intro p
    refine ExpDioph.congr (ExpDioph.or (expDioph_instrEncodedStep W b a p I) (ih (p + 1))) ?_
    intro v
    simp [encodedStepFrom]

/-- **The step relation is exponential Diophantine**, hence Diophantine by `ExpDioph.dioph`.

The program is a fixed finite list, so this is a finite disjunction assembled nonuniformly —
no instruction is ever encoded, and no lookup is ever computed. -/
theorem expDioph_encodedStep (P : Program k) (W b a : ExpTerm α) :
    ExpDioph {v : α → ℕ | EncodedStep P (W.eval v) (b.eval v) (a.eval v)} :=
  expDioph_encodedStepFrom W b a P 0

theorem dioph_encodedStep (P : Program k) (W b a : ExpTerm α) :
    Dioph {v : α → ℕ | EncodedStep P (W.eval v) (b.eval v) (a.eval v)} :=
  (expDioph_encodedStep P W b a).dioph

end RegisterMachine

end Hilbert10


/- Source: Hilbert10.Internal.ForMathlib.ChooseDigit, Hilbert10 v2.3.0, Apache-2.0. -/
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/

/-!
# Binomial coefficients are base-`u` digits

The coefficient-extraction identity underlying #33: for a base large enough to hold every
coefficient, the binomial coefficients of `n` are literally the base-`u` digits of
`(u + 1) ^ n`.

```lean
n.choose k = ((2 ^ (n + 1) + 1) ^ n / (2 ^ (n + 1)) ^ k) % 2 ^ (n + 1)
```

Unconditional: for `k > n` the digit and the coefficient are both zero.

## Route

Mathlib's digits API does nearly all of it. The little-endian list `[n.choose 0, …, n.choose n]`
has base-`u` value `(u + 1) ^ n` by the binomial theorem; every entry is below `u` because
`n.choose k ≤ 2 ^ n < 2 ^ (n + 1)`; its last entry is `n.choose n = 1`, so `Nat.digits_ofDigits`
recovers the list on the nose; and `Nat.getD_digits` turns a list lookup into division and
modulus.

So no bespoke coefficient extraction is needed — the obstacle was already in mathlib.
-/

namespace Nat

/-- The base-`u` value of a list of the form `(range m).map f`. -/
theorem ofDigits_range_map (u : ℕ) :
    ∀ (m : ℕ) (f : ℕ → ℕ),
      Nat.ofDigits u ((List.range m).map f) = ∑ i ∈ Finset.range m, f i * u ^ i := by
  intro m
  induction m with
  | zero => intro f; simp
  | succ m ih =>
    intro f
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.ofDigits_cons]
    simp only [Function.comp_def]
    rw [ih (fun i => f (i + 1)), Finset.sum_range_succ' (fun i => f i * u ^ i) m]
    simp only [pow_zero, mul_one, pow_succ, Finset.mul_sum]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring

/-- The digit list of `(u + 1) ^ n` in base `u`, when `u` is large enough. -/
theorem digits_add_one_pow {u n : ℕ} (hu : 2 ^ n < u) :
    Nat.digits u ((u + 1) ^ n) = (List.range (n + 1)).map (n.choose ·) := by
  have hu1 : 1 < u := lt_of_le_of_lt (Nat.one_le_two_pow) hu
  have hval : Nat.ofDigits u ((List.range (n + 1)).map (n.choose ·)) = (u + 1) ^ n := by
    rw [ofDigits_range_map]
    rw [add_pow u 1 n]
    exact (Finset.sum_congr rfl fun i _ => by push_cast; ring).symm
  rw [← hval]
  refine Nat.digits_ofDigits u hu1 _ (fun l hl => ?_) (fun h => ?_)
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl
    exact lt_of_le_of_lt (Nat.choose_le_two_pow n i) hu
  · rw [List.getLast_map, List.getLast_range]
    simp

/-- **Binomial coefficients are base-`u` digits.** Unconditional in `k`. -/
theorem choose_eq_baseDigit (n k : ℕ) :
    n.choose k = ((2 ^ (n + 1) + 1) ^ n / (2 ^ (n + 1)) ^ k) % 2 ^ (n + 1) := by
  set u := 2 ^ (n + 1) with hu
  have hun : 2 ^ n < u := by
    rw [hu]
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hu2 : 2 ≤ u := by
    have : (2 : ℕ) ^ 1 ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa using this
  have hgetD := Nat.getD_digits ((u + 1) ^ n) k hu2
  rw [digits_add_one_pow hun] at hgetD
  rw [← hgetD]
  -- the list lookup is the coefficient, on both sides of `k ≤ n`
  by_cases hk : k < n + 1
  · rw [List.getD_eq_getElem _ _ (by simpa using hk)]
    simp
  · rw [List.getD_eq_default _ _ (by simpa using Nat.not_lt.mp hk)]
    exact Nat.choose_eq_zero_of_lt (show n < k by omega)

end Nat


/- Source: Hilbert10.Internal.ForMathlib.BinarySubmask, Hilbert10 v2.3.0, Apache-2.0. -/
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/

/-!
# Binary submasks

Generic bit-level material, extracted from the route spike (#15) once it became clear the
proofs are about an arbitrary power-of-two boundary rather than anything in the machine
encoding. Nothing here mentions a machine, a block layout, or a guard bit.

`Nat.IsBinarySubmask` is stated on `Nat.testBit`, which is the canonical form for this
project: #18 consumes it directly, and #34's contract is phrased in terms of it.

## Main results

* `Nat.isBinarySubmask_two_pow_sub_one_iff`: being a submask of `2 ^ k - 1` is fitting in
  `k` bits.
* `Nat.isBinarySubmask_add_mul_two_pow_iff`: a submask condition splits at a power-of-two
  boundary, provided the low part fits below it.
-/

namespace Nat

/-- Every binary digit of `a` is at most the corresponding digit of `b`. -/
def IsBinarySubmask (a b : ℕ) : Prop := ∀ i, a.testBit i = true → b.testBit i = true

@[simp] theorem isBinarySubmask_zero_iff {x : ℕ} : IsBinarySubmask x 0 ↔ x = 0 := by
  constructor
  · intro h
    refine Nat.zero_of_testBit_eq_false fun i => ?_
    by_contra hc
    simpa using h i (by simpa using hc)
  · rintro rfl i hi
    simp at hi

theorem isBinarySubmask_refl (a : ℕ) : IsBinarySubmask a a := fun _ h => h

theorem IsBinarySubmask.trans {a b c : ℕ} (hab : IsBinarySubmask a b)
    (hbc : IsBinarySubmask b c) : IsBinarySubmask a c := fun i h => hbc i (hab i h)

/-- A number is a submask of `2 ^ k - 1` exactly when it fits in `k` bits, since `2 ^ k - 1`
is precisely the low `k` bits. -/
theorem isBinarySubmask_two_pow_sub_one_iff {k x : ℕ} :
    IsBinarySubmask x (2 ^ k - 1) ↔ x < 2 ^ k := by
  simp only [IsBinarySubmask, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  constructor
  · intro h
    refine Nat.lt_pow_two_of_testBit x fun i hi => ?_
    by_contra hc
    exact absurd (h i (by simpa using hc)) (by omega)
  · intro hx i hi
    by_contra hik
    have hle : (2 : ℕ) ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx hle)] at hi
    simp at hi

/-- A submask condition splits at a power-of-two boundary: below the boundary and above it
are independent bit ranges. The hypothesis is what makes `a` the low part. -/
theorem isBinarySubmask_add_mul_two_pow_iff {width x a b : ℕ} (ha : a < 2 ^ width) :
    IsBinarySubmask x (a + 2 ^ width * b) ↔
      IsBinarySubmask (x % 2 ^ width) a ∧ IsBinarySubmask (x / 2 ^ width) b := by
  have hmask : ∀ j, (a + 2 ^ width * b).testBit j =
      if j < width then a.testBit j else b.testBit (j - width) := by
    intro j
    have h : a + 2 ^ width * b = 2 ^ width * b + a := by omega
    rw [h, Nat.testBit_two_pow_mul_add b ha j]
  simp only [IsBinarySubmask, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have := h i hi.2
      rw [hmask i, if_pos hi.1] at this
      exact this
    · have := h (i + width) hi
      rw [hmask _, if_neg (by omega)] at this
      simpa using this
  · rintro ⟨hlo, hhi⟩ i hi
    rw [hmask i]
    by_cases hiw : i < width
    · rw [if_pos hiw]
      exact hlo i ⟨hiw, hi⟩
    · rw [if_neg hiw]
      exact hhi (i - width) (by rwa [Nat.sub_add_cancel (by omega)])

end Nat


/- Source: Hilbert10.Internal.ForMathlib.SubmaskChoose, Hilbert10 v2.3.0, Apache-2.0. -/
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/

/-!
# Binary submasks and binomial parity

Issue #18: the bridge between the bit-level definition and the arithmetic one,

```lean
Nat.IsBinarySubmask k n ↔ Odd (n.choose k)
```

## Route

An adapter around mathlib's Lucas's theorem (`Choose.lucas_theorem_nat`) rather than a
development from Kummer. At `p = 2` Lucas gives

```
n.choose k ≡ ∏ i ∈ range a, (n / 2 ^ i % 2).choose (k / 2 ^ i % 2)   [MOD 2]
```

for any `a` with `n, k < 2 ^ a`. Each local factor is `(n.testBit i).toNat.choose
(k.testBit i).toNat`, and a four-way bit split shows it is `1` exactly when
`k.testBit i → n.testBit i`, and `0` otherwise. The product is odd exactly when every factor
is `1`, and bits at or above the bound vanish on both sides, so no condition on `a` survives
into the statement.

Taking `a := max n k + 1` therefore yields the theorem **unconditionally** — no `k ≤ n`
hypothesis and no separate `IsBinarySubmask k n → k ≤ n` lemma first. Kummer and the
`padicValNat` lemmas stay unused unless #33 turns out to need them.

Kept in a separate file so `BinarySubmask` remains importable by consumers that need only the
bit lemmas, without dragging in the `Choose` hierarchy.
-/

namespace Nat

/-- The local Lucas factor at bit `i`: `1` unless `k` has a bit that `n` lacks. -/
theorem choose_bit_eq_one_iff (n k i : ℕ) :
    (n / 2 ^ i % 2).choose (k / 2 ^ i % 2) = 1 ↔ (k.testBit i = true → n.testBit i = true) := by
  rw [← toNat_testBit, ← toNat_testBit]
  cases hn : n.testBit i <;> cases hk : k.testBit i <;> simp

/-- Bits at or above a bound where both numbers vanish impose no constraint. -/
theorem submask_iff_forall_lt {k n a : ℕ} (hk : k < 2 ^ a) :
    IsBinarySubmask k n ↔ ∀ i < a, k.testBit i = true → n.testBit i = true := by
  constructor
  · intro h i _ hi
    exact h i hi
  · intro h i hi
    by_cases hia : i < a
    · exact h i hia hi
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hk
        (Nat.pow_le_pow_right (by omega) (by omega)))] at hi
      simp at hi

/-- **Binary submask is binomial parity.** Unconditional: no `k ≤ n` hypothesis. -/
theorem isBinarySubmask_iff_odd_choose (k n : ℕ) :
    IsBinarySubmask k n ↔ Odd (n.choose k) := by
  classical
  set a := max n k + 1 with ha
  have hn : n < 2 ^ a := lt_of_le_of_lt (le_max_left n k) (by
    have := Nat.lt_two_pow_self (n := max n k)
    calc max n k < 2 ^ max n k := this
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) (by omega))
  have hk : k < 2 ^ a := lt_of_le_of_lt (le_max_right n k) (by
    have := Nat.lt_two_pow_self (n := max n k)
    calc max n k < 2 ^ max n k := this
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) (by omega))
  -- Lucas at `p = 2`
  have hluc : n.choose k ≡ ∏ i ∈ Finset.range a,
      (n / 2 ^ i % 2).choose (k / 2 ^ i % 2) [MOD 2] :=
    Choose.lucas_theorem_nat hn hk
  have hodd : Odd (n.choose k) ↔
      (∏ i ∈ Finset.range a, (n / 2 ^ i % 2).choose (k / 2 ^ i % 2)) % 2 = 1 := by
    rw [Nat.odd_iff]
    exact ⟨fun h => by rwa [← hluc], fun h => by rwa [hluc]⟩
  -- the product is odd exactly when every factor is one
  have hfac : ∀ i, (n / 2 ^ i % 2).choose (k / 2 ^ i % 2) ≤ 1 := by
    intro i
    rw [← toNat_testBit, ← toNat_testBit]
    cases n.testBit i <;> cases k.testBit i <;> simp
  have hprod : (∏ i ∈ Finset.range a, (n / 2 ^ i % 2).choose (k / 2 ^ i % 2)) % 2 = 1 ↔
      ∀ i ∈ Finset.range a, (n / 2 ^ i % 2).choose (k / 2 ^ i % 2) = 1 := by
    constructor
    · intro h i hi
      by_contra hne
      have hzero : (n / 2 ^ i % 2).choose (k / 2 ^ i % 2) = 0 := by
        have := hfac i; omega
      rw [Finset.prod_eq_zero hi hzero] at h
      simp at h
    · intro h
      have hone : (∏ i ∈ Finset.range a, (n / 2 ^ i % 2).choose (k / 2 ^ i % 2)) = 1 := by
        rw [Finset.prod_congr rfl h]
        simp
      rw [hone]
  rw [hodd, hprod, submask_iff_forall_lt hk]
  exact ⟨fun h i hi => (choose_bit_eq_one_iff n k i).mpr (h i (Finset.mem_range.mp hi)),
    fun h i hi => (choose_bit_eq_one_iff n k i).mp (h i (Finset.mem_range.mpr hi))⟩

end Nat


/- Source: Hilbert10.Internal.ExpDiophChoose, Hilbert10 v2.3.0, Apache-2.0. -/
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/

/-!
# Binomial coefficients and binary submasks are exponential Diophantine

Issues #33 and #34. Both reduce to packaging, now that `Nat.choose_eq_baseDigit` supplies the
coefficient extraction and `Nat.isBinarySubmask_iff_odd_choose` (#18) supplies the parity
bridge.

`chooseTerm` is **compositional over terms**, not over variable names, so it can be applied to
whatever expressions a machine encoding produces rather than only to atoms. It introduces no
new `ExpTerm` constructor: `pow`, `div` and `mod` already exist, which is precisely the reason
#16 made `div` and `mod` constructors rather than closure lemmas.

Kept in its own file so `ExpDioph` stays importable without the `Choose` hierarchy.
-/

namespace Hilbert10

variable {α : Type}

namespace ExpTerm

/-- The base used to read binomial coefficients off as digits: `2 ^ (n + 1)`. -/
def chooseBase (n : ExpTerm α) : ExpTerm α := .pow (.const 2) (.add n (.const 1))

/-- `n.choose k`, as an exponential term in `n` and `k`. -/
def chooseTerm (n k : ExpTerm α) : ExpTerm α :=
  .mod (.div (.pow (.add (chooseBase n) (.const 1)) n) (.pow (chooseBase n) k)) (chooseBase n)

@[simp] theorem eval_chooseTerm (n k : ExpTerm α) (v : α → ℕ) :
    (chooseTerm n k).eval v = (n.eval v).choose (k.eval v) := by
  simp only [chooseTerm, chooseBase, eval]
  exact (Nat.choose_eq_baseDigit (n.eval v) (k.eval v)).symm

end ExpTerm

namespace ExpDioph

/-- **#33.** The graph of `Nat.choose` is exponential Diophantine, with no witnesses. -/
theorem of_choose (n k r : ExpTerm α) :
    ExpDioph {v : α → ℕ | (n.eval v).choose (k.eval v) = r.eval v} := by
  refine (of_eq (s := ExpTerm.chooseTerm n k) (t := r)).congr fun v => ?_
  simp [Set.mem_setOf_eq]

/-- **#34.** The binary submask relation is exponential Diophantine — the consumer lemma the
route spike's `Guarded.mask` needs, in exactly the shape it was stated in. -/
theorem of_isBinarySubmask (a b : ExpTerm α) :
    ExpDioph {v : α → ℕ | Nat.IsBinarySubmask (a.eval v) (b.eval v)} := by
  refine (of_eq (s := .mod (ExpTerm.chooseTerm b a) (.const 2)) (t := .const 1)).congr fun v => ?_
  simp only [Set.mem_setOf_eq, ExpTerm.eval, ExpTerm.eval_chooseTerm]
  rw [Nat.isBinarySubmask_iff_odd_choose, Nat.odd_iff]

end ExpDioph

end Hilbert10


/- Source: Hilbert10.Internal.BlockPacking, Hilbert10 v2.3.0, Apache-2.0. -/
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/

/-!
# Guarded block packing

The reusable layer extracted from the route spike (#15): a block layout with one guard bit
per block, and the two APIs its two consumers actually need.

## Two APIs, deliberately

The spike proved both directions of a machine encoding against this layer, and they consume
it differently:

* **soundness** uses the global characterisation `isBinarySubmask_guardMask_iff`, which turns
  a mask hypothesis into every block bound plus `R < blockBase k ^ t`;
* **completeness** uses the recursive split `isBinarySubmask_split` together with
  `guardMask_succ`, peeling one block from each side in step.

Both are exported. Factoring against only one consumer would have picked the wrong API.

The layout is fixed at **one guard bit**: data values below `2 ^ k`, blocks of width `k + 1`.
That is the construction the spike validated, and it is the right reusable unit; block layouts
with more guard bits or non-uniform fields are not generalised over here.

`geom` is not new API — it is `∑ i ∈ Finset.range t, b ^ i`, mathlib's geometric sum, given a
local name for readability. What is worth keeping is `geom_unique`, the subtraction-free
uniqueness statement, which is stated against that sum.
-/

namespace Hilbert10

open Finset

/-- `∑ i < t, b ^ i`, the geometric sum that counts one decrement per step. -/
def geom (b t : ℕ) : ℕ := ∑ i ∈ range t, b ^ i

/-- Peeling the first digit: one more step multiplies the geometric sum by the base. -/
theorem geom_succ (b n : ℕ) : geom b (n + 1) = 1 + b * geom b n := by
  simp only [geom, Finset.sum_range_succ']
  rw [Finset.mul_sum]
  simp [pow_succ, mul_comm, add_comm]

/-- The geometric identity, in the subtraction-free form the arithmetisation needs. Holds
for every base, including degenerate ones. -/
theorem geom_spec (b t : ℕ) : geom b t * b + 1 = geom b t + b ^ t := by
  induction t with
  | zero => simp [geom]
  | succ t ih =>
    rw [geom_succ, pow_succ]
    nlinarith [ih]

/-- The geometric identity determines its solution, for any base at least `2`. This is what
lets an encoding carry the geometric sum as a *variable* rather than a computed value. -/
theorem geom_unique {b t G : ℕ} (hb : 2 ≤ b) (h : G * b + 1 = G + b ^ t) :
    G = geom b t := by
  obtain ⟨C, hC⟩ : ∃ C, b = C + 1 := ⟨b - 1, by omega⟩
  have hC0 : 0 < C := by omega
  have h1 : G * C + 1 = b ^ t := by
    have h' : G * C + G + 1 = G + b ^ t := by
      calc G * C + G + 1 = G * (C + 1) + 1 := by ring
        _ = G + b ^ t := by rw [← hC]; exact h
    omega
  have h2 : geom b t * C + 1 = b ^ t := by
    have hg := geom_spec b t
    have h' : geom b t * C + geom b t + 1 = geom b t + b ^ t := by
      calc geom b t * C + geom b t + 1 = geom b t * (C + 1) + 1 := by ring
        _ = geom b t + b ^ t := by rw [← hC]; exact hg
    omega
  exact Nat.eq_of_mul_eq_mul_right hC0 (Nat.add_right_cancel (h1.trans h2.symm))

/-- Permitted register values are `< 2 ^ k`. -/
def dataBound (k : ℕ) : ℕ := 2 ^ k

/-- The packing base: one guard bit above the data field. -/
def blockBase (k : ℕ) : ℕ := 2 ^ (k + 1)

theorem blockBase_eq (k : ℕ) : blockBase k = 2 * dataBound k := by
  simp [blockBase, dataBound, pow_succ, mul_comm]

theorem two_le_blockBase (k : ℕ) : 2 ≤ blockBase k := by
  simpa [blockBase] using Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_succ (Nat.zero_le k))

/-- `guardMask k t` is the number whose set bits are the low `k` bits of each of the first
`t` blocks of width `k + 1`. -/
def guardMask (k t : ℕ) : ℕ := (dataBound k - 1) * geom (blockBase k) t

theorem guardMask_zero (k : ℕ) : guardMask k 0 = 0 := by simp [guardMask, geom]

/-- One more block, prepended below the rest. -/
theorem guardMask_succ (k t : ℕ) :
    guardMask k (t + 1) = (dataBound k - 1) + blockBase k * guardMask k t := by
  simp only [guardMask, geom_succ, Nat.mul_add, mul_one]
  ring

/-- The split, specialised to the block layout. The content is generic — see
`Nat.isBinarySubmask_add_mul_two_pow_iff` — since `blockBase k` is a power of two. -/
theorem isBinarySubmask_split {k x a b : ℕ} (ha : a < blockBase k) :
    Nat.IsBinarySubmask x (a + blockBase k * b) ↔
      Nat.IsBinarySubmask (x % blockBase k) a ∧ Nat.IsBinarySubmask (x / blockBase k) b :=
  Nat.isBinarySubmask_add_mul_two_pow_iff ha

/-- The API bridge: `Guarded.mask` is stated with the closed form `(dataBound k - 1) * G`, and
after `geo_unique` that *is* `guardMask k t`. Definitional, but named so the rewrite step is
explicit. -/
theorem guardMask_eq (k t : ℕ) :
    guardMask k t = (dataBound k - 1) * geom (blockBase k) t := rfl

/-- Fitting in the data field, specialised from
`Nat.isBinarySubmask_two_pow_sub_one_iff`. This is where the guard bit does its work:
`dataBound k - 1` permits precisely the low `k` bits. -/
theorem isBinarySubmask_dataBound_sub_one_iff {k x : ℕ} :
    Nat.IsBinarySubmask x (dataBound k - 1) ↔ x < dataBound k :=
  Nat.isBinarySubmask_two_pow_sub_one_iff

/-- **The mask characterisation.** Stated as an equivalence, so that it serves soundness
(every block bound, plus the global bound), completeness (the mask reduced to ordinary bounds
on packed values), and fixes #34's exact semantic contract. -/
theorem isBinarySubmask_guardMask_iff {k t R : ℕ} :
    Nat.IsBinarySubmask R (guardMask k t) ↔
      R < blockBase k ^ t ∧ ∀ i < t, (R / blockBase k ^ i) % blockBase k < dataBound k := by
  induction t generalizing R with
  | zero =>
    simp only [guardMask_zero, pow_zero, Nat.lt_one_iff, Nat.isBinarySubmask_zero_iff]
    constructor
    · intro h
      exact ⟨h, by omega⟩
    · rintro ⟨h, -⟩
      exact h
  | succ t ih =>
    have hlow : dataBound k - 1 < blockBase k := by
      simp only [dataBound, blockBase]
      have h1 : 0 < 2 ^ k := Nat.two_pow_pos k
      have h2 : (2 : ℕ) ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
      omega
    rw [guardMask_succ, isBinarySubmask_split hlow, isBinarySubmask_dataBound_sub_one_iff, ih]
    have hB : 0 < blockBase k := by simp [blockBase]
    constructor
    · rintro ⟨hmod, hdiv, hblk⟩
      refine ⟨?_, fun i hi => ?_⟩
      · rw [pow_succ]
        exact (Nat.div_lt_iff_lt_mul hB).mp hdiv
      · cases i with
        | zero => simpa using hmod
        | succ i =>
          have := hblk i (by omega)
          rwa [Nat.div_div_eq_div_mul, ← pow_succ'] at this
    · rintro ⟨hlt, hblk⟩
      refine ⟨by simpa using hblk 0 (by omega), ?_, fun i hi => ?_⟩
      · refine (Nat.div_lt_iff_lt_mul hB).mpr ?_
        rwa [← pow_succ]
      · have := hblk (i + 1) (by omega)
        rwa [Nat.div_div_eq_div_mul, ← pow_succ']


end Hilbert10


/- Source: Hilbert10.Internal.RunWidth, Hilbert10 v2.3.0, Apache-2.0. -/
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/

/-!
# A width that is big enough

Issue #46. #45 leaves every statement conditional on `FitsConfig w`, so something has to produce
a `w`. This file produces one, for a bounded prefix of a run.

## Deliberately not minimal

The width is a *sum*, not a maximum and not a logarithm:

```
configWeight c = c.pc + ∑ r, c.regs r
programWeight P = P.length + ∑ I ∈ P, I.jumpWeight
runWidth P c n = programWeight P + ∑ i ≤ n, configWeight (run P c i)
```

Every quantity that has to fit is one summand of `runWidth`, so every bound is
`Finset.single_le_sum` followed by `Nat.lt_two_pow_self : m < 2 ^ m`. There is no `Nat.log`, no
`Finset.max'`, no case split on emptiness, and no arithmetic to verify: the width is grotesquely
larger than necessary, which costs nothing because it is representation data inside an
existential that #47 and #48 immediately eliminate.

Using the weight as an exponent is the whole trick. `runWidth` bounds the *values*, and
`2 ^ runWidth` then dominates them with room to spare, so the two roles a width plays — being
large enough to hold a value, and being a field width — never have to be reconciled.

## Main results

* `RegisterMachine.fits_runWidth` — every configuration of the prefix fits
* `RegisterMachine.exists_width` — the packaged form: one width for the configurations, the
  program length, and every jump target in the program
* `RegisterMachine.encodedStep_run` — the handoff: at this width, consecutive configurations of
  a run are related by #45's step relation
-/

namespace Hilbert10

namespace RegisterMachine

variable {k : ℕ}

/-- Everything a single configuration needs to fit, added up. -/
def configWeight (c : Config k) : ℕ := c.pc + ∑ r, c.regs r

/-- The jump targets of one instruction, added up. -/
def Instr.jumpWeight : Instr k → ℕ
  | .inc _ j => j
  | .dec _ jpos jzero => jpos + jzero

/-- Everything the program's own constants need to fit, added up. -/
def programWeight (P : Program k) : ℕ := P.length + (P.map Instr.jumpWeight).sum

/-- A width large enough for the first `n + 1` configurations of the run from `c`, and for the
program's constants. -/
def runWidth (P : Program k) (c : Config k) (n : ℕ) : ℕ :=
  programWeight P + ∑ i ∈ Finset.range (n + 1), configWeight (run P c i)

theorem pc_le_configWeight (c : Config k) : c.pc ≤ configWeight c := Nat.le_add_right _ _

theorem regs_le_configWeight (c : Config k) (r : Fin k) : c.regs r ≤ configWeight c :=
  le_trans (Finset.single_le_sum (f := c.regs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r))
    (Nat.le_add_left _ _)

theorem length_le_programWeight (P : Program k) : P.length ≤ programWeight P :=
  Nat.le_add_right _ _

theorem jumpWeight_le_programWeight {P : Program k} {I : Instr k} (hI : I ∈ P) :
    I.jumpWeight ≤ programWeight P :=
  le_trans (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hI))
    (Nat.le_add_left _ _)

theorem programWeight_le_runWidth (P : Program k) (c : Config k) (n : ℕ) :
    programWeight P ≤ runWidth P c n := Nat.le_add_right _ _

theorem configWeight_le_runWidth {P : Program k} {c : Config k} {i n : ℕ} (hi : i ≤ n) :
    configWeight (run P c i) ≤ runWidth P c n :=
  le_trans (Finset.single_le_sum (f := fun j => configWeight (run P c j))
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))) (Nat.le_add_left _ _)

/-- The one arithmetic fact this file uses: a weight is dwarfed by two to that weight. -/
theorem lt_two_pow_runWidth {P : Program k} {c : Config k} {n m : ℕ} (h : m ≤ runWidth P c n) :
    m < 2 ^ runWidth P c n :=
  lt_of_le_of_lt h Nat.lt_two_pow_self

theorem runWidth_mono {P : Program k} {c : Config k} {m n : ℕ} (h : m ≤ n) :
    runWidth P c m ≤ runWidth P c n := by
  refine Nat.add_le_add_left (Finset.sum_le_sum_of_subset ?_) _
  intro x hx
  simp only [Finset.mem_range] at hx ⊢
  omega

/-- **Every configuration of the prefix fits.** -/
theorem fits_runWidth {P : Program k} {c : Config k} {i n : ℕ} (hi : i ≤ n) :
    FitsConfig (runWidth P c n) (run P c i) :=
  ⟨lt_two_pow_runWidth (le_trans (pc_le_configWeight _) (configWeight_le_runWidth hi)),
    fun r => lt_two_pow_runWidth
      (le_trans (regs_le_configWeight _ r) (configWeight_le_runWidth hi))⟩

theorem length_lt_two_pow_runWidth (P : Program k) (c : Config k) (n : ℕ) :
    P.length < 2 ^ runWidth P c n :=
  lt_two_pow_runWidth (le_trans (length_le_programWeight P) (programWeight_le_runWidth P c n))

theorem jumpWeight_lt_two_pow_runWidth {P : Program k} {I : Instr k} (hI : I ∈ P) (c : Config k)
    (n : ℕ) : I.jumpWeight < 2 ^ runWidth P c n :=
  lt_two_pow_runWidth (le_trans (jumpWeight_le_programWeight hI) (programWeight_le_runWidth P c n))

/-- **The packaged form.** One width under which the whole prefix of the run is representable and
every constant of the program fits.

The jump targets are listed separately because that is the shape #45's `EncodedStep` asks for:
each disjunct bounds the target it selects. -/
theorem exists_width (P : Program k) (c : Config k) (n : ℕ) :
    ∃ w, P.length < 2 ^ w
      ∧ (∀ (r : Fin k) (j : ℕ), Instr.inc r j ∈ P → j < 2 ^ w)
      ∧ (∀ (r : Fin k) (jpos jzero : ℕ), Instr.dec r jpos jzero ∈ P →
          jpos < 2 ^ w ∧ jzero < 2 ^ w)
      ∧ ∀ i ≤ n, FitsConfig w (run P c i) := by
  refine ⟨runWidth P c n, length_lt_two_pow_runWidth P c n, ?_, ?_, fun i hi => fits_runWidth hi⟩
  · intro r j hI
    have := jumpWeight_lt_two_pow_runWidth hI c n
    simpa [Instr.jumpWeight] using this
  · intro r jpos jzero hI
    have := jumpWeight_lt_two_pow_runWidth hI c n
    simp only [Instr.jumpWeight] at this
    omega

/-- The handoff to #47: at `runWidth`, consecutive configurations of the run are related by the
encoded step. This is where #45's local statement and #46's width meet, and it is the only place
the two files need to be read together. -/
theorem encodedStep_run {P : Program k} {c : Config k} {i n : ℕ} (hi : i < n)
    (hpc : (run P c i).pc < P.length) :
    EncodedStep P (runWidth P c n) (configCode (runWidth P c n) (run P c i))
      (configCode (runWidth P c n) (run P c (i + 1))) := by
  have hstep : step P (run P c i) = run P c (i + 1) := (run_succ P c i).symm
  rw [← hstep]
  exact encodedStep_configCode (fits_runWidth (by omega))
    (hstep ▸ fits_runWidth (P := P) (c := c) (i := i + 1) (n := n) (by omega)) hpc

end RegisterMachine

end Hilbert10


/- Source: Hilbert10.Internal.PackedRun, Hilbert10 v2.3.0, Apache-2.0. -/
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/

/-!
# A whole run as one number

Issue #47: packed-run completeness, semantically. An accepting run becomes a single natural
number whose blocks are the configuration codes of its successive configurations.

## Two nestings of the same construction

`fieldsCode` is used twice, at two widths, and that is the whole design.

*Inner*: a configuration of an `r`-register machine is `r + 1` fields of width `w`, so it
occupies `w * (r + 1)` bits (#45).

*Outer*: a run of `n + 1` configurations is `n + 1` blocks of width `w * (r + 1) + 1` — the
configuration, plus `BlockPacking`'s single guard bit. `Nat.IsBinarySubmask R (guardMask …)`
says exactly that every block's guard bit is clear, which by
`isBinarySubmask_guardMask_iff` is exactly that every block holds a configuration.

So extraction is `field_fieldsCode` at the outer width, and the mask obligation is the existing
`BlockPacking` characterisation. No new packing arithmetic appears here.

## Indexing

The width is written `w * (k + 1)` where `k` is the *program's* register count, so a
`Program (k + 1)` — which is what `CleanScratch` deals in — gets `w * (k + 2)` automatically.
The specialisation happens only at the `Accepts` endpoint.

## Scope

The bounded conjunction `∀ i < n, EncodedStep …` is left visible. Turning it into an exponential
Diophantine condition is #49; this file is semantics only.

## Main results

* `RegisterMachine.EncodedRun` — the packed-run predicate
* `RegisterMachine.encodedRun_packRun` — every prefix of a run packs
* `RegisterMachine.encodedRun_sound` — and every packed run is a run
* `RegisterMachine.accepts_iff_exists_encodedRun` — the two directions combined, and the exact
  statement #49 represents
-/

namespace Hilbert10

namespace RegisterMachine

variable {k : ℕ}

/-- **A packed run.** `R` codes `n + 1` configurations in blocks of width `w * (k + 1) + 1`,
consecutive blocks are related by one step of `P`, and the first and last are `start` and
`finish`. -/
def EncodedRun (P : Program k) (w n R start finish : ℕ) : Prop :=
  Nat.IsBinarySubmask R (guardMask (w * (k + 1)) (n + 1)) ∧
    configField (w * (k + 1) + 1) R 0 = start ∧
      configField (w * (k + 1) + 1) R n = finish ∧
        ∀ i < n, EncodedStep P w (configField (w * (k + 1) + 1) R i)
          (configField (w * (k + 1) + 1) R (i + 1))

/-- The packing: block `i` is the code of the `i`-th configuration. -/
def packRun (P : Program k) (c : Config k) (w n : ℕ) : ℕ :=
  fieldsCode (w * (k + 1) + 1) fun i : Fin (n + 1) => configCode w (run P c i)

/-- Each block of a configuration code sits strictly inside its data field, leaving the guard
bit clear. This is the one numeric fact the outer layer needs about the inner one. -/
theorem configCode_lt_dataBound {w : ℕ} {c : Config k} (h : FitsConfig w c) :
    configCode w c < dataBound (w * (k + 1)) :=
  configCode_lt_two_pow h

theorem configCode_lt_blockBase {w : ℕ} {c : Config k} (h : FitsConfig w c) :
    configCode w c < 2 ^ (w * (k + 1) + 1) :=
  lt_trans (configCode_lt_two_pow h) (Nat.pow_lt_pow_right (by norm_num) (by omega))

/-- Extraction: the blocks of `packRun` are the configuration codes. -/
theorem field_packRun {P : Program k} {c : Config k} {w n : ℕ}
    (hfit : ∀ i ≤ n, FitsConfig w (run P c i)) {i : ℕ} (hi : i ≤ n) :
    configField (w * (k + 1) + 1) (packRun P c w n) i = configCode w (run P c i) := by
  have := field_fieldsCode
    (w := w * (k + 1) + 1) (f := fun j : Fin (n + 1) => configCode w (run P c j))
    (fun j => configCode_lt_blockBase (hfit j (by omega))) ⟨i, by omega⟩
  simpa [packRun] using this

theorem packRun_lt {P : Program k} {c : Config k} {w n : ℕ}
    (hfit : ∀ i ≤ n, FitsConfig w (run P c i)) :
    packRun P c w n < blockBase (w * (k + 1)) ^ (n + 1) :=
  fieldsCode_lt fun j => configCode_lt_blockBase (hfit j (by omega))

/-- The guard bits are clear. Immediately from `BlockPacking`'s characterisation, since each
block is a configuration code and so below `dataBound`. -/
theorem isBinarySubmask_packRun {P : Program k} {c : Config k} {w n : ℕ}
    (hfit : ∀ i ≤ n, FitsConfig w (run P c i)) :
    Nat.IsBinarySubmask (packRun P c w n) (guardMask (w * (k + 1)) (n + 1)) := by
  refine isBinarySubmask_guardMask_iff.mpr ⟨packRun_lt hfit, fun i hi => ?_⟩
  rw [show packRun P c w n / blockBase (w * (k + 1)) ^ i % blockBase (w * (k + 1))
      = configField (w * (k + 1) + 1) (packRun P c w n) i from rfl,
    field_packRun hfit (by omega)]
  exact configCode_lt_dataBound (hfit i (by omega))

/-- **Every prefix of a run packs.** The width is #46's, so no fitting hypothesis is needed. -/
theorem encodedRun_packRun {P : Program k} {c : Config k} {n : ℕ}
    (hin : ∀ i < n, (run P c i).pc < P.length) :
    EncodedRun P (runWidth P c n) n (packRun P c (runWidth P c n) n)
      (configCode (runWidth P c n) c) (configCode (runWidth P c n) (run P c n)) := by
  set w := runWidth P c n with hw
  have hfit : ∀ i ≤ n, FitsConfig w (run P c i) := fun i hi => fits_runWidth hi
  refine ⟨isBinarySubmask_packRun hfit, ?_, field_packRun hfit le_rfl, fun i hi => ?_⟩
  · rw [field_packRun hfit (Nat.zero_le n), run_zero]
  · rw [field_packRun hfit (by omega), field_packRun hfit (by omega)]
    exact encodedStep_run hi (hin i hi)

/-- **The endpoint #49 consumes.** An accepting run of `P` is a packed run from the clean input
configuration to the clean output configuration, *with the boundary constants bounded*.

The three bounds are not redundant with the mask. `EncodedRun` bounds its blocks, but an
oversized `x`, `y` or `P.length` carries inside `configCode` exactly as an oversized register
value carried inside `setField` before #45 was corrected, and the packed run would still satisfy
every block constraint. Stating them is what lets #48 recover the *exact* clean boundary
configurations rather than merely bounded ones. They are free at #46's width and cheap for
`ExpDioph`, being three `of_lt` conjuncts.

`Accepts` supplies exactly what `encodedRun_packRun` needs: the run length, the in-range program
counter at every transition, and the exit equation. Fitting comes from #46 internally and is
never an obligation on the caller. -/
theorem exists_encodedRun_of_accepts {P : Program (k + 1)} {x y : ℕ} (h : Accepts P x y) :
    ∃ n w R, x < 2 ^ w ∧ y < 2 ^ w ∧ P.length < 2 ^ w ∧
      EncodedRun P w n R
        (configCode w (⟨0, unaryConfig k x⟩ : Config (k + 1)))
        (configCode w (⟨P.length, unaryConfig k y⟩ : Config (k + 1))) := by
  obtain ⟨n, hin, hex⟩ := h
  refine ⟨n, runWidth P ⟨0, unaryConfig k x⟩ n,
    packRun P ⟨0, unaryConfig k x⟩ (runWidth P ⟨0, unaryConfig k x⟩ n) n, ?_, ?_,
    length_lt_two_pow_runWidth P ⟨0, unaryConfig k x⟩ n, ?_⟩
  · have := (fits_runWidth (P := P) (c := ⟨0, unaryConfig k x⟩) (i := 0) (n := n)
      (Nat.zero_le n)).2 0
    rw [run_zero] at this
    simpa using this
  · have := (fits_runWidth (P := P) (c := ⟨0, unaryConfig k x⟩) (i := n) (n := n) le_rfl).2 0
    rw [hex] at this
    simpa using this
  · have := encodedRun_packRun (P := P) (c := ⟨0, unaryConfig k x⟩) (n := n) hin
    rwa [hex] at this

/-- The code of a clean configuration, in closed form. The register file is zero above
register `0`, so the whole code is two terms — which is what makes the endpoint equalities of
#49 ordinary exponential terms rather than nested sums. -/
theorem configCode_unaryConfig (w p x : ℕ) :
    configCode w (⟨p, unaryConfig k x⟩ : Config (k + 1)) = p + 2 ^ w * x := by
  have h1 : (@Fin.cons (k + 1) (fun _ => ℕ) p (unaryConfig k x)) ∘ Fin.succ = unaryConfig k x := by
    funext i; simp
  have h2 : (unaryConfig k x) ∘ Fin.succ = fun _ : Fin k => 0 := by
    funext i; exact unaryConfig_of_ne (Fin.succ_ne_zero i)
  rw [configCode, fieldsCode_succ, h1, fieldsCode_succ, h2, fieldsCode_const_zero]
  simp

/-! ### Soundness

The inverse of `encodedRun_packRun`. Every carry argument was discharged in #45, so this is an
induction over block indices and nothing else. -/

/-- **A packed run really is a run.** Generic in the boundary configurations; the clean
specialisation comes after.

The invariant is that block `i`, decoded, is the `i`-th configuration of the run. It is
maintained by `decodeConfig_step_of_encodedStep`, which needs only the block bound the mask
already supplies, and `n = 0` needs no separate case because the base case is the identification
of block `0`. -/
theorem encodedRun_sound {P : Program k} {w n R : ℕ} {start finish : Config k}
    (hs : FitsConfig w start) (hf : FitsConfig w finish)
    (h : EncodedRun P w n R (configCode w start) (configCode w finish)) :
    (∀ i < n, (run P start i).pc < P.length) ∧ run P start n = finish := by
  obtain ⟨hmask, h0, hn, hstep⟩ := h
  have hblk : ∀ i < n + 1, configField (w * (k + 1) + 1) R i < 2 ^ (w * (k + 1)) := fun i hi =>
    (isBinarySubmask_guardMask_iff.mp hmask).2 i hi
  have key : ∀ i, i ≤ n → decodeConfig w (configField (w * (k + 1) + 1) R i) = run P start i := by
    intro i
    induction i with
    | zero => intro _; rw [h0, decodeConfig_configCode hs, run_zero]
    | succ i ih =>
      intro hi
      rw [decodeConfig_step_of_encodedStep (hblk i (by omega)) (hstep i (by omega)),
        ih (by omega), run_succ]
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [← key i (by omega)]
    exact configField_zero_lt_of_encodedStep (hstep i hi)
  · rw [← key n le_rfl, hn, decodeConfig_configCode hf]

/-- The clean boundary configurations fit as soon as their two constants do. -/
theorem fitsConfig_unaryConfig {w p x : ℕ} (hp : p < 2 ^ w) (hx : x < 2 ^ w) :
    FitsConfig w (⟨p, unaryConfig k x⟩ : Config (k + 1)) := by
  refine ⟨hp, fun i => ?_⟩
  rcases eq_or_ne i 0 with rfl | hi
  · simpa using hx
  · simp [unaryConfig_of_ne hi]

/-- **The exact endpoint.** `Accepts` — the trace relation #20 hands over — is *equivalent* to
the existence of a packed run with bounded boundary constants.

`EncodedRun` itself stays generic; the boundary bounds live only here, where they are needed to
pin the endpoints down to the clean configurations. #49 targets this right-hand side verbatim. -/
theorem accepts_iff_exists_encodedRun {P : Program (k + 1)} {x y : ℕ} :
    Accepts P x y ↔
      ∃ n w R, x < 2 ^ w ∧ y < 2 ^ w ∧ P.length < 2 ^ w ∧
        EncodedRun P w n R
          (configCode w (⟨0, unaryConfig k x⟩ : Config (k + 1)))
          (configCode w (⟨P.length, unaryConfig k y⟩ : Config (k + 1))) := by
  refine ⟨exists_encodedRun_of_accepts, ?_⟩
  rintro ⟨n, w, R, hx, hy, hlen, hrun⟩
  exact ⟨n, encodedRun_sound (fitsConfig_unaryConfig (Nat.two_pow_pos w) hx)
    (fitsConfig_unaryConfig hlen hy) hrun⟩

end RegisterMachine

end Hilbert10


/- Source: Hilbert10.Internal.AcceptsDioph, Hilbert10 v2.3.0, Apache-2.0. -/
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/

/-!
# The machine route, reduced to one obligation

Issue #49, first phase. #48 closed the semantic chain: `Accepts` is *equivalent* to the
existence of a packed run. This file represents every part of that statement except one, and
gives the remainder a name.

## What is discharged here

The endpoint of `accepts_iff_exists_encodedRun` has eight conjuncts under four existentials.
Seven of them are ordinary exponential Diophantine atoms:

* the two input and output bounds, `of_lt`;
* two endpoint equalities, `of_eq`, using the closed form `configCode w ⟨p, unaryConfig k x⟩
  = p + 2 ^ w * x`.

The rest — the program-length bound, the guard mask, and the bounded conjunction over indices —
is bundled into `Aggregation` and taken as a hypothesis, so that the accounting cannot drift:
`expDioph_accepts` is *conditional*, and the condition is a single `def` one can read.

## Why the bundle, and not the conjunct alone

The mask is not hard to represent. It is `ExpDioph.of_isBinarySubmask` (#34) applied to
`guardMask` with `geom` carried as a *variable* pinned by `geom_unique` — which is exactly what
that subtraction-free identity was proved for — and the program-length bound is one `of_lt`.
They are bundled anyway, because any construction that discharges the bounded conjunction needs
them as *hypotheses*: without the mask it must reason about arbitrary, possibly overflowing
block values, and without `P.length < 2 ^ w` it cannot bound instruction indices inside a block.
Stating the obligation as the weakest thing the endpoint actually needs is the same "prove only
the endpoint" rule the rest of the development follows. The geometric-sum witness therefore
stays internal to whatever proof discharges `Aggregation`.

## How it is discharged, and what did not count as progress

`Aggregation` is the same bounded-universal theorem the direct-route spike isolated in
`Spike/Sequences.lean`. `SelectorRegsDioph.aggregation_succ` discharges it at every register
count, by the selector encoding rather than by any bounded-universal representation: finitely
many identities over one-hot selector lanes replace the quantifier outright. Two things would
not have counted as progress, and did not happen:

* adding a bounded-product or bounded-forall constructor to `ExpTerm` — that relocates the
  missing proof into new syntax;
* `boundedForall_eq_iff_prod`. Product-equals-one is *equivalent* to the bounded universal for
  those gap factors, so the reduction is free and the representation of the variable product is
  the whole of the difficulty.

A discharge has to come from an independently proved representation theorem, and attribution
belongs at the deepest non-circular one — here, the selector construction.

## Main definitions

* `RegisterMachine.blockTerm` — outer block lookup at a **variable** index
* `RegisterMachine.Aggregation` — the obligation, discharged in `SelectorRegsDioph`

## Main results

* `RegisterMachine.expDioph_accepts` — conditional on `Aggregation`; the unconditional form
  is `RegisterMachine.dioph_accepts_regs`
-/

namespace Hilbert10

namespace RegisterMachine

variable {α : Type} {k : ℕ}

/-! ### Terms for the outer layer

`ConfigCodingDioph`'s `fieldTerm` reads a field at a numeral index, which is right for the
inner layer: the program is fixed, so its register indices are numerals. The outer index runs
over blocks and is a variable, so it needs its own term. -/

/-- The data width of one block: `w * (k + 1)` for a `k`-register machine. -/
def dataBaseTerm (k : ℕ) (W : ExpTerm α) : ExpTerm α :=
  .pow (.const 2) (.mul W (.const (k + 1)))

@[simp] theorem eval_dataBaseTerm (k : ℕ) (W : ExpTerm α) (v : α → ℕ) :
    (dataBaseTerm k W).eval v = 2 ^ (W.eval v * (k + 1)) := rfl

/-- The outer packing base: one block is the data plus one guard bit. -/
def outerBaseTerm (k : ℕ) (W : ExpTerm α) : ExpTerm α :=
  .pow (.const 2) (.add (.mul W (.const (k + 1))) (.const 1))

@[simp] theorem eval_outerBaseTerm (k : ℕ) (W : ExpTerm α) (v : α → ℕ) :
    (outerBaseTerm k W).eval v = 2 ^ (W.eval v * (k + 1) + 1) := rfl

/-- **Outer block lookup at a variable index.** -/
def blockTerm (k : ℕ) (W R I : ExpTerm α) : ExpTerm α :=
  .mod (.div R (.pow (outerBaseTerm k W) I)) (outerBaseTerm k W)

@[simp] theorem eval_blockTerm (k : ℕ) (W R I : ExpTerm α) (v : α → ℕ) :
    (blockTerm k W R I).eval v
      = configField (W.eval v * (k + 1) + 1) (R.eval v) (I.eval v) := rfl

/-! ### The obligation -/

/-- **The obligation for one program**: a bounded conjunction of step relations over a variable
number of block indices, bundled with the two facts any proof of it would have to assume anyway.

Stated with `N`, `W`, `R` as terms and the index quantified semantically, so that it cannot be
satisfied by making the index a numeral or by assuming a representable lookup function.

Separated from `Aggregation` because it is provable for particular programs — see
`Spike/SelectorSliceDioph` — long before it is provable for all of them, and the endpoint below
only ever needs it at the one program it is applied to. -/
def StepBundle (P : Program k) (N W R : ExpTerm α) : Set (α → ℕ) :=
  {v : α → ℕ |
    P.length < 2 ^ W.eval v ∧
    Nat.IsBinarySubmask (R.eval v) (guardMask (W.eval v * (k + 1)) (N.eval v + 1)) ∧
    ∀ i < N.eval v,
      EncodedStep P (W.eval v)
        (configField (W.eval v * (k + 1) + 1) (R.eval v) i)
        (configField (W.eval v * (k + 1) + 1) (R.eval v) (i + 1))}

/-- **The sole remaining representability obligation of #21**: `StepBundle`, uniformly in the
program. -/
def Aggregation (k : ℕ) : Prop :=
  ∀ {α : Type} (P : Program k) (N W R : ExpTerm α), ExpDioph (StepBundle P N W R)

/-! ### Everything else -/

/-- The witness block of `expDioph_accepts`: `0` is the run length, `1` the width, `2` the
packed run. There is no fourth witness — the geometric sum moved inside `Aggregation`. -/
def runBody (P : Program (k + 1)) (X Y : ExpTerm α) : Set ((α ⊕ Fin 3) → ℕ) :=
  {u | (X.map Sum.inl).eval u < 2 ^ u (Sum.inr 1) ∧
    (Y.map Sum.inl).eval u < 2 ^ u (Sum.inr 1) ∧
    configField (u (Sum.inr 1) * (k + 1 + 1) + 1) (u (Sum.inr 2)) 0
      = 2 ^ u (Sum.inr 1) * (X.map Sum.inl).eval u ∧
    configField (u (Sum.inr 1) * (k + 1 + 1) + 1) (u (Sum.inr 2)) (u (Sum.inr 0))
      = P.length + 2 ^ u (Sum.inr 1) * (Y.map Sum.inl).eval u ∧
    (P.length < 2 ^ u (Sum.inr 1) ∧
      Nat.IsBinarySubmask (u (Sum.inr 2))
        (guardMask (u (Sum.inr 1) * (k + 1 + 1)) (u (Sum.inr 0) + 1)) ∧
      ∀ i < u (Sum.inr 0),
        EncodedStep P (u (Sum.inr 1))
          (configField (u (Sum.inr 1) * (k + 1 + 1) + 1) (u (Sum.inr 2)) i)
          (configField (u (Sum.inr 1) * (k + 1 + 1) + 1) (u (Sum.inr 2)) (i + 1)))}

theorem expDioph_runBody_of_bundle {P : Program (k + 1)}
    (hP : ∀ {β : Type} (N W R : ExpTerm β), ExpDioph (StepBundle P N W R)) (X Y : ExpTerm α) :
    ExpDioph (runBody P X Y) := by
  refine ExpDioph.congr (ExpDioph.and
    (ExpDioph.of_lt (s := X.map Sum.inl) (t := widthTerm (.var (Sum.inr 1)))) (ExpDioph.and
    (ExpDioph.of_lt (s := Y.map Sum.inl) (t := widthTerm (.var (Sum.inr 1)))) (ExpDioph.and
    (ExpDioph.of_eq
      (s := blockTerm (k + 1) (.var (Sum.inr 1)) (.var (Sum.inr 2)) (.const 0))
      (t := .mul (widthTerm (.var (Sum.inr 1))) (X.map Sum.inl))) (ExpDioph.and
    (ExpDioph.of_eq
      (s := blockTerm (k + 1) (.var (Sum.inr 1)) (.var (Sum.inr 2)) (.var (Sum.inr 0)))
      (t := .add (.const P.length) (.mul (widthTerm (.var (Sum.inr 1))) (Y.map Sum.inl))))
    (hP (.var (Sum.inr 0)) (.var (Sum.inr 1)) (.var (Sum.inr 2))))))) ?_
  intro u
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, runBody, StepBundle, widthTerm, ExpTerm.eval,
    eval_blockTerm]

theorem expDioph_runBody (hagg : Aggregation (k + 1)) (P : Program (k + 1)) (X Y : ExpTerm α) :
    ExpDioph (runBody P X Y) :=
  expDioph_runBody_of_bundle (fun {β} N W R => hagg (α := β) P N W R) X Y

/-- **The endpoint, for a single program.**

Every conjunct of `accepts_iff_exists_encodedRun` other than the bundle is discharged here:
the input and output bounds, and the two endpoint equalities. Only `StepBundle` for the one
program in hand is assumed, so a program whose aggregation is provable is representable
outright, without waiting for `Aggregation`. -/
theorem expDioph_accepts_of_bundle {P : Program (k + 1)}
    (hP : ∀ {β : Type} (N W R : ExpTerm β), ExpDioph (StepBundle P N W R)) (X Y : ExpTerm α) :
    ExpDioph {v : α → ℕ | Accepts P (X.eval v) (Y.eval v)} := by
  refine ExpDioph.congr (ExpDioph.ex (expDioph_runBody_of_bundle hP X Y)) fun v => ?_
  simp only [runBody, Set.mem_setOf_eq, ExpTerm.eval_map, Sum.elim_comp_inl, Sum.elim_inr]
  rw [accepts_iff_exists_encodedRun]
  simp only [EncodedRun, configCode_unaryConfig, Nat.zero_add]
  constructor
  · rintro ⟨u, hx, hy, h0, hn, hlen, hmask, hstep⟩
    exact ⟨u 0, u 1, u 2, hx, hy, hlen, hmask, h0, hn, hstep⟩
  · rintro ⟨n, w, R, hx, hy, hlen, hmask, h0, hn, hstep⟩
    exact ⟨![n, w, R], hx, hy, h0, hn, hlen, hmask, hstep⟩

/-- **The endpoint, conditional on aggregation.** -/
theorem expDioph_accepts (hagg : Aggregation (k + 1)) (P : Program (k + 1)) (X Y : ExpTerm α) :
    ExpDioph {v : α → ℕ | Accepts P (X.eval v) (Y.eval v)} :=
  expDioph_accepts_of_bundle (fun {β} N W R => hagg (α := β) P N W R) X Y

end RegisterMachine

end Hilbert10
