module

public import Mathlib.Computability.Reduce
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Quotient.Bilinear

@[expose] public section

/-!
# Manin's Conjecture 7.2: bilinear equations over `ℤ` are undecidable

Source: F. Manin, *Rational homotopy type and computability*, Found. Comput. Math. 23 (2023),
no. 5, 1817–1849, doi:10.1007/s10208-022-09582-8, arXiv:2007.10632, Conjecture 7.2.
This source is cited below as [Man23].

Let `B : ℤ^m × ℤ^n → ℤ^p` be a `ℤ`-bilinear map. The decision problem `Q-BLIN(B)` of [Man23, §7]
has as instances the finite systems

  `∑_{i,j} a^{(q)}_{ij} · B(u_i, v_j) = c_q`   (`q = 1, …, s`),

with given coefficients `a^{(q)}_{ij} ∈ ℤ` and right-hand sides `c_q ∈ ℤ^p`, and asks whether there
are vectors `u_1, …, u_r ∈ ℤ^m` and `v_1, …, v_r ∈ ℤ^n` satisfying every equation.
[Man23, Conjecture 7.2] states that `Q-BLIN(B)` is undecidable for every nonzero `B`.

This file states that conjecture. It imports Mathlib only. The definitions below encode an instance
of `Q-BLIN(B)` as finite data over `ℤ` and `ℕ`, so that "undecidable" is the Mathlib statement
`¬ ComputablePred _` for the standard `Primcodable` structure on lists, products, `ℤ` and `ℕ`.

The encoding does not fix the number `r` of unknown vectors in advance. Unknowns are indexed by all
natural numbers, `u : ℕ → ℤ^m` and `v : ℕ → ℤ^n`, and a system mentions only finitely many of them.
This is the same problem: a system mentions indices below some `r`, and the values of `u` and `v`
at the other indices are irrelevant.
-/

namespace ManinBilinear

/-- One term `a · B(u_i, v_j)` of a bilinear equation, encoded as the triple `(a, i, j)`:
`a : ℤ` is the coefficient, `i : ℕ` is the index of the unknown `u_i` in the left argument of `B`,
and `j : ℕ` is the index of the unknown `v_j` in the right argument of `B`. -/
abbrev RawTerm := ℤ × ℕ × ℕ

/-- One equation `∑_k a_k · B(u_{i_k}, v_{j_k}) = c` of a `Q-BLIN(B)` instance, encoded as a
pair: the finite list of the terms `(a_k, i_k, j_k)` of the left-hand side, and a list of integers
giving the coordinates of the right-hand side `c ∈ ℤ^p` (read by `rhsVector`). A pair of indices
may occur in several terms; the terms are added. -/
abbrev RawEquation := List RawTerm × List ℤ

/-- An instance of `Q-BLIN(B)` [Man23, §7]: a finite list of equations, to be satisfied
simultaneously by one choice of the unknowns `u_i`, `v_j`. -/
abbrev RawSystem := List RawEquation

/-- The right-hand side `c ∈ ℤ^p` encoded by a list of integers: the `i`-th coordinate of `c` is
the `i`-th entry of the list (counting from `0`), and it is `0` when the list has no such entry.
Entries at positions `≥ p` are ignored. Every vector of `ℤ^p` is encoded by some list. -/
def rhsVector {p : ℕ} (c : List ℤ) : Fin p → ℤ :=
  fun i => c[i.val]?.getD 0

/-- The value in `ℤ^p` of the left-hand side `∑_{(a,i,j) ∈ ts} a · B(u_i, v_j)` of an equation
with term list `ts`, at the assignment `u : ℕ → U`, `v : ℕ → V` of the unknowns. Here `U` and `V`
are arbitrary abelian groups (`ℤ`-modules); in Manin's problem `U = ℤ^m` and `V = ℤ^n`. -/
def evalTerms {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    [Module ℤ U] [Module ℤ V] {p : ℕ}
    (B : U →ₗ[ℤ] V →ₗ[ℤ] (Fin p → ℤ)) (u : ℕ → U) (v : ℕ → V)
    (ts : List RawTerm) : Fin p → ℤ :=
  (ts.map fun t => t.1 • B (u t.2.1) (v t.2.2)).sum

/-- Solvability of an instance `S` of `Q-BLIN(B)`: there are values `u_i ∈ U` and `v_j ∈ V` of the
unknowns such that every equation `(ts, c)` of `S` holds, that is,
`∑_{(a,i,j) ∈ ts} a · B(u_i, v_j) = c` in `ℤ^p`. For `U = ℤ^m`, `V = ℤ^n` the set of systems `S`
with `rawSat B S` is the set of yes-instances of Manin's problem `Q-BLIN(B)` [Man23, §7]. -/
def rawSat {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    [Module ℤ U] [Module ℤ V] {p : ℕ}
    (B : U →ₗ[ℤ] V →ₗ[ℤ] (Fin p → ℤ)) (S : RawSystem) : Prop :=
  ∃ (u : ℕ → U) (v : ℕ → V),
    ∀ e ∈ S, evalTerms B u v e.1 = rhsVector e.2

end ManinBilinear

/-- **Manin's Conjecture 7.2** [Man23, Conjecture 7.2]. For every nonzero `ℤ`-bilinear map
`B : ℤ^m × ℤ^n → ℤ^p`, the problem `Q-BLIN(B)` is undecidable: no algorithm decides whether a
given finite system of equations `∑_{i,j} a_{ij} · B(u_i, v_j) = c` has a solution in vectors
`u_i ∈ ℤ^m`, `v_j ∈ ℤ^n`. -/
theorem ManinKP.Manin72Unconditional.manin72 :
    ∀ {m n p : ℕ} (B : (Fin m → ℤ) →ₗ[ℤ] (Fin n → ℤ) →ₗ[ℤ] (Fin p → ℤ)), B ≠ 0 →
      ¬ ComputablePred (ManinBilinear.rawSat B) := sorry
