module

public import Mathlib
public import Mathproof.Manin72Full.GlueStollVariableChange
public import Mathproof.Manin72Full.GlueStollWeakMordellWeil

@[expose] public section

/-!
# The Mordell-Weil Theorem

The goal of this file is the **Mordell-Weil Theorem**: the group `E(K)` of `K`-rational
points of an elliptic curve `E` over a number field `K` is finitely generated. It comes in
three versions:

* `fg_point`: for `E` given by an equation `y² = x³ + a₂x² + a₄x + a₆` (that is, with
  `a₁ = a₃ = 0`) over the fraction field `K` of a Dedekind domain, where `K` has admissible
  absolute values satisfying the Northcott property and the needed class-group and unit-group
  finiteness statements are taken as hypotheses;
* `fg_point_of_variableChange`: for an arbitrary `E` over such a `K` with `2` invertible,
  by completing the square and transferring along the isomorphism of point groups from
  `EllipticCurves.VariableChange`;
* `fg_point_of_numberField`: for an arbitrary `E` over a number field, where all hypotheses
  are theorems.

The proof is by descent (`AddCommGroup.fg_of_descent'`, in Mathlib): the Weak Mordell-Weil
Theorem of `EllipticCurves.WeakMordellWeil` provides the finiteness of `E(K)/2E(K)`,
and the naïve height `h(P) = logHeight (x(P))` provides the required height function. The
main technical step on the way, and the bulk of this file, is the *approximate parallelogram
law* `∃ C, ∀ P Q : E(K), |h(P+Q) + h(P-Q) - 2*h(P) - 2*h(Q)| ≤ C`
(`approx_parallelogram_law`), proved via the addition-and-multiplication map on
`x`-coordinates and the bounds on heights of images under tuples of homogeneous polynomials.
Together with the Northcott property it also yields the
finiteness of sets of points of bounded naïve height (`finite_naiveHeight_le`) and of the
torsion subgroup of `E(K)` (`finite_torsion`).
-/

/-
We work with affine points; this seems to be quite a bit less painful
than using projective points.
-/

namespace WeierstrassCurve.Affine

variable {R : Type*} [CommRing R] {W' : Affine R}

/-!
### `sym2x` and the addition-and-multiplication map

We show that the following diagram commutes.

```
  Sym² W ∋ {P, Q} ↦ {P+Q, P-Q} ∈ Sym² W
     ↓ sym2x                        ↓ sym2x
     ℙ²       - addSubMap -→        ℙ²
```

Here `W` is an arbitrary Weierstrass curve; the formulas are expressed in terms of the
`b`-invariants `b₂, b₄, b₆, b₈`.
-/

--#40303

open MvPolynomial Nat

variable {F : Type*} [Field F] {W : Affine F}

section Decidable

variable [DecidableEq F]

end Decidable

-- end #40303

private lemma Point.sym2x_P_P_eq_addSubMap (P : W.Point) :
    sym2x P P = fun i ↦ (addSubMap W i).eval <| P.sym2x 0 := by
  match P with
  | 0 =>
    simp only [sym2x_zero_zero, succ_eq_add_one, reduceAdd, addSubMap, Fin.isValue]
    ext i : 1
    fin_cases i <;> simp
  | some .. =>
    simp only [sym2x_some_some, succ_eq_add_one, reduceAdd, sym2x_some_zero, addSubMap, Fin.isValue]
    ext i : 1
    fin_cases i <;> simp [pow_two, two_mul]

section Decidable

variable [DecidableEq F]

private lemma Point.sym2x_P_add_P_zero (P : W.Point) :
    ∃ t : F, t ≠ 0 ∧ t • sym2x (P + P) 0 = fun i ↦ (addSubMap W i).eval <| P.sym2x P := by
  match P with
  | 0 =>
    refine ⟨1, one_ne_zero, ?_⟩
    rw [add_zero, sym2x_zero_zero, one_smul, addSubMap]
    ext i : 1
    fin_cases i <;> simp
  | some x y h =>
    have Heq := (W.equation_iff x y).mp h.1
    have Hrs : (fun i ↦ (addSubMap W i).eval <| (some x y h).sym2x (some x y h)) =
          ![x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈,
            4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆, 0] := by
      ext i : 1
      fin_cases i <;> simp [addSubMap] <;> ring
    rw [Hrs]
    by_cases! H : y = W.negY x y
    · have H' := (den_duplication_eq_zero_iff h.1).mpr H
      rw [H', add_self_of_Y_eq H, sym2x_zero_zero]
      refine ⟨_, den_duplication_ne_zero_or_num_duplication_ne_zero h |>.neg_resolve_left H', ?_⟩
      simp
    · have H' := (den_duplication_eq_zero_iff h.1).not.mpr H
      refine ⟨_, H', ?_⟩
      simp [Point.sym2x_eq, Point.xRep_add_self_of_Y_ne h H, mul_div_cancel₀ _ H']

end Decidable

/-!
### The naïve height
-/

section AAV

open Height

variable [AdmissibleAbsValues F]

variable (W)

variable [W.toAffine.IsElliptic]

end AAV

section Northcott

open Height

variable [AdmissibleAbsValues F]

instance [Northcott (logHeight₁ (K := F))] : Northcott (Point.naiveHeight (F := F) (W := W)) := by
  eta_expand
  simp only [Point.naiveHeight_eq_logHeight₁]
  rw [← Function.comp_def]
  have : Filter.TendstoCofinite fun P : W.Point ↦ P.xRep 0 :=
    (Filter.tendstoCofinite_iff_finite_preimage_singleton _).mpr finite_preimage_xRep0
  exact Northcott.comp_of_finite_fibers ..

variable [Northcott (logHeight₁ (K := F))]

variable [DecidableEq F] [W.toAffine.IsElliptic]

/-- **The Mordell-Weil Theorem**, general version: `E(K)` is finitely generated, for an
elliptic curve `E` given by an equation `y² = f(x)` with a monic cubic `f` (`a₁ = a₃ = 0`)
over a field `K` such that
* `K` has admissible absolute values satisfying the Northcott property (so heights work);
* `K` is the fraction field of a Dedekind domain `R`; and
* for each irreducible factor `p` of `f`, the integral closure of `R` in `K[X]/(p)` has
  finite class group and finitely generated unit group.

For `K` a number field all of these hold; see `fg_point_of_numberField`.

Note that the per-factor hypotheses cannot be replaced by the corresponding hypotheses on `R`
itself: by a theorem of Claborn, refined by Leedham-Green and by Clark
(*Elliptic Dedekind domains revisited*, Enseign. Math. 55 (2009)), **every** abelian group is
the class group of the integral closure of a PID in a separable *quadratic* field extension,
so `Finite (ClassGroup R)` gives no control over the class groups of the factors. (Whether
adding `Group.FG Rˣ` rescues the implication appears to be unknown; all known proofs of the
per-factor statements require `K` to be a global field.) -/
theorem fg_point (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R F]
    [IsFractionRing R F] [W.IsCharNeTwoNF]
    [(p : W.f.Factors_stoll) → Finite (ClassGroup (W.ringOfIntegersFactor R p))]
    [(p : W.f.Factors_stoll) → Group.FG (W.ringOfIntegersFactor R p)ˣ] :
    AddGroup.FG W.Point := by
  have H₂ (P : W.Point) : 0 ≤ P.naiveHeight := by
    rw [Point.naiveHeight_eq_logHeight P]
    positivity
  obtain ⟨C, hC⟩ := approx_parallelogram_law W
  exact AddCommGroup.fg_of_descent' (W.finite_index_range_nsmulAddMonoidHom_two R) H₂ hC

/-- **The Mordell-Weil Theorem** for an arbitrary Weierstrass curve: `E(K)` is finitely
generated, given an admissible change of variables `C` bringing `E` into the normal form
`y² = cubic` (i.e., `a₁ = a₃ = 0`), together with the finiteness hypotheses of `fg_point`
for the model `C • E`. The result is transferred along the isomorphism of point groups
`Point.equivVariableChange_stoll`.

Such a `C` exists whenever `2` is invertible in `K`
(`WeierstrassCurve.exists_variableChange_isCharNeTwoNF`, completing the square). -/
theorem fg_point_of_variableChange (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R F]
    [IsFractionRing R F] (C : VariableChange F) [(C • W).IsCharNeTwoNF]
    [(p : (C • W).toAffine.f.Factors_stoll) →
      Finite (ClassGroup ((C • W).toAffine.ringOfIntegersFactor R p))]
    [(p : (C • W).toAffine.f.Factors_stoll) →
      Group.FG ((C • W).toAffine.ringOfIntegersFactor R p)ˣ] :
    AddGroup.FG W.Point := by
  have := fg_point (W := (C • W).toAffine) R
  exact AddGroup.fg_of_surjective (f := (Point.equivVariableChange_stoll W C).toAddMonoidHom)
    (Point.equivVariableChange_stoll W C).surjective

end Northcott

section NumberField

open NumberField

variable {F : Type*} [Field F] [NumberField F] [DecidableEq F] {W : Affine F}
  [W.toAffine.IsElliptic]

/-- **The Mordell-Weil Theorem**: the group `E(K)` of `K`-rational points of an elliptic
curve `E` over a number field `K` is finitely generated.

The square on the left-hand side is completed by an admissible change of variables (possible
since `K` has characteristic `0`), and the finiteness hypotheses of `fg_point` for the
resulting model are the class number theorem and Dirichlet's unit theorem. -/
theorem fg_point_of_numberField : AddGroup.FG W.Point := by
  have := invertibleOfNonzero (two_ne_zero (α := F))
  obtain ⟨C, hC⟩ := exists_variableChange_isCharNeTwoNF (W := W)
  have (p : (C • W).toAffine.f.Factors_stoll) :
      Finite (ClassGroup ((C • W).toAffine.ringOfIntegersFactor (𝓞 F) p)) :=
    NumberField.finite_classGroup_integralClosure F (AdjoinRoot (p : Polynomial F))
  have (p : (C • W).toAffine.f.Factors_stoll) :
      Group.FG ((C • W).toAffine.ringOfIntegersFactor (𝓞 F) p)ˣ :=
    NumberField.fg_units_integralClosure F (AdjoinRoot (p : Polynomial F))
  exact fg_point_of_variableChange (𝓞 F) C

end NumberField

end WeierstrassCurve.Affine

end

-- P1-UP (2026-12-07): 20 declarations removed here because Mathlib v4.36 now ships them under the same
-- names (den_duplication_*, addX_*, Point.xRep_*, finite_preimage_xRep*, Point.sym2x_*, Point.naiveHeight*,
-- abs_logHeight_sym2x_sub_le, approx_parallelogram_law, finite_naiveHeight_le, finite_torsion).
