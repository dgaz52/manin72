module

public import Mathproof.Manin72Full.GlueStollVariableChange
import all Mathproof.Manin72Full.GlueStollVariableChange
public import Mathproof.ManinKPEllipticFixed
public import Mathproof.ManinKPAnalytic

@[expose] public section

/-! # Rank stability: statements and bookkeeping (Manin 7.2 full, lane 4)

* `MordellWeilNumberField` : the Mordell–Weil theorem (statement only; proved from Stoll's
  `EllipticCurves` in `GlueMordellWeil`, registered as a classical axiom as fallback).
* `KoymansPaganoRankStability` : the rank-stability existence theorem, an explicit hypothesis.
* `RankStableData` : what lanes 2/3 consume (short integral model, the multiplier `N`, a
  non-torsion base point), and `exists_rankStableData` deriving it.
-/

namespace ManinKP

open WeierstrassCurve WeierstrassCurve.Affine
open scoped NumberField

/-- The Mordell–Weil theorem over number fields (Mordell 1922, Weil 1929; Silverman AEC VIII.6.7):
the group of rational points of an elliptic curve over a number field is finitely generated. -/
def MordellWeilNumberField : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] (W : WeierstrassCurve K)
    [W.IsElliptic], Module.Finite ℤ W.toAffine.Point

/-- Rank stability in quadratic extensions: for every quadratic extension `L/K` of number fields
there is an elliptic curve `E/K` with `rk E(L) = rk E(K) > 0`.

This is equation (1.1) of Koymans–Pagano, *Hilbert's tenth problem via additive combinatorics*
(arXiv 2412.01768), proved there (Thm 2.4) for `L = K(i)` with `K` having at least 32 real places.
For ARBITRARY quadratic `L/K` with an elliptic curve it is Zywina, *Rank one elliptic curves and
rank stability* (arXiv 2505.16960, 2025), Thm 1.1 (even with both ranks equal to 1);
Alpöge–Bhargava–Ho–Shnidman (arXiv 2501.18774) prove the analogue with an abelian variety.
NOT formalized; never an axiom. Ranks are `Module.finrank ℤ` of the Mathlib point groups, which
are the actual ranks under Mordell–Weil. -/
def KoymansPaganoRankStability : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [DecidableEq K] [DecidableEq L], Module.finrank K L = 2 →
    ∃ W : WeierstrassCurve K, W.IsElliptic ∧
      Module.finrank ℤ (W.baseChange L).toAffine.Point = Module.finrank ℤ W.toAffine.Point ∧
      0 < Module.finrank ℤ W.toAffine.Point

/-- The conclusion of rank stability for one fixed pair `L/K`: an elliptic `E/K` with
`rk E(L) = rk E(K) > 0`. -/
def RankStableCurve (K L : Type) [Field K] [Field L] [Algebra K L]
    [DecidableEq K] [DecidableEq L] : Prop :=
  ∃ W : WeierstrassCurve K, W.IsElliptic ∧
    Module.finrank ℤ (W.baseChange L).toAffine.Point = Module.finrank ℤ W.toAffine.Point ∧
    0 < Module.finrank ℤ W.toAffine.Point

/-- The data consumed by the Poonen set: a short Weierstrass model `y² = x³ + a₄ x + a₆` over `K`
with integral coefficients, a multiplier `N ≥ 1` with `N • E(L) ⊆ E(K)`, and a non-torsion
point of `E(K)`. -/
structure RankStableData (K L : Type) [Field K] [Field L] [Algebra K L]
    [DecidableEq K] [DecidableEq L] where
  W : WeierstrassCurve K
  elliptic : W.IsElliptic
  a₁ : W.a₁ = 0
  a₂ : W.a₂ = 0
  a₃ : W.a₃ = 0
  a₄_int : IsIntegral ℤ W.a₄
  a₆_int : IsIntegral ℤ W.a₆
  N : ℕ
  N_pos : 0 < N
  nsmul_mem : ∀ R : (W.baseChange L).toAffine.Point,
    ∃ P : W.toAffine.Point, N • R = ellipticBasePoints W.toAffine (L := L) P
  P : W.toAffine.Point
  P_nontorsion : ∀ n : ℕ, 0 < n → n • P ≠ 0

section Transport

variable {F : Type*} [Field F] [DecidableEq F]

/-- Ranks are invariant under admissible changes of variables (Stoll's point isomorphism). -/
theorem finrank_point_variableChange (V : WeierstrassCurve F) [V.IsElliptic]
    (C : VariableChange F) :
    Module.finrank ℤ (C • V).toAffine.Point = Module.finrank ℤ V.toAffine.Point :=
  (Point.equivVariableChange_stoll V C).toIntLinearEquiv.finrank_eq

theorem finrank_point_eq_of_eq {V V' : WeierstrassCurve F} (h : V = V') :
    Module.finrank ℤ V.toAffine.Point = Module.finrank ℤ V'.toAffine.Point := by
  subst h; rfl

end Transport

/-- The scaling change of variables `x ↦ d²x, y ↦ d³y`, which multiplies `aᵢ` by `dⁱ`. -/
def scaleChange {F : Type*} [Field F] (d : F) (hd : d ≠ 0) : VariableChange F :=
  ⟨(Units.mk0 d hd)⁻¹, 0, 0, 0⟩

theorem scaleChange_smul {F : Type*} [Field F] (d : F) (hd : d ≠ 0) (V : WeierstrassCurve F) :
    (scaleChange d hd • V).a₁ = d * V.a₁ ∧ (scaleChange d hd • V).a₂ = d ^ 2 * V.a₂ ∧
      (scaleChange d hd • V).a₃ = d ^ 3 * V.a₃ ∧ (scaleChange d hd • V).a₄ = d ^ 4 * V.a₄ ∧
      (scaleChange d hd • V).a₆ = d ^ 6 * V.a₆ := by
  simp [scaleChange, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆]

theorem exists_int_mul_isIntegral {K : Type*} [Field K] [NumberField K] (x : K) :
    ∃ m : ℤ, m ≠ 0 ∧ IsIntegral ℤ ((m : K) * x) := by
  obtain ⟨y, hy, hi⟩ := exists_integral_multiples ℤ ℚ ({x} : Finset K)
  exact ⟨y, hy, by simpa [zsmul_eq_mul] using hi x (Finset.mem_singleton_self x)⟩

theorem isIntegral_intCast' {K : Type*} [Field K] (c : ℤ) : IsIntegral ℤ (c : K) := by
  simpa using (isIntegral_algebraMap (R := ℤ) (A := K) (x := c))

/-- Every elliptic curve over a number field has a short model with integral coefficients
related by an admissible change of variables. -/
theorem exists_short_integral_model {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K) :
    ∃ C : VariableChange K, (C • W).a₁ = 0 ∧ (C • W).a₂ = 0 ∧ (C • W).a₃ = 0 ∧
      IsIntegral ℤ (C • W).a₄ ∧ IsIntegral ℤ (C • W).a₆ := by
  have : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  have : Invertible (3 : K) := invertibleOfNonzero three_ne_zero
  obtain ⟨W₁, hs, hW₁⟩ : ∃ W₁ : WeierstrassCurve K, W₁.IsShortNF ∧ W₁ = W.toShortNF • W :=
    ⟨_, W.toShortNF_spec, rfl⟩
  obtain ⟨m₁, hm₁, hi₁⟩ := exists_int_mul_isIntegral W₁.a₄
  obtain ⟨m₂, hm₂, hi₂⟩ := exists_int_mul_isIntegral W₁.a₆
  let d : K := (m₁ : K) * m₂
  have hd : d ≠ 0 := mul_ne_zero (by exact_mod_cast hm₁) (by exact_mod_cast hm₂)
  obtain ⟨e1, e2, e3, e4, e6⟩ := scaleChange_smul d hd W₁
  refine ⟨scaleChange d hd * W.toShortNF, ?_⟩
  rw [mul_smul, ← hW₁, e1, e2, e3, e4, e6, hs.a₁, hs.a₂, hs.a₃]
  refine ⟨mul_zero _, mul_zero _, mul_zero _, ?_, ?_⟩
  · have : d ^ 4 * W₁.a₄ = ((m₁ ^ 3 * m₂ ^ 4 : ℤ) : K) * ((m₁ : K) * W₁.a₄) := by
      simp only [d]; push_cast; ring
    rw [this]
    exact (isIntegral_intCast' _).mul hi₁
  · have : d ^ 6 * W₁.a₆ = ((m₁ ^ 6 * m₂ ^ 5 : ℤ) : K) * ((m₂ : K) * W₁.a₆) := by
      simp only [d]; push_cast; ring
    rw [this]
    exact (isIntegral_intCast' _).mul hi₂

/-- Bookkeeping for one pair: a rank-stable curve plus Mordell–Weil give the Poonen data. -/
theorem exists_rankStableData_of_curve (hMW : MordellWeilNumberField)
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [DecidableEq K] [DecidableEq L] (hcurve : RankStableCurve K L) :
    Nonempty (RankStableData K L) := by
  obtain ⟨W, hW, hrank, hpos⟩ := hcurve
  obtain ⟨C, h1, h2, h3, h4, h6⟩ := exists_short_integral_model W
  let W' := C • W
  have hW' : W'.IsElliptic := inferInstance
  have : (W.baseChange L).IsElliptic := inferInstanceAs (W.map (algebraMap K L)).IsElliptic
  have : (W'.baseChange L).IsElliptic := inferInstanceAs (W'.map (algebraMap K L)).IsElliptic
  have hL : W'.baseChange L = C.map (algebraMap K L) • W.baseChange L :=
    (map_variableChange W C (algebraMap K L)).symm
  have rK : Module.finrank ℤ W'.toAffine.Point = Module.finrank ℤ W.toAffine.Point :=
    finrank_point_variableChange W C
  have rL : Module.finrank ℤ (W'.baseChange L).toAffine.Point =
      Module.finrank ℤ (W.baseChange L).toAffine.Point :=
    (finrank_point_eq_of_eq hL).trans (finrank_point_variableChange _ _)
  have : Module.Finite ℤ W'.toAffine.Point := hMW K W'
  have : Module.Finite ℤ (W'.baseChange L).toAffine.Point := hMW L (W'.baseChange L)
  -- the multiplier
  let B := ellipticBasePoints W'.toAffine (L := L)
  have hB : Module.finrank ℤ (LinearMap.range B) =
      Module.finrank ℤ (W'.baseChange L).toAffine.Point := by
    rw [← (LinearEquiv.ofInjective _ (ellipticBasePoints_injective W'.toAffine (L := L))).finrank_eq]
    change Module.finrank ℤ W'.toAffine.Point = _
    rw [rK, rL, hrank]
  obtain ⟨N, hN, hmul⟩ := exists_pos_nsmul_mem_of_equal_rank (LinearMap.range B) hB
  -- a non-torsion point
  have hnt : ¬ Module.IsTorsion ℤ W'.toAffine.Point := by
    rw [← Module.finrank_eq_zero_iff_isTorsion, rK]
    omega
  simp only [Module.IsTorsion, not_forall] at hnt
  obtain ⟨P, hP⟩ := hnt
  refine ⟨⟨W', hW', h1, h2, h3, h4, h6, N, hN, fun R => ?_, P, fun n hn h => hP ?_⟩⟩
  · obtain ⟨P', hP'⟩ := LinearMap.mem_range.mp (hmul R)
    exact ⟨P', hP'.symm⟩
  · refine ⟨⟨(n : ℤ), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hn.ne')⟩, ?_⟩
    change (n : ℤ) • P = 0
    rw [natCast_zsmul]; exact h

/-- Bookkeeping: rank stability plus Mordell–Weil give the data of the Poonen set. -/
theorem exists_rankStableData (hMW : MordellWeilNumberField) (hKP : KoymansPaganoRankStability)
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [DecidableEq K] [DecidableEq L] (hd : Module.finrank K L = 2) :
    Nonempty (RankStableData K L) :=
  exists_rankStableData_of_curve hMW K L (hKP K L hd)

end ManinKP
