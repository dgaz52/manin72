module

public import Mathproof.Manin72Full.GlueKPLiteral
public import Mathproof.Manin72Full.GlueMordellWeil
public import Mathproof.ManinKPTwistRank

@[expose] public section

/-! # Blueprint for discharging rank stability (Manin 7.2 full, lane 6)

Top-level statements of the two literature routes to the explicit hypotheses
`KoymansPaganoRankStability` / `KoymansPaganoCorollary25`, and the compositions, proved.
The full lemma DAG was kept in a separate planning note.

* **Zywina route** (arXiv 2505.16960, Thm 1.5 + §4). `ZywinaCore`: for every number field `K`
  and nonsquare `D ∈ K` there are `a, b` with `ab(a+b)(a-b) ≠ 0` such that the curve
  `E_{a,b,1} : y² = x³ + 4a(a+b) x² + 2a(a+b)²(a-b) x` has positive rank and its quadratic twist
  `E_{a,b,D}` by `D` has rank `0`. Proved here: `ZywinaCore → KoymansPaganoRankStability`
  (the in-tree hypothesis, for ALL quadratic `L/K`), using Mordell–Weil (proved, Stoll port)
  and `elliptic_rank_stable_of_nonsquare_twist_rank_zero`.
* **Koymans–Pagano route** (arXiv 2412.01768v3, Thm 2.4 ⇒ Cor 2.5). `KPTheorem24` plus the
  real-place count `KPRealPlaceBound` give `KoymansPaganoCorollary25`, which `manin72_kp25`
  consumes.
-/

namespace ManinKP

open WeierstrassCurve WeierstrassCurve.Affine NumberField
open scoped WeierstrassCurve.Affine

/-! ## Zywina's family -/

/-- Zywina's curve `E_{a,b,d} : y² = x³ + 4a(a+b)d x² + 2a(a+b)²(a-b)d² x`
(arXiv 2505.16960, eq. (1.1) for `d = 1`, eq. (2.3) in general). -/
def zywinaCurve {K : Type*} [CommRing K] (a b d : K) : WeierstrassCurve K :=
  ⟨0, 4 * a * (a + b) * d, 0, 2 * a * (a + b) ^ 2 * (a - b) * d ^ 2, 0⟩

theorem zywinaCurve_Δ {K : Type*} [CommRing K] (a b d : K) :
    (zywinaCurve a b d).Δ = 2 ^ 9 * a ^ 3 * (a + b) ^ 7 * (a - b) ^ 2 * d ^ 6 := by
  simp only [zywinaCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem zywinaCurve_isElliptic {K : Type*} [Field K] [CharZero K] {a b d : K}
    (hab : a * b * (a + b) * (a - b) ≠ 0) (hd : d ≠ 0) : (zywinaCurve a b d).IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  rw [zywinaCurve_Δ]
  have ha : a ≠ 0 := fun h => hab (by rw [h]; ring)
  have hp : a + b ≠ 0 := fun h => hab (by rw [h]; ring)
  have hm : a - b ≠ 0 := fun h => hab (by rw [h]; ring)
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h2)
    (pow_ne_zero _ ha)) (pow_ne_zero _ hp)) (pow_ne_zero _ hm)) (pow_ne_zero _ hd)

/-- `E_{a,b,D}` is the quadratic twist of `E_{a,b,1}` by `D`, on the nose. -/
theorem shortQuadraticTwist_zywinaCurve {K : Type*} [Field K] (a b D : K) :
    shortQuadraticTwist (zywinaCurve a b 1).toAffine D = (zywinaCurve a b D).toAffine := by
  simp only [shortQuadraticTwist, zywinaCurve, WeierstrassCurve.toAffine]
  congr 1 <;> ring

/-- **Zywina, Theorem 1.5 + Lemma 4.1 (existence of `a, b`)**, as consumed downstream.
NOT formalized; the blueprint decomposes it (KP-BLUEPRINT.md, nodes Z1–Z14). -/
def ZywinaCore : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] (D : K), ¬ IsSquare D →
    ∃ a b : K, a * b * (a + b) * (a - b) ≠ 0 ∧
      0 < Module.finrank ℤ (zywinaCurve a b 1).toAffine.Point ∧
      Module.finrank ℤ (zywinaCurve a b D).toAffine.Point = 0

/-- Every quadratic extension in characteristic `0` is `K(√D)` with `D` a nonsquare of `K`. -/
theorem exists_sqrt_generator {K L : Type*} [Field K] [Field L] [Algebra K L] [CharZero K]
    [IsGalois K L] (hd : Module.finrank K L = 2) :
    ∃ (t : L) (D : K), t ^ 2 = algebraMap K L D ∧ ¬ IsSquare D := by
  haveI : FiniteDimensional K L := Module.finite_of_finrank_pos (by omega)
  have hc := (IsGalois.card_aut_eq_finrank K L).trans hd
  obtain ⟨s, hs, _⟩ := (Nat.card_eq_two_iff' (1 : L ≃ₐ[K] L)).mp hc
  have hfix (y : L) (hy : s y = y) : ∃ c : K, algebraMap K L c = y :=
    mem_range_of_quadraticAut_fixed hd s hs y hy
  have hne : ∃ y : L, s y ≠ y := by
    by_contra h
    push_neg at h
    exact hs (AlgEquiv.ext h)
  obtain ⟨y, hy⟩ := hne
  have hs2 : ∀ z : L, s (s z) = z := by
    intro z
    have : s * s = 1 := by
      have h1 : orderOf s = 2 := by
        have hdvd : orderOf s ∣ 2 := hc ▸ orderOf_dvd_natCard s
        rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h | h
        · exact absurd (orderOf_eq_one_iff.mp h) hs
        · exact h
      rw [← sq, ← h1, pow_orderOf_eq_one]
    exact congrArg (fun f : L ≃ₐ[K] L => f z) this
  let t : L := y - s y
  have hst : s t = -t := by simp only [t, map_sub, hs2]; ring
  have ht0 : t ≠ 0 := fun h => hy (by
    have h' : y - s y = 0 := h
    exact (sub_eq_zero.mp h').symm)
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have hneg (h : -t = t) : False := by
    have h2 : (2 : L) * t = 0 := by linear_combination -h
    exact ht0 ((mul_eq_zero.mp h2).resolve_left two_ne_zero)
  obtain ⟨D, hD⟩ := hfix (t ^ 2) (by rw [map_pow, hst]; ring)
  refine ⟨t, D, hD.symm, ?_⟩
  rintro ⟨c, rfl⟩
  have hsq : t ^ 2 = (algebraMap K L c) ^ 2 := by rw [← hD, map_mul, sq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · have : s t = t := by rw [h, AlgEquiv.commutes]
    rw [hst] at this
    exact hneg this
  · have : s t = t := by rw [h, map_neg, AlgEquiv.commutes]
    rw [hst] at this
    exact hneg this

/-- **Composition (Zywina route).** `ZywinaCore` discharges the in-tree hypothesis
`KoymansPaganoRankStability` for every quadratic extension. -/
theorem koymansPaganoRankStability_of_zywinaCore (hZ : ZywinaCore) :
    KoymansPaganoRankStability := by
  intro K L _ _ _ _ _ _ _ hd
  haveI : Algebra.IsQuadraticExtension K L := { finrank_eq_two' := hd }
  haveI : FiniteDimensional K L := Module.finite_of_finrank_pos (by omega)
  obtain ⟨t, D, ht2, hDns⟩ := exists_sqrt_generator (K := K) (L := L) hd
  obtain ⟨a, b, hab, hpos, hzero⟩ := hZ K D hDns
  have hD0 : D ≠ 0 := by rintro rfl; exact hDns ⟨0, by ring⟩
  haveI hE := zywinaCurve_isElliptic hab (one_ne_zero (α := K))
  haveI hED := zywinaCurve_isElliptic hab hD0
  let W := (zywinaCurve a b 1).toAffine
  haveI : (W⁄L).IsElliptic := inferInstanceAs ((zywinaCurve a b 1).map (algebraMap K L)).IsElliptic
  haveI : Module.Finite ℤ ((zywinaCurve a b 1).baseChange L).toAffine.Point :=
    mordellWeilNumberField L _
  haveI : Module.Finite ℤ (zywinaCurve a b D).toAffine.Point := mordellWeilNumberField K _
  have e := shortQuadraticTwist_zywinaCurve a b D
  haveI : ((shortQuadraticTwist W D)⁄K).IsElliptic := by
    change (zywinaCurve a b D).IsElliptic.{0} at hED
    rw [show (shortQuadraticTwist W D)⁄K = (zywinaCurve a b D).toAffine from e]
    exact hED
  haveI : Module.Finite ℤ ((shortQuadraticTwist W D)⁄K).Point := by
    rw [show (shortQuadraticTwist W D)⁄K = (zywinaCurve a b D).toAffine from e]
    infer_instance
  have hr : Module.finrank ℤ ((shortQuadraticTwist W D)⁄K).Point = 0 := by
    rw [show (shortQuadraticTwist W D)⁄K = (zywinaCurve a b D).toAffine from e]
    exact hzero
  have key := elliptic_rank_stable_of_nonsquare_twist_rank_zero W rfl rfl D hDns t ht2 hd hr
  exact ⟨zywinaCurve a b 1, hE, key.symm, hpos⟩

/-! ## Koymans–Pagano route -/

/-- **Koymans–Pagano, Theorem 2.4** (arXiv 2412.01768v3, §2, proved in §5): `K` with at least 32
real places, `L = K(i)`. NOT formalized. -/
def KPTheorem24 : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [DecidableEq K] [DecidableEq L],
    Module.finrank K L = 2 → (∃ i : L, i ^ 2 = -1) → 32 ≤ InfinitePlace.nrRealPlaces K →
    RankStableCurve K L

/-- The group-theoretic step "Theorem 2.4 ⇒ Corollary 2.5" of KP §2: under (i)–(iii) of Cor 2.5,
`K` has at least `[K₀ : ℚ] = 64 ≥ 32` real places (centralizer count, eq. (2.1)).
A lane target; purely Galois theory, no arithmetic. -/
def KPRealPlaceBound : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [DecidableEq K] [DecidableEq L],
    Module.finrank K L = 2 → (∃ i : L, i ^ 2 = -1) → IsGalois ℚ L →
    (∃ w : InfinitePlace K, w.IsReal) →
    (∀ p ∈ kpPrimes, ∃ x : K, x ^ 2 = (p : K)) →
    32 ≤ InfinitePlace.nrRealPlaces K

/-- **Composition (KP route).** -/
theorem koymansPaganoCorollary25_of_theorem24 (h24 : KPTheorem24) (hpl : KPRealPlaceBound) :
    KoymansPaganoCorollary25 := by
  intro K L _ _ _ _ _ _ _ hd hi hgal hreal hsq
  exact h24 K L hd hi (hpl K L hd hi hgal hreal hsq)

end ManinKP

