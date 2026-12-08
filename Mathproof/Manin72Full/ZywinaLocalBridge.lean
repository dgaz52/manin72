module

public import Mathproof.Manin72Full.ZywinaLocalImages
public import Mathproof.Manin72Full.KPTwistSelmerFinite
public import Mathproof.Manin72Full.ZywinaSelmerPhi
public import Mathproof.Manin72Full.TauHilbertLocal

@[expose] public section

/-! # Bridge: lane 8 local images ⟶ lane 9/10 hypotheses for `selPhi (zA a b d) (zB a b d)`

For lane 10's `ZywinaPhiHat.selPhi (zA a b d) (zB a b d)` (Kummer images over `v.adicCompletion K`):

* `selPhi_le_selmerGroup` : if outside `T ∪ {q₁, q₂}` the primes are odd and `a`, `a + b`, `d`
  are units, then `selPhi ≤ K(T ∪ {q₁,q₂}, 2)`: the hypothesis `hSel` of
  `ZywinaSelmer.selmer_eq_of_data` / `card_selPhi_eq_two_of_data`.
* `selPhi_locRes_eq_one` : at an odd prime `p` with `v_p(a) = v_p(a+b) = v_p(d) = 0`,
  `v_p(a - b) = 1` (Zywina Lemma 2.2(ii), case `m = (0,0,1)`), every class of `selPhi` is locally
  trivial: `∀ σ ∈ selPhi, locRes p σ = 1`. This is `hSel₀` (at `p₀`) and the `Sel ⊆ ker locRes`
  inputs at `S₃` and at `q₃` (for `hP_of_q₃`).
* `finCard_eq_one_of_case001` : in the same situation the local image is trivial,
  `ZywinaPhiHat.finCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) p = 1` (lane 10's `hS3`, `hq3`).

Hensel at odd places: lane 12's `TauHilbert.adicCompletion_isSquare_of_val_sub_one_lt`.
-/

namespace ManinKP.ZywinaLocal

open WeierstrassCurve WeierstrassCurve.Affine Polynomial IsDedekindDomain NumberField
open ManinKP.TwistSelmer
open scoped NumberField

section Generic

variable {L : Type*} [Field L]

theorem sqClass_eq_sqc (x : L) : ZywinaPhiHat.sqClass x = sqc x := by
  by_cases hx : x = 0
  · rw [hx, sqc_zero]; unfold ZywinaPhiHat.sqClass; exact dif_pos rfl
  · rw [sqc_of_ne hx]; unfold ZywinaPhiHat.sqClass; exact dif_neg hx

lemma zywina_eq_iff {a b d x y : L}
    (h : y ^ 2 = x ^ 3 + (-2 * ZywinaPhiHat.zA a b d) * x ^ 2 +
      (ZywinaPhiHat.zA a b d ^ 2 - 4 * ZywinaPhiHat.zB a b d) * x) :
    (isoCurve' (4 * a * (a + b) * d) (2 * a * (a + b) ^ 2 * (a - b) * d ^ 2)).toAffine.Equation
      x y := by
  rw [isoCurve'_eq, (isK_kCurve _ _).equation_iff]
  simp only [ZywinaPhiHat.zA, ZywinaPhiHat.zB] at h
  linear_combination h

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (ν : Valuation L Γ₀)

/-- At a good odd place the Kummer image consists of classes of even valuation. -/
theorem kummerImage_zywina_le_even {a b d : L} (h2 : ν (2 : L) = 1) (ha : ν a = 1)
    (hab : ν (a + b) = 1) (hd : ν d = 1) :
    ZywinaPhiHat.kummerImage (-2 * ZywinaPhiHat.zA a b d)
        (ZywinaPhiHat.zA a b d ^ 2 - 4 * ZywinaPhiHat.zB a b d) ≤ evenClasses ν := by
  rw [ZywinaPhiHat.kummerImage, Subgroup.closure_le]
  obtain ⟨-, vB⟩ := zywina_vals ν h2 ha hab hd
  have eB : ZywinaPhiHat.zA a b d ^ 2 - 4 * ZywinaPhiHat.zB a b d =
      8 * a * (a + b) ^ 3 * d ^ 2 := (ZywinaPhiHat.zywina_isogenous_coeffs a b d).2
  rintro c (rfl | ⟨x, y, hx, hxy, rfl⟩)
  · rw [sqClass_eq_sqc, eB]
    have hB0 : 8 * a * (a + b) ^ 3 * d ^ 2 ≠ 0 := fun h0 ↦ by
      rw [h0, map_zero] at vB; exact zero_ne_one vB
    exact sqc_mem_evenClasses ν hB0 ⟨1, by rw [vB]; simp⟩
  · rw [sqClass_eq_sqc]
    exact sqc_mem_evenClasses ν hx
      (localImage_subset_units_of_good ν h2 ha hab hd (zywina_eq_iff hxy) hx)

/-- In case `m = (0,0,1)` (with Hensel) the Kummer image is trivial. -/
theorem kummerImage_zywina_eq_bot (hsq : ∀ t : L, ν (t - 1) < 1 → IsSquare t) {a b d : L}
    (h2 : ν (2 : L) = 1) (ha : ν a = 1) (hab : ν (a + b) = 1) (hd : ν d = 1)
    (hlt : ν (a - b) < 1) (hodd : ∀ s : L, ν s ^ 2 ≠ ν (a - b)) :
    ZywinaPhiHat.kummerImage (-2 * ZywinaPhiHat.zA a b d)
        (ZywinaPhiHat.zA a b d ^ 2 - 4 * ZywinaPhiHat.zB a b d) = ⊥ := by
  obtain ⟨hBsq, hx⟩ := localImage_trivial_case_001 ν hsq h2 ha hab hd hlt hodd
  rw [ZywinaPhiHat.kummerImage, Subgroup.closure_eq_bot_iff]
  have eB : ZywinaPhiHat.zA a b d ^ 2 - 4 * ZywinaPhiHat.zB a b d =
      8 * a * (a + b) ^ 3 * d ^ 2 := (ZywinaPhiHat.zywina_isogenous_coeffs a b d).2
  obtain ⟨-, vB⟩ := zywina_vals ν h2 ha hab hd
  rintro c (rfl | ⟨x, y, hx0, hxy, rfl⟩)
  · rw [sqClass_eq_sqc, eB]
    have hB0 : 8 * a * (a + b) ^ 3 * d ^ 2 ≠ 0 := fun h0 ↦ by
      rw [h0, map_zero] at vB; exact zero_ne_one vB
    exact (sqc_eq_one_iff hB0).mpr hBsq
  · rw [sqClass_eq_sqc]
    exact (sqc_eq_one_iff hx0).mpr (hx x y (zywina_eq_iff hxy) hx0)

end Generic

section NumberField

variable {K : Type*} [Field K] [NumberField K]

lemma kummerImage_algebraMap (L : Type*) [Field L] [Algebra K L] (a b d : K) :
    ZywinaPhiHat.kummerImage (algebraMap K L (-2 * ZywinaPhiHat.zA a b d))
        (algebraMap K L (ZywinaPhiHat.zA a b d ^ 2 - 4 * ZywinaPhiHat.zB a b d)) =
      ZywinaPhiHat.kummerImage
        (-2 * ZywinaPhiHat.zA (algebraMap K L a) (algebraMap K L b) (algebraMap K L d))
        (ZywinaPhiHat.zA (algebraMap K L a) (algebraMap K L b) (algebraMap K L d) ^ 2 -
          4 * ZywinaPhiHat.zB (algebraMap K L a) (algebraMap K L b) (algebraMap K L d)) := by
  congr 1 <;> simp only [ZywinaPhiHat.zA, ZywinaPhiHat.zB, map_mul, map_neg, map_sub, map_add,
    map_pow, map_ofNat]

lemma local_mem (a b d : K) (σ : Units.modPow K 2)
    (hσ : σ ∈ ZywinaPhiHat.selPhi (ZywinaPhiHat.zA a b d) (ZywinaPhiHat.zB a b d))
    (v : HeightOneSpectrum (𝓞 K)) :
    ZywinaPhiHat.resSq (v.adicCompletion K) σ ∈ ZywinaPhiHat.kummerImage
        (-2 * ZywinaPhiHat.zA (algebraMap K (v.adicCompletion K) a)
          (algebraMap K (v.adicCompletion K) b) (algebraMap K (v.adicCompletion K) d))
        (ZywinaPhiHat.zA (algebraMap K (v.adicCompletion K) a)
            (algebraMap K (v.adicCompletion K) b) (algebraMap K (v.adicCompletion K) d) ^ 2 -
          4 * ZywinaPhiHat.zB (algebraMap K (v.adicCompletion K) a)
            (algebraMap K (v.adicCompletion K) b) (algebraMap K (v.adicCompletion K) d)) := by
  rw [← kummerImage_algebraMap]
  have := Subgroup.mem_iInf.mp (Subgroup.mem_inf.mp hσ).1 v
  exact this

/-- **`hSel`**: `selPhi (zA a b d) (zB a b d) ≤ K(T ∪ {q₁, q₂}, 2)` when every prime outside
`T ∪ {q₁, q₂}` is odd and `a`, `a + b`, `d` are units there (Zywina Lemma 2.2(i)). -/
theorem selPhi_le_selmerGroup (a b d : K) (S : Set (HeightOneSpectrum (𝓞 K)))
    (hgood : ∀ v ∉ S, (2 : 𝓞 K) ∉ v.asIdeal ∧ v.valuation K a = 1 ∧
      v.valuation K (a + b) = 1 ∧ v.valuation K d = 1) :
    ZywinaPhiHat.selPhi (ZywinaPhiHat.zA a b d) (ZywinaPhiHat.zB a b d) ≤
      selmerGroup (R := 𝓞 K) (K := K) (S := S) (n := 2) := by
  classical
  intro σ hσ v hv
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective σ
  obtain ⟨h2, ha, hab, hd⟩ := hgood v hv
  have hloc := local_mem a b d _ hσ v
  refine valuationOfNeZeroMod_eq_one_of_mem v u ?_
  refine kummerImage_zywina_le_even _ (TauHilbert.adicCompletion_val_two v h2) ?_ ?_ ?_ hloc
  · rw [valued_algebraMap]; exact ha
  · rw [← map_add, valued_algebraMap]; exact hab
  · rw [valued_algebraMap]; exact hd

/-- An element of `ℤᵐ⁰` that is a square is never `exp (-1)`. -/
lemma sq_ne_exp_neg_one {L : Type*} [Field L] (ν : Valuation L (WithZero (Multiplicative ℤ)))
    (s : L) : ν s ^ 2 ≠ WithZero.exp (-1 : ℤ) := by
  by_cases hs : ν s = 0
  · rw [hs]; simp [WithZero.exp]
  obtain ⟨g, hg⟩ := WithZero.ne_zero_iff_exists.mp hs
  rw [← hg, ← WithZero.coe_pow,
    show WithZero.exp (-1 : ℤ) = ((Multiplicative.ofAdd (-1 : ℤ) : Multiplicative ℤ) :
      WithZero (Multiplicative ℤ)) from rfl, Ne, WithZero.coe_inj]
  intro h
  have := congrArg Multiplicative.toAdd h
  rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] at this
  push_cast at this
  omega

lemma kummerImage_eq_bot_at (a b d : K) (p : HeightOneSpectrum (𝓞 K))
    (hp2 : (2 : 𝓞 K) ∉ p.asIdeal) (ha : p.valuation K a = 1) (hab : p.valuation K (a + b) = 1)
    (hd : p.valuation K d = 1) (hamb : p.valuation K (a - b) = WithZero.exp (-1 : ℤ)) :
    ZywinaPhiHat.kummerImage
        (-2 * ZywinaPhiHat.zA (algebraMap K (p.adicCompletion K) a)
          (algebraMap K (p.adicCompletion K) b) (algebraMap K (p.adicCompletion K) d))
        (ZywinaPhiHat.zA (algebraMap K (p.adicCompletion K) a)
            (algebraMap K (p.adicCompletion K) b) (algebraMap K (p.adicCompletion K) d) ^ 2 -
          4 * ZywinaPhiHat.zB (algebraMap K (p.adicCompletion K) a)
            (algebraMap K (p.adicCompletion K) b) (algebraMap K (p.adicCompletion K) d)) = ⊥ := by
  have hv : Valued.v (algebraMap K (p.adicCompletion K) a - algebraMap K (p.adicCompletion K) b) =
      WithZero.exp (-1 : ℤ) := by
    classical
    rw [← map_sub, valued_algebraMap, hamb]
  classical
  refine kummerImage_zywina_eq_bot _ (TauHilbert.adicCompletion_isSquare_of_val_sub_one_lt p hp2)
    (TauHilbert.adicCompletion_val_two p hp2) ?_ ?_ ?_ ?_ ?_
  · rw [valued_algebraMap]; exact ha
  · rw [← map_add, valued_algebraMap]; exact hab
  · rw [valued_algebraMap]; exact hd
  · rw [hv]; exact WithZero.exp_lt_exp.mpr (by norm_num)
  · intro s; rw [hv]; exact sq_ne_exp_neg_one _ s

/-- **Local triviality at a case-`(0,0,1)` prime** (`p₀`, `S₃`, `q₃`): every class of
`selPhi (zA a b d) (zB a b d)` restricts to `1` at `p`. -/
theorem selPhi_locRes_eq_one (a b d : K) (p : HeightOneSpectrum (𝓞 K))
    (hp2 : (2 : 𝓞 K) ∉ p.asIdeal) (ha : p.valuation K a = 1) (hab : p.valuation K (a + b) = 1)
    (hd : p.valuation K d = 1) (hamb : p.valuation K (a - b) = WithZero.exp (-1 : ℤ)) :
    ∀ σ ∈ ZywinaPhiHat.selPhi (ZywinaPhiHat.zA a b d) (ZywinaPhiHat.zB a b d),
      ZywinaSelmer.locRes p σ = 1 := by
  intro σ hσ
  have h := local_mem a b d σ hσ p
  rw [kummerImage_eq_bot_at a b d p hp2 ha hab hd hamb, Subgroup.mem_bot] at h
  exact h

/-- Lane 10's `hS3` / `hq3` input: the local image at a case-`(0,0,1)` prime has size 1. -/
theorem finCard_eq_one_of_case001 (a b d : K) (p : HeightOneSpectrum (𝓞 K))
    (hp2 : (2 : 𝓞 K) ∉ p.asIdeal) (ha : p.valuation K a = 1) (hab : p.valuation K (a + b) = 1)
    (hd : p.valuation K d = 1) (hamb : p.valuation K (a - b) = WithZero.exp (-1 : ℤ)) :
    ZywinaPhiHat.finCard (-2 * ZywinaPhiHat.zA a b d)
      (ZywinaPhiHat.zA a b d ^ 2 - 4 * ZywinaPhiHat.zB a b d) p = 1 := by
  rw [ZywinaPhiHat.finCard, kummerImage_algebraMap, kummerImage_eq_bot_at a b d p hp2 ha hab hd hamb]
  exact Subgroup.card_bot

/-! ### KP route: Hensel hypotheses of `KPTwistSelmerLocal` discharged at odd places -/

/-- `isSquare_iff_residue` at an odd place: a unit of `K_p` is a square iff it is a square
mod `p` (the Legendre-symbol test). -/
theorem isSquare_iff_residue_adic (p : HeightOneSpectrum (𝓞 K)) (hp2 : (2 : 𝓞 K) ∉ p.asIdeal)
    {c : p.adicCompletion K} (hc : Valued.v c = 1) :
    IsSquare c ↔ ∃ s : p.adicCompletion K, Valued.v (c - s ^ 2) < 1 :=
  isSquare_iff_residue Valued.v (TauHilbert.adicCompletion_isSquare_of_val_sub_one_lt p hp2) hc

open Classical in
/-- `twist_range_δ_eq` at an odd place `p ∥ d`: the local image for the twist is
`{1, (ab, -da), (da, a(a - b)), (db, d(b - a))}`, unconditionally. -/
theorem twist_range_δ_eq_adic (p : HeightOneSpectrum (𝓞 K)) (hp2 : (2 : 𝓞 K) ∉ p.asIdeal)
    {a b d : p.adicCompletion K} [(twist a b d).IsElliptic] (ha : Valued.v a = 1)
    (hb : Valued.v b = 1) (hab : Valued.v (a - b) = 1)
    (hodd : ∀ s : p.adicCompletion K, Valued.v s ^ 2 ≠ Valued.v d ^ 3) :
    ((δ (twist_split a b d)).range : Set _) =
      {1, (sqc (a * b), sqc (-(d * a))), (sqc (d * a), sqc (a * (a - b))),
        (sqc (d * b), sqc (d * (b - a)))} :=
  twist_range_δ_eq Valued.v (TauHilbert.adicCompletion_isSquare_of_val_sub_one_lt p hp2)
    ha hb hab hodd

end NumberField

end ManinKP.ZywinaLocal

