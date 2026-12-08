module

public import Mathproof.Manin72Full.ZywinaRegionsDyadicGlobal
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.Analysis.AbsoluteValue.Equivalence

@[expose] public section

/-! # Lane P3: `WeakApproxSquareClasses` proved

Mathlib's abstract weak approximation (`AbsoluteValue.denseRange_algebraMap_pi`) for the family
`{|.|_p : p in T} + {infinite places}` (pairwise inequivalent, nontrivial), plus local constancy of square
classes (lane 15's dyadic Hensel `sqClass_eq_of_close`) and the sign criterion at real places.
-/

namespace ManinKP.DischargeWeakApprox

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Topology Filter
open ManinKP.ZywinaPhiHat ManinKP.ZywinaRegions ManinKP.ZywinaDyadic
open scoped NNReal

variable {K : Type} [Field K] [NumberField K]

lemma hb2 : (1 : ℝ≥0) < 2 := by norm_num

/-- The `p`-adic absolute value with base `2`. -/
noncomputable abbrev pAbv (p : HeightOneSpectrum (𝓞 K)) : AbsoluteValue K ℝ := p.adicAbv hb2

lemma pAbv_lt_iff (p : HeightOneSpectrum (𝓞 K)) {x y : K} :
    pAbv p x < pAbv p y ↔ p.valuation K x < p.valuation K y := by
  show ((WithZeroMulInt.toNNReal (ne_zero_of_lt hb2) (p.valuation K x) : ℝ≥0) : ℝ) <
    ((WithZeroMulInt.toNNReal (ne_zero_of_lt hb2) (p.valuation K y) : ℝ≥0) : ℝ) ↔ _
  rw [NNReal.coe_lt_coe]
  exact (WithZeroMulInt.toNNReal_strictMono hb2).lt_iff_lt

lemma pAbv_nontrivial (p : HeightOneSpectrum (𝓞 K)) : (pAbv p).IsNontrivial := by
  obtain ⟨π, hπ⟩ := p.intValuation_exists_uniformizer
  refine ⟨algebraMap (𝓞 K) K π, ?_, ?_⟩
  · intro h
    rw [(IsFractionRing.injective (𝓞 K) K).eq_iff' (map_zero _)] at h
    rw [h, map_zero] at hπ
    exact WithZero.zero_ne_coe hπ
  · intro h
    have h1 : pAbv p (algebraMap (𝓞 K) K π) < 1 := by
      rw [adicAbv_coe_lt_one_iff]
      rw [← intValuation_lt_one_iff_mem, hπ]
      exact WithZero.coe_lt_one.2 (by decide)
    rw [h] at h1; exact lt_irrefl _ h1

lemma not_isEquiv_pp {p q : HeightOneSpectrum (𝓞 K)} (hpq : p ≠ q) :
    ¬ (pAbv p).IsEquiv (pAbv q) := by
  intro h
  have : ¬ p.asIdeal ≤ q.asIdeal := by
    intro hle
    exact hpq (HeightOneSpectrum.ext (p.isMaximal.eq_of_le q.isPrime.ne_top hle))
  obtain ⟨x, hxp, hxq⟩ := Set.not_subset.1 this
  have h1 : pAbv p (algebraMap (𝓞 K) K x) < 1 := (adicAbv_coe_lt_one_iff _ _ _).2 hxp
  have h2 : pAbv q (algebraMap (𝓞 K) K x) = 1 := (adicAbv_coe_eq_one_iff _ _ _).2 hxq
  rw [h.lt_one_iff] at h1
  rw [h2] at h1; exact lt_irrefl _ h1

lemma infPlace_two (w : InfinitePlace K) : w (2 : K) = 2 := by
  rw [← InfinitePlace.norm_embedding_eq, map_ofNat]; simp

lemma not_isEquiv_pw (p : HeightOneSpectrum (𝓞 K)) (w : InfinitePlace K) :
    ¬ (pAbv p).IsEquiv w.1 := by
  intro h
  have h1 : pAbv p (2 : K) ≤ 1 := by
    have := adicAbv_coe_le_one (K := K) p hb2 (2 : 𝓞 K)
    rwa [map_ofNat] at this
  rw [h.le_one_iff] at h1
  have : w.1 (2 : K) = 2 := infPlace_two w
  rw [this] at h1; norm_num at h1

/-- The family of absolute values `T ⊕ S∞`. -/
noncomputable def abvFam (T : Finset (HeightOneSpectrum (𝓞 K))) :
    (T ⊕ InfinitePlace K) → AbsoluteValue K ℝ
  | .inl p => pAbv p.1
  | .inr w => w.1

lemma abvFam_nontrivial (T : Finset (HeightOneSpectrum (𝓞 K))) (i : T ⊕ InfinitePlace K) :
    (abvFam T i).IsNontrivial := by
  rcases i with p | w
  · exact pAbv_nontrivial p.1
  · exact w.isNontrivial

lemma abvFam_pairwise (T : Finset (HeightOneSpectrum (𝓞 K))) :
    Pairwise fun i j => ¬ (abvFam T i).IsEquiv (abvFam T j) := by
  rintro (p | w) (q | u) hne
  · exact not_isEquiv_pp (fun h => hne (congrArg Sum.inl (Subtype.ext h)))
  · exact not_isEquiv_pw p.1 u
  · exact fun h => not_isEquiv_pw q.1 w h.symm
  · exact fun h => hne (congrArg Sum.inr ((InfinitePlace.eq_iff_isEquiv).2 h))

/-- **Weak approximation** in the form used: for targets `k i ∈ K` and radii `ε i > 0`, some
`x ∈ K` is `ε i`-close to `k i` in every absolute value of the family. -/
theorem exists_close (T : Finset (HeightOneSpectrum (𝓞 K))) (k : T ⊕ InfinitePlace K → K)
    (ε : T ⊕ InfinitePlace K → ℝ) (hε : ∀ i, 0 < ε i) :
    ∃ x : K, ∀ i, abvFam T i (x - k i) < ε i := by
  have hd := AbsoluteValue.denseRange_algebraMap_pi (abvFam_nontrivial T) (abvFam_pairwise T)
  set U : Set ((i : T ⊕ InfinitePlace K) → WithAbs (abvFam T i)) :=
    ⋂ i, (fun f => f i) ⁻¹' Metric.ball (WithAbs.toAbs (abvFam T i) (k i)) (ε i)
  have hU : IsOpen U := isOpen_iInter_of_finite fun i =>
    Metric.isOpen_ball.preimage (continuous_apply i)
  have hne : (U).Nonempty := ⟨fun i => WithAbs.toAbs (abvFam T i) (k i), by
    simp only [U, Set.mem_iInter, Set.mem_preimage]
    intro i; exact Metric.mem_ball_self (hε i)⟩
  obtain ⟨x, hx⟩ := hd.exists_mem_open hU hne
  refine ⟨x, fun i => ?_⟩
  have := Set.mem_iInter.1 hx i
  simp only [Set.mem_preimage, Metric.mem_ball] at this
  rw [dist_eq_norm] at this
  exact this

end ManinKP.DischargeWeakApprox
namespace ManinKP.DischargeWeakApprox

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Topology Filter
open ManinKP.ZywinaPhiHat ManinKP.ZywinaRegions ManinKP.ZywinaDyadic
open scoped NNReal

variable {K : Type} [Field K] [NumberField K]

lemma ringEquivReal_algebraMap (w : InfinitePlace K) (hw : w.IsReal) (x : K) :
    InfinitePlace.Completion.ringEquivRealOfIsReal hw (algebraMap K w.Completion x) =
      InfinitePlace.embedding_of_isReal hw x := by
  rw [InfinitePlace.Completion.ringEquivRealOfIsReal_apply, InfinitePlace.Completion.algebraMap_apply]
  exact InfinitePlace.Completion.extensionEmbeddingOfIsReal_coe hw _

lemma isSquare_real_iff (w : InfinitePlace K) (hw : w.IsReal) (u : w.Completion) :
    IsSquare u ↔ 0 ≤ InfinitePlace.Completion.ringEquivRealOfIsReal hw u := by
  set e := InfinitePlace.Completion.ringEquivRealOfIsReal hw
  constructor
  · rintro ⟨r, rfl⟩; rw [map_mul]; exact mul_self_nonneg _
  · intro hu
    refine ⟨e.symm (Real.sqrt (e u)), ?_⟩
    apply e.injective
    rw [map_mul, RingEquiv.apply_symm_apply, Real.mul_self_sqrt hu]

lemma isSquare_complex (w : InfinitePlace K) (hw : w.IsComplex) (u : w.Completion) :
    IsSquare u := by
  set e := InfinitePlace.Completion.ringEquivComplexOfIsComplex hw
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (e u) (by norm_num : 0 < 2)
  refine ⟨e.symm r, ?_⟩
  apply e.injective
  rw [map_mul, RingEquiv.apply_symm_apply, ← sq, hr]

lemma isSquare_mul_inv_of {F : Type*} [Field F] {y t : F} (h : IsSquare (y * t)) :
    IsSquare (y * t⁻¹) := by
  obtain ⟨r, hr⟩ := h
  by_cases ht : t = 0
  · subst ht; simp
  · refine ⟨r * t⁻¹, ?_⟩
    calc y * t⁻¹ = (y * t) * t⁻¹ * t⁻¹ := by field_simp
      _ = _ := by rw [hr]; ring

open Classical in
/-- **Weak approximation for square classes** (lane 9's `WeakApproxSquareClasses`), proved. -/
theorem weakApproxSquareClasses_proved : ZywinaSelmer.WeakApproxSquareClasses := by
  intro K _ _ T t s
  -- finite-place targets in `K`
  have hfin : ∀ p : HeightOneSpectrum (𝓞 K), ∃ k : K, k ≠ 0 ∧
      Valued.v (algebraMap K (p.adicCompletion K) k - (t p : p.adicCompletion K)) <
        Valued.v (4 : p.adicCompletion K) * Valued.v ((t p : p.adicCompletion K)) := by
    intro p
    have ht0 : (t p : p.adicCompletion K) ≠ 0 := (t p).ne_zero
    have hcl : (t p : p.adicCompletion K) ∈
        closure (Set.range (algebraMap K (p.adicCompletion K))) := by
      rw [(denseRange_algebraMap K p).closure_range]; trivial
    obtain ⟨_, hk, ⟨k, rfl⟩⟩ := mem_closure_iff_nhds.1 hcl _
      (ball_mem_nhds (t p : p.adicCompletion K) (4 * (t p : p.adicCompletion K))
        (mul_ne_zero (four_ne_zero_adic p) ht0))
    simp only [Set.mem_setOf_eq, map_mul] at hk
    exact ⟨k, fun hk0 => ne_zero_of_close ht0 hk (by rw [hk0, map_zero]), hk⟩
  choose kf hkf0 hkf using hfin
  let kw : InfinitePlace K → K := fun w => if IsSquare (s w : w.Completion) then 1 else -1
  let k : T ⊕ InfinitePlace K → K := fun i => match i with
    | .inl p => kf p.1
    | .inr w => kw w
  let ε : T ⊕ InfinitePlace K → ℝ := fun i => match i with
    | .inl p => pAbv p.1 (4 * kf p.1)
    | .inr _ => 1
  have hε : ∀ i, 0 < ε i := by
    rintro (p | w)
    · exact (pAbv p.1).pos (mul_ne_zero (by norm_num) (hkf0 p.1))
    · exact one_pos
  obtain ⟨x, hx⟩ := exists_close T k ε hε
  have hxw : ∀ w : InfinitePlace K, w (x - kw w) < 1 := fun w => hx (.inr w)
  have hx0 : x ≠ 0 := by
    intro h0
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
    have := hxw w
    rw [h0, zero_sub, ← InfinitePlace.norm_embedding_eq] at this
    simp only [kw] at this
    split_ifs at this <;> simp at this
  refine ⟨x, hx0, fun p hp => ?_, fun w => ?_⟩
  · -- finite places
    have h1 : pAbv p (x - kf p) < pAbv p (4 * kf p) := hx (.inl ⟨p, hp⟩)
    rw [pAbv_lt_iff] at h1
    set F := p.adicCompletion K
    have hk0 : algebraMap K F (kf p) ≠ 0 := (map_ne_zero _).2 (hkf0 p)
    have hclose : Valued.v (algebraMap K F x - algebraMap K F (kf p)) <
        Valued.v (4 : F) * Valued.v (algebraMap K F (kf p)) := by
      have e4 : (4 : F) * algebraMap K F (kf p) = algebraMap K F (4 * kf p) := by
        rw [map_mul, map_ofNat]
      rw [← map_mul, e4, ← map_sub]
      exact (val_algebraMap p (x - kf p)).trans_lt (h1.trans_eq (val_algebraMap p _).symm)
    have hy0 : algebraMap K F x ≠ 0 := (map_ne_zero _).2 hx0
    have ht0 : (t p : F) ≠ 0 := (t p).ne_zero
    have e1 := sqClass_eq_of_close (henselFour_adic p) hk0 hclose
    have e2 := sqClass_eq_of_close (henselFour_adic p) ht0 (hkf p)
    exact isSquare_mul_inv_of ((sqClass_eq_iff hy0 ht0).1 (e1.trans e2))
  · -- infinite places
    rcases w.isReal_or_isComplex with hw | hw
    · set e := InfinitePlace.Completion.ringEquivRealOfIsReal hw
      have hs0 : (s w : w.Completion) ≠ 0 := (s w).ne_zero
      have hd := hxw w
      rw [← InfinitePlace.norm_embedding_of_isReal hw, map_sub, Real.norm_eq_abs, abs_lt] at hd
      rw [isSquare_real_iff w hw, map_mul, map_inv₀, ringEquivReal_algebraMap]
      by_cases hs : IsSquare (s w : w.Completion)
      · have hpos := (isSquare_real_iff w hw _).1 hs
        simp only [kw, hs, if_true, map_one] at hd
        exact mul_nonneg (by linarith) (inv_nonneg.2 hpos)
      · have hneg : e (s w : w.Completion) < 0 := by
          by_contra hc; exact hs ((isSquare_real_iff w hw _).2 (not_lt.1 hc))
        simp only [kw, hs, if_false, map_neg, map_one] at hd
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (inv_nonpos.2 hneg.le)
    · exact isSquare_complex w hw _

end ManinKP.DischargeWeakApprox

