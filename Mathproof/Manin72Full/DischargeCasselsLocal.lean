module

public import Mathproof.Manin72Full.DischargeCassels
public import Mathproof.Manin72Full.DischargeReciprocity

@[expose] public section

/-! # Lane P3b: discharging the local Cassels package

* (i) `HilbertPairingNondeg` follows from the quadratic norm index `QuadraticNormIndex`
  (`hilbertPairingNondeg_of_normIndex`), which is PROVED at odd finite places
  (`quadraticNormIndex_odd`), real and complex places; only the dyadic places remain
  (`DyadicQuadraticNormIndex`).
* (ii)+(iii) `KummerDuality` is PROVED at complex places (`kummerDuality_complex`); the finite and
  real places remain (`KummerDualityFiniteReal`).
* `casselsSelmerRatio_of_reduced : QuadraticReciprocityK → MultiquadraticFrobenius →
  DyadicQuadraticNormIndex → KummerDualityFiniteReal → CasselsSelmerRatio`.
-/

namespace ManinKP.DischargeCassels

open IsDedekindDomain NumberField ManinKP.ZywinaPhiHat ManinKP.ZywinaSelmer
open ManinKP.ZywinaRegions ManinKP.ZywinaKill ManinKP.TwistSelmer

section NormGroup

variable {F : Type*} [Field F]

theorem hs_congr_right {a b b' : F} (hb : b ≠ 0) (hb' : b' ≠ 0) (h : sqClass b = sqClass b') :
    HilbertSolvable F a b ↔ HilbertSolvable F a b' := by
  rw [hilbertSolvable_comm, hs_congr_left hb hb' h, hilbertSolvable_comm]

theorem hs_mul (h2 : (2 : F) ≠ 0) {a b c : F} (ha : a ≠ 0) (hb : HilbertSolvable F a b)
    (hc : HilbertSolvable F a c) : HilbertSolvable F a (b * c) := by
  obtain ⟨x, y, rfl⟩ := (DischargeReciprocity.hilbertSolvable_iff_exists h2 ha).1 hb
  obtain ⟨z, w, rfl⟩ := (DischargeReciprocity.hilbertSolvable_iff_exists h2 ha).1 hc
  exact (DischargeReciprocity.hilbertSolvable_iff_exists h2 ha).2
    ⟨x * z + a * y * w, x * w + y * z, by ring⟩

/-- The norm group `N(F(√a)^×)F^×²/F^×²` (classes `x` with `(a, x) = 1`). -/
noncomputable def normSub (h2 : (2 : F) ≠ 0) (a : F) (ha : a ≠ 0) : Subgroup (SqCl F) where
  carrier := {x | HilbertSolvable F a (hrep x)}
  one_mem' := by
    show HilbertSolvable F a (hrep 1)
    have h := sqClass_hrep (1 : SqCl F)
    rw [sqClass_eq_one_iff (hrep_ne _)] at h
    exact DischargeReciprocity.hilbertSolvable_of_isSquare_right a h
  mul_mem' := by
    intro x y hx hy
    show HilbertSolvable F a (hrep (x * y))
    rw [hs_congr_right (hrep_ne _) (mul_ne_zero (hrep_ne x) (hrep_ne y))
      (by rw [sqClass_mul (hrep_ne x) (hrep_ne y), sqClass_hrep, sqClass_hrep, sqClass_hrep])]
    exact hs_mul h2 ha hx hy
  inv_mem' := by
    intro x hx
    rw [inv_eq_of_mul_eq_one_right (sqClass_mul_self x)]
    exact hx

theorem mem_normSub (h2 : (2 : F) ≠ 0) {a : F} (ha : a ≠ 0) {b : F} (hb : b ≠ 0) :
    sqClass b ∈ normSub h2 a ha ↔ HilbertSolvable F a b :=
  hs_congr_right (hrep_ne _) hb (sqClass_hrep _)

/-- **Local class field theory for quadratic extensions** (norm index): for `a ∉ F^×²`,
`[F^× : N(F(√a)^×)] = 2` (Serre, *Local Fields* XIV §1 / Neukirch V.1.3 + V.3; for `ℚ_p`: Serre,
*A Course in Arithmetic* III.1.2). Stated as: the norm group has index `2` in `F^×/F^×²`. -/
def QuadraticNormIndex (F : Type*) [Field F] : Prop :=
  ∃ h2 : (2 : F) ≠ 0, ∀ (a : F) (ha : a ≠ 0), ¬ IsSquare a → (normSub h2 a ha).index = 2

/-- (i) follows from the quadratic norm index. -/
theorem hilbertPairingNondeg_of_normIndex (h : QuadraticNormIndex F) : HilbertPairingNondeg F := by
  obtain ⟨h2, hI⟩ := h
  refine ⟨fun a b c ha hb hc => ?_, fun a ha hall => ?_⟩
  · by_cases hsq : IsSquare a
    · simp only [hilbertSolvable_of_isSquare_left hsq]
    · have := Subgroup.mul_mem_iff_of_index_two (hI a ha hsq) (a := sqClass b) (b := sqClass c)
      rwa [← sqClass_mul hb hc, mem_normSub h2 ha (mul_ne_zero hb hc), mem_normSub h2 ha hb,
        mem_normSub h2 ha hc] at this
  · by_contra hsq
    have hne : normSub h2 a ha ≠ ⊤ := by
      intro ht
      have := hI a ha hsq
      rw [ht, Subgroup.index_top] at this
      exact absurd this (by norm_num)
    apply hne
    rw [eq_top_iff]
    intro x _
    exact hall _ (hrep_ne x)

/-- If `|F^×/F^×²| = n`, a proper nontrivial norm group of order `n/2` has index `2`. -/
theorem index_two_of_card {H : Subgroup (SqCl F)} {n : ℕ} (hG : Nat.card (SqCl F) = 2 * n)
    (hH : Nat.card H = n) (hn : n ≠ 0) : H.index = 2 := by
  have := H.card_mul_index
  rw [hH, hG] at this
  exact (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hn) (by rw [this]; ring)).symm.symm

end NormGroup

section OddPlace

variable {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
  (hv2 : (2 : 𝓞 K) ∉ v.asIdeal)
include hv2

/-- **(i) at odd places**: the quadratic norm index is `2` (from lane 14's odd-place symbols). -/
theorem quadraticNormIndex_odd : QuadraticNormIndex (v.adicCompletion K) := by
  classical
  have h2 : (2 : v.adicCompletion K) ≠ 0 := fun h => by
    have := TauHilbert.adicCompletion_val_two v hv2
    rw [h, map_zero] at this; exact zero_ne_one this
  refine ⟨h2, fun a ha hsq => ?_⟩
  set N := normSub h2 a ha
  have h4 := card_sqCl_odd v hv2
  have : Finite (SqCl (v.adicCompletion K)) := Nat.finite_of_card_ne_zero (by rw [h4]; norm_num)
  -- a nontrivial class in `N` and a class outside `N`
  obtain ⟨⟨x, hxN, hx1⟩, ⟨y, hyN⟩⟩ : (∃ x ∈ N, x ≠ 1) ∧ ∃ y, y ∉ N := by
    obtain ⟨π₀, hπ₀⟩ := v.valuation_exists_uniformizer K
    have hπ : Valued.v (algebraMap K (v.adicCompletion K) π₀) = WithZero.exp (-1) := by
      rw [val_algebraMap, hπ₀]
    have hπ0 : algebraMap K (v.adicCompletion K) π₀ ≠ 0 := fun h => by
      rw [h, map_zero] at hπ; exact WithZero.zero_ne_coe hπ
    have hπodd : ¬ EvenVal Valued.v (algebraMap K (v.adicCompletion K) π₀) :=
      adic_not_evenVal_of_exp_odd v _ (-1) (by decide) hπ
    by_cases hev : sqClass a ∈ evenClasses Valued.v
    · obtain ⟨u, hu0, hu1, hus⟩ := exists_unit_of_mem_even _ hev
      have hunsq : ¬ IsSquare u := fun h => hsq (by
        rw [← sqClass_eq_one_iff ha, hus, sqClass_eq_one_iff hu0]; exact h)
      refine ⟨⟨sqClass u, ?_, ?_⟩, ⟨sqClass (algebraMap K (v.adicCompletion K) π₀), ?_⟩⟩
      · rw [mem_normSub h2 ha hu0, hs_congr_left ha hu0 hus]
        exact adic_hilbertSolvable_of_units v hv2 hu1 hu1
      · rw [Ne, sqClass_eq_one_iff hu0]; exact hunsq
      · rw [mem_normSub h2 ha hπ0, hs_congr_left ha hu0 hus,
          adic_hilbertSolvable_unit_odd_iff v hv2 hu1 hπodd]
        exact hunsq
    · have haodd : ¬ EvenVal Valued.v a := fun h => hev (by
        rw [ZywinaLocal.sqClass_eq_sqc]; exact sqc_mem_evenClasses _ ha h)
      obtain ⟨u, hu, hnsq⟩ := exists_nonsquare_unit v hv2
      have hvu := (val_eq_one_iff_not_mem v u).2 hu
      have hu0 : algebraMap (𝓞 K) (v.adicCompletion K) u ≠ 0 := fun h => by
        rw [h, map_zero] at hvu; exact zero_ne_one hvu
      have hunsq := not_isSquare_of_nonsquare v u hu hnsq
      have hna : -a ≠ 0 := neg_ne_zero.2 ha
      refine ⟨⟨sqClass (-a), ?_, ?_⟩, ⟨sqClass (algebraMap (𝓞 K) (v.adicCompletion K) u), ?_⟩⟩
      · rw [mem_normSub h2 ha hna]
        exact ⟨1, 1, 0, Or.inl one_ne_zero, by ring⟩
      · intro h1
        apply hev
        have hm1 : sqClass a = sqClass (-1 : v.adicCompletion K) := by
          rw [sqClass_eq_iff ha (neg_ne_zero.2 one_ne_zero)]
          rw [sqClass_eq_one_iff hna] at h1
          simpa using h1
        rw [hm1, ZywinaLocal.sqClass_eq_sqc]
        exact sqc_mem_evenClasses _ (neg_ne_zero.2 one_ne_zero) ⟨1, by simp⟩
      · rw [mem_normSub h2 ha hu0, hilbertSolvable_comm,
          adic_hilbertSolvable_unit_odd_iff v hv2 hvu haodd]
        exact hunsq
  -- counting
  have hdvd := Subgroup.card_subgroup_dvd_card N
  rw [h4, show (4 : ℕ) = 2 ^ 2 by norm_num] at hdvd
  obtain ⟨k, hk, hkN⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hdvd
  interval_cases k
  · exact absurd (by rw [Subgroup.eq_bot_of_card_eq N hkN] at hxN; exact hxN) hx1
  · exact index_two_of_card (n := 2) (by rw [h4]) hkN (by norm_num)
  · exact absurd (by rw [Subgroup.eq_top_of_card_eq N (by rw [hkN, h4]; norm_num)]; trivial) hyN

end OddPlace

section Infinite

variable {K : Type} [Field K] [NumberField K]

theorem quadraticNormIndex_complex (w : InfinitePlace K) (hw : w.IsComplex) :
    QuadraticNormIndex w.Completion :=
  ⟨DischargeReciprocity.two_ne_zero_of_algebra (K := K), fun a _ hsq =>
    absurd (DischargeReciprocity.isSquare_complexCompletion w hw a) hsq⟩

theorem real_not_hs_self {a : ℝ} (ha : a < 0) : ¬ HilbertSolvable ℝ a a := by
  rintro ⟨x, y, z, hne, h⟩
  have h1 : a * x ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha.le (sq_nonneg x)
  have h2 : a * y ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha.le (sq_nonneg y)
  have h3 : 0 ≤ z ^ 2 := sq_nonneg z
  have hx : x = 0 := by
    have : a * x ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 ((mul_eq_zero.1 this).resolve_left ha.ne)
  have hy : y = 0 := by
    have : a * y ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 ((mul_eq_zero.1 this).resolve_left ha.ne)
  have hz : z = 0 := by
    subst hx hy
    have : z ^ 2 = 0 := by rw [← h]; ring
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  rcases hne with h1 | h1 | h1 <;> contradiction

theorem quadraticNormIndex_real (w : InfinitePlace K) (hw : w.IsReal) :
    QuadraticNormIndex w.Completion := by
  classical
  have h2 := DischargeReciprocity.two_ne_zero_of_algebra (K := K) (L := w.Completion)
  refine ⟨h2, fun a ha hsq => ?_⟩
  set e := InfinitePlace.Completion.ringEquivRealOfIsReal hw
  have hea : e a < 0 := by
    by_contra h
    push_neg at h
    apply hsq
    refine ⟨e.symm (Real.sqrt (e a)), e.injective ?_⟩
    rw [map_mul, RingEquiv.apply_symm_apply, Real.mul_self_sqrt h]
  have hN : normSub h2 a ha = ⊥ := by
    have hc := ZywinaCount.card_sqCl_infinitePlace w
    rw [if_pos hw] at hc
    have : Finite (SqCl w.Completion) := Nat.finite_of_card_ne_zero (by rw [hc]; norm_num)
    have hdvd := Subgroup.card_subgroup_dvd_card (normSub h2 a ha)
    rw [hc] at hdvd
    rcases (Nat.dvd_prime Nat.prime_two).1 hdvd with h1 | h1
    · exact Subgroup.eq_bot_of_card_eq _ h1
    · exfalso
      have ht := Subgroup.eq_top_of_card_eq _ (h1.trans hc.symm)
      have hmem : sqClass a ∈ normSub h2 a ha := by rw [ht]; trivial
      rw [mem_normSub h2 ha ha, DischargeReciprocity.hilbertSolvable_ringEquiv e] at hmem
      exact real_not_hs_self hea hmem
  have hc := ZywinaCount.card_sqCl_infinitePlace w
  rw [if_pos hw] at hc
  exact index_two_of_card (n := 1) (by rw [hc]) (by rw [hN, Subgroup.card_bot]) one_ne_zero

theorem kummerDuality_complex (w : InfinitePlace K) (hw : w.IsComplex) :
    KummerDuality w.Completion := by
  intro α β _ a ha
  have h1 : ∀ x : w.Completion, x ≠ 0 → sqClass x = 1 := fun x hx =>
    (sqClass_eq_one_iff hx).2 (DischargeReciprocity.isSquare_complexCompletion w hw x)
  rw [h1 a ha]
  exact ⟨fun _ b _ _ => hilbertSolvable_of_isSquare_left
    (DischargeReciprocity.isSquare_complexCompletion w hw a), fun _ => Subgroup.one_mem _⟩

end Infinite

end ManinKP.DischargeCassels
namespace ManinKP.DischargeCassels

open IsDedekindDomain NumberField ManinKP.ZywinaPhiHat ManinKP.ZywinaSelmer

section Reduced

/-- **Remaining (i)**: local CFT norm index for quadratic extensions at the dyadic places
(`[K_v^× : N(K_v(√a)^×)] = 2` for `a ∉ K_v^×²`; Serre, *Local Fields* XIV §1 Prop. 1 + §2;
Neukirch, *Algebraic Number Theory* V.1.3, V.3.4–3.5; O'Meara 63:10–63:13). -/
def DyadicQuadraticNormIndex : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)),
    (2 : 𝓞 K) ∈ v.asIdeal → QuadraticNormIndex (v.adicCompletion K)

/-- **Remaining (ii)+(iii)**: local Kummer duality for 2-isogenies at every finite and every real
place (Tate local duality: Cassels 1965 (7.15)–(7.17), (3.5)–(3.6), (4.2), (7.28); local image
sizes: Schaefer 1996 Lemma 3.8, Schaefer–Stoll 2004 Lemma 4.4 and §5;
`|Im δ_v|·|Im δ̂_v| = |K_v^×/K_v^×²|`). The complex places are proved
(`kummerDuality_complex`). -/
def KummerDualityFiniteReal : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    (∀ v : HeightOneSpectrum (𝓞 K), KummerDuality (v.adicCompletion K)) ∧
    ∀ w : InfinitePlace K, w.IsReal → KummerDuality w.Completion

/-- (i) at every place, from the dyadic norm index alone. -/
theorem localHilbertNondeg_of_dyadic (hDy : DyadicQuadraticNormIndex) : LocalHilbertNondeg := by
  intro K _ _
  refine ⟨fun v => hilbertPairingNondeg_of_normIndex ?_, fun w => hilbertPairingNondeg_of_normIndex ?_⟩
  · by_cases h2 : (2 : 𝓞 K) ∈ v.asIdeal
    · exact hDy K v h2
    · exact quadraticNormIndex_odd v h2
  · by_cases hw : w.IsReal
    · exact quadraticNormIndex_real w hw
    · exact quadraticNormIndex_complex w (InfinitePlace.not_isReal_iff_isComplex.1 hw)

theorem localKummerDuality_of (hK : KummerDualityFiniteReal) : LocalKummerDuality := by
  intro K _ _
  refine ⟨(hK K).1, fun w => ?_⟩
  by_cases hw : w.IsReal
  · exact (hK K).2 w hw
  · exact kummerDuality_complex w (InfinitePlace.not_isReal_iff_isComplex.1 hw)

/-- **Cassels' Selmer-ratio formula**, reduced to: Hilbert reciprocity (P2), Chebotarev for
multiquadratic extensions (P1), the dyadic quadratic norm index, and local Kummer duality at the
finite and real places. -/
theorem casselsSelmerRatio_of_reduced (hQR : QuadraticReciprocityK)
    (hMF : MultiquadraticFrobenius) (hDy : DyadicQuadraticNormIndex)
    (hK : KummerDualityFiniteReal) : CasselsSelmerRatio :=
  casselsSelmerRatio_of hQR hMF ⟨localHilbertNondeg_of_dyadic hDy, localKummerDuality_of hK⟩

end Reduced

end ManinKP.DischargeCassels

