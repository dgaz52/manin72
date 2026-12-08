module

public import Mathproof.Manin72Full.ZywinaRegionsDyadicPhi
public import Mathproof.Manin72Full.ZywinaCountRay

@[expose] public section

/-! # Lane 15: Zywina Lemma 3.1(g), (f) in lane 16's exact forms; Lemma 2.2(iii)-type and (v) images

* `finCard_eq_four_of_case010_nonsq` : Lemma 2.2(v) (`m = (0,1,0)`, `d` not a local square: `finCard = 4`).
* `kummerImage_eq_closure_of_dominant` : one-term-dominant image `= ⟨[β]⟩` (Lemma 2.2(iii) shape).
* `kummerImage_twist_sq`, `phiCentre_eq_of_isSquare` : `Φ_{D,v} = Φ_{1,v}` when `D` is a square in `K_v`.
* `finite_sqCl_inf`, `exists_surj_selmer` (Zywina (3.6) from lane 9's `WeakApproxSquareClasses`),
  `lemma31g_of_surj`, `zywina_lemma31g` (lane 16's `Lemma31g` for `Φ_1` and `Φ_D`), `zywina_lemma31f` (3.1(f) on
  `S0 ∪ (S1o ∪ S1')` from the balance on `S0 ∪ S1o`).
-/

namespace ManinKP.ZywinaDyadic

open Filter Topology ManinKP.ZywinaPhiHat ManinKP.ZywinaRegions
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField

section Sizes

lemma card_eq_four_of_two_gens {G : Type*} [CommGroup G] [Finite G] (hG : Nat.card G = 4)
    (H : Subgroup G) {s t : G} (hs : s ∈ H) (ht : t ∈ H) (hs1 : s ≠ 1) (ht1 : t ≠ 1)
    (hst : s ≠ t) (hst1 : s * t ≠ 1) (hsts : s * t ≠ s) (hstt : s * t ≠ t) :
    Nat.card H = 4 := by
  refine le_antisymm (hG ▸ Subgroup.card_le_card_group H) ?_
  have hsub : ({1, s, t, s * t} : Set G) ⊆ (H : Set G) := by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact H.one_mem
    · exact hs
    · exact ht
    · exact H.mul_mem hs ht
  have hcard : ({1, s, t, s * t} : Set G).ncard = 4 := by
    rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_pair hstt.symm]
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨hst, hsts.symm⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨hs1.symm, ht1.symm, hst1.symm⟩
  calc 4 = ({1, s, t, s * t} : Set G).ncard := hcard.symm
    _ ≤ (H : Set G).ncard := Set.ncard_le_ncard hsub
    _ = Nat.card H := (Nat.card_coe_set_eq _).symm

variable {K : Type*} [Field K] [NumberField K] (p : HeightOneSpectrum (𝓞 K))

lemma val_le_one_add {F : Type*} [Field F] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    [Valued F Γ] {z w : F} (hz : Valued.v z ≤ 1) (hw : Valued.v w ≤ 1) :
    Valued.v (z + w) ≤ 1 := (Valuation.map_add _ _ _).trans (max_le hz hw)

lemma val_le_one_mul {F : Type*} [Field F] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    [Valued F Γ] {z w : F} (hz : Valued.v z ≤ 1) (hw : Valued.v w ≤ 1) :
    Valued.v (z * w) ≤ 1 := by rw [map_mul]; exact mul_le_one' hz hw

/-- **Zywina Lemma 2.2(v)**: at `p ∤ 2` with `(v_p(a), v_p(a+b)) = (0, 1)`, `v_p(d) = 0` and `d`
NOT a square in `K_p`, the local image of `δ_{d,p}` is all of `K_p^×/K_p^×²` (`finCard = 4`).
Explicit points: `(0,0) ↦ [2a(a+b)]` (odd valuation) and `x = (a+b)²(d + (a+b)(d-1)/(8a)) ↦ [d]`. -/
theorem finCard_eq_four_of_case010_nonsq (hp2 : (2 : 𝓞 K) ∉ p.asIdeal) {a b d : K}
    (ha : p.valuation K a = 1) (hab : p.valuation K (a + b) = WithZero.exp (-1))
    (hd : p.valuation K d = 1)
    (hnsq : ¬ IsSquare (algebraMap K (p.adicCompletion K) d)) :
    finCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) p = 4 := by
  set ι := algebraMap K (p.adicCompletion K)
  have h2 : Valued.v (2 : p.adicCompletion K) = 1 := ManinKP.TauHilbert.adicCompletion_val_two p hp2
  have h20 : (2 : p.adicCompletion K) ≠ 0 := fun h => by rw [h, map_zero] at h2; exact zero_ne_one h2
  have v8 : Valued.v (8 : p.adicCompletion K) = 1 := by
    rw [show (8 : p.adicCompletion K) = 2 ^ 3 by norm_num, map_pow, h2, one_pow]
  have v4 : Valued.v (4 : p.adicCompletion K) = 1 := by
    rw [show (4 : p.adicCompletion K) = 2 ^ 2 by norm_num, map_pow, h2, one_pow]
  set A := ι (-2 * zA a b d)
  set B := ι (zA a b d ^ 2 - 4 * zB a b d)
  set ϖ := ι (a + b)
  have hA : A = -8 * ι a * ϖ * ι d := by
    simp only [A, ϖ, zA, map_mul, map_neg, map_ofNat, map_add]; ring
  have hB : B = 8 * ι a * ϖ ^ 3 * ι d ^ 2 := by
    simp only [B, ϖ, zA, zB, map_mul, map_sub, map_pow, map_ofNat, map_add]; ring
  have va : Valued.v (ι a) = 1 := by rw [val_algebraMap, ha]
  have vϖ : Valued.v ϖ = WithZero.exp (-1) := by rw [val_algebraMap, hab]
  have vd : Valued.v (ι d) = 1 := by rw [val_algebraMap, hd]
  have ha0 : ι a ≠ 0 := fun h => by rw [h, map_zero] at va; exact zero_ne_one va
  have hd0 : ι d ≠ 0 := fun h => by rw [h, map_zero] at vd; exact zero_ne_one vd
  have hϖ0 : ϖ ≠ 0 := fun h => by rw [h, map_zero] at vϖ; exact WithZero.zero_ne_coe vϖ
  have hϖ1 : Valued.v ϖ ≤ 1 := by
    rw [vϖ, ← WithZero.exp_zero, WithZero.exp_le_exp]; norm_num
  have h80 : (8 : p.adicCompletion K) ≠ 0 := fun h => by rw [h, map_zero] at v8; exact zero_ne_one v8
  -- the point with class `[d]`
  obtain ⟨e, he⟩ : ∃ e : p.adicCompletion K, e = (ι d - 1) / (8 * ι a) := ⟨_, rfl⟩
  have he8 : 8 * ι a * e = ι d - 1 := by rw [he]; field_simp
  have ve : Valued.v e ≤ 1 := by
    rw [he, map_div₀, map_mul, v8, va, mul_one, div_one]
    exact (Valuation.map_sub _ _ _).trans (max_le vd.le (by simp))
  have vϖe : Valued.v (ϖ * e) < 1 := by
    rw [map_mul, vϖ]
    calc WithZero.exp (-1) * Valued.v e ≤ WithZero.exp (-1) * 1 := lmul_le ve _
      _ < 1 := by rw [mul_one, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  have hcl : Valued.v ((ι d + ϖ * e) - ι d) < Valued.v (4 : p.adicCompletion K) * Valued.v (ι d) := by
    rw [v4, vd, one_mul, add_sub_cancel_left]; exact vϖe
  have hc0 : ι d + ϖ * e ≠ 0 := ne_zero_of_close hd0 hcl
  have hcd : sqClass (ι d + ϖ * e) = sqClass (ι d) := sqClass_eq_of_close (henselFour_adic p) hd0 hcl
  set x := ϖ ^ 2 * (ι d + ϖ * e)
  have hx0 : x ≠ 0 := mul_ne_zero (pow_ne_zero 2 hϖ0) hc0
  set R := 2 * ι d ^ 2 * e + ι d * e + 3 * ι d * e ^ 2 * ϖ + e ^ 3 * ϖ ^ 2
  have hkey : x ^ 3 + A * x ^ 2 + B * x - (ϖ ^ 3 * ι d) ^ 2 = ϖ ^ 7 * R := by
    simp only [x, R]; rw [hA, hB]
    linear_combination (-(ϖ ^ 6) * (ι d + ϖ * e) * ι d) * he8
  have v3 : Valued.v (3 : p.adicCompletion K) ≤ 1 := by
    rw [show (3 : p.adicCompletion K) = 1 + 2 by norm_num]
    exact val_le_one_add (by simp) h2.le
  have vR : Valued.v R ≤ 1 := by
    simp only [R]
    refine val_le_one_add (val_le_one_add (val_le_one_add ?_ ?_) ?_) ?_
    · exact val_le_one_mul (val_le_one_mul h2.le (by rw [map_pow, vd, one_pow])) ve
    · exact val_le_one_mul vd.le ve
    · exact val_le_one_mul (val_le_one_mul (val_le_one_mul v3 vd.le)
        (by rw [map_pow]; exact pow_le_one₀ zero_le' ve)) hϖ1
    · exact val_le_one_mul (by rw [map_pow]; exact pow_le_one₀ zero_le' ve)
        (by rw [map_pow]; exact pow_le_one₀ zero_le' hϖ1)
  have hs0 : ϖ ^ 3 * ι d ≠ 0 := mul_ne_zero (pow_ne_zero 3 hϖ0) hd0
  have hsqr : IsSquare (x ^ 3 + A * x ^ 2 + B * x) := by
    refine isSquare_of_close p hp2 hs0 ?_
    rw [hkey, map_mul, map_pow, map_pow, map_mul, map_pow, vϖ, vd, mul_one]
    calc WithZero.exp (-1) ^ 7 * Valued.v R ≤ WithZero.exp (-1) ^ 7 * 1 := lmul_le vR _
      _ < (WithZero.exp (-1) ^ 3) ^ 2 := by
        rw [mul_one, ← pow_mul, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul, WithZero.exp_lt_exp]
        norm_num
  obtain ⟨y, hy⟩ := hsqr
  have hdmem : sqClass (ι d) ∈ kummerImage A B := by
    have hxm : sqClass x ∈ kummerImage A B :=
      Subgroup.subset_closure (Or.inr ⟨x, y, hx0, by rw [hy]; ring, rfl⟩)
    rwa [show x = (ι d + ϖ * e) * ϖ ^ 2 by simp only [x]; ring, sqClass_mul_sq hc0 hϖ0, hcd] at hxm
  have hBmem : sqClass B ∈ kummerImage A B := Subgroup.subset_closure (Or.inl rfl)
  -- distinctness
  have vB : Valued.v B = WithZero.exp (-3) := by
    rw [hB, map_mul, map_mul, map_mul, map_pow, map_pow, v8, va, vϖ, vd, one_mul, one_mul, one_pow,
      mul_one, ← WithZero.exp_nsmul]; congr 1
  have hB0 : B ≠ 0 := fun h => by rw [h, map_zero] at vB; exact WithZero.zero_ne_coe vB
  have hBns : ¬ IsSquare B := not_isSquare_of_val_exp (by decide) vB
  have hdBns : ¬ IsSquare (ι d * B) := by
    refine not_isSquare_of_val_exp (m := -3) (by decide) ?_
    rw [map_mul, vd, one_mul, vB]
  have hs1 : sqClass (ι d) ≠ 1 := fun h => hnsq ((sqClass_eq_one_iff hd0).1 h)
  have ht1 : sqClass B ≠ 1 := fun h => hBns ((sqClass_eq_one_iff hB0).1 h)
  have hst : sqClass (ι d) ≠ sqClass B := fun h => hdBns ((sqClass_eq_iff hd0 hB0).1 h)
  have hst1 : sqClass (ι d) * sqClass B ≠ 1 := by
    rw [← sqClass_mul hd0 hB0]; exact fun h => hdBns ((sqClass_eq_one_iff (mul_ne_zero hd0 hB0)).1 h)
  have hsts : sqClass (ι d) * sqClass B ≠ sqClass (ι d) := fun h =>
    ht1 (by simpa using h)
  have hstt : sqClass (ι d) * sqClass B ≠ sqClass B := fun h =>
    hs1 (by simpa using h)
  haveI := finite_sqCl p
  unfold finCard
  change Nat.card (kummerImage A B) = 4
  exact card_eq_four_of_two_gens (card_sqCl_odd p hp2) _ hdmem hBmem hs1 ht1 hst hst1 hsts hstt

end Sizes

end ManinKP.ZywinaDyadic

namespace ManinKP.ZywinaDyadic

open Filter Topology ManinKP.ZywinaPhiHat ManinKP.ZywinaRegions ManinKP.ZywinaCount
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField

section Global

variable {K : Type} [Field K] [NumberField K]

/-- Square classes at an infinite place: `{1, [-1]}` (real) or `{1}` (complex). -/
theorem finite_sqCl_inf (w : InfinitePlace K) : Finite (SqCl w.Completion) := by
  classical
  refine Finite.of_surjective (fun b : Bool => if b then sqClass (-1 : w.Completion) else 1) ?_
  intro c
  obtain ⟨z, hz0, rfl⟩ := sqClass_surjective c
  rcases w.isReal_or_isComplex with hw | hw
  · set e := InfinitePlace.Completion.ringEquivRealOfIsReal hw
    have hsq : ∀ u : w.Completion, 0 < e u → IsSquare u := by
      intro u hu
      refine ⟨e.symm (Real.sqrt (e u)), ?_⟩
      apply e.injective
      rw [map_mul, RingEquiv.apply_symm_apply, Real.mul_self_sqrt hu.le]
    have hez : e z ≠ 0 := by simpa using hz0
    rcases lt_or_gt_of_ne hez with hn | hp
    · refine ⟨true, ?_⟩
      simp only [↓reduceIte]
      rw [sqClass_eq_iff (neg_ne_zero.2 one_ne_zero) hz0]
      exact hsq _ (by rw [map_mul, map_neg, map_one]; linarith)
    · refine ⟨false, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ((sqClass_eq_one_iff hz0).2 (hsq z hp)).symm
  · refine ⟨false, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    set e := InfinitePlace.Completion.ringEquivComplexOfIsComplex hw
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (e z) (by norm_num : 0 < 2)
    refine ((sqClass_eq_one_iff hz0).2 ⟨e.symm r, ?_⟩).symm
    apply e.injective
    rw [map_mul, RingEquiv.apply_symm_apply, ← sq, hr]

theorem finite_setOf_valuation_ne_one {x : K} (hx : x ≠ 0) :
    {v : HeightOneSpectrum (𝓞 K) | v.valuation K x ≠ 1}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 K) x).union
    (HeightOneSpectrum.Support.finite (𝓞 K) x⁻¹)).subset fun v hv => ?_
  simp only [Set.mem_setOf_eq] at hv
  simp only [Set.mem_union, HeightOneSpectrum.Support, Set.mem_setOf_eq]
  rcases lt_or_gt_of_ne hv with h | h
  · right
    have h0 : 0 < v.valuation K x := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx)
    rw [map_inv₀]; exact (one_lt_inv₀ h0).2 h
  · left; exact h

/-- **Surjectivity onto finitely many local square classes** (Zywina (3.6)), from lane 9's
`WeakApproxSquareClasses`: after adding a finite set `S1'` of primes outside `T₀`, every family of
local classes on `T₀ ∪ S∞` is the restriction of an element of `K(T₀ ∪ S1', 2)`. -/
theorem exists_surj_selmer [DecidableEq (HeightOneSpectrum (𝓞 K))] (hW : ManinKP.ZywinaSelmer.WeakApproxSquareClasses)
    (T₀ : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ S1' : Finset (HeightOneSpectrum (𝓞 K)), Disjoint T₀ S1' ∧
      ∀ (x : ∀ v : HeightOneSpectrum (𝓞 K), SqCl (v.adicCompletion K))
        (y : ∀ w : InfinitePlace K, SqCl w.Completion),
        ∃ τ ∈ selmerGroup (R := 𝓞 K) (K := K) (S := ((T₀ ∪ S1' : Finset _) :
            Set (HeightOneSpectrum (𝓞 K)))) (n := 2),
          (∀ v ∈ T₀, resSq (v.adicCompletion K) τ = x v) ∧
            ∀ w : InfinitePlace K, resSq w.Completion τ = y w := by
  classical
  haveI : ∀ v : HeightOneSpectrum (𝓞 K), Finite (SqCl (v.adicCompletion K)) := finite_sqCl
  haveI : ∀ w : InfinitePlace K, Finite (SqCl w.Completion) := finite_sqCl_inf
  let I := (∀ v : T₀, SqCl ((v : HeightOneSpectrum (𝓞 K)).adicCompletion K)) ×
    (∀ w : InfinitePlace K, SqCl w.Completion)
  have rep : ∀ {E : Type} [Field E] (c : SqCl E), ∃ u : Eˣ, (QuotientGroup.mk u : SqCl E) = c :=
    fun c => QuotientGroup.mk_surjective c
  have hex : ∀ i : I, ∃ x : K, x ≠ 0 ∧
      (∀ v (hv : v ∈ T₀), sqClass (algebraMap K (v.adicCompletion K) x) = i.1 ⟨v, hv⟩) ∧
      ∀ w, sqClass (algebraMap K w.Completion x) = i.2 w := by
    intro i
    obtain ⟨x, hx0, h1, h2⟩ := hW K T₀
      (fun p => if hp : p ∈ T₀ then (rep (i.1 ⟨p, hp⟩)).choose else 1)
      (fun w => (rep (i.2 w)).choose)
    refine ⟨x, hx0, fun v hv => ?_, fun w => ?_⟩
    · have h := h1 v hv
      rw [dif_pos hv] at h
      rw [sqClass_eq_mk_of_isSquare ((map_ne_zero _).2 hx0) _ h]
      exact (rep (i.1 ⟨v, hv⟩)).choose_spec
    · rw [sqClass_eq_mk_of_isSquare ((map_ne_zero _).2 hx0) _ (h2 w)]
      exact (rep (i.2 w)).choose_spec
  choose X hX0 hX1 hX2 using hex
  have hfin : (⋃ i : I, {v : HeightOneSpectrum (𝓞 K) | v.valuation K (X i) ≠ 1}).Finite :=
    Set.finite_iUnion fun i => finite_setOf_valuation_ne_one (hX0 i)
  refine ⟨hfin.toFinset \ T₀, Finset.disjoint_sdiff, fun x y => ?_⟩
  let i : I := (fun v => x v, y)
  refine ⟨sqClass (X i), sqClass_mem_selmer _ (hX0 i) fun v hv => ?_, fun v hv => ?_, fun w => ?_⟩
  · by_contra hne
    apply hv
    have hm : v ∈ hfin.toFinset := by
      rw [Set.Finite.mem_toFinset]; exact Set.mem_iUnion.2 ⟨i, hne⟩
    by_cases hT : v ∈ T₀
    · exact Finset.mem_coe.2 (Finset.mem_union_left _ hT)
    · exact Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hm, hT⟩))
  · rw [resSq_sqClass, hX1 i v hv]
  · rw [resSq_sqClass, hX2 i w]

variable (v : HeightOneSpectrum (𝓞 K))

/-- A fixed uniformizer of `K_v` coming from `K`. -/
noncomputable def unif : v.adicCompletion K :=
  algebraMap K (v.adicCompletion K) (v.valuation_exists_uniformizer K).choose

theorem val_unif : Valued.v (unif v) = WithZero.exp (-1) := by
  rw [unif, val_algebraMap]; exact (v.valuation_exists_uniformizer K).choose_spec

theorem unif_ne_zero : unif v ≠ 0 := fun h => by
  have := val_unif v; rw [h, map_zero] at this; exact WithZero.zero_ne_coe this

/-- Every class of even valuation is a unit class. -/
theorem exists_unit_of_even {w : v.adicCompletion K} (hw : w ≠ 0) {j : ℤ}
    (hj : Valued.v w = WithZero.exp (2 * j)) :
    ∃ u : v.adicCompletion K, Valued.v u = 1 ∧ u ≠ 0 ∧ sqClass u = sqClass w := by
  have hπ := unif_ne_zero v
  refine ⟨w * unif v ^ (2 * j), ?_, mul_ne_zero hw (zpow_ne_zero _ hπ), ?_⟩
  · rw [map_mul, map_zpow₀, val_unif, hj, ← WithZero.exp_zsmul, ← WithZero.exp_add]
    rw [← WithZero.exp_zero]; congr 1; simp
  · rw [mul_comm (2 : ℤ) j, zpow_mul, zpow_two, ← sq]
    exact sqClass_mul_sq hw (zpow_ne_zero _ hπ)

/-- If `Φ` contains a class of odd valuation, every class is in `Φ` up to a unit class. -/
theorem exists_unit_mem_of_odd (Φ : Subgroup (SqCl (v.adicCompletion K)))
    {t : v.adicCompletion K} (ht0 : t ≠ 0) {m : ℤ} (hm : Odd m)
    (ht : Valued.v t = WithZero.exp m) (htΦ : sqClass t ∈ Φ) (g : SqCl (v.adicCompletion K)) :
    ∃ z : (v.adicCompletion K)ˣ, Valued.v (z : v.adicCompletion K) = 1 ∧
      g * (QuotientGroup.mk z : SqCl _) ∈ Φ := by
  obtain ⟨w, hw0, rfl⟩ := sqClass_surjective g
  have hvw : Valued.v w ≠ 0 := (Valuation.ne_zero_iff _).2 hw0
  set k := WithZero.log (Valued.v w)
  have hk : Valued.v w = WithZero.exp k := (WithZero.exp_log hvw).symm
  have mkinv : ∀ (u : v.adicCompletion K) (hu : u ≠ 0),
      (QuotientGroup.mk (Units.mk0 u⁻¹ (inv_ne_zero hu)) : SqCl _) = sqClass u := by
    intro u hu
    rw [← sqClass_of_ne (inv_ne_zero hu)]
    calc sqClass u⁻¹ = sqClass (u * (u⁻¹) ^ 2) := by congr 1; field_simp
      _ = sqClass u := sqClass_mul_sq hu (inv_ne_zero hu)
  obtain ⟨j, hj | hj⟩ := Int.even_or_odd' k
  · obtain ⟨u, hu1, hu0, hcl⟩ := exists_unit_of_even v hw0 (j := j) (by rw [hk, hj])
    refine ⟨Units.mk0 u⁻¹ (inv_ne_zero hu0), by simp [map_inv₀, hu1], ?_⟩
    rw [mkinv u hu0, ← hcl, sqClass_mul_self]; exact Φ.one_mem
  · obtain ⟨n, hn⟩ := hm
    have hw' : Valued.v (w / t) = WithZero.exp (2 * (j - n)) := by
      rw [map_div₀, hk, ht, ← WithZero.exp_sub]; congr 1; rw [hj, hn]; ring
    obtain ⟨u, hu1, hu0, hcl⟩ := exists_unit_of_even v (div_ne_zero hw0 ht0) hw'
    refine ⟨Units.mk0 u⁻¹ (inv_ne_zero hu0), by simp [map_inv₀, hu1], ?_⟩
    rw [mkinv u hu0, hcl]
    have e1 : sqClass w = sqClass (w / t) * sqClass t := by
      rw [← sqClass_mul (div_ne_zero hw0 ht0) ht0, div_mul_cancel₀ w ht0]
    rw [e1, mul_right_comm, sqClass_mul_self, one_mul]; exact htΦ

/-- **Lemma 3.1(g) glue**: exact restriction on `T₀ = S0 ∪ S1o` plus unit corrections at `S1'`,
where every `Φ_v` (`v ∈ S1'`) contains a class of odd valuation, gives lane 16's `Lemma31g`. -/
theorem lemma31g_of_surj [DecidableEq (HeightOneSpectrum (𝓞 K))]
    (S0 S1o S1' : Finset (HeightOneSpectrum (𝓞 K))) (hdisj : Disjoint (S0 ∪ S1o) S1')
    (Φ : ∀ v : HeightOneSpectrum (𝓞 K), Subgroup (SqCl (v.adicCompletion K)))
    (hsurj : ∀ (x : ∀ v : HeightOneSpectrum (𝓞 K), SqCl (v.adicCompletion K))
        (y : ∀ w : InfinitePlace K, SqCl w.Completion),
        ∃ τ ∈ selmerGroup (R := 𝓞 K) (K := K) (S := ((S0 ∪ S1o ∪ S1' : Finset _) :
            Set (HeightOneSpectrum (𝓞 K)))) (n := 2),
          (∀ v ∈ S0 ∪ S1o, resSq (v.adicCompletion K) τ = x v) ∧
            ∀ w : InfinitePlace K, resSq w.Completion τ = y w)
    (hodd : ∀ v ∈ S1', ∃ t : v.adicCompletion K, t ≠ 0 ∧ (∃ m : ℤ, Odd m ∧
      Valued.v t = WithZero.exp m) ∧ sqClass t ∈ Φ v) :
    Lemma31g S0 (S1o ∪ S1') Φ := by
  classical
  intro x y
  obtain ⟨τ, hτ, hx, hy⟩ := hsurj x y
  have hz : ∀ v ∈ S1', ∃ z : (v.adicCompletion K)ˣ, Valued.v (z : v.adicCompletion K) = 1 ∧
      resSq (v.adicCompletion K) τ * (x v)⁻¹ * (QuotientGroup.mk z : SqCl _) ∈ Φ v := by
    intro v hv
    obtain ⟨t, ht0, ⟨m, hm, ht⟩, htΦ⟩ := hodd v hv
    exact exists_unit_mem_of_odd v (Φ v) ht0 hm ht htΦ _
  choose Z hZ1 hZΦ using hz
  refine ⟨τ, by rwa [← Finset.union_assoc], fun v => if h : v ∈ S1' then Z v h else 1,
    fun v hv => ?_, fun v hv => ?_, fun v hv => ?_, hy⟩
  · dsimp only
    by_cases h : v ∈ S1'
    · rw [dif_pos h]; exact hZ1 v h
    · rw [dif_neg h]; simp
  · rw [hx v (Finset.mem_union_left _ hv), mul_inv_cancel]; exact (Φ v).one_mem
  · dsimp only
    rcases Finset.mem_union.1 hv with h1 | h1
    · have hn : v ∉ S1' := fun h => Finset.disjoint_left.1 hdisj (Finset.mem_union_right _ h1) h
      rw [dif_neg hn, hx v (Finset.mem_union_right _ h1)]
      simp
    · rw [dif_pos h1, mul_right_comm]; exact hZΦ v h1

end Global

end ManinKP.ZywinaDyadic

namespace ManinKP.ZywinaDyadic

open Filter Topology ManinKP.ZywinaPhiHat ManinKP.ZywinaRegions ManinKP.ZywinaCount
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField

section Twist

variable {F : Type*} [Field F]

lemma kummerSet_twist_subset {s : F} (hs : s ≠ 0) (α β : F) :
    kummerSet (s ^ 2 * α) (s ^ 4 * β) ⊆ kummerSet α β := by
  rintro _ (rfl | ⟨x, y, hx, hxy, rfl⟩)
  · rcases eq_or_ne β 0 with hβ | hβ
    · left; simp [hβ]
    · left
      rw [show s ^ 4 * β = β * (s ^ 2) ^ 2 by ring]
      exact sqClass_mul_sq hβ (pow_ne_zero 2 hs)
  · right
    refine ⟨x / s ^ 2, y / s ^ 3, div_ne_zero hx (pow_ne_zero 2 hs), ?_, ?_⟩
    · rw [div_pow, hxy]; field_simp
    · calc sqClass x = sqClass (x / s ^ 2 * s ^ 2) := by rw [div_mul_cancel₀ x (pow_ne_zero 2 hs)]
        _ = sqClass (x / s ^ 2) := sqClass_mul_sq (div_ne_zero hx (pow_ne_zero 2 hs)) hs

/-- **Twist invariance**: twisting by a square does not change the Kummer image. -/
theorem kummerImage_twist_sq {s : F} (hs : s ≠ 0) (α β : F) :
    kummerImage (s ^ 2 * α) (s ^ 4 * β) = kummerImage α β := by
  refine le_antisymm (Subgroup.closure_mono (kummerSet_twist_subset hs α β))
    (Subgroup.closure_mono ?_)
  have h := kummerSet_twist_subset (inv_ne_zero hs) (s ^ 2 * α) (s ^ 4 * β)
  rwa [show s⁻¹ ^ 2 * (s ^ 2 * α) = α by field_simp,
    show s⁻¹ ^ 4 * (s ^ 4 * β) = β by field_simp] at h

end Twist

section Case100

variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

theorem val_le_exp_neg_one_of_lt_one {x : v.adicCompletion K} (hx : x ≠ 0)
    (h : Valued.v x < 1) : Valued.v x ≤ WithZero.exp (-1) := by
  have hvx : Valued.v x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  rw [← WithZero.exp_log hvx] at h ⊢
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at h
  rw [WithZero.exp_le_exp]; omega

/-- **Zywina Lemma 2.2(iii)-type image** (all valuation cases dominated by one term): at `v ∤ 2`,
if `v β = exp (-1)` and `v α ≤ exp (-1)`, the Kummer image is generated by `[β]`. -/
theorem kummerImage_eq_closure_of_dominant (hv2 : (2 : 𝓞 K) ∉ v.asIdeal)
    {α β : v.adicCompletion K} (hβ : Valued.v β = WithZero.exp (-1))
    (hα : Valued.v α ≤ WithZero.exp (-1)) :
    kummerImage α β = Subgroup.closure {sqClass β} := by
  have hsq := henselFour_adic v
  have h2 := ManinKP.TauHilbert.adicCompletion_val_two v hv2
  have v4 : Valued.v (4 : v.adicCompletion K) = 1 := by
    rw [show (4 : v.adicCompletion K) = 2 * 2 by norm_num, map_mul, h2, one_mul]
  have he1 : WithZero.exp (-1 : ℤ) < 1 := by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  have he0 : (0 : WithZero (Multiplicative ℤ)) < WithZero.exp (-1) := by
    exact zero_lt_iff.2 WithZero.exp_ne_zero
  have hβ0 : β ≠ 0 := fun h => by rw [h, map_zero] at hβ; exact WithZero.zero_ne_coe hβ
  refine le_antisymm ((Subgroup.closure_le _).2 ?_)
    ((Subgroup.closure_le _).2 (Set.singleton_subset_iff.2 (Subgroup.subset_closure (Or.inl rfl))))
  rintro _ (rfl | ⟨x, y, hx, hxy, rfl⟩)
  · exact Subgroup.subset_closure rfl
  · set V := Valued.v x
    have hV0 : 0 < V := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx)
    have hf : IsSquare (x ^ 3 + α * x ^ 2 + β * x) := ⟨y, by rw [← sq, hxy]⟩
    by_cases hV : 1 ≤ V
    · -- `x³` dominates
      have hM : x ^ 3 ≠ 0 := pow_ne_zero 3 hx
      have hcl : Valued.v ((x ^ 3 + α * x ^ 2 + β * x) - x ^ 3) <
          Valued.v (4 : v.adicCompletion K) * Valued.v (x ^ 3) := by
        rw [v4, one_mul, show (x ^ 3 + α * x ^ 2 + β * x) - x ^ 3 = α * x ^ 2 + β * x by ring]
        have hV2 : 0 < V ^ 2 := pow_pos hV0 2
        refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
        · rw [map_mul, map_pow, map_pow, mul_comm]
          calc V ^ 2 * Valued.v α < V ^ 2 * V :=
                mul_lt_mul_of_pos_left (lt_of_le_of_lt hα (lt_of_lt_of_le he1 hV)) hV2
            _ = V ^ 3 := (pow_succ V 2).symm
        · rw [map_mul, map_pow]
          calc Valued.v β * V < V ^ 2 * V := by
                refine mul_lt_mul_of_pos_right ?_ hV0
                rw [hβ]; exact lt_of_lt_of_le he1 (one_le_pow₀ hV)
            _ = V ^ 3 := (pow_succ V 2).symm
      have hc := sqClass_eq_of_close hsq hM hcl
      have hf0 := ne_zero_of_close hM hcl
      rw [(sqClass_eq_one_iff hf0).2 hf, show x ^ 3 = x * x ^ 2 by ring,
        sqClass_mul_sq hx hx] at hc
      rw [← hc]; exact (Subgroup.closure _).one_mem
    · -- `βx` dominates
      push_neg at hV
      have hVe := val_le_exp_neg_one_of_lt_one v hx hV
      have hM : β * x ≠ 0 := mul_ne_zero hβ0 hx
      have hcl : Valued.v ((x ^ 3 + α * x ^ 2 + β * x) - β * x) <
          Valued.v (4 : v.adicCompletion K) * Valued.v (β * x) := by
        rw [v4, one_mul, show (x ^ 3 + α * x ^ 2 + β * x) - β * x = x ^ 3 + α * x ^ 2 by ring,
          map_mul, hβ]
        have hV2 : V ^ 2 < V := by
          rw [sq]; calc V * V < 1 * V := mul_lt_mul_of_pos_right hV hV0
            _ = V := one_mul V
        refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
        · rw [map_pow, show V ^ 3 = V ^ 2 * V from pow_succ V 2]
          refine mul_lt_mul_of_pos_right ?_ hV0
          calc V ^ 2 ≤ WithZero.exp (-1) ^ 2 := pow_le_pow_left₀ hV0.le hVe 2
            _ = WithZero.exp (-1) * WithZero.exp (-1) := sq _
            _ < 1 * WithZero.exp (-1) := mul_lt_mul_of_pos_right he1 he0
            _ = _ := one_mul _
        · rw [map_mul, map_pow]
          calc Valued.v α * V ^ 2 ≤ WithZero.exp (-1) * V ^ 2 := mul_le_mul_left hα _
            _ < WithZero.exp (-1) * V := mul_lt_mul_of_pos_left hV2 he0
      have hc := sqClass_eq_of_close hsq hM hcl
      have hf0 := ne_zero_of_close hM hcl
      rw [(sqClass_eq_one_iff hf0).2 hf, sqClass_mul hβ0 hx] at hc
      have : sqClass x = sqClass β := by
        calc sqClass x = sqClass β * (sqClass β * sqClass x) := by
              rw [← mul_assoc, sqClass_mul_self, one_mul]
          _ = sqClass β := by rw [← hc, mul_one]
      rw [this]; exact Subgroup.subset_closure rfl

/-- The centre `(π_v, 1)` (valuations `(1, 0, 0)`, Zywina's `S1'` choice). -/
noncomputable def centre100 : v.adicCompletion K × v.adicCompletion K := (unif v, 1)

theorem val_unif_add_one : Valued.v (unif v + 1) = 1 := by
  rw [add_comm, Valuation.map_add_eq_of_lt_left, map_one]
  rw [map_one, val_unif, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num

theorem val_unif_sub_one : Valued.v (unif v - 1) = 1 := by
  rw [sub_eq_add_neg, add_comm, Valuation.map_add_eq_of_lt_left, Valuation.map_neg, map_one]
  rw [Valuation.map_neg, map_one, val_unif, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num

theorem centre100_nondeg : (centre100 v).1 ≠ 0 ∧ (centre100 v).1 + (centre100 v).2 ≠ 0 ∧
    (centre100 v).1 - (centre100 v).2 ≠ 0 := by
  refine ⟨unif_ne_zero v, fun h => ?_, fun h => ?_⟩
  · have := val_unif_add_one v; simp only [centre100] at h; rw [h, map_zero] at this
    exact zero_ne_one this
  · have := val_unif_sub_one v; simp only [centre100] at h; rw [h, map_zero] at this
    exact zero_ne_one this

/-- At `v ∤ 2`, `v(d) = 0`: `Φ_{d,v}` at the centre `(π_v, 1)` is generated by `[β_d]`, which has
odd valuation, and it does not depend on `d` (Zywina's use of Lemma 2.2(iii) for `S1'`). -/
theorem phiCentre_centre100 (hv2 : (2 : 𝓞 K) ∉ v.asIdeal) {d : K} (hd : v.valuation K d = 1) :
    Valued.v (phiCoeffs (algebraMap K (v.adicCompletion K) d) (centre100 v)).2 =
        WithZero.exp (-1) ∧
      phiCentre v d (centre100 v).1 (centre100 v).2 =
        Subgroup.closure {sqClass (phiCoeffs (algebraMap K (v.adicCompletion K) d)
          (centre100 v)).2} := by
  set ι := algebraMap K (v.adicCompletion K)
  have h2 := ManinKP.TauHilbert.adicCompletion_val_two v hv2
  have v8 : Valued.v (8 : v.adicCompletion K) = 1 := by
    rw [show (8 : v.adicCompletion K) = 2 ^ 3 by norm_num, map_pow, h2, one_pow]
  have vd : Valued.v (ι d) = 1 := by rw [val_algebraMap, hd]
  have hβ : (phiCoeffs (ι d) (centre100 v)).2 = 8 * unif v * (unif v + 1) ^ 3 * ι d ^ 2 := by
    simp only [phiCoeffs, centre100, zA, zB]; ring
  have hα : (phiCoeffs (ι d) (centre100 v)).1 = -(8 * unif v * (unif v + 1) * ι d) := by
    simp only [phiCoeffs, centre100, zA]; ring
  have vβ : Valued.v (phiCoeffs (ι d) (centre100 v)).2 = WithZero.exp (-1) := by
    rw [hβ, map_mul, map_mul, map_mul, map_pow, map_pow, v8, val_unif, val_unif_add_one, vd]
    simp
  refine ⟨vβ, ?_⟩
  refine kummerImage_eq_closure_of_dominant v hv2 vβ (le_of_eq ?_)
  rw [hα, Valuation.map_neg, map_mul, map_mul, map_mul, v8, val_unif, val_unif_add_one, vd]
  simp

theorem phiCentre_centre100_indep (hv2 : (2 : 𝓞 K) ∉ v.asIdeal) {D : K}
    (hD : v.valuation K D = 1) :
    phiCentre v 1 (centre100 v).1 (centre100 v).2 = phiCentre v D (centre100 v).1 (centre100 v).2 := by
  rw [(phiCentre_centre100 v hv2 (d := 1) (by simp)).2, (phiCentre_centre100 v hv2 hD).2]
  have hD0 : algebraMap K (v.adicCompletion K) D ≠ 0 := by
    refine (map_ne_zero _).2 fun h => ?_; rw [h, map_zero] at hD; exact zero_ne_one hD
  have hb1 : (phiCoeffs (algebraMap K (v.adicCompletion K) 1) (centre100 v)).2 ≠ 0 := by
    intro h
    have := (phiCentre_centre100 v hv2 (d := 1) (by simp)).1
    rw [h, map_zero] at this; exact WithZero.zero_ne_coe this
  congr 2
  rw [show (phiCoeffs (algebraMap K (v.adicCompletion K) D) (centre100 v)).2 =
      (phiCoeffs (algebraMap K (v.adicCompletion K) 1) (centre100 v)).2 *
        (algebraMap K (v.adicCompletion K) D) ^ 2 by
      simp only [phiCoeffs, zA, zB, map_one]; ring]
  exact (sqClass_mul_sq hb1 hD0).symm

/-- Twist invariance for Zywina's `Φ`: if `D` is a square in `K_v`, `Φ_{D,v} = Φ_{1,v}`. -/
theorem phiCentre_eq_of_isSquare {D : K} (hD0 : D ≠ 0)
    (hsq : IsSquare (algebraMap K (v.adicCompletion K) D)) (a₀ b₀ : v.adicCompletion K) :
    phiCentre v D a₀ b₀ = phiCentre v 1 a₀ b₀ := by
  obtain ⟨s, hs⟩ := hsq
  have hs0 : s ≠ 0 := by
    rintro rfl; rw [mul_zero] at hs; exact hD0 ((map_eq_zero _).1 hs)
  unfold phiCentre
  conv_rhs => rw [← kummerImage_twist_sq hs0]
  congr 1 <;> simp only [phiCoeffs, zA, zB, map_one, hs] <;> ring

end Case100

section Assemble

variable {K : Type} [Field K] [NumberField K]

/-- **Zywina Lemma 3.1(g) in lane 16's exact form** (`Lemma31g`), for `d = 1` and `d = D`
simultaneously, from lane 9's named hypothesis `WeakApproxSquareClasses`. Given `S0` (containing
the dyadic primes and the primes where `D` is not a unit), any `S1o` and any centres `c`, there is
a finite `S1'` disjoint from `S0 ∪ S1o` and new centres `c'` (equal to `c` off `S1'`, equal to
`(π_v, 1)` on `S1'`) such that `Lemma31g S0 (S1o ∪ S1') Φ_d` holds for `Φ_d v = phiCentre v d (c' v)`,
and `Φ_1 = Φ_D` on `S1'`. The centres on `S1'` are nondegenerate, so `regionU_mem_nhds` applies. -/
theorem zywina_lemma31g [DecidableEq (HeightOneSpectrum (𝓞 K))]
    (hW : ManinKP.ZywinaSelmer.WeakApproxSquareClasses) (S0 S1o : Finset (HeightOneSpectrum (𝓞 K)))
    (hdy : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S0) {D : K}
    (hD : ∀ v ∉ S0, v.valuation K D = 1)
    (c : ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletion K × v.adicCompletion K) :
    ∃ (S1' : Finset (HeightOneSpectrum (𝓞 K)))
      (c' : ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletion K × v.adicCompletion K),
      Disjoint (S0 ∪ S1o) S1' ∧ (∀ v ∉ S1', c' v = c v) ∧
      (∀ v ∈ S1', (c' v).1 ≠ 0 ∧ (c' v).1 + (c' v).2 ≠ 0 ∧ (c' v).1 - (c' v).2 ≠ 0) ∧
      Lemma31g S0 (S1o ∪ S1') (fun v => phiCentre v 1 (c' v).1 (c' v).2) ∧
      Lemma31g S0 (S1o ∪ S1') (fun v => phiCentre v D (c' v).1 (c' v).2) ∧
      ∀ v ∈ S1', phiCentre v 1 (c' v).1 (c' v).2 = phiCentre v D (c' v).1 (c' v).2 := by
  classical
  obtain ⟨S1', hdisj, hsurj⟩ := exists_surj_selmer hW (S0 ∪ S1o)
  have hS0 : ∀ v ∈ S1', v ∉ S0 := fun v hv h0 =>
    Finset.disjoint_left.1 hdisj (Finset.mem_union_left _ h0) hv
  have h2 : ∀ v ∈ S1', (2 : 𝓞 K) ∉ v.asIdeal := fun v hv h => hS0 v hv (hdy v h)
  let c' : ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletion K × v.adicCompletion K :=
    fun v => if v ∈ S1' then centre100 v else c v
  have hc' : ∀ v ∈ S1', c' v = centre100 v := fun v hv => if_pos hv
  have hodd : ∀ d : K, (∀ v ∈ S1', v.valuation K d = 1) → ∀ v ∈ S1',
      ∃ t : v.adicCompletion K, t ≠ 0 ∧ (∃ m : ℤ, Odd m ∧ Valued.v t = WithZero.exp m) ∧
        sqClass t ∈ phiCentre v d (c' v).1 (c' v).2 := by
    intro d hd v hv
    obtain ⟨hvβ, hΦ⟩ := phiCentre_centre100 v (h2 v hv) (hd v hv)
    refine ⟨_, fun h => by rw [h, map_zero] at hvβ; exact WithZero.zero_ne_coe hvβ,
      ⟨-1, by decide, hvβ⟩, ?_⟩
    rw [hc' v hv, hΦ]; exact Subgroup.subset_closure rfl
  refine ⟨S1', c', hdisj, fun v hv => if_neg hv,
    (fun v hv => by rw [hc' v hv]; exact centre100_nondeg v), ?_, ?_, fun v hv => ?_⟩
  · exact lemma31g_of_surj S0 S1o S1' hdisj _ hsurj (hodd 1 fun v _ => by simp)
  · exact lemma31g_of_surj S0 S1o S1' hdisj _ hsurj (hodd D fun v hv => hD v (hS0 v hv))
  · rw [hc' v hv]; exact phiCentre_centre100_indep v (h2 v hv) (hD v (hS0 v hv))

/-- **Zywina Lemma 3.1(f) in lane 16's exact form**, reduced to the balance on `S0 ∪ S1o`:
adding primes where `Φ_1 = Φ_D` (such as `S1'` of `zywina_lemma31g`) preserves it. -/
theorem zywina_lemma31f [DecidableEq (HeightOneSpectrum (𝓞 K))]
    (S0 S1o S1' : Finset (HeightOneSpectrum (𝓞 K))) (hdisj : Disjoint (S0 ∪ S1o) S1')
    (Φ₁ Φ_D : ∀ v : HeightOneSpectrum (𝓞 K), Subgroup (SqCl (v.adicCompletion K)))
    (hf0 : ∏ v ∈ S0 ∪ S1o, Nat.card (Φ₁ v) = ∏ v ∈ S0 ∪ S1o, Nat.card (Φ_D v))
    (heq : ∀ v ∈ S1', Φ₁ v = Φ_D v) :
    ∏ v ∈ S0 ∪ (S1o ∪ S1'), Nat.card (Φ₁ v) = ∏ v ∈ S0 ∪ (S1o ∪ S1'), Nat.card (Φ_D v) := by
  rw [← Finset.union_assoc, Finset.prod_union hdisj, Finset.prod_union hdisj, hf0]
  congr 1
  exact Finset.prod_congr rfl fun v hv => by rw [heq v hv]

end Assemble

end ManinKP.ZywinaDyadic

