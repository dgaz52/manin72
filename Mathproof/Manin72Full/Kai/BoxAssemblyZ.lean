module

public import Mathlib
public import Mathproof.Manin72Full.Kai.BoxAssemblyDefs

@[expose] public section

/-! # F18 (box PNT, Step B): the region of small norm

`Z = {x : ν(coordMap β x) ≤ t^n}` inside the box `[-N,N]^ι` is covered by the convex slabs
`{normAtPlace w (coordMap β x) ≤ t}`, one per infinite place.

* `latErr_le`: `latErr ι x ≤ 2n(2n+3)(2x+4)^(n-1)`.
* `exists_normAtPlace_le`: `ν(x) ≤ t^n` gives a place with `normAtPlace w x ≤ t`.
* `volume_slab_le`: a slab in the box has volume `≤ C t N^(n-1)` (`convexBodyLT_volume`).
* `smallNorm_volume_le`, `smallNorm_card_le`: volume and class-point count of `Z`.
-/

namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField NumberField.Units NumberField.InfinitePlace
  NumberField.mixedEmbedding Finset MeasureTheory Module
open scoped Classical NNReal

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma latErr_le {x : ℝ} (hx : 0 ≤ x) :
    latErr ι x ≤ 2 * (Fintype.card ι : ℝ) * (2 * (Fintype.card ι : ℝ) + 3) *
      (2 * x + 4) ^ (Fintype.card ι - 1) := by
  unfold latErr
  push_cast
  have h1 : (⌈x⌉₊ : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one hx).le
  have h2 : (2 * (⌈x⌉₊ : ℝ) + 2) ≤ 2 * x + 4 := by linarith
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 _) (by positivity)

/-- `#ι = [K : ℚ]` for a `ℤ`-basis of a nonzero ideal. -/
lemma BoxAsm.card_eq_finrank {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) :
    Fintype.card ι = finrank ℚ K := by
  have hn : finrank ℚ K = Fintype.card ι := by
    rw [← RingOfIntegers.rank]
    exact (Ideal.finrank_eq_finrank (Module.Free.chooseBasis ℤ (𝓞 K)) a ha).symm.trans
      (Module.finrank_eq_card_basis β)
  exact hn.symm

lemma normAtPlace_le_norm (w : InfinitePlace K) (x : mixedSpace K) : normAtPlace w x ≤ ‖x‖ := by
  rw [norm_eq_sup'_normAtPlace]
  exact Finset.le_sup' (fun w => normAtPlace w x) (Finset.mem_univ w)

/-- `ν(x) ≤ t^n` gives a place where `x` is `≤ t`. -/
lemma exists_normAtPlace_le {x : mixedSpace K} {t : ℝ} (ht : 0 < t)
    (h : mixedEmbedding.norm x ≤ t ^ finrank ℚ K) : ∃ w, normAtPlace w x ≤ t := by
  by_contra hc
  push Not at hc
  have hlt : t ^ finrank ℚ K < mixedEmbedding.norm x := by
    rw [mixedEmbedding.norm_apply, ← sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_lt_prod_of_nonempty₀ (fun w _ => pow_pos ht _)
      (fun w _ => pow_lt_pow_left₀ (hc w) ht.le mult_ne_zero) Finset.univ_nonempty
  linarith

lemma mem_convexBodyLT_of_normAtPlace_lt {f : InfinitePlace K → ℝ≥0} {x : mixedSpace K}
    (h : ∀ w, normAtPlace w x < f w) : x ∈ convexBodyLT K f := by
  refine Set.mem_prod.2 ⟨Set.mem_univ_pi.2 fun w => ?_, Set.mem_univ_pi.2 fun w => ?_⟩
  · have h1 := h w.1
    rw [normAtPlace_apply_of_isReal w.2] at h1
    exact mem_ball_zero_iff.2 h1
  · have h1 := h w.1
    rw [normAtPlace_apply_of_isComplex w.2] at h1
    exact mem_ball_zero_iff.2 h1

/-- A slab is convex. -/
lemma convex_slab {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (w : InfinitePlace K) (t : ℝ) :
    Convex ℝ {x : ι → ℝ | normAtPlace w (coordMap β x) ≤ t} := by
  intro x hx y hy p r hp hr hpr
  show normAtPlace w (coordMap β (p • x + r • y)) ≤ t
  have hx' : normAtPlace w (coordMap β x) ≤ t := hx
  have hy' : normAtPlace w (coordMap β y) ≤ t := hy
  have e : coordMap β (p • x + r • y) = p • coordMap β x + r • coordMap β y := by
    rw [← coordLin_apply, map_add, map_smul, map_smul, coordLin_apply, coordLin_apply]
  rw [e]
  calc normAtPlace w (p • coordMap β x + r • coordMap β y)
      ≤ normAtPlace w (p • coordMap β x) + normAtPlace w (r • coordMap β y) :=
        normAtPlace_add_le w _ _
    _ = p * normAtPlace w (coordMap β x) + r * normAtPlace w (coordMap β y) := by
        rw [normAtPlace_smul, normAtPlace_smul, abs_of_nonneg hp, abs_of_nonneg hr]
    _ ≤ p * t + r * t :=
        add_le_add (mul_le_mul_of_nonneg_left hx' hp) (mul_le_mul_of_nonneg_left hy' hr)
    _ = t := by rw [← add_mul, hpr, one_mul]

/-- **Volume of a slab inside the box.** -/
theorem volume_slab_le {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) :
    ∃ Cs : ℝ, 0 ≤ Cs ∧ ∀ N t : ℝ, 1 ≤ N → 0 < t → t ≤ N → ∀ w : InfinitePlace K,
      volume {x : ι → ℝ | (∀ i, |x i| ≤ N) ∧ normAtPlace w (coordMap β x) ≤ t} ≤
        ENNReal.ofReal (Cs * t * N ^ (Fintype.card ι - 1)) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hlip, hanti⟩ := exists_coordMap_bounds ha β
  have hcard := BoxAsm.card_eq_finrank ha β
  have hc := covolA_pos ha
  have hF : (0 : ℝ) ≤ (convexBodyLTFactor K : ℝ) := NNReal.coe_nonneg _
  refine ⟨(convexBodyLTFactor K : ℝ) * 2 * (2 * (C₁ + 1)) ^ (finrank ℚ K - 1) / covolA a,
    by positivity, ?_⟩
  intro N t hN ht htN w
  have hN0 : (0 : ℝ) ≤ N := by linarith
  set C' : ℝ := 2 * (C₁ + 1) * N with hC'
  have hC'pos : 0 < C' := by positivity
  have h2tC : 2 * t ≤ C' := by rw [hC']; nlinarith
  set f : InfinitePlace K → ℝ≥0 := fun w' =>
    if w' = w then Real.toNNReal (2 * t) else Real.toNNReal C' with hf
  have hfw : (f w : ℝ) = 2 * t := by
    rw [hf]
    simp only [↓reduceIte]
    exact Real.coe_toNNReal _ (by positivity)
  have hfw' : ∀ w', w' ≠ w → (f w' : ℝ) = C' := by
    intro w' hw'
    rw [hf]
    simp only [hw', ↓reduceIte]
    exact Real.coe_toNNReal _ hC'pos.le
  -- the slab lies in the preimage of the convex body
  have hsub : {x : ι → ℝ | (∀ i, |x i| ≤ N) ∧ normAtPlace w (coordMap β x) ≤ t} ⊆
      coordMap β ⁻¹' convexBodyLT K f := by
    rintro x ⟨hxN, hxt⟩
    refine mem_convexBodyLT_of_normAtPlace_lt fun w' => ?_
    by_cases hw' : w' = w
    · rw [hw', hfw]; linarith
    · rw [hfw' w' hw']
      have h1 : ‖x‖ ≤ N := (pi_norm_le_iff_of_nonneg hN0).2 fun j => by
        rw [Real.norm_eq_abs]; exact hxN j
      have h2 : ‖coordMap β x‖ ≤ C₁ * N :=
        (hlip x).trans (mul_le_mul_of_nonneg_left h1 hC₁.le)
      have h3 := normAtPlace_le_norm w' (coordMap β x)
      rw [hC']; nlinarith
  -- volume of the convex body
  have hprod : ∏ w', ((f w' : ℝ)) ^ mult w' ≤ 2 * t * C' ^ (finrank ℚ K - 1) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w)]
    have h2 : ∏ w' ∈ Finset.univ.erase w, ((f w' : ℝ)) ^ mult w' =
        C' ^ (∑ w' ∈ Finset.univ.erase w, mult w') := by
      rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun w' hw' => ?_
      rw [hfw' w' (Finset.ne_of_mem_erase hw')]
    have hsum : mult w + ∑ w' ∈ Finset.univ.erase w, mult w' = finrank ℚ K := by
      rw [Finset.add_sum_erase Finset.univ _ (Finset.mem_univ w)]
      exact sum_mult_eq
    have hm1 : 1 ≤ mult w := Nat.one_le_iff_ne_zero.2 mult_ne_zero
    have h3 : (2 * t) ^ mult w ≤ 2 * t * C' ^ (mult w - 1) := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm1
      rw [hk, pow_add, pow_one, Nat.add_sub_cancel_left]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2tC _) (by positivity)
    rw [h2, hfw]
    calc (2 * t) ^ mult w * C' ^ (∑ w' ∈ Finset.univ.erase w, mult w')
        ≤ 2 * t * C' ^ (mult w - 1) * C' ^ (∑ w' ∈ Finset.univ.erase w, mult w') :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = 2 * t * C' ^ (finrank ℚ K - 1) := by
          rw [mul_assoc, ← pow_add]
          congr 2
          omega
  have hB : volume (convexBodyLT K f) =
      ENNReal.ofReal ((convexBodyLTFactor K : ℝ) * ∏ w', ((f w' : ℝ)) ^ mult w') := by
    rw [convexBodyLT_volume, ENNReal.ofReal_mul hF, ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity)]
    simp only [ENNReal.ofReal_pow (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
    push_cast
    rfl
  have hpre : volume (coordMap β ⁻¹' convexBodyLT K f) =
      ENNReal.ofReal ((convexBodyLTFactor K : ℝ) * (∏ w', ((f w' : ℝ)) ^ mult w') / covolA a) := by
    have h := volume_coordMap_image ha β (coordMap β ⁻¹' convexBodyLT K f)
    rw [Set.image_preimage_eq _ (coordMap_bijective ha β).2, hB] at h
    have hc' : ENNReal.ofReal ((Ideal.absNorm a : ℝ) * (2⁻¹) ^ nrComplexPlaces K *
        √|(discr K : ℝ)|) = ENNReal.ofReal (covolA a) := rfl
    rw [hc'] at h
    rw [ENNReal.ofReal_div_of_pos hc, h, mul_comm,
      ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top]
  refine (measure_mono hsub).trans ?_
  rw [hpre]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : (convexBodyLTFactor K : ℝ) * 2 * (2 * (C₁ + 1)) ^ (finrank ℚ K - 1) / covolA a * t *
      N ^ (Fintype.card ι - 1) =
      (convexBodyLTFactor K : ℝ) * (2 * t * C' ^ (finrank ℚ K - 1)) / covolA a := by
    have hpw : C' ^ (finrank ℚ K - 1) = (2 * (C₁ + 1)) ^ (finrank ℚ K - 1) * N ^ (finrank ℚ K - 1) := by
      rw [hC', mul_pow]
    rw [hpw, hcard]
    ring
  rw [e]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hprod hF) hc.le

/-- **Volume of the small-norm region.** -/
theorem smallNorm_volume_le {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) :
    ∃ Cz : ℝ, 0 ≤ Cz ∧ ∀ N t : ℝ, 1 ≤ N → 0 < t → t ≤ N → ∀ S : Set (ι → ℝ),
      S ⊆ {v | ∀ i, |v i| ≤ N} →
      volume {x : ι → ℝ | x ∈ S ∧ mixedEmbedding.norm (coordMap β x) ≤ t ^ finrank ℚ K} ≤
        ENNReal.ofReal (Cz * t * N ^ (Fintype.card ι - 1)) := by
  obtain ⟨Cs, hCs, hslab⟩ := volume_slab_le ha β
  refine ⟨(Fintype.card (InfinitePlace K) : ℝ) * Cs, by positivity, ?_⟩
  intro N t hN ht htN S hSN
  have hsub : {x : ι → ℝ | x ∈ S ∧ mixedEmbedding.norm (coordMap β x) ≤ t ^ finrank ℚ K} ⊆
      ⋃ w : InfinitePlace K,
        {x : ι → ℝ | (∀ i, |x i| ≤ N) ∧ normAtPlace w (coordMap β x) ≤ t} := by
    rintro x ⟨hxS, hx⟩
    obtain ⟨w, hw⟩ := exists_normAtPlace_le ht hx
    exact Set.mem_iUnion.2 ⟨w, hSN hxS, hw⟩
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun w _ => hslab N t hN ht htN w).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  ring

/-- **Class points of small norm.** -/
theorem smallNorm_card_le {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) :
    ∃ Cz : ℝ, 0 ≤ Cz ∧ ∀ N t : ℝ, 1 ≤ N → 0 < t → t ≤ N → ∀ S : Set (ι → ℝ), Convex ℝ S →
      S ⊆ {v | ∀ i, |v i| ≤ N} → ∀ q : ℕ, 1 ≤ q → ∀ c : ι → ℤ,
      ((((boxPts N S q c).filter fun v =>
          mixedEmbedding.norm (coordMap β (fun i => (v i : ℝ))) ≤ t ^ finrank ℚ K).card : ℕ) : ℝ) ≤
        Cz * (t + 1) * N ^ (Fintype.card ι - 1) := by
  obtain ⟨Cs, hCs, hslab⟩ := volume_slab_le ha β
  set cn : ℝ := 2 * (Fintype.card ι : ℝ) * (2 * (Fintype.card ι : ℝ) + 3) *
    8 ^ (Fintype.card ι - 1) with hcn
  have hcn0 : 0 ≤ cn := by positivity
  refine ⟨(Fintype.card (InfinitePlace K) : ℝ) * (Cs + cn), by positivity, ?_⟩
  intro N t hN ht htN S hS hSN q hq c
  have hN0 : (0 : ℝ) ≤ N := by linarith
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hNp : 0 ≤ N ^ (Fintype.card ι - 1) := by positivity
  -- one slab
  have hone : ∀ w : InfinitePlace K,
      (((boxPts N (S ∩ {x : ι → ℝ | normAtPlace w (coordMap β x) ≤ t}) q c).card : ℕ) : ℝ) ≤
        (Cs * t + cn) * N ^ (Fintype.card ι - 1) := by
    intro w
    have hconv : Convex ℝ (S ∩ {x : ι → ℝ | normAtPlace w (coordMap β x) ≤ t}) :=
      hS.inter (convex_slab β w t)
    have hbox : ∀ x ∈ S ∩ {x : ι → ℝ | normAtPlace w (coordMap β x) ≤ t}, ∀ i, |x i| ≤ N :=
      fun x hx => hSN hx.1
    have h1 := (abs_le.1 (abs_card_boxPts_sub_volume_le hconv hbox q (by omega) c)).2
    have hvol : volume.real (S ∩ {x : ι → ℝ | normAtPlace w (coordMap β x) ≤ t}) ≤
        Cs * t * N ^ (Fintype.card ι - 1) := by
      rw [measureReal_def]
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono ?_).trans
        (hslab N t hN ht htN w))
      rintro x ⟨hxS, hx⟩
      exact ⟨hSN hxS, hx⟩
    have hvol0 : 0 ≤ volume.real (S ∩ {x : ι → ℝ | normAtPlace w (coordMap β x) ≤ t}) :=
      measureReal_nonneg
    have hdiv : volume.real (S ∩ {x : ι → ℝ | normAtPlace w (coordMap β x) ≤ t}) /
        (q : ℝ) ^ Fintype.card ι ≤ Cs * t * N ^ (Fintype.card ι - 1) :=
      (div_le_self hvol0 (one_le_pow₀ hqr)).trans hvol
    have hx0 : 0 ≤ (N + q) / q := by positivity
    have hle : (N + q) / q ≤ N + 1 := by
      rw [div_le_iff₀ (show (0 : ℝ) < (q : ℝ) by linarith)]
      nlinarith
    have hlat : latErr ι ((N + q) / q) ≤ cn * N ^ (Fintype.card ι - 1) := by
      have h8 : 2 * ((N + q) / q) + 4 ≤ 8 * N := by linarith
      have hpw : (2 * ((N + q) / q) + 4) ^ (Fintype.card ι - 1) ≤ (8 * N) ^ (Fintype.card ι - 1) :=
        pow_le_pow_left₀ (by positivity) h8 _
      calc latErr ι ((N + q) / q)
          ≤ 2 * (Fintype.card ι : ℝ) * (2 * (Fintype.card ι : ℝ) + 3) *
              (2 * ((N + q) / q) + 4) ^ (Fintype.card ι - 1) := latErr_le hx0
        _ ≤ 2 * (Fintype.card ι : ℝ) * (2 * (Fintype.card ι : ℝ) + 3) *
              (8 * N) ^ (Fintype.card ι - 1) := mul_le_mul_of_nonneg_left hpw (by positivity)
        _ = cn * N ^ (Fintype.card ι - 1) := by rw [hcn, mul_pow]; ring
    linarith
  -- union over the places
  have hsub : ((boxPts N S q c).filter fun v =>
        mixedEmbedding.norm (coordMap β (fun i => (v i : ℝ))) ≤ t ^ finrank ℚ K) ⊆
      (Finset.univ : Finset (InfinitePlace K)).biUnion fun w =>
        boxPts N (S ∩ {x : ι → ℝ | normAtPlace w (coordMap β x) ≤ t}) q c := by
    intro v hv
    obtain ⟨hvb, hvν⟩ := Finset.mem_filter.1 hv
    obtain ⟨w, hw⟩ := exists_normAtPlace_le ht hvν
    refine Finset.mem_biUnion.2 ⟨w, Finset.mem_univ w, ?_⟩
    have hvb' := hvb
    simp only [boxPts, Finset.mem_filter] at hvb' ⊢
    exact ⟨hvb'.1, ⟨hvb'.2.1, hw⟩, hvb'.2.2⟩
  have hcard := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hcard' : ((((boxPts N S q c).filter fun v =>
        mixedEmbedding.norm (coordMap β (fun i => (v i : ℝ))) ≤ t ^ finrank ℚ K).card : ℕ) : ℝ) ≤
      ∑ w : InfinitePlace K,
        (((boxPts N (S ∩ {x : ι → ℝ | normAtPlace w (coordMap β x) ≤ t}) q c).card : ℕ) : ℝ) := by
    exact_mod_cast hcard
  refine hcard'.trans ((Finset.sum_le_sum fun w _ => hone w).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h4 : (Cs * t + cn) ≤ (Cs + cn) * (t + 1) := by nlinarith
  calc (Fintype.card (InfinitePlace K) : ℝ) * ((Cs * t + cn) * N ^ (Fintype.card ι - 1))
      ≤ (Fintype.card (InfinitePlace K) : ℝ) * ((Cs + cn) * (t + 1) * N ^ (Fintype.card ι - 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 hNp) (by positivity)
    _ = (Fintype.card (InfinitePlace K) : ℝ) * (Cs + cn) * (t + 1) *
          N ^ (Fintype.card ι - 1) := by ring

end ManinKP.Kai
