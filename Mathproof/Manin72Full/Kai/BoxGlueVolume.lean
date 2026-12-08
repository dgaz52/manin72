module

public import Mathlib
public import Mathproof.Manin72Full.Kai.BoxGluePolar

@[expose] public section

/-! # F10: the volume of a polar cell, without a Jacobian

* `det_mul_mixedSpace`: `|det (x ↦ g x)| = norm g` on `mixedSpace K`.
* `gEl`, `trEl`: explicit norm-one elements with prescribed signs, twisted angles and `ucE`.
* `mul_mem_polarCell`: multiplication by `trEl` moves a polar cell to another one.
* `volume_polarCell_eq`: polar cells with the same norm window have the same volume.
* `normLeOne_eq_iUnion`: `normLeOne K` is the disjoint union of the `2^{r₁} M^{r₂+r}` cells with
  norm in `(0, 1]` and `κ, m ∈ [0, M)`.
* `volume_polarCell`: `vol(cell) = (Y₂ − Y₁) vol(normLeOne) / (2^{r₁} M^{r₂+r})`.
-/

namespace ManinKP.Kai

open NumberField NumberField.Units NumberField.InfinitePlace NumberField.mixedEmbedding Finset
open NumberField.Units.dirichletUnitTheorem MeasureTheory AddCircle Module
open NumberField.mixedEmbedding.fundamentalCone
open scoped Classical Pointwise

variable {K : Type*} [Field K] [NumberField K]

lemma prod_infinitePlace (f : InfinitePlace K → ℝ) :
    ∏ w, f w = (∏ w : {w : InfinitePlace K // IsReal w}, f w.1) *
      ∏ w : {w : InfinitePlace K // IsComplex w}, f w.1 := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun w : InfinitePlace K => IsReal w) f]
  congr 1
  exact Fintype.prod_equiv (Equiv.subtypeEquivRight (fun w : InfinitePlace K => not_isReal_iff_isComplex)) _ _
    (fun _ => rfl)

theorem det_mul_mixedSpace (g : mixedSpace K) :
    |LinearMap.det (LinearMap.mul ℝ (mixedSpace K) g)| = mixedEmbedding.norm g := by
  have h1 : LinearMap.mul ℝ (mixedSpace K) g =
      LinearMap.prodMap (LinearMap.mul ℝ ({w : InfinitePlace K // IsReal w} → ℝ) g.1)
        (LinearMap.mul ℝ ({w : InfinitePlace K // IsComplex w} → ℂ) g.2) :=
    LinearMap.ext fun x => rfl
  have h2 : LinearMap.mul ℝ ({w : InfinitePlace K // IsReal w} → ℝ) g.1 =
      LinearMap.pi fun w => (LinearMap.mul ℝ ℝ (g.1 w)).comp (LinearMap.proj w) :=
    LinearMap.ext fun x => rfl
  have h3 : LinearMap.mul ℝ ({w : InfinitePlace K // IsComplex w} → ℂ) g.2 =
      LinearMap.pi fun w => (LinearMap.mul ℝ ℂ (g.2 w)).comp (LinearMap.proj w) :=
    LinearMap.ext fun x => rfl
  have h4 : ∀ c : ℝ, LinearMap.det (LinearMap.mul ℝ ℝ c) = c := fun c => by
    rw [LinearMap.det_ring]; simp
  have h5 : ∀ z : ℂ, LinearMap.det (LinearMap.mul ℝ ℂ z) = Complex.normSq z := fun z => by
    rw [← Algebra.norm_complex_apply]; rfl
  rw [h1, LinearMap.det_prodMap, h2, h3, LinearMap.det_pi, LinearMap.det_pi]
  simp_rw [h4, h5]
  rw [mixedEmbedding.norm_apply, prod_infinitePlace, abs_mul, Finset.abs_prod, Finset.abs_prod]
  congr 1
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [normAtPlace_apply_of_isReal w.2, mult, if_pos w.2, pow_one, Real.norm_eq_abs]
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [normAtPlace_apply_of_isComplex w.2, mult, if_neg (not_isReal_iff_isComplex.2 w.2),
      Complex.normSq_eq_norm_sq, abs_of_nonneg (sq_nonneg _)]

/-- Multiplication by a norm-one element preserves volume (preimage form). -/
theorem volume_preimage_mul (g : mixedSpace K) (hg : mixedEmbedding.norm g = 1)
    (B : Set (mixedSpace K)) : volume ((fun x : mixedSpace K => g * x) ⁻¹' B) = volume B := by
  have hdet : |LinearMap.det (LinearMap.mul ℝ (mixedSpace K) g)| = 1 := by
    rw [det_mul_mixedSpace, hg]
  have hne : LinearMap.det (LinearMap.mul ℝ (mixedSpace K) g) ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hdet
    exact zero_ne_one hdet
  have h := Measure.addHaar_preimage_linearMap (volume : Measure (mixedSpace K)) hne B
  rw [abs_inv, hdet, inv_one, ENNReal.ofReal_one, one_mul] at h
  exact h

/-! ## Explicit norm-one elements -/

lemma units_cast_mul_self (u : ℤˣ) : (((u : ℤ) : ℝ)) * ((u : ℤ) : ℝ) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

lemma abs_units_cast (u : ℤˣ) : |(((u : ℤ) : ℝ))| = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

variable (K)

/-- `Σ_l t_l log |ε_l|_w`. -/
noncomputable def gRad (t : Fin (rank K) → ℝ) (w : InfinitePlace K) : ℝ :=
  ∑ l, t l * Real.log (w (((fundSystem K l : (𝓞 K)ˣ) : 𝓞 K) : K))

/-- The element with signs `sg`, moduli `exp (gRad t w)` and arguments `φ`. -/
noncomputable def gEl (sg : {w : InfinitePlace K // IsReal w} → ℤˣ)
    (φ : {w : InfinitePlace K // IsComplex w} → ℝ) (t : Fin (rank K) → ℝ) : mixedSpace K :=
  (fun w => (((sg w : ℤˣ) : ℤ) : ℝ) * Real.exp (gRad K t w.1),
    fun w => Complex.exp (((gRad K t w.1 : ℝ) : ℂ) + Complex.I * ((φ w : ℝ) : ℂ)))

variable {K}

theorem normAtPlace_gEl (sg : {w : InfinitePlace K // IsReal w} → ℤˣ)
    (φ : {w : InfinitePlace K // IsComplex w} → ℝ) (t : Fin (rank K) → ℝ)
    (w : InfinitePlace K) : normAtPlace w (gEl K sg φ t) = Real.exp (gRad K t w) := by
  rcases isReal_or_isComplex w with hw | hw
  · rw [normAtPlace_apply_of_isReal hw]
    show ‖(((sg ⟨w, hw⟩ : ℤˣ) : ℤ) : ℝ) * Real.exp (gRad K t w)‖ = _
    rw [norm_mul, Real.norm_eq_abs, abs_units_cast, one_mul,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  · rw [normAtPlace_apply_of_isComplex hw]
    show ‖Complex.exp (((gRad K t w : ℝ) : ℂ) + Complex.I * ((φ ⟨w, hw⟩ : ℝ) : ℂ))‖ = _
    rw [Complex.norm_exp]
    simp

theorem norm_gEl (sg : {w : InfinitePlace K // IsReal w} → ℤˣ)
    (φ : {w : InfinitePlace K // IsComplex w} → ℝ) (t : Fin (rank K) → ℝ) :
    mixedEmbedding.norm (gEl K sg φ t) = 1 := by
  rw [mixedEmbedding.norm_apply]
  simp_rw [normAtPlace_gEl]
  have h : ∀ w : InfinitePlace K, Real.exp (gRad K t w) ^ mult w =
      Real.exp ((mult w : ℝ) * gRad K t w) := fun w => by rw [← Real.exp_nat_mul]
  simp_rw [h]
  rw [← Real.exp_sum]
  have hz : ∑ w : InfinitePlace K, (mult w : ℝ) * gRad K t w = 0 := by
    unfold gRad
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ => ?_
    have h0 := sum_mult_mul_log (fundSystem K l)
    calc ∑ w : InfinitePlace K, (mult w : ℝ) *
          (t l * Real.log (w (((fundSystem K l : (𝓞 K)ˣ) : 𝓞 K) : K)))
        = t l * ∑ w : InfinitePlace K, (mult w : ℝ) *
            Real.log (w (((fundSystem K l : (𝓞 K)ˣ) : 𝓞 K) : K)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun w _ => by ring
      _ = 0 := by rw [h0, mul_zero]
  rw [hz, Real.exp_zero]

theorem logMap_gEl (sg : {w : InfinitePlace K // IsReal w} → ℤˣ)
    (φ : {w : InfinitePlace K // IsComplex w} → ℝ) (t : Fin (rank K) → ℝ) :
    logMap (gEl K sg φ t) = (logBasis K).equivFun.symm t := by
  ext w
  rw [logMap_apply_of_norm_eq_one (norm_gEl sg φ t), normAtPlace_gEl, Real.log_exp,
    Module.Basis.equivFun_symm_apply, Finset.sum_apply]
  unfold gRad
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Pi.smul_apply, logBasis_apply, logEmbedding_component, smul_eq_mul]
  ring

theorem ucE_gEl (sg : {w : InfinitePlace K // IsReal w} → ℤˣ)
    (φ : {w : InfinitePlace K // IsComplex w} → ℝ) (t : Fin (rank K) → ℝ) (l : Fin (rank K)) :
    ucE K (gEl K sg φ t) l = t l := by
  unfold ucE
  rw [logMap_gEl, LinearEquiv.apply_symm_apply]

theorem twE_gEl (sg : {w : InfinitePlace K // IsReal w} → ℤˣ)
    (φ : {w : InfinitePlace K // IsComplex w} → ℝ) (t : Fin (rank K) → ℝ)
    (w : {w : InfinitePlace K // IsComplex w}) :
    twE K w (gEl K sg φ t) =
      Complex.exp (Complex.I * ((φ w + ∑ l, t l * argCoef K w.1 l : ℝ) : ℂ)) := by
  unfold twE
  simp_rw [ucE_gEl]
  have e1 : (gEl K sg φ t).2 w =
      Complex.exp (((gRad K t w.1 : ℝ) : ℂ) + Complex.I * ((φ w : ℝ) : ℂ)) := rfl
  have e2 : ‖(gEl K sg φ t).2 w‖ = Real.exp (gRad K t w.1) := by
    rw [e1, Complex.norm_exp]
    simp
  rw [e2, e1, Complex.exp_add, Complex.ofReal_exp,
    mul_div_cancel_left₀ _ (Complex.exp_ne_zero _), ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem angE_gEl (sg : {w : InfinitePlace K // IsReal w} → ℤˣ)
    (φ : {w : InfinitePlace K // IsComplex w} → ℝ) (t : Fin (rank K) → ℝ)
    (w : {w : InfinitePlace K // IsComplex w}) :
    angE K w (gEl K sg φ t) =
      (((φ w + ∑ l, t l * argCoef K w.1 l) / (2 * Real.pi) : ℝ) : UnitAddCircle) := by
  unfold angE
  rw [twE_gEl, angOf_exp]

variable (K)

/-- The norm-one element with signs `sg`, twisted angles `dκ_w / M` and `ucE = dm / M`. -/
noncomputable def trEl (M : ℕ) (sg : {w : InfinitePlace K // IsReal w} → ℤˣ)
    (dκ : {w : InfinitePlace K // IsComplex w} → ℤ) (dm : Fin (rank K) → ℤ) : mixedSpace K :=
  gEl K sg
    (fun w => 2 * Real.pi * ((dκ w : ℝ) / M) - ∑ l, ((dm l : ℝ) / M) * argCoef K w.1 l)
    (fun l => (dm l : ℝ) / M)

variable {K}

theorem angE_trEl (M : ℕ) (sg : {w : InfinitePlace K // IsReal w} → ℤˣ)
    (dκ : {w : InfinitePlace K // IsComplex w} → ℤ) (dm : Fin (rank K) → ℤ)
    (w : {w : InfinitePlace K // IsComplex w}) :
    angE K w (trEl K M sg dκ dm) = (((dκ w : ℝ) / M : ℝ) : UnitAddCircle) := by
  unfold trEl
  rw [angE_gEl]
  congr 1
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  field_simp
  ring

/-- Multiplication by `trEl` moves polar cells. -/
theorem mul_mem_polarCell {M : ℕ} {Y₁ Y₂ : ℝ} (hY₁ : 0 ≤ Y₁)
    {sg : {w : InfinitePlace K // IsReal w} → ℤˣ}
    {κ : {w : InfinitePlace K // IsComplex w} → ℤ} {m : Fin (rank K) → ℤ}
    (sg' : {w : InfinitePlace K // IsReal w} → ℤˣ)
    (dκ : {w : InfinitePlace K // IsComplex w} → ℤ) (dm : Fin (rank K) → ℤ)
    {x : mixedSpace K} (hx : x ∈ polarCell K M Y₁ Y₂ sg κ m) :
    trEl K M sg' dκ dm * x ∈ polarCell K M Y₁ Y₂ (sg' * sg) (dκ + κ) (dm + m) := by
  obtain ⟨⟨h1, h2⟩, hs, ha, hu⟩ := mem_polarCell.1 hx
  have hg1 : mixedEmbedding.norm (trEl K M sg' dκ dm) = 1 := norm_gEl _ _ _
  have hg : mixedEmbedding.norm (trEl K M sg' dκ dm) ≠ 0 := by rw [hg1]; exact one_ne_zero
  have hx0 : mixedEmbedding.norm x ≠ 0 := (lt_of_le_of_lt hY₁ h1).ne'
  have hn : mixedEmbedding.norm (trEl K M sg' dκ dm * x) = mixedEmbedding.norm x := by
    rw [map_mul, hg1, one_mul]
  refine mem_polarCell.2 ⟨⟨by rw [hn]; exact h1, by rw [hn]; exact h2⟩, fun w => ?_, fun w => ?_,
    fun l => ?_⟩
  · have e : (trEl K M sg' dκ dm * x).1 w =
        ((((sg' w : ℤˣ) : ℤ) : ℝ) * Real.exp (gRad K (fun l => (dm l : ℝ) / M) w.1)) * x.1 w :=
      rfl
    have e' : ((((sg' * sg) w : ℤˣ) : ℤ) : ℝ) = (((sg' w : ℤˣ) : ℤ) : ℝ) * (((sg w : ℤˣ) : ℤ) : ℝ) := by
      rw [Pi.mul_apply]; push_cast; rfl
    rw [e, e']
    have h3 := hs w
    have h4 := units_cast_mul_self (sg' w)
    have h5 := Real.exp_pos (gRad K (fun l => (dm l : ℝ) / M) w.1)
    calc (0 : ℝ) < Real.exp (gRad K (fun l => (dm l : ℝ) / M) w.1) *
          ((((sg w : ℤˣ) : ℤ) : ℝ) * x.1 w) := mul_pos h5 h3
      _ = ((((sg' w : ℤˣ) : ℤ) : ℝ) * (((sg' w : ℤˣ) : ℤ) : ℝ)) *
          (Real.exp (gRad K (fun l => (dm l : ℝ) / M) w.1) *
            ((((sg w : ℤˣ) : ℤ) : ℝ) * x.1 w)) := by rw [h4, one_mul]
      _ = _ := by ring
  · rw [angE_mul hg hx0, angE_trEl]
    have h3 := add_mem_arc (ha w) ((dκ w : ℝ) / M)
    have e1 : (((dκ + κ) w : ℤ) : ℝ) / M = (dκ w : ℝ) / M + (κ w : ℝ) / M := by
      rw [Pi.add_apply]; push_cast; ring
    have e2 : ((((dκ + κ) w : ℤ) : ℝ) + 1) / M = (dκ w : ℝ) / M + ((κ w : ℝ) + 1) / M := by
      rw [Pi.add_apply]; push_cast; ring
    rw [e1, e2]
    exact h3
  · rw [ucE_mul hg hx0]
    have e0 : ucE K (trEl K M sg' dκ dm) l = (dm l : ℝ) / M := ucE_gEl _ _ _ l
    have h3 := hu l
    have e1 : (((dm + m) l : ℤ) : ℝ) / M = (dm l : ℝ) / M + (m l : ℝ) / M := by
      rw [Pi.add_apply]; push_cast; ring
    have e2 : ((((dm + m) l : ℤ) : ℝ) + 1) / M = (dm l : ℝ) / M + ((m l : ℝ) + 1) / M := by
      rw [Pi.add_apply]; push_cast; ring
    rw [e0, e1, e2]
    exact ⟨by linarith [h3.1], by linarith [h3.2]⟩

theorem volume_polarCell_le {M : ℕ} {Y₁ Y₂ : ℝ} (hY₁ : 0 ≤ Y₁)
    (sg sg' : {w : InfinitePlace K // IsReal w} → ℤˣ)
    (κ κ' : {w : InfinitePlace K // IsComplex w} → ℤ) (m m' : Fin (rank K) → ℤ) :
    volume (polarCell K M Y₁ Y₂ sg κ m) ≤ volume (polarCell K M Y₁ Y₂ sg' κ' m') := by
  have hsub : polarCell K M Y₁ Y₂ sg κ m ⊆
      (fun x : mixedSpace K => trEl K M (sg' * sg) (κ' - κ) (m' - m) * x) ⁻¹'
        polarCell K M Y₁ Y₂ sg' κ' m' := by
    intro x hx
    have h := mul_mem_polarCell hY₁ (sg' * sg) (κ' - κ) (m' - m) hx
    have e1 : sg' * sg * sg = sg' := by
      funext w
      rw [Pi.mul_apply, Pi.mul_apply, mul_assoc, Int.units_mul_self, mul_one]
    rw [e1, sub_add_cancel, sub_add_cancel] at h
    exact h
  exact (measure_mono hsub).trans (le_of_eq (volume_preimage_mul _ (norm_gEl _ _ _) _))

/-- Polar cells with the same norm window have the same volume. -/
theorem volume_polarCell_eq {M : ℕ} {Y₁ Y₂ : ℝ} (hY₁ : 0 ≤ Y₁)
    (sg sg' : {w : InfinitePlace K // IsReal w} → ℤˣ)
    (κ κ' : {w : InfinitePlace K // IsComplex w} → ℤ) (m m' : Fin (rank K) → ℤ) :
    volume (polarCell K M Y₁ Y₂ sg κ m) = volume (polarCell K M Y₁ Y₂ sg' κ' m') :=
  le_antisymm (volume_polarCell_le hY₁ sg sg' κ κ' m m') (volume_polarCell_le hY₁ sg' sg κ' κ m' m)

/-! ## Scaling -/

theorem volume_polarCell_zero_left (M : ℕ) {Y : ℝ} (hY : 0 < Y)
    (sg : {w : InfinitePlace K // IsReal w} → ℤˣ)
    (κ : {w : InfinitePlace K // IsComplex w} → ℤ) (m : Fin (rank K) → ℤ) :
    volume (polarCell K M 0 Y sg κ m) = ENNReal.ofReal Y * volume (polarCell K M 0 1 sg κ m) := by
  have hn : finrank ℚ K ≠ 0 := (finrank_pos (R := ℚ) (M := K)).ne'
  set c : ℝ := Y ^ ((finrank ℚ K : ℝ)⁻¹) with hc_def
  have hc : 0 < c := Real.rpow_pos_of_pos hY _
  have hcn : c ^ finrank ℚ K = Y := Real.rpow_inv_natCast_pow hY.le hn
  have hci : 0 < c⁻¹ := inv_pos.2 hc
  have hnorm : ∀ x : mixedSpace K,
      mixedEmbedding.norm (c⁻¹ • x) = Y⁻¹ * mixedEmbedding.norm x := fun x => by
    rw [mixedEmbedding.norm_smul, abs_of_pos hci, inv_pow, hcn]
  have hset : polarCell K M 0 Y sg κ m = c • polarCell K M 0 1 sg κ m := by
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne', mem_polarCell, mem_polarCell]
    have hfst : ∀ w, (c⁻¹ • x).1 w = c⁻¹ * x.1 w := fun w => rfl
    constructor
    · rintro ⟨⟨h1, h2⟩, hs, ha, hu⟩
      have hx : mixedEmbedding.norm x ≠ 0 := h1.ne'
      refine ⟨⟨?_, ?_⟩, fun w => ?_, fun w => ?_, fun l => ?_⟩
      · rw [hnorm]; exact mul_pos (inv_pos.2 hY) h1
      · rw [hnorm, inv_mul_le_iff₀ hY, mul_one]; exact h2
      · rw [hfst, mul_left_comm]; exact mul_pos hci (hs w)
      · rw [angE_smul hx hci]; exact ha w
      · rw [ucE_smul hx hci.ne']; exact hu l
    · rintro ⟨⟨h1, h2⟩, hs, ha, hu⟩
      have hx0 : 0 < mixedEmbedding.norm x := by
        rcases (mixedEmbedding.norm_nonneg x).eq_or_lt with h0 | h0
        · rw [hnorm, ← h0, mul_zero] at h1
          exact absurd h1 (lt_irrefl _)
        · exact h0
      have hx : mixedEmbedding.norm x ≠ 0 := hx0.ne'
      refine ⟨⟨hx0, ?_⟩, fun w => ?_, fun w => ?_, fun l => ?_⟩
      · rw [hnorm, inv_mul_le_iff₀ hY, mul_one] at h2; exact h2
      · have h3 := hs w
        rw [hfst, mul_left_comm] at h3
        have h4 : (0 : ℝ) < c * (c⁻¹ * ((((sg w : ℤˣ) : ℤ) : ℝ) * x.1 w)) := mul_pos hc h3
        rwa [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at h4
      · have h3 := ha w
        rw [angE_smul hx hci] at h3; exact h3
      · have h3 := hu l
        rw [ucE_smul hx hci.ne'] at h3; exact h3
  rw [hset, Measure.addHaar_smul, mixedEmbedding.finrank, hcn, abs_of_pos hY]

/-! ## `normLeOne` as a union of cells -/

lemma coe_fract (y : ℝ) : ((Int.fract y : ℝ) : UnitAddCircle) = (y : UnitAddCircle) := by
  have h : Int.fract y = y - (⌊y⌋ : ℝ) := rfl
  rw [h, AddCircle.coe_sub, sub_eq_self, AddCircle.coe_eq_zero_iff]
  exact ⟨⌊y⌋, by simp⟩

lemma exists_fin_Ico {M : ℕ} (hM : 0 < M) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) :
    ∃ k : Fin M, θ ∈ Set.Ico ((((k : ℕ) : ℤ) : ℝ) / M) (((((k : ℕ) : ℤ) : ℝ) + 1) / M) := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have h0 : 0 ≤ ⌊θ * M⌋ := Int.floor_nonneg.2 (mul_nonneg hθ.1 hMr.le)
  have h1 : ⌊θ * M⌋ < (M : ℤ) := by
    rw [Int.floor_lt]
    have : θ * M < 1 * M := mul_lt_mul_of_pos_right hθ.2 hMr
    simpa using this
  have h2 : ((⌊θ * M⌋.toNat : ℕ) : ℤ) = ⌊θ * M⌋ := Int.toNat_of_nonneg h0
  have h3 : ⌊θ * M⌋.toNat < M := by
    have : ((⌊θ * M⌋.toNat : ℕ) : ℤ) < (M : ℤ) := by rw [h2]; exact h1
    exact_mod_cast this
  refine ⟨⟨⌊θ * M⌋.toNat, h3⟩, ?_⟩
  show θ ∈ Set.Ico ((((⌊θ * M⌋.toNat : ℕ) : ℤ) : ℝ) / M)
    (((((⌊θ * M⌋.toNat : ℕ) : ℤ) : ℝ) + 1) / M)
  rw [h2]
  exact ⟨by rw [div_le_iff₀ hMr]; exact Int.floor_le _,
    by rw [lt_div_iff₀ hMr]; exact Int.lt_floor_add_one _⟩

lemma int_eq_of_mem_Ico {M : ℕ} (hM : 0 < M) {k k' : ℤ} {θ : ℝ}
    (h : θ ∈ Set.Ico ((k : ℝ) / M) (((k : ℝ) + 1) / M))
    (h' : θ ∈ Set.Ico ((k' : ℝ) / M) (((k' : ℝ) + 1) / M)) : k = k' := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have e1 : ⌊θ * M⌋ = k := by
    rw [Int.floor_eq_iff]
    exact ⟨by have := h.1; rwa [div_le_iff₀ hMr] at this,
      by have := h.2; rwa [lt_div_iff₀ hMr] at this⟩
  have e2 : ⌊θ * M⌋ = k' := by
    rw [Int.floor_eq_iff]
    exact ⟨by have := h'.1; rwa [div_le_iff₀ hMr] at this,
      by have := h'.2; rwa [lt_div_iff₀ hMr] at this⟩
  rw [← e1, e2]

lemma Ico_fin_subset {M : ℕ} (hM : 0 < M) (k : Fin M) :
    Set.Ico ((((k : ℕ) : ℤ) : ℝ) / M) (((((k : ℕ) : ℤ) : ℝ) + 1) / M) ⊆ Set.Ico (0 : ℝ) 1 := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  intro θ hθ
  have hk : ((((k : ℕ) : ℤ) : ℝ)) + 1 ≤ M := by
    have : (k : ℕ) + 1 ≤ M := k.2
    exact_mod_cast this
  have hk0 : (0 : ℝ) ≤ (((k : ℕ) : ℤ) : ℝ) := by positivity
  refine ⟨le_trans (div_nonneg hk0 hMr.le) hθ.1, lt_of_lt_of_le hθ.2 ?_⟩
  rw [div_le_one hMr]
  exact hk

variable (K)

/-- Index of the cells of `normLeOne`. -/
abbrev CellIdx (M : ℕ) : Type _ :=
  ({w : InfinitePlace K // IsReal w} → ℤˣ) × ({w : InfinitePlace K // IsComplex w} → Fin M) ×
    (Fin (rank K) → Fin M)

/-- The cell of `normLeOne` with index `p`. -/
def cellP (M : ℕ) (p : CellIdx K M) : Set (mixedSpace K) :=
  polarCell K M 0 1 p.1 (fun w => ((p.2.1 w : ℕ) : ℤ)) (fun l => ((p.2.2 l : ℕ) : ℤ))

variable {K}

theorem normLeOne_eq_iUnion {M : ℕ} (hM : 0 < M) : normLeOne K = ⋃ p : CellIdx K M, cellP K M p := by
  ext x
  rw [Set.mem_iUnion, mem_normLeOne, mem_fundamentalCone_iff_ucE]
  constructor
  · rintro ⟨⟨hu, hx⟩, h1⟩
    have hx0 : 0 < mixedEmbedding.norm x := lt_of_le_of_ne (mixedEmbedding.norm_nonneg x) (Ne.symm hx)
    have hκ : ∀ w : {w : InfinitePlace K // IsComplex w}, ∃ k : Fin M,
        angE K w x ∈ arc ((((k : ℕ) : ℤ) : ℝ) / M) (((((k : ℕ) : ℤ) : ℝ) + 1) / M) := by
      intro w
      obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (angE K w x)
      obtain ⟨k, hk⟩ := exists_fin_Ico hM (θ := Int.fract y) ⟨Int.fract_nonneg y, Int.fract_lt_one y⟩
      exact ⟨k, Int.fract y, hk, (coe_fract y).trans hy⟩
    have hm : ∀ l : Fin (rank K), ∃ k : Fin M,
        ucE K x l ∈ Set.Ico ((((k : ℕ) : ℤ) : ℝ) / M) (((((k : ℕ) : ℤ) : ℝ) + 1) / M) :=
      fun l => exists_fin_Ico hM (hu l)
    choose κ hκ' using hκ
    choose m hm' using hm
    refine ⟨(fun w => if 0 < x.1 w then 1 else -1, κ, m), ?_⟩
    refine mem_polarCell.2 ⟨⟨hx0, h1⟩, fun w => ?_, hκ', hm'⟩
    have hw := fst_ne_zero_of_norm_ne_zero hx w
    show 0 < ((((if 0 < x.1 w then (1 : ℤˣ) else -1 : ℤˣ) : ℤ) : ℝ)) * x.1 w
    split_ifs with hpos
    · simpa using hpos
    · have : x.1 w < 0 := lt_of_le_of_ne (not_lt.1 hpos) hw
      simpa using this
  · rintro ⟨p, hp⟩
    obtain ⟨⟨h1, h2⟩, _, _, hu⟩ := mem_polarCell.1 hp
    exact ⟨⟨fun l => Ico_fin_subset hM (p.2.2 l) (hu l), h1.ne'⟩, h2⟩

theorem cellP_disjoint {M : ℕ} (hM : 0 < M) {p p' : CellIdx K M} (hne : p ≠ p') :
    Disjoint (cellP K M p) (cellP K M p') := by
  rw [Set.disjoint_left]
  intro x hp hp'
  obtain ⟨_, hs, ha, hu⟩ := mem_polarCell.1 hp
  obtain ⟨_, hs', ha', hu'⟩ := mem_polarCell.1 hp'
  apply hne
  refine Prod.ext (funext fun w => ?_) (Prod.ext (funext fun w => ?_) (funext fun l => ?_))
  · have h1 := hs w
    have h2 := hs' w
    rcases Int.units_eq_one_or (p.1 w) with e | e <;>
      rcases Int.units_eq_one_or (p'.1 w) with e' | e' <;> rw [e] at h1 ⊢ <;> rw [e'] at h2 ⊢
    · exfalso
      simp at h1 h2
      linarith
    · exfalso
      simp at h1 h2
      linarith
  · obtain ⟨θ, hθ, e⟩ := ha w
    obtain ⟨θ', hθ', e'⟩ := ha' w
    have hθ1 := Ico_fin_subset hM (p.2.1 w) hθ
    have hθ1' := Ico_fin_subset hM (p'.2.1 w) hθ'
    have heq : θ = θ' := by
      have h : ((θ : ℝ) : UnitAddCircle) = (θ' : UnitAddCircle) := e.trans e'.symm
      rw [AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0) (by simpa using hθ1) (by simpa using hθ1')] at h
      exact h
    rw [← heq] at hθ'
    have := int_eq_of_mem_Ico hM hθ hθ'
    exact Fin.ext (by exact_mod_cast this)
  · have := int_eq_of_mem_Ico hM (hu l) (hu' l)
    exact Fin.ext (by exact_mod_cast this)

theorem card_cellIdx (M : ℕ) : Fintype.card (CellIdx K M) =
    2 ^ nrRealPlaces K * M ^ (nrComplexPlaces K + rank K) := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_units_int, Fintype.card_fin, Fintype.card_fin, pow_add]

theorem volume_normLeOne_ne_top : volume (normLeOne K) ≠ ⊤ := by
  rw [volume_normLeOne]
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
    (ENNReal.pow_ne_top ENNReal.coe_ne_top)) ENNReal.ofReal_ne_top

/-- **Volume of a polar cell.** -/
theorem volume_polarCell {M : ℕ} (hM : 0 < M) {Y₁ Y₂ : ℝ} (hY₁ : 0 ≤ Y₁) (hY : Y₁ ≤ Y₂)
    (sg : {w : InfinitePlace K // IsReal w} → ℤˣ)
    (κ : {w : InfinitePlace K // IsComplex w} → ℤ) (m : Fin (rank K) → ℤ) :
    volume (polarCell K M Y₁ Y₂ sg κ m) =
      ENNReal.ofReal ((Y₂ - Y₁) * (volume (normLeOne K)).toReal /
        (2 ^ nrRealPlaces K * (M : ℝ) ^ (nrComplexPlaces K + rank K))) := by
  set V0 := volume (polarCell K M 0 1 (1 : {w : InfinitePlace K // IsReal w} → ℤˣ) 0 0) with hV0
  have hall : ∀ (sg : {w : InfinitePlace K // IsReal w} → ℤˣ)
      (κ : {w : InfinitePlace K // IsComplex w} → ℤ) (m : Fin (rank K) → ℤ),
      volume (polarCell K M 0 1 sg κ m) = V0 := fun sg κ m =>
    volume_polarCell_eq (le_refl _) _ _ _ _ _ _
  have hcard0 : (0 : ℝ) < 2 ^ nrRealPlaces K * (M : ℝ) ^ (nrComplexPlaces K + rank K) := by
    have : (0 : ℝ) < M := by exact_mod_cast hM
    positivity
  have hsum : volume (normLeOne K) =
      ((2 ^ nrRealPlaces K * M ^ (nrComplexPlaces K + rank K) : ℕ) : ENNReal) * V0 := by
    rw [normLeOne_eq_iUnion hM, measure_iUnion (fun p p' hne => cellP_disjoint hM hne)
      (fun p => measurableSet_polarCell _ _ _ _ _ _), tsum_fintype]
    have : ∀ p : CellIdx K M, volume (cellP K M p) = V0 := fun p => hall _ _ _
    rw [Finset.sum_congr rfl fun p _ => this p, Finset.sum_const, Finset.card_univ,
      card_cellIdx, nsmul_eq_mul]
  have hV0top : V0 ≠ ⊤ := by
    intro h
    rw [h, ENNReal.mul_top (by
      have : (2 ^ nrRealPlaces K * M ^ (nrComplexPlaces K + rank K) : ℕ) ≠ 0 :=
        Nat.mul_ne_zero (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ hM.ne')
      exact_mod_cast this)] at hsum
    exact volume_normLeOne_ne_top hsum
  have hV0real : V0.toReal = (volume (normLeOne K)).toReal /
      (2 ^ nrRealPlaces K * (M : ℝ) ^ (nrComplexPlaces K + rank K)) := by
    rw [hsum, ENNReal.toReal_mul, ENNReal.toReal_natCast]
    push_cast
    field_simp
  have hzero : ∀ Y : ℝ, 0 ≤ Y → volume (polarCell K M 0 Y sg κ m) = ENNReal.ofReal (Y * V0.toReal) := by
    intro Y hY0
    rcases hY0.eq_or_lt with h0 | h0
    · have hemp : polarCell K M 0 Y sg κ m = ∅ := by
        ext x
        rw [mem_polarCell, ← h0]
        constructor
        · rintro ⟨⟨h1, h2⟩, _⟩
          exact absurd (lt_of_lt_of_le h1 h2) (lt_irrefl _)
        · intro h; exact absurd h (Set.notMem_empty x)
      rw [hemp, measure_empty, ← h0, zero_mul, ENNReal.ofReal_zero]
    · rw [volume_polarCell_zero_left M h0, hall, ENNReal.ofReal_mul h0.le,
        ENNReal.ofReal_toReal hV0top]
  have hdiff : polarCell K M Y₁ Y₂ sg κ m =
      polarCell K M 0 Y₂ sg κ m \ polarCell K M 0 Y₁ sg κ m := by
    ext x
    rw [Set.mem_diff, mem_polarCell, mem_polarCell, mem_polarCell]
    constructor
    · rintro ⟨hν, hr⟩
      exact ⟨⟨⟨lt_of_le_of_lt hY₁ hν.1, hν.2⟩, hr⟩, fun h => absurd h.1.2 (not_le.2 hν.1)⟩
    · rintro ⟨⟨hν, hr⟩, hn⟩
      exact ⟨⟨lt_of_not_ge fun hle => hn ⟨⟨hν.1, hle⟩, hr⟩, hν.2⟩, hr⟩
  have hsubset : polarCell K M 0 Y₁ sg κ m ⊆ polarCell K M 0 Y₂ sg κ m := by
    intro x hx
    obtain ⟨⟨h1, h2⟩, hr⟩ := mem_polarCell.1 hx
    exact mem_polarCell.2 ⟨⟨h1, h2.trans hY⟩, hr⟩
  rw [hdiff, measure_diff hsubset (measurableSet_polarCell _ _ _ _ _ _).nullMeasurableSet
    (by rw [hzero Y₁ hY₁]; exact ENNReal.ofReal_ne_top), hzero Y₁ hY₁, hzero Y₂ (hY₁.trans hY),
    ← ENNReal.ofReal_sub _ (mul_nonneg hY₁ ENNReal.toReal_nonneg), hV0real]
  congr 1
  ring

end ManinKP.Kai
