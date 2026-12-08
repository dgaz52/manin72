module

public import Mathproof.Manin72Full.Kai.BoxUnitsComplete

@[expose] public section

/-! # F10: polar data on the mixed space `E = mixedSpace K`

* `ucE K x l`: the `l`-th coordinate of Mathlib's `logMap x` in the basis `logEmbedding ε_l`
  (`= unitCoord K a l` at `x = mixedEmbedding K a`). Mathlib's `fundamentalCone K` is
  `{norm ≠ 0, ucE_l ∈ [0,1) ∀ l}` (`mem_fundamentalCone_iff_ucE`).
* `twE K w x`: the twisted direction at a complex place (`= (angType K w).eval a` on `K`);
  `angE K w x` its angle in `ℝ/ℤ`.
* `arc a b`: the image of `[a, b)` in `ℝ/ℤ`.
* `polarCell K M Y₁ Y₂ sg κ m`: norm in `(Y₁, Y₂]`, signs `sg`, twisted angles in
  `[κ_w/M, (κ_w+1)/M)`, `ucE_l ∈ [m_l/M, (m_l+1)/M)`. Measurable.
-/

namespace ManinKP.Kai

open NumberField NumberField.Units NumberField.InfinitePlace NumberField.mixedEmbedding Finset
open NumberField.Units.dirichletUnitTheorem MeasureTheory AddCircle

variable (K : Type*) [Field K] [NumberField K]

/-! ## Angles of unit complex numbers -/

/-- The angle in `ℝ/ℤ` of a (unit) complex number. -/
noncomputable def angOf (z : ℂ) : UnitAddCircle :=
  ((Complex.arg z / (2 * Real.pi) : ℝ) : UnitAddCircle)

theorem fourier_angOf {z : ℂ} (hz : ‖z‖ = 1) : (fourier 1 (angOf z) : ℂ) = z := by
  have h := fourier_arg_eq_zpow z hz 1
  rw [zpow_one] at h
  exact h

theorem fourier_one_injective {x y : UnitAddCircle}
    (h : (fourier 1 x : ℂ) = fourier 1 y) : x = y := by
  rw [fourier_one, fourier_one] at h
  exact AddCircle.injective_toCircle one_ne_zero (Circle.ext h)

theorem angOf_mul {z z' : ℂ} (hz : ‖z‖ = 1) (hz' : ‖z'‖ = 1) :
    angOf (z * z') = angOf z + angOf z' := by
  apply fourier_one_injective
  rw [fourier_angOf (by rw [norm_mul, hz, hz', one_mul]), fourier_one, AddCircle.toCircle_add,
    Circle.coe_mul, ← fourier_one, ← fourier_one, fourier_angOf hz, fourier_angOf hz']

theorem angOf_exp (θ : ℝ) :
    angOf (Complex.exp (Complex.I * (θ : ℂ))) = ((θ / (2 * Real.pi) : ℝ) : UnitAddCircle) := by
  apply fourier_one_injective
  have hn : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
  rw [fourier_angOf hn, fourier_coe_apply]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

theorem measurable_angOf : Measurable angOf := by
  unfold angOf
  exact AddCircle.measurable_mk'.comp (Complex.measurable_arg.div_const _)

/-- The image of `[a, b)` in `ℝ/ℤ`. -/
def arc (a b : ℝ) : Set UnitAddCircle := (fun t : ℝ => (t : UnitAddCircle)) '' Set.Ico a b

theorem measurableSet_arc (a b : ℝ) : MeasurableSet (arc a b) := by
  by_cases hab : a < b
  · have h : arc a b = (fun t : ℝ => (t : UnitAddCircle)) '' Set.Ioo a b ∪ {(a : UnitAddCircle)} := by
      unfold arc
      rw [← Set.image_singleton, ← Set.image_union, Set.Ioo_union_left hab]
    rw [h]
    exact (QuotientAddGroup.isOpenMap_coe _
      isOpen_Ioo).measurableSet.union (measurableSet_singleton _)
  · unfold arc
    rw [Set.Ico_eq_empty hab, Set.image_empty]
    exact MeasurableSet.empty

theorem add_mem_arc {a b : ℝ} {θ : UnitAddCircle} (hθ : θ ∈ arc a b) (s : ℝ) :
    (s : UnitAddCircle) + θ ∈ arc (s + a) (s + b) := by
  obtain ⟨t, ht, rfl⟩ := hθ
  exact ⟨s + t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by push_cast; rfl⟩

/-! ## Radial coordinates -/

/-- Coordinates of `logMap x` in the basis `logEmbedding ε_l`. -/
noncomputable def ucE (x : mixedSpace K) (l : Fin (rank K)) : ℝ :=
  (logBasis K).equivFun (logMap x) l

variable {K}

theorem ucE_mul {x y : mixedSpace K} (hx : mixedEmbedding.norm x ≠ 0)
    (hy : mixedEmbedding.norm y ≠ 0) (l : Fin (rank K)) :
    ucE K (x * y) l = ucE K x l + ucE K y l := by
  unfold ucE
  rw [logMap_mul hx hy, map_add]
  rfl

theorem ucE_smul {x : mixedSpace K} (hx : mixedEmbedding.norm x ≠ 0) {c : ℝ} (hc : c ≠ 0)
    (l : Fin (rank K)) : ucE K (c • x) l = ucE K x l := by
  unfold ucE
  rw [logMap_real_smul hx hc]

open Classical in
theorem mem_fundamentalCone_iff_ucE {x : mixedSpace K} :
    x ∈ fundamentalCone K ↔
      (∀ l, ucE K x l ∈ Set.Ico (0 : ℝ) 1) ∧ mixedEmbedding.norm x ≠ 0 := by
  unfold fundamentalCone
  rw [Set.mem_diff, Set.mem_preimage, ZSpan.mem_fundamentalDomain]
  rfl

theorem measurable_logMap : Measurable (logMap : mixedSpace K → logSpace K) := by
  unfold logMap
  refine measurable_pi_iff.mpr fun w => measurable_const.mul ?_
  exact (continuous_normAtPlace _).measurable.log.sub <|
    (mixedEmbedding.continuous_norm _).measurable.log.mul measurable_const

theorem measurable_ucE (l : Fin (rank K)) : Measurable fun x : mixedSpace K => ucE K x l := by
  have h1 : Continuous ((logBasis K).equivFun : logSpace K → Fin (rank K) → ℝ) :=
    LinearMap.continuous_of_finiteDimensional (logBasis K).equivFun.toLinearMap
  exact (measurable_pi_apply l).comp (h1.measurable.comp measurable_logMap)

theorem logMap_mixedEmbedding {a : K} (ha : a ≠ 0) : logMap (mixedEmbedding K a) = logVec K a := by
  ext w
  rw [logMap_apply, normAtPlace_apply, norm_eq_norm]
  unfold logVec
  rw [logNorm_eq K a ha, div_eq_mul_inv]
  rw [Rat.cast_abs]

theorem ucE_mixedEmbedding {a : K} (ha : a ≠ 0) (l : Fin (rank K)) :
    ucE K (mixedEmbedding K a) l = unitCoord K a l := by
  unfold ucE unitCoord
  rw [logMap_mixedEmbedding ha]

/-! ## Twisted angles at complex places -/

variable (K)

/-- `−arg σ_w(ε_l)`. -/
noncomputable def argCoef (w : InfinitePlace K) (l : Fin (rank K)) : ℝ :=
  -Complex.arg (w.embedding (((fundSystem K l : (𝓞 K)ˣ) : 𝓞 K) : K))

/-- The twisted direction at a complex place. -/
noncomputable def twE (w : {w : InfinitePlace K // IsComplex w}) (x : mixedSpace K) : ℂ :=
  x.2 w / (‖x.2 w‖ : ℂ) *
    Complex.exp (Complex.I * ((∑ l, ucE K x l * argCoef K w.1 l : ℝ) : ℂ))

/-- Its angle in `ℝ/ℤ`. -/
noncomputable def angE (w : {w : InfinitePlace K // IsComplex w}) (x : mixedSpace K) :
    UnitAddCircle := angOf (twE K w x)

variable {K}

theorem snd_ne_zero_of_norm_ne_zero {x : mixedSpace K} (hx : mixedEmbedding.norm x ≠ 0)
    (w : {w : InfinitePlace K // IsComplex w}) : x.2 w ≠ 0 := by
  have h := mixedEmbedding.norm_ne_zero_iff.1 hx w.1
  rw [normAtPlace_apply_of_isComplex w.2] at h
  exact norm_ne_zero_iff.1 h

theorem fst_ne_zero_of_norm_ne_zero {x : mixedSpace K} (hx : mixedEmbedding.norm x ≠ 0)
    (w : {w : InfinitePlace K // IsReal w}) : x.1 w ≠ 0 := by
  have h := mixedEmbedding.norm_ne_zero_iff.1 hx w.1
  rw [normAtPlace_apply_of_isReal w.2] at h
  exact norm_ne_zero_iff.1 h

theorem norm_twE {x : mixedSpace K} (hx : mixedEmbedding.norm x ≠ 0)
    (w : {w : InfinitePlace K // IsComplex w}) : ‖twE K w x‖ = 1 := by
  have h0 := snd_ne_zero_of_norm_ne_zero hx w
  unfold twE
  rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, norm_div,
    Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h0)]

theorem twE_mul {x y : mixedSpace K} (hx : mixedEmbedding.norm x ≠ 0)
    (hy : mixedEmbedding.norm y ≠ 0) (w : {w : InfinitePlace K // IsComplex w}) :
    twE K w (x * y) = twE K w x * twE K w y := by
  unfold twE
  have e1 : (x * y).2 w = x.2 w * y.2 w := rfl
  have e2 : ((∑ l, ucE K (x * y) l * argCoef K w.1 l : ℝ) : ℂ) =
      ((∑ l, ucE K x l * argCoef K w.1 l : ℝ) : ℂ) +
        ((∑ l, ucE K y l * argCoef K w.1 l : ℝ) : ℂ) := by
    rw [← Complex.ofReal_add, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun l _ => by rw [ucE_mul hx hy]; ring
  rw [e1, e2, mul_add, Complex.exp_add, norm_mul]
  push_cast
  have h1 : ((‖x.2 w‖ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast norm_ne_zero_iff.2 (snd_ne_zero_of_norm_ne_zero hx w)
  have h2 : ((‖y.2 w‖ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast norm_ne_zero_iff.2 (snd_ne_zero_of_norm_ne_zero hy w)
  field_simp

theorem twE_smul {x : mixedSpace K} (hx : mixedEmbedding.norm x ≠ 0) {c : ℝ} (hc : 0 < c)
    (w : {w : InfinitePlace K // IsComplex w}) : twE K w (c • x) = twE K w x := by
  unfold twE
  have e1 : (c • x).2 w = (c : ℂ) * x.2 w := by
    show c • x.2 w = _
    rw [Complex.real_smul]
  have e2 : ∀ l, ucE K (c • x) l = ucE K x l := fun l => ucE_smul hx hc.ne' l
  simp_rw [e2]
  rw [e1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
  have h1 : ((‖x.2 w‖ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast norm_ne_zero_iff.2 (snd_ne_zero_of_norm_ne_zero hx w)
  have h2 : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  push_cast
  field_simp

theorem angE_mul {x y : mixedSpace K} (hx : mixedEmbedding.norm x ≠ 0)
    (hy : mixedEmbedding.norm y ≠ 0) (w : {w : InfinitePlace K // IsComplex w}) :
    angE K w (x * y) = angE K w x + angE K w y := by
  unfold angE
  rw [twE_mul hx hy, angOf_mul (norm_twE hx w) (norm_twE hy w)]

theorem angE_smul {x : mixedSpace K} (hx : mixedEmbedding.norm x ≠ 0) {c : ℝ} (hc : 0 < c)
    (w : {w : InfinitePlace K // IsComplex w}) : angE K w (c • x) = angE K w x := by
  unfold angE
  rw [twE_smul hx hc]

theorem twE_mixedEmbedding {a : K} (ha : a ≠ 0) (w : {w : InfinitePlace K // IsComplex w}) :
    twE K w (mixedEmbedding K a) = (angType K w.1).eval a := by
  unfold twE
  rw [angType_eval K w.1 a ha, radLog_eq_sum_coord, mixedEmbedding_apply_isComplex]
  simp_rw [ucE_mixedEmbedding ha]
  rfl

theorem angE_mixedEmbedding {a : K} (ha : a ≠ 0) (w : {w : InfinitePlace K // IsComplex w}) :
    angE K w (mixedEmbedding K a) = (angType K w.1).angle a := by
  unfold angE InfType.angle
  rw [twE_mixedEmbedding ha]
  rfl

theorem measurable_twE (w : {w : InfinitePlace K // IsComplex w}) :
    Measurable fun x : mixedSpace K => twE K w x := by
  unfold twE
  have h1 : Measurable fun x : mixedSpace K => x.2 w :=
    (measurable_pi_apply w).comp measurable_snd
  have h2 : Measurable fun x : mixedSpace K => ((‖x.2 w‖ : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp h1.norm
  have h3 : Measurable fun x : mixedSpace K =>
      ((∑ l, ucE K x l * argCoef K w.1 l : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp
      (Finset.measurable_sum _ fun l _ => (measurable_ucE l).mul_const _)
  exact (h1.div h2).mul (Complex.measurable_exp.comp (measurable_const.mul h3))

theorem measurable_angE (w : {w : InfinitePlace K // IsComplex w}) :
    Measurable fun x : mixedSpace K => angE K w x :=
  measurable_angOf.comp (measurable_twE w)

/-! ## Polar cells -/

variable (K)

/-- A polar cell of `E`. -/
def polarCell (M : ℕ) (Y₁ Y₂ : ℝ) (sg : {w : InfinitePlace K // IsReal w} → ℤˣ)
    (κ : {w : InfinitePlace K // IsComplex w} → ℤ) (m : Fin (rank K) → ℤ) :
    Set (mixedSpace K) :=
  {x | Y₁ < mixedEmbedding.norm x ∧ mixedEmbedding.norm x ≤ Y₂} ∩
    {x | ∀ w, 0 < (((sg w : ℤˣ) : ℤ) : ℝ) * x.1 w} ∩
    {x | ∀ w, angE K w x ∈ arc ((κ w : ℝ) / M) (((κ w : ℝ) + 1) / M)} ∩
    {x | ∀ l, ucE K x l ∈ Set.Ico ((m l : ℝ) / M) (((m l : ℝ) + 1) / M)}

variable {K}

theorem mem_polarCell {M : ℕ} {Y₁ Y₂ : ℝ} {sg : {w : InfinitePlace K // IsReal w} → ℤˣ}
    {κ : {w : InfinitePlace K // IsComplex w} → ℤ} {m : Fin (rank K) → ℤ} {x : mixedSpace K} :
    x ∈ polarCell K M Y₁ Y₂ sg κ m ↔
      (Y₁ < mixedEmbedding.norm x ∧ mixedEmbedding.norm x ≤ Y₂) ∧
      (∀ w, 0 < (((sg w : ℤˣ) : ℤ) : ℝ) * x.1 w) ∧
      (∀ w, angE K w x ∈ arc ((κ w : ℝ) / M) (((κ w : ℝ) + 1) / M)) ∧
      ∀ l, ucE K x l ∈ Set.Ico ((m l : ℝ) / M) (((m l : ℝ) + 1) / M) := by
  unfold polarCell
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, and_assoc]

theorem measurableSet_polarCell (M : ℕ) (Y₁ Y₂ : ℝ)
    (sg : {w : InfinitePlace K // IsReal w} → ℤˣ)
    (κ : {w : InfinitePlace K // IsComplex w} → ℤ) (m : Fin (rank K) → ℤ) :
    MeasurableSet (polarCell K M Y₁ Y₂ sg κ m) := by
  unfold polarCell
  have hν : Measurable (mixedEmbedding.norm : mixedSpace K → ℝ) :=
    (mixedEmbedding.continuous_norm K).measurable
  refine ((MeasurableSet.inter ?_ ?_).inter ?_).inter ?_
  · exact (measurableSet_lt measurable_const hν).inter (measurableSet_le hν measurable_const)
  · rw [Set.setOf_forall]
    refine MeasurableSet.iInter fun w => ?_
    exact measurableSet_lt measurable_const
      (measurable_const.mul ((measurable_pi_apply w).comp measurable_fst))
  · rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun w => measurable_angE w (measurableSet_arc _ _)
  · rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun l => measurable_ucE l measurableSet_Ico

end ManinKP.Kai
