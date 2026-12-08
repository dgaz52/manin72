module

public import Mathlib
public import Mathproof.Manin72Full.Kai.BoxAssemblyDefs

@[expose] public section

/-! # F18 (box PNT, Step B): the finite family of polar cells covering the box

Windows `winY Y₀ M j = Y₀ (1 + 1/M)^j`. The cell with index `k = (j, sg, κ, m)` is
`cellOf K M Y₀ k = polarCell K M (winY j) (winY (j+1)) sg κ m`.

* `exists_cellOf_mem`: every `x` with `ν(x) > Y₀` lies in a cell, with `κ ∈ [0, M)`.
* `cellOf_disjoint`: cells with different indices (`κ, κ' ∈ [0, M)`) are disjoint.
* `exists_cell_finset`: a FINITE set of cells, each meeting the image of the box `[-N,N]^ι`,
  covers the part `ν > Y₀` of that image. Finiteness is by compactness (`exists_ucE_bound`,
  `exists_mixedNorm_bound`); no constant of it enters any estimate.
-/

namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField NumberField.Units NumberField.InfinitePlace
  NumberField.mixedEmbedding Finset MeasureTheory Module
open NumberField.mixedEmbedding.fundamentalCone NumberField.Units.dirichletUnitTheorem
open scoped Classical

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The `j`-th window endpoint `Y₀ (1 + 1/M)^j`. -/
noncomputable def winY (Y₀ : ℝ) (M : ℕ) (j : ℕ) : ℝ := Y₀ * (1 + 1 / (M : ℝ)) ^ j

lemma winY_zero (Y₀ : ℝ) (M : ℕ) : winY Y₀ M 0 = Y₀ := by
  unfold winY; rw [pow_zero, mul_one]

lemma winY_succ (Y₀ : ℝ) (M : ℕ) (j : ℕ) :
    winY Y₀ M (j + 1) = (1 + 1 / (M : ℝ)) * winY Y₀ M j := by
  unfold winY; rw [pow_succ]; ring

lemma one_le_winRatio (M : ℕ) : (1 : ℝ) ≤ 1 + 1 / (M : ℝ) := by
  have : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
  linarith

lemma winY_mono {Y₀ : ℝ} (hY₀ : 0 < Y₀) {M : ℕ} {j j' : ℕ} (h : j ≤ j') :
    winY Y₀ M j ≤ winY Y₀ M j' := by
  unfold winY
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_winRatio M) h) hY₀.le

lemma le_winY {Y₀ : ℝ} (hY₀ : 0 < Y₀) (M : ℕ) (j : ℕ) : Y₀ ≤ winY Y₀ M j := by
  have := winY_mono (M := M) hY₀ (Nat.zero_le j)
  rwa [winY_zero] at this

variable (K) in
/-- Index of a cell: window, signs, complex angles, radial coordinates. -/
abbrev CellIx : Type _ :=
  ℕ × ({w : InfinitePlace K // IsReal w} → ℤˣ) × ({w : InfinitePlace K // IsComplex w} → ℤ) ×
    (Fin (rank K) → ℤ)

variable (K) in
/-- The cell with index `k`. -/
noncomputable def cellOf (M : ℕ) (Y₀ : ℝ) (k : CellIx K) : Set (mixedSpace K) :=
  polarCell K M (winY Y₀ M k.1) (winY Y₀ M (k.1 + 1)) k.2.1 k.2.2.1 k.2.2.2

lemma mem_cellOf {M : ℕ} {Y₀ : ℝ} {k : CellIx K} {x : mixedSpace K} :
    x ∈ cellOf K M Y₀ k ↔
      x ∈ polarCell K M (winY Y₀ M k.1) (winY Y₀ M (k.1 + 1)) k.2.1 k.2.2.1 k.2.2.2 := Iff.rfl

lemma mem_Ico_zero_one_of_int {M : ℕ} (hM : 0 < M) {κ : ℤ} (h : 0 ≤ κ ∧ κ < M) {θ : ℝ}
    (hθ : θ ∈ Set.Ico ((κ : ℝ) / M) (((κ : ℝ) + 1) / M)) : θ ∈ Set.Ico (0 : ℝ) 1 := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have h0 : (0 : ℝ) ≤ κ := by exact_mod_cast h.1
  have h1 : (κ : ℝ) + 1 ≤ M := by
    have : κ + 1 ≤ (M : ℤ) := by omega
    exact_mod_cast this
  exact ⟨le_trans (div_nonneg h0 hMr.le) hθ.1, lt_of_lt_of_le hθ.2 ((div_le_one hMr).2 h1)⟩

/-- **Every point with `ν > Y₀` lies in a cell.** -/
theorem exists_cellOf_mem {M : ℕ} (hM : 0 < M) {Y₀ : ℝ} (hY₀ : 0 < Y₀) {x : mixedSpace K}
    (hx : Y₀ < mixedEmbedding.norm x) :
    ∃ k : CellIx K, x ∈ cellOf K M Y₀ k ∧ (∀ w, 0 ≤ k.2.2.1 w ∧ k.2.2.1 w < M) ∧
      (∀ J : ℕ, mixedEmbedding.norm x ≤ winY Y₀ M J → k.1 < J) ∧
      ∀ l, k.2.2.2 l = ⌊ucE K x l * M⌋ := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hr : (1 : ℝ) < 1 + 1 / (M : ℝ) := by
    have : (0 : ℝ) < 1 / (M : ℝ) := by positivity
    linarith
  have hx0 : mixedEmbedding.norm x ≠ 0 := (hY₀.trans hx).ne'
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (mixedEmbedding.norm x / Y₀) hr
  have hP : ∃ n, mixedEmbedding.norm x ≤ winY Y₀ M n := by
    refine ⟨n, ?_⟩
    unfold winY
    rw [div_lt_iff₀ hY₀, mul_comm] at hn
    exact hn.le
  obtain ⟨n₀, hspec, hmin⟩ : ∃ n₀, mixedEmbedding.norm x ≤ winY Y₀ M n₀ ∧
      ∀ m < n₀, ¬ mixedEmbedding.norm x ≤ winY Y₀ M m :=
    ⟨Nat.find hP, Nat.find_spec hP, fun m hm => Nat.find_min hP hm⟩
  have h0 : n₀ ≠ 0 := by
    rintro rfl
    rw [winY_zero] at hspec
    linarith
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have hlt : winY Y₀ M j < mixedEmbedding.norm x := not_le.1 (hmin j (Nat.lt_succ_self j))
  have hκ : ∀ w : {w : InfinitePlace K // IsComplex w}, ∃ k : Fin M,
      angE K w x ∈ arc ((((k : ℕ) : ℤ) : ℝ) / M) (((((k : ℕ) : ℤ) : ℝ) + 1) / M) := by
    intro w
    obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (angE K w x)
    obtain ⟨k, hk⟩ := exists_fin_Ico hM (θ := Int.fract y) ⟨Int.fract_nonneg y, Int.fract_lt_one y⟩
    exact ⟨k, Int.fract y, hk, (coe_fract y).trans hy⟩
  choose κ hκ' using hκ
  refine ⟨(j, fun w => if 0 < x.1 w then 1 else -1, fun w => (((κ w : ℕ) : ℤ)),
    fun l => ⌊ucE K x l * M⌋), ?_, fun w => ⟨Int.natCast_nonneg _, ?_⟩, fun J hJ => ?_,
    fun l => rfl⟩
  · refine mem_cellOf.2 (mem_polarCell.2 ⟨⟨hlt, hspec⟩, fun w => ?_, hκ', fun l => ⟨?_, ?_⟩⟩)
    · have hw := fst_ne_zero_of_norm_ne_zero hx0 w
      show 0 < ((((if 0 < x.1 w then (1 : ℤˣ) else -1 : ℤˣ) : ℤ) : ℝ)) * x.1 w
      split_ifs with hpos
      · simpa using hpos
      · have : x.1 w < 0 := lt_of_le_of_ne (not_lt.1 hpos) hw
        simpa using this
    · show ((⌊ucE K x l * M⌋ : ℤ) : ℝ) / M ≤ ucE K x l
      rw [div_le_iff₀ hMr]
      exact Int.floor_le _
    · show ucE K x l < (((⌊ucE K x l * M⌋ : ℤ) : ℝ) + 1) / M
      rw [lt_div_iff₀ hMr]
      exact Int.lt_floor_add_one _
  · show (((κ w : ℕ) : ℤ)) < (M : ℤ)
    exact_mod_cast (κ w).2
  · show j < J
    by_contra h
    exact hmin J (Nat.lt_succ_of_le (not_lt.1 h)) hJ

/-- **Cells with different indices are disjoint.** -/
theorem cellOf_disjoint {M : ℕ} (hM : 0 < M) {Y₀ : ℝ} (hY₀ : 0 < Y₀) {k k' : CellIx K}
    (hκ : ∀ w, 0 ≤ k.2.2.1 w ∧ k.2.2.1 w < M) (hκ' : ∀ w, 0 ≤ k'.2.2.1 w ∧ k'.2.2.1 w < M)
    (hne : k ≠ k') : Disjoint (cellOf K M Y₀ k) (cellOf K M Y₀ k') := by
  rw [Set.disjoint_left]
  intro x hp hp'
  obtain ⟨hn, hs, ha, hu⟩ := mem_polarCell.1 (mem_cellOf.1 hp)
  obtain ⟨hn', hs', ha', hu'⟩ := mem_polarCell.1 (mem_cellOf.1 hp')
  apply hne
  have hj : k.1 = k'.1 := by
    rcases lt_trichotomy k.1 k'.1 with h | h | h
    · exfalso
      have := winY_mono (M := M) hY₀ (by omega : k.1 + 1 ≤ k'.1)
      linarith [hn.2, hn'.1]
    · exact h
    · exfalso
      have := winY_mono (M := M) hY₀ (by omega : k'.1 + 1 ≤ k.1)
      linarith [hn'.2, hn.1]
  refine Prod.ext hj (Prod.ext (funext fun w => ?_) (Prod.ext (funext fun w => ?_)
    (funext fun l => ?_)))
  · have h1 := hs w
    have h2 := hs' w
    rcases Int.units_eq_one_or (k.2.1 w) with e | e <;>
      rcases Int.units_eq_one_or (k'.2.1 w) with e' | e' <;> rw [e] at h1 ⊢ <;> rw [e'] at h2 ⊢
    · exfalso
      simp at h1 h2
      linarith
    · exfalso
      simp at h1 h2
      linarith
  · obtain ⟨θ, hθ, e⟩ := ha w
    obtain ⟨θ', hθ', e'⟩ := ha' w
    have hθ1 := mem_Ico_zero_one_of_int hM (hκ w) hθ
    have hθ1' := mem_Ico_zero_one_of_int hM (hκ' w) hθ'
    have heq : θ = θ' := by
      have h : ((θ : ℝ) : UnitAddCircle) = (θ' : UnitAddCircle) := e.trans e'.symm
      rw [AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0) (by simpa using hθ1)
        (by simpa using hθ1')] at h
      exact h
    rw [← heq] at hθ'
    exact int_eq_of_mem_Ico hM hθ hθ'
  · exact int_eq_of_mem_Ico hM (hu l) (hu' l)

/-- `ucE` is bounded on `{‖x‖ ≤ R, ν(x) ≥ Y₀}` (compactness). -/
theorem exists_ucE_bound (R : ℝ) {Y₀ : ℝ} (hY₀ : 0 < Y₀) :
    ∃ U : ℝ, ∀ x : mixedSpace K, ‖x‖ ≤ R → Y₀ ≤ mixedEmbedding.norm x →
      ∀ l, |ucE K x l| ≤ U := by
  have hcomp : IsCompact (Metric.closedBall (0 : mixedSpace K) R ∩
      (mixedEmbedding.norm : mixedSpace K → ℝ) ⁻¹' Set.Ici Y₀) :=
    (isCompact_closedBall 0 R).inter_right
      (isClosed_Ici.preimage (mixedEmbedding.continuous_norm K))
  have hν : ∀ x ∈ Metric.closedBall (0 : mixedSpace K) R ∩
      (mixedEmbedding.norm : mixedSpace K → ℝ) ⁻¹' Set.Ici Y₀, mixedEmbedding.norm x ≠ 0 :=
    fun x hx => (lt_of_lt_of_le hY₀ hx.2).ne'
  have hlog : ContinuousOn (logMap : mixedSpace K → logSpace K)
      (Metric.closedBall (0 : mixedSpace K) R ∩
        (mixedEmbedding.norm : mixedSpace K → ℝ) ⁻¹' Set.Ici Y₀) := by
    refine continuousOn_pi.2 fun w => ?_
    simp only [logMap_apply]
    refine continuousOn_const.mul (ContinuousOn.sub ?_ ?_)
    · exact ContinuousOn.log (continuous_normAtPlace _).continuousOn fun x hx =>
        mixedEmbedding.norm_ne_zero_iff.1 (hν x hx) _
    · exact (ContinuousOn.log (mixedEmbedding.continuous_norm K).continuousOn hν).mul
        continuousOn_const
  have h1 : Continuous ((logBasis K).equivFun : logSpace K → Fin (rank K) → ℝ) :=
    LinearMap.continuous_of_finiteDimensional (logBasis K).equivFun.toLinearMap
  obtain ⟨U, hU⟩ := hcomp.exists_bound_of_continuousOn (h1.comp_continuousOn hlog)
  refine ⟨U, fun x hx hY l => ?_⟩
  have h2 := hU x ⟨mem_closedBall_zero_iff.2 hx, hY⟩
  have h3 := norm_le_pi_norm (((logBasis K).equivFun) (logMap x)) l
  rw [Real.norm_eq_abs] at h3
  unfold ucE
  exact h3.trans h2

/-- `ν` is bounded on `{‖x‖ ≤ R}`. -/
theorem exists_mixedNorm_bound (K : Type*) [Field K] [NumberField K] (R : ℝ) :
    ∃ V : ℝ, ∀ x : mixedSpace K, ‖x‖ ≤ R → mixedEmbedding.norm x ≤ V := by
  obtain ⟨V, hV⟩ := (isCompact_closedBall (0 : mixedSpace K) R).exists_bound_of_continuousOn
    (mixedEmbedding.continuous_norm K).continuousOn
  refine ⟨V, fun x hx => ?_⟩
  have := hV x (mem_closedBall_zero_iff.2 hx)
  rw [Real.norm_eq_abs] at this
  exact (le_abs_self _).trans this

/-- **A finite family of cells, each meeting the box, covering `{ν > Y₀}` in the box.** -/
theorem exists_cell_finset {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) {N : ℝ}
    (hN : 0 ≤ N) {M : ℕ} (hM : 0 < M) {Y₀ : ℝ} (hY₀ : 0 < Y₀) :
    ∃ s : Finset (CellIx K),
      (∀ k ∈ s, (∀ w, 0 ≤ k.2.2.1 w ∧ k.2.2.1 w < M) ∧
        ∃ y : ι → ℝ, (∀ i, |y i| ≤ N) ∧ coordMap β y ∈ cellOf K M Y₀ k) ∧
      ∀ y : ι → ℝ, (∀ i, |y i| ≤ N) → Y₀ < mixedEmbedding.norm (coordMap β y) →
        ∃ k ∈ s, coordMap β y ∈ cellOf K M Y₀ k := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hlip, hanti⟩ := exists_coordMap_bounds ha β
  obtain ⟨V, hV⟩ := exists_mixedNorm_bound K (C₁ * N)
  obtain ⟨U, hU⟩ := exists_ucE_bound (K := K) (C₁ * N) hY₀
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hr : (1 : ℝ) < 1 + 1 / (M : ℝ) := by
    have : (0 : ℝ) < 1 / (M : ℝ) := by positivity
    linarith
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (V / Y₀) hr
  have hVJ : V ≤ winY Y₀ M J := by
    unfold winY
    rw [div_lt_iff₀ hY₀, mul_comm] at hJ
    exact hJ.le
  obtain ⟨T, hT⟩ : ∃ T : ℤ, T = ⌈U * M⌉ + 1 := ⟨_, rfl⟩
  have hTr : U * M + 1 ≤ (T : ℝ) := by
    rw [hT]; push_cast; linarith [Int.le_ceil (U * M)]
  set s₀ : Finset (CellIx K) := (Finset.range J) ×ˢ ((Finset.univ :
      Finset ({w : InfinitePlace K // IsReal w} → ℤˣ)) ×ˢ
    ((Fintype.piFinset fun _ : {w : InfinitePlace K // IsComplex w} => Finset.Ico (0 : ℤ) M) ×ˢ
      (Fintype.piFinset fun _ : Fin (rank K) => Finset.Icc (-T) T))) with hs₀
  have hmem : ∀ k : CellIx K, k ∈ s₀ ↔ k.1 < J ∧ (∀ w, 0 ≤ k.2.2.1 w ∧ k.2.2.1 w < M) ∧
      ∀ l, -T ≤ k.2.2.2 l ∧ k.2.2.2 l ≤ T := by
    intro k
    rw [hs₀]
    simp only [Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Ico, Finset.mem_range,
      Finset.mem_univ, true_and, Finset.mem_Icc]
  refine ⟨s₀.filter (fun k => ∃ y : ι → ℝ, (∀ i, |y i| ≤ N) ∧ coordMap β y ∈ cellOf K M Y₀ k),
    fun k hk => ?_, fun y hy hYy => ?_⟩
  · obtain ⟨hk0, hy⟩ := Finset.mem_filter.1 hk
    exact ⟨((hmem k).1 hk0).2.1, hy⟩
  · have hn : ‖coordMap β y‖ ≤ C₁ * N :=
      (hlip y).trans (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hN).2 fun j => by
        rw [Real.norm_eq_abs]; exact hy j) hC₁.le)
    obtain ⟨k, hk, hκ, hJk, hm⟩ := exists_cellOf_mem hM hY₀ hYy
    refine ⟨k, Finset.mem_filter.2 ⟨(hmem k).2 ⟨hJk J ((hV _ hn).trans hVJ), hκ, fun l => ?_⟩,
      y, hy, hk⟩, hk⟩
    rw [hm l]
    have hu := hU _ hn hYy.le l
    have h1 : |ucE K (coordMap β y) l * M| ≤ U * M := by
      rw [abs_mul, abs_of_pos hMr]
      exact mul_le_mul_of_nonneg_right hu hMr.le
    rw [abs_le] at h1
    constructor
    · rw [Int.le_floor]
      push_cast
      linarith [h1.1]
    · have h2 : ((⌊ucE K (coordMap β y) l * M⌋ : ℤ) : ℝ) ≤ (T : ℝ) := by
        linarith [Int.floor_le (ucE K (coordMap β y) l * M), h1.2]
      exact_mod_cast h2

end ManinKP.Kai
