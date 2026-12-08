module

public import Mathlib
public import Mathproof.Manin72Full.Kai.BoxCellFund
public import Mathproof.Manin72Full.Kai.BoxGlueArc

@[expose] public section

/-! # F17: the cell sum at one norm level

`signed_sharp_cell_sum` applied to the unit families `unitU K`, `unitT K e` (`e = unitExp_box K q`),
the fundamental finset `fundP a e M m X`, the arcs of a polar cell and the closed balls of
`BoxGlueArc`.  On `fundP`, the sign and angle conditions are exactly membership of
`mixedEmbedding K x` in `polarCell K M 0 (X · N(a)) sg κ m` (`fundP_cond_iff`), so the sum is

`cellT = Σ_{x ∈ fundP} Λ^a(x) 1[x ≡ c] 1[x ∈ polarCell K M 0 (X N(a)) sg κ m]`.

`cell_level` is the resulting three-part bound, with the Haar measures of the balls replaced by
`(1 ± η)`-multiples of the arc lengths.
-/

namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField NumberField.Units NumberField.InfinitePlace Finset Module
open MeasureTheory
open scoped Classical

/-! ## Norm level and the fundamental finset -/

section general

variable {K : Type*} [Field K] [NumberField K]

lemma mem_idealsUpTo_iff {X : ℝ} {J : Ideal (𝓞 K)} :
    J ∈ idealsUpTo K X ↔ Ideal.absNorm J ≤ ⌊X⌋₊ := by
  unfold idealsUpTo
  simp

lemma idealOf_mem_idealsUpTo_iff {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) {x : 𝓞 K} (hx : x ∈ a) {X : ℝ}
    (hX : 0 ≤ X) :
    idealOf a x ∈ idealsUpTo K X ↔
      |((Algebra.norm ℚ (x : K) : ℚ) : ℝ)| ≤ X * (Ideal.absNorm a : ℝ) := by
  obtain ⟨J, hJ⟩ := BoxFourier.exists_span_eq_mul hx
  have hs := span_eq_idealOf hJ
  have hN : (Ideal.absNorm (Ideal.span {x}) : ℝ) = |((Algebra.norm ℚ (x : K) : ℚ) : ℝ)| := by
    rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, ← Algebra.coe_norm_int, Rat.cast_intCast, Int.cast_abs]
  have hNa : (0 : ℝ) < Ideal.absNorm a := by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 ha)
  have hN' : |((Algebra.norm ℚ (x : K) : ℚ) : ℝ)| =
      (Ideal.absNorm a : ℝ) * (Ideal.absNorm (idealOf a x) : ℝ) := by
    rw [← hN, hs, map_mul, Nat.cast_mul]
  rw [mem_idealsUpTo_iff, Nat.le_floor_iff hX, hN', mul_comm X]
  constructor
  · intro h
    exact mul_le_mul_of_nonneg_left h hNa.le
  · intro h
    exact le_of_mul_le_mul_left h hNa

/-- A lattice point of a polar cell with upper norm level `X · N(a)` lies in `fundP a e M m X`. -/
lemma mem_fundP_of_mem_polarCell {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) {e M : ℕ} (he : 0 < e)
    (hM : 0 < M) {X Y₁ : ℝ} (hX : 0 ≤ X) {sg : {w : InfinitePlace K // IsReal w} → ℤˣ}
    {κ : {w : InfinitePlace K // IsComplex w} → ℤ} {m : Fin (rank K) → ℤ} {x : 𝓞 K}
    (hxa : x ∈ a) (hx0 : x ≠ 0)
    (h : mixedEmbedding K (x : K) ∈ polarCell K M Y₁ (X * (Ideal.absNorm a : ℝ)) sg κ m) :
    x ∈ fundP a e M m X := by
  have hxK : (x : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 hx0
  obtain ⟨⟨-, hN⟩, -, -, hu⟩ := (mixedEmbedding_mem_polarCell_iff hxK).1 h
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have her : (1 : ℝ) ≤ e := by exact_mod_cast he
  refine (mem_fundP ha he).2 ⟨hxa, hx0, (idealOf_mem_idealsUpTo_iff ha hxa hX).2 ?_,
    fun l => ⟨(hu l).1, lt_of_lt_of_le (hu l).2 ?_⟩⟩
  · simpa using hN
  · rw [add_div]
    have h1 : (1 : ℝ) / M ≤ 1 := by
      rw [div_le_one (by linarith)]
      exact hMr
    linarith

end general

/-! ## The families of the cell -/

section families

variable (K : Type*) [Field K] [NumberField K]

/-- Number of sign characters. -/
noncomputable abbrev dR_box : ℕ := Fintype.card {w : InfinitePlace K // IsReal w}

/-- Number of angular characters. -/
noncomputable abbrev dT : ℕ :=
  Fintype.card ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K))

/-- The sign pattern, reindexed. -/
noncomputable def sgF (sg : {w : InfinitePlace K // IsReal w} → ℤˣ) : Fin (dR_box K) → ℤ :=
  fun j => ((sg ((Fintype.equivFin {w : InfinitePlace K // IsReal w}).symm j) : ℤˣ) : ℤ)

/-- Lower endpoints of the angular windows. -/
noncomputable def cellLo (e M : ℕ) (κ : {w : InfinitePlace K // IsComplex w} → ℤ)
    (m : Fin (rank K) → ℤ) : {w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K) → ℝ :=
  Sum.elim (fun v => (κ v : ℝ) / M) (fun l => (m l : ℝ) / ((M : ℝ) * e))

/-- Upper endpoints of the angular windows. -/
noncomputable def cellHi (e M : ℕ) (κ : {w : InfinitePlace K // IsComplex w} → ℤ)
    (m : Fin (rank K) → ℤ) : {w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K) → ℝ :=
  Sum.elim (fun v => ((κ v : ℝ) + 1) / M) (fun l => ((m l : ℝ) + 1) / ((M : ℝ) * e))

/-- Lengths of the angular windows. -/
noncomputable def cellLen (e M : ℕ) :
    {w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K) → ℝ :=
  Sum.elim (fun _ => 1 / (M : ℝ)) (fun _ => 1 / ((M : ℝ) * e))

/-- The angular windows. -/
noncomputable def cellS (e M : ℕ) (κ : {w : InfinitePlace K // IsComplex w} → ℤ)
    (m : Fin (rank K) → ℤ) : Fin (dT K) → Set UnitAddCircle :=
  fun j => arc
    (cellLo K e M κ m
      ((Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K))).symm j))
    (cellHi K e M κ m
      ((Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K))).symm j))

/-- Outer balls. -/
noncomputable def cellSp (e M : ℕ) (κ : {w : InfinitePlace K // IsComplex w} → ℤ)
    (m : Fin (rank K) → ℤ) (δ : ℝ) : Fin (dT K) → Set UnitAddCircle :=
  fun j => Metric.closedBall
    ((((cellLo K e M κ m
        ((Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K))).symm j) +
      cellHi K e M κ m
        ((Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K))).symm j)) / 2 :
        ℝ)) : UnitAddCircle)
    ((cellHi K e M κ m
        ((Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K))).symm j) -
      cellLo K e M κ m
        ((Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K))).symm j)) / 2 +
      δ / 4)

/-- Inner balls. -/
noncomputable def cellSm (e M : ℕ) (κ : {w : InfinitePlace K // IsComplex w} → ℤ)
    (m : Fin (rank K) → ℤ) (δ : ℝ) : Fin (dT K) → Set UnitAddCircle :=
  fun j => Metric.closedBall
    ((((cellLo K e M κ m
        ((Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K))).symm j) +
      cellHi K e M κ m
        ((Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K))).symm j)) / 2 :
        ℝ)) : UnitAddCircle)
    ((cellHi K e M κ m
        ((Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K))).symm j) -
      cellLo K e M κ m
        ((Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K))).symm j)) / 2 -
      δ / 2)

/-- The product of the window lengths: `M^{-r₂} (M e)^{-r}`. -/
noncomputable def cellL (e M : ℕ) : ℝ :=
  (1 / (M : ℝ)) ^ Fintype.card {w : InfinitePlace K // IsComplex w} *
    (1 / ((M : ℝ) * e)) ^ rank K

variable {K}

lemma cellHi_sub_cellLo (e M : ℕ) (κ : {w : InfinitePlace K // IsComplex w} → ℤ)
    (m : Fin (rank K) → ℤ) (s : {w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K)) :
    cellHi K e M κ m s - cellLo K e M κ m s = cellLen K e M s := by
  rcases s with v | l
  · show ((κ v : ℝ) + 1) / M - (κ v : ℝ) / M = 1 / (M : ℝ)
    ring
  · show ((m l : ℝ) + 1) / ((M : ℝ) * e) - (m l : ℝ) / ((M : ℝ) * e) = 1 / ((M : ℝ) * e)
    ring

lemma prod_cellLen (e M : ℕ) :
    ∏ j : Fin (dT K), cellLen K e M
      ((Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K))).symm j) =
      cellL K e M := by
  rw [Equiv.prod_comp
    (Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K))).symm
    (cellLen K e M), Fintype.prod_sum_type]
  unfold cellL
  congr 1
  · show ∏ _v : {w : InfinitePlace K // IsComplex w}, (1 / (M : ℝ)) = _
    rw [Finset.prod_const, Finset.card_univ]
  · show ∏ _l : Fin (rank K), (1 / ((M : ℝ) * e)) = _
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma cellLen_bounds {e M : ℕ} (he : 0 < e) (hM : 0 < M) {δ η : ℝ} (hδ : 0 < δ)
    (hδη : δ * ((M : ℝ) * e) ≤ η)
    (s : {w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K)) :
    0 < cellLen K e M s ∧ cellLen K e M s ≤ 1 ∧ δ ≤ η * cellLen K e M s := by
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have her : (1 : ℝ) ≤ e := by exact_mod_cast he
  have hMe : (1 : ℝ) ≤ (M : ℝ) * e := by nlinarith
  rcases s with v | l
  · show 0 < 1 / (M : ℝ) ∧ 1 / (M : ℝ) ≤ 1 ∧ δ ≤ η * (1 / (M : ℝ))
    refine ⟨one_div_pos.2 (by linarith), ?_, ?_⟩
    · rw [div_le_one (by linarith)]
      exact hMr
    · rw [mul_one_div, le_div_iff₀ (by linarith)]
      nlinarith [mul_nonneg (mul_nonneg hδ.le (by linarith : (0 : ℝ) ≤ M))
        (by linarith : (0 : ℝ) ≤ (e : ℝ) - 1)]
  · show 0 < 1 / ((M : ℝ) * e) ∧ 1 / ((M : ℝ) * e) ≤ 1 ∧ δ ≤ η * (1 / ((M : ℝ) * e))
    refine ⟨one_div_pos.2 (by linarith), ?_, ?_⟩
    · rw [div_le_one (by linarith)]
      exact hMe
    · rw [mul_one_div, le_div_iff₀ (by linarith)]
      exact hδη

lemma haar_outer_le {a b δ η : ℝ} (hδ : 0 ≤ δ) (hab : 0 ≤ b - a) (h : δ ≤ η * (b - a)) :
    (AddCircle.haarAddCircle : Measure UnitAddCircle).real
      (Metric.closedBall ((((a + b) / 2 : ℝ)) : UnitAddCircle) ((b - a) / 2 + δ / 4)) ≤
      (b - a) * (1 + η / 2) := by
  rw [haar_real_closedBall _ (by linarith)]
  refine (min_le_right _ _).trans ?_
  nlinarith

lemma haar_inner_ge {a b δ η : ℝ} (hab : 0 ≤ b - a) (hab1 : b - a ≤ 1) (hη0 : 0 ≤ η)
    (hη : η ≤ 1) (h : δ ≤ η * (b - a)) :
    (b - a) * (1 - η) ≤ (AddCircle.haarAddCircle : Measure UnitAddCircle).real
      (Metric.closedBall ((((a + b) / 2 : ℝ)) : UnitAddCircle) ((b - a) / 2 - δ / 2)) := by
  have h1 := mul_nonneg (sub_nonneg.2 hη) hab
  have h2 := mul_nonneg hη0 hab
  rw [haar_real_closedBall _ (by nlinarith)]
  refine le_min ?_ ?_
  · nlinarith
  · nlinarith

lemma prod_cellSp_le {e M : ℕ} (he : 0 < e) (hM : 0 < M) {δ η : ℝ} (hδ : 0 < δ)
    (hδη : δ * ((M : ℝ) * e) ≤ η) (κ : {w : InfinitePlace K // IsComplex w} → ℤ)
    (m : Fin (rank K) → ℤ) :
    ∏ j, (AddCircle.haarAddCircle : Measure UnitAddCircle).real (cellSp K e M κ m δ j) ≤
      (1 + η / 2) ^ dT K * cellL K e M := by
  have hstep : ∀ j : Fin (dT K),
      (AddCircle.haarAddCircle : Measure UnitAddCircle).real (cellSp K e M κ m δ j) ≤
        cellLen K e M
          ((Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K))).symm j) *
          (1 + η / 2) := by
    intro j
    obtain ⟨h0, -, h2⟩ := cellLen_bounds (K := K) he hM hδ hδη
      ((Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K))).symm j)
    rw [← cellHi_sub_cellLo e M κ m] at h0 h2 ⊢
    exact haar_outer_le hδ.le h0.le h2
  calc ∏ j, (AddCircle.haarAddCircle : Measure UnitAddCircle).real (cellSp K e M κ m δ j)
      ≤ ∏ j : Fin (dT K), cellLen K e M
          ((Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K))).symm j) *
          (1 + η / 2) :=
        Finset.prod_le_prod₀ (fun j _ => measureReal_nonneg) (fun j _ => hstep j)
    _ = (1 + η / 2) ^ dT K * cellL K e M := by
        rw [Finset.prod_mul_distrib, prod_cellLen, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, mul_comm]

lemma prod_cellSm_ge {e M : ℕ} (he : 0 < e) (hM : 0 < M) {δ η : ℝ} (hδ : 0 < δ)
    (hδη : δ * ((M : ℝ) * e) ≤ η) (hη : η ≤ 1)
    (κ : {w : InfinitePlace K // IsComplex w} → ℤ) (m : Fin (rank K) → ℤ) :
    (1 - η) ^ dT K * cellL K e M ≤
      ∏ j, (AddCircle.haarAddCircle : Measure UnitAddCircle).real (cellSm K e M κ m δ j) := by
  have hη0 : 0 ≤ η := le_trans (by positivity) hδη
  have hstep : ∀ j : Fin (dT K),
      cellLen K e M
          ((Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K))).symm j) *
          (1 - η) ≤
        (AddCircle.haarAddCircle : Measure UnitAddCircle).real (cellSm K e M κ m δ j) := by
    intro j
    obtain ⟨h0, h1, h2⟩ := cellLen_bounds (K := K) he hM hδ hδη
      ((Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K))).symm j)
    rw [← cellHi_sub_cellLo e M κ m] at h0 h1 h2 ⊢
    exact haar_inner_ge h0.le h1 hη0 hη h2
  calc (1 - η) ^ dT K * cellL K e M
      = ∏ j : Fin (dT K), cellLen K e M
          ((Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K))).symm j) *
          (1 - η) := by
        rw [Finset.prod_mul_distrib, prod_cellLen, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, mul_comm]
    _ ≤ _ := Finset.prod_le_prod₀
        (fun j _ => mul_nonneg (cellLen_bounds (K := K) he hM hδ hδη _).1.le (by linarith))
        (fun j _ => hstep j)

/-! ## Sizes -/

lemma card_real_eq : Fintype.card {w : InfinitePlace K // IsReal w} = nrRealPlaces K :=
  @Fintype.card_congr _ _ _ _ (Equiv.refl _)

lemma card_complex_eq : Fintype.card {w : InfinitePlace K // IsComplex w} = nrComplexPlaces K :=
  @Fintype.card_congr _ _ _ _ (Equiv.refl _)

lemma dT_eq : dT K = nrComplexPlaces K + rank K := by
  show Fintype.card ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K)) = _
  rw [Fintype.card_sum, Fintype.card_fin, card_complex_eq]

lemma sum_size_unitU : ∑ j, (unitU K j).size = (nrRealPlaces K : ℝ) := by
  have h : ∀ j, (unitU K j).size = 1 := fun j => size_kType K _
  calc ∑ j, (unitU K j).size = ∑ _j : Fin (dR_box K), (1 : ℝ) := Finset.sum_congr rfl fun j _ => h j
    _ = (dR_box K : ℝ) := by simp
    _ = (nrRealPlaces K : ℝ) := congrArg (fun n : ℕ => (n : ℝ)) card_real_eq

lemma sum_size_unitT_le {e : ℕ} (he : 0 < e) : ∑ j, (unitT K e j).size ≤ unitCharBound K := by
  have h1 : ∑ j, (unitT K e j).size =
      ∑ s : {w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K), (unitTs K e s).size :=
    Equiv.sum_comp
      (Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K))).symm
      (fun s => (unitTs K e s).size)
  have h2 : ∀ w : InfinitePlace K, (angType K w).size ≤ 1 + (radType K (fun i =>
      -Complex.arg (w.embedding (((fundSystem K i : (𝓞 K)ˣ) : 𝓞 K) : K)))).size := by
    intro w
    unfold angType
    refine (InfType.size_add_le _ _).trans ?_
    rw [size_kType]
  have e1 : ∑ w ∈ (Finset.univ : Finset {w : InfinitePlace K // IsComplex w}).map
        (Function.Embedding.subtype _), (angType K w).size =
      ∑ v : {w : InfinitePlace K // IsComplex w}, (angType K v.1).size :=
    Finset.sum_map _ _ _
  have h3 : ∑ v : {w : InfinitePlace K // IsComplex w}, (angType K v.1).size ≤
      ∑ w : InfinitePlace K, (angType K w).size := by
    rw [← e1]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun w _ _ => (angType K w).size_nonneg)
  have h4 : ∑ v : {w : InfinitePlace K // IsComplex w}, (unitTs K e (Sum.inl v)).size =
      ∑ v : {w : InfinitePlace K // IsComplex w}, (angType K v.1).size :=
    Finset.sum_congr rfl fun v _ => rfl
  have h5 : ∑ l : Fin (rank K), (unitTs K e (Sum.inr l)).size ≤
      ∑ l : Fin (rank K), (radType K (fun i => if i = l then 2 * Real.pi else 0)).size :=
    Finset.sum_le_sum fun l _ => size_radChar_le K he l
  rw [h1, Fintype.sum_sum_type, h4]
  unfold unitCharBound
  exact add_le_add (h3.trans (Finset.sum_le_sum fun w _ => h2 w)) h5

/-! ## The cell condition on the fundamental finset -/

/-- On `fundP`, the sign and angle conditions are membership in the polar cell `(0, X N(a)]`. -/
theorem fundP_cond_iff {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) {e M : ℕ} (he : 0 < e) (hM : 0 < M)
    {X : ℝ} (hX : 0 ≤ X) (sg : {w : InfinitePlace K // IsReal w} → ℤˣ)
    (κ : {w : InfinitePlace K // IsComplex w} → ℤ) (m : Fin (rank K) → ℤ) {x : 𝓞 K}
    (hx : x ∈ fundP a e M m X) :
    ((∀ j, (unitU K j).eval (x : K) = ((sgF K sg j : ℤ) : ℂ)) ∧
        ∀ j, (unitT K e j).angle (x : K) ∈ cellS K e M κ m j) ↔
      mixedEmbedding K (x : K) ∈ polarCell K M 0 (X * (Ideal.absNorm a : ℝ)) sg κ m := by
  obtain ⟨hxa, hx0, hxX, hw⟩ := (mem_fundP ha he).1 hx
  have hxK : (x : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 hx0
  have hpos : (0 : ℝ) < |((Algebra.norm ℚ (x : K) : ℚ) : ℝ)| :=
    abs_pos.2 (by exact_mod_cast (Algebra.norm_ne_zero_iff.2 hxK))
  have hle := (idealOf_mem_idealsUpTo_iff ha hxa hX).1 hxX
  have h1 : (∀ j, (unitU K j).eval (x : K) = ((sgF K sg j : ℤ) : ℂ)) ↔
      ∀ w : {w : InfinitePlace K // IsReal w},
        (kType K w.1).eval (x : K) = (((sg w : ℤ)) : ℂ) := by
    constructor
    · intro h w
      have h' : (kType K (((Fintype.equivFin {w : InfinitePlace K // IsReal w}).symm
          ((Fintype.equivFin {w : InfinitePlace K // IsReal w}) w))).1).eval (x : K) =
          (((sg ((Fintype.equivFin {w : InfinitePlace K // IsReal w}).symm
            ((Fintype.equivFin {w : InfinitePlace K // IsReal w}) w)) : ℤˣ) : ℤ) : ℂ) :=
        h ((Fintype.equivFin {w : InfinitePlace K // IsReal w}) w)
      rw [Equiv.symm_apply_apply] at h'
      exact h'
    · intro h j
      exact h _
  have h2 : (∀ j, (unitT K e j).angle (x : K) ∈ cellS K e M κ m j) ↔
      (∀ v : {w : InfinitePlace K // IsComplex w},
        (angType K v.1).angle (x : K) ∈ arc ((κ v : ℝ) / M) (((κ v : ℝ) + 1) / M)) ∧
      ∀ l : Fin (rank K), (radChar K e l).angle (x : K) ∈
        arc ((m l : ℝ) / ((M : ℝ) * e)) (((m l : ℝ) + 1) / ((M : ℝ) * e)) := by
    constructor
    · intro h
      refine ⟨fun v => ?_, fun l => ?_⟩
      · have h' : (unitTs K e
            ((Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K))).symm
              ((Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K)))
                (Sum.inl v)))).angle (x : K) ∈
            arc (cellLo K e M κ m
              ((Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K))).symm
                ((Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K)))
                  (Sum.inl v))))
              (cellHi K e M κ m
              ((Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K))).symm
                ((Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K)))
                  (Sum.inl v)))) :=
          h ((Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K)))
            (Sum.inl v))
        rw [Equiv.symm_apply_apply] at h'
        exact h'
      · have h' : (unitTs K e
            ((Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K))).symm
              ((Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K)))
                (Sum.inr l)))).angle (x : K) ∈
            arc (cellLo K e M κ m
              ((Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K))).symm
                ((Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K)))
                  (Sum.inr l))))
              (cellHi K e M κ m
              ((Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K))).symm
                ((Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K)))
                  (Sum.inr l)))) :=
          h ((Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K)))
            (Sum.inr l))
        rw [Equiv.symm_apply_apply] at h'
        exact h'
    · rintro ⟨hc, hr⟩ j
      show (unitTs K e
          ((Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K))).symm
            j)).angle (x : K) ∈
        arc (cellLo K e M κ m
          ((Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K))).symm j))
          (cellHi K e M κ m
          ((Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K))).symm j))
      rcases (Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K))).symm j
        with v | l
      · exact hc v
      · exact hr l
  have h3 : ∀ l : Fin (rank K), ((radChar K e l).angle (x : K) ∈
        arc ((m l : ℝ) / ((M : ℝ) * e)) (((m l : ℝ) + 1) / ((M : ℝ) * e)) ↔
      unitCoord K (x : K) l ∈ Set.Ico ((m l : ℝ) / M) (((m l : ℝ) + 1) / M)) :=
    fun l => radChar_angle_mem_iff he hM l (x : K) (m l) (hw l)
  rw [mixedEmbedding_mem_polarCell_iff hxK, h1, h2]
  constructor
  · rintro ⟨hs, hc, hr⟩
    exact ⟨⟨by simpa using hpos, by simpa using hle⟩, hs, hc, fun l => (h3 l).1 (hr l)⟩
  · rintro ⟨-, hs, hc, hu⟩
    exact ⟨hs, hc, fun l => (h3 l).2 (hu l)⟩

lemma weight_eq {Λ : ℝ} {p q q' r : Prop} {d1 d1' : Decidable p} {d2 : Decidable q}
    {d3 : Decidable q'} {d4 : Decidable r} (h : (q ∧ q') ↔ r) :
    Λ * @ite ℝ p d1 1 0 * @ite ℝ q d2 1 0 * @ite ℝ q' d3 1 0 =
      Λ * @ite ℝ p d1' 1 0 * @ite ℝ r d4 1 0 := by
  by_cases hp : p <;> by_cases hq : q <;> by_cases hq' : q' <;> by_cases hr : r <;>
    simp_all

end families

/-! ## The level theorem -/

section level

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The weight `Λ^a(x) · 1[x ≡ c mod q] · 1[x ∈ polarCell K M 0 (X N(a)) sg κ m]`. -/
noncomputable def cellW {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) (c : ι → ℤ) (M : ℕ)
    (sg : {w : InfinitePlace K // IsReal w} → ℤˣ)
    (κ : {w : InfinitePlace K // IsComplex w} → ℤ) (m : Fin (rank K) → ℤ) (X : ℝ)
    (x : 𝓞 K) : ℝ :=
  vonMangoldtA a x * (if x - pt β c ∈ Ideal.span {(q : 𝓞 K)} * a then 1 else 0) *
    (if mixedEmbedding K (x : K) ∈ polarCell K M 0 (X * (Ideal.absNorm a : ℝ)) sg κ m
      then 1 else 0)

/-- The cell sum at level `X`, over the fundamental finset. -/
noncomputable def cellT {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) (c : ι → ℤ) (M : ℕ)
    (sg : {w : InfinitePlace K // IsReal w} → ℤˣ)
    (κ : {w : InfinitePlace K // IsComplex w} → ℤ) (m : Fin (rank K) → ℤ) (X : ℝ) : ℝ :=
  ∑ x ∈ fundP a (unitExp_box K q) M m X, cellW β q c M sg κ m X x

end level

/-- **The cell sum at one level.** With `e = unitExp_box K q`, `ε = 4/(N_F δ²)`,
`Mn = 2^{-r₁} cellMain`, `L = M^{-r₂} (M e)^{-r}` and the Hecke error `E`:
`(1−ε)^d T ≤ (1+η/2)^d L Mn + E`, `(1−η)^d L Mn − E ≤ T + ε G`, `(1−ε)^d G ≤ Mn + E`. -/
theorem cell_level (hH : HeckePrimeSumError)
    (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (a : Ideal (𝓞 K)) (ha : a ≠ ⊥) (β : Basis ι ℤ a) (A B : ℝ) (hA : 1 < A) (hB : 0 < B) :
    ∃ C X₀ : ℝ, 0 ≤ C ∧ ∀ X : ℝ, X₀ ≤ X → 0 ≤ X → ∀ q : ℕ, 1 ≤ q →
      (q : ℝ) ≤ Real.log X ^ B →
      ∀ M : ℕ, 0 < M → ∀ NF : ℕ, 0 < NF →
        (nrRealPlaces K : ℝ) + (NF : ℝ) * unitCharBound K ≤ Real.log X ^ B →
      ∀ δ η : ℝ, 0 < δ → 4 / ((NF : ℝ) * δ ^ 2) ≤ 1 →
        δ * ((M : ℝ) * (unitExp_box K q : ℕ)) ≤ η → η ≤ 1 →
      ∀ (c : ι → ℤ) (sg : {w : InfinitePlace K // IsReal w} → ℤˣ)
        (κ : {w : InfinitePlace K // IsComplex w} → ℤ) (m : Fin (rank K) → ℤ),
      ∃ G : ℝ, 0 ≤ G ∧
        (1 - 4 / ((NF : ℝ) * δ ^ 2)) ^ dT K * cellT β q c M sg κ m X ≤
          (1 + η / 2) ^ dT K * cellL K (unitExp_box K q) M *
              ((1 / 2 : ℝ) ^ dR_box K * cellMain β q c (unitTransversal K (unitExp_box K q)) X) +
            C * ((unitTransversal K (unitExp_box K q)).card : ℝ) * (NF : ℝ) ^ dT K * X *
              Real.log X ^ (-A) ∧
        (1 - η) ^ dT K * cellL K (unitExp_box K q) M *
              ((1 / 2 : ℝ) ^ dR_box K * cellMain β q c (unitTransversal K (unitExp_box K q)) X) -
            C * ((unitTransversal K (unitExp_box K q)).card : ℝ) * (NF : ℝ) ^ dT K * X *
              Real.log X ^ (-A) ≤
          cellT β q c M sg κ m X + 4 / ((NF : ℝ) * δ ^ 2) * G ∧
        (1 - 4 / ((NF : ℝ) * δ ^ 2)) ^ dT K * G ≤
          (1 / 2 : ℝ) ^ dR_box K * cellMain β q c (unitTransversal K (unitExp_box K q)) X +
            C * ((unitTransversal K (unitExp_box K q)).card : ℝ) * (NF : ℝ) ^ dT K * X *
              Real.log X ^ (-A) := by
  obtain ⟨C, X₀, hC, h⟩ := signed_sharp_cell_sum hH K a ha β A B hA hB
  refine ⟨C, X₀, hC, fun X hX hX0 q hq hqB M hM NF hNF hsize δ η hδ hε hδη hη c sg κ m => ?_⟩
  have he : 0 < unitExp_box K q := unitExp_pos K hq
  have hNs : (∑ j, (unitU K j).size) + (NF : ℝ) * ∑ j, (unitT K (unitExp_box K q) j).size ≤
      Real.log X ^ B := by
    rw [sum_size_unitU]
    refine le_trans ?_ hsize
    have h1 := sum_size_unitT_le (K := K) he
    have h2 : (0 : ℝ) ≤ NF := Nat.cast_nonneg _
    have h3 := mul_le_mul_of_nonneg_left h1 h2
    linarith
  have hsgF : ∀ j, sgF K sg j = 1 ∨ sgF K sg j = -1 := by
    intro j
    unfold sgF
    rcases Int.units_eq_one_or
      (sg ((Fintype.equivFin {w : InfinitePlace K // IsReal w}).symm j)) with h1 | h1
    · left; rw [h1]; rfl
    · right; rw [h1]; rfl
  obtain ⟨k1, k2, k3⟩ := h X hX q hq hqB (unitPowSubgroup K (unitExp_box K q))
    (unitTransversal K (unitExp_box K q)) (isUnitTransversal_unitPow K he) (unitPow_congr K q) c
    (dR_box K) (dT K) (unitU K) (unitT K (unitExp_box K q))
    (fun j h hh => unitU_trivial (even_unitExp K q) j h hh)
    (fun j h hh => unitT_trivial he j h hh)
    (fun j x hx => unitU_eval_sign j x hx)
    (fun As mm hh => unit_family_independent he As mm hh) NF hNF hNs
    (fundP a (unitExp_box K q) M m X) (fundP_hP1 ha he M m X) (fundP_hP2 ha he M m X)
    (sgF K sg) hsgF δ hδ hε
    (cellSm K (unitExp_box K q) M κ m δ) (cellS K (unitExp_box K q) M κ m)
    (cellSp K (unitExp_box K q) M κ m δ)
    (fun j => measurableSet_closedBall_circle _ _)
    (fun j => measurableSet_closedBall_circle _ _)
    (fun j => chordNbhd_arc_inner hδ _ _) (fun j => chordNbhd_arc_outer δ _ _)
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = ∑ x ∈ fundP a (unitExp_box K q) M m X,
      signW β q c (unitU K) (sgF K sg) x := ⟨_, rfl⟩
  rw [← hG] at k2 k3
  have hG0 : 0 ≤ G := by
    rw [hG]
    exact Finset.sum_nonneg fun x _ => signW_nonneg β q c _ _ x
  have hT' : ∀ f : 𝓞 K → ℝ,
      (∀ x ∈ fundP a (unitExp_box K q) M m X, f x = cellW β q c M sg κ m X x) →
      ∑ x ∈ fundP a (unitExp_box K q) M m X, f x = cellT β q c M sg κ m X := by
    intro f hf
    unfold cellT
    exact Finset.sum_congr rfl hf
  have hpt : ∀ (D : ∀ x : 𝓞 K, Decidable
      (∀ j, (unitT K (unitExp_box K q) j).angle (x : K) ∈ cellS K (unitExp_box K q) M κ m j)),
      ∀ x ∈ fundP a (unitExp_box K q) M m X,
      signW β q c (unitU K) (sgF K sg) x *
        @ite ℝ (∀ j, (unitT K (unitExp_box K q) j).angle (x : K) ∈
          cellS K (unitExp_box K q) M κ m j) (D x) 1 0 = cellW β q c M sg κ m X x := by
    intro D x hx
    unfold signW cellW
    exact weight_eq (fundP_cond_iff ha he hM hX0 sg κ m hx)
  have hT'' : ∀ (D : ∀ x : 𝓞 K, Decidable
      (∀ j, (unitT K (unitExp_box K q) j).angle (x : K) ∈ cellS K (unitExp_box K q) M κ m j)),
      ∑ x ∈ fundP a (unitExp_box K q) M m X, signW β q c (unitU K) (sgF K sg) x *
        @ite ℝ (∀ j, (unitT K (unitExp_box K q) j).angle (x : K) ∈
          cellS K (unitExp_box K q) M κ m j) (D x) 1 0 = cellT β q c M sg κ m X :=
    fun D => hT' _ (hpt D)
  rw [hT''] at k1 k2
  have hMn0 : 0 ≤ (1 / 2 : ℝ) ^ dR_box K *
      cellMain β q c (unitTransversal K (unitExp_box K q)) X :=
    mul_nonneg (by positivity) (cellMain_nonneg β q c _ hX0)
  have hP := mul_le_mul_of_nonneg_right (prod_cellSp_le (K := K) he hM hδ hδη κ m) hMn0
  have hQ := mul_le_mul_of_nonneg_right (prod_cellSm_ge (K := K) he hM hδ hδη hη κ m) hMn0
  exact ⟨G, hG0, by linarith, by linarith, k3⟩

end ManinKP.Kai
