module

public import Mathproof.Manin72Full.Kai.BoxFourierCell
public import Mathproof.Manin72Full.Kai.BoxMainHecke

@[expose] public section

/-! # F8: one polar cell, from `HeckePrimeSumError` (assembly, no geometry)

* `sum_cellCoeff_heckeMain`: the main term of F5's `smooth_cell_heckeSum_error` for the class
  indicator `Φ = classInd q c`, when no nonzero combination `Σ m_j T_j` is of norm type:
  `(∏_j μ(S_j)) · cellMain`, `cellMain = #R · [c generates a/qa] / #genGrid · X / h_K`.
* `smooth_cell_sum`: the element form. For an `H`-fundamental finite set `P` of the nonzero
  `x ∈ a` with `N((x)/a) ≤ X`,
  `Σ_{x ∈ P, x ≡ c} Λ^a(x) ∏_j fejerSmooth N S_j (angle_j x) = (∏ μ(S_j)) · cellMain + O(…)`.
* `sharp_cell_sum`: the sandwich for sharp cells `1[angle_j x ∈ S_j ∀ j]`, between the smooth
  sums for a chord-`δ`-enlargement `S⁺` and a chord-`δ`-shrinking `S⁻`, with `ε = 4/(N δ²)`.
-/

namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField Module Finset NumberField.InfinitePlace MeasureTheory AddCircle

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma qPeriodic_classInd (q : ℕ) (c : ι → ℤ) : QPeriodic q (classInd q c) := by
  intro v w
  unfold classInd
  refine if_congr (forall_congr' fun i => ?_) rfl rfl
  have h : (v + (q : ℤ) • w) i - c i = (v i - c i) + (q : ℤ) * w i := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [h]
  exact dvd_add_left (dvd_mul_right _ _)

lemma norm_classInd_le (q : ℕ) (c : ι → ℤ) (v : ι → ℤ) : ‖classInd q c v‖ ≤ 1 := by
  unfold classInd
  split_ifs <;> simp

/-- The norm exponent of a norm-type infinity type is unique. -/
lemma InfType.isNormType_unique {T : InfType K} {t t' : ℝ} (h : T.IsNormType t)
    (h' : T.IsNormType t') : t = t' := by
  obtain ⟨w⟩ : Nonempty (InfinitePlace K) := inferInstance
  have h1 := (h w).1
  have h2 := (h' w).1
  have hm : (mult w : ℝ) ≠ 0 := by exact_mod_cast (mult_pos (w := w)).ne'
  rw [h1] at h2
  exact mul_right_cancel₀ hm h2

/-- A norm-type character with `t = 0` is trivial on `K^×`. -/
theorem InfType.eval_eq_one_of_isNormType_zero {T : InfType K} (hT : T.IsNormType 0) (x : K)
    (hx : x ≠ 0) : T.eval x = 1 := by
  unfold InfType.eval
  refine Finset.prod_eq_one fun w _ => ?_
  obtain ⟨ht, hre, hcx⟩ := hT w
  have h0 : w.embedding x ≠ 0 := (map_ne_zero _).2 hx
  have ht0 : T.t w = 0 := by rw [ht, zero_mul]
  have e2 : Complex.exp (Complex.I * ((T.t w * Real.log ‖w.embedding x‖ : ℝ) : ℂ)) = 1 := by
    rw [ht0, zero_mul]; simp
  rw [e2, mul_one]
  rcases NumberField.InfinitePlace.isReal_or_isComplex w with hw | hw
  · obtain ⟨m, hm⟩ := hre hw
    have hconj : (starRingEnd ℂ) (w.embedding x) = w.embedding x := by
      rw [← NumberField.ComplexEmbedding.conjugate_coe_eq,
        NumberField.ComplexEmbedding.isReal_iff.1 (NumberField.InfinitePlace.isReal_iff.1 hw)]
    have hzz : w.embedding x * w.embedding x = ((‖w.embedding x‖ : ℝ) : ℂ) ^ 2 := by
      have h := Complex.mul_conj (w.embedding x)
      rw [hconj, Complex.normSq_eq_norm_sq] at h
      rw [h]; push_cast; ring
    have hn0 : ((‖w.embedding x‖ : ℝ) : ℂ) ^ 2 ≠ 0 :=
      pow_ne_zero _ (by exact_mod_cast norm_ne_zero_iff.2 h0)
    have hz : (w.embedding x / ((‖w.embedding x‖ : ℝ) : ℂ)) ^ (2 : ℤ) = 1 := by
      rw [zpow_ofNat, div_pow, sq (w.embedding x), hzz, div_self hn0]
    rw [hm, ← two_mul, zpow_mul, hz, one_zpow]
  · rw [hcx hw, zpow_zero]

theorem heckeMain_of_isNormType_zero {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ)
    (Φ : (ι → ℤ) → ℂ) {T : InfType K} (hT : T.IsNormType 0) (X : ℝ) :
    heckeMain β q Φ T X = genAvg β q Φ * (X : ℂ) / (classNumber K : ℂ) := by
  have hex : ∃ t : ℝ, T.IsNormType t := ⟨0, hT⟩
  have hc : hex.choose = 0 := InfType.isNormType_unique hex.choose_spec hT
  unfold heckeMain
  rw [dif_pos hex, hc]
  simp

theorem heckeMain_of_not_normType_box {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ)
    (Φ : (ι → ℤ) → ℂ) {T : InfType K} (hT : ¬ ∃ t : ℝ, T.IsNormType t) (X : ℝ) :
    heckeMain β q Φ T X = 0 := by
  unfold heckeMain
  rw [dif_neg hT]

lemma InfType.lin_zero_isNormType {d : ℕ} (T : Fin d → InfType K) :
    (InfType.lin T 0).IsNormType 0 := by
  intro w
  refine ⟨?_, fun _ => ?_, fun _ => ?_⟩
  · show ∑ j, (((0 : Fin d → ℤ) j : ℤ) : ℝ) * (T j).t w = 0 * (mult w : ℝ)
    simp
  · show Even (∑ j, (0 : Fin d → ℤ) j * (T j).k w)
    simp
  · show ∑ j, (0 : Fin d → ℤ) j * (T j).k w = 0
    simp

lemma BoxGlue.sum_diag_const (N : ℕ) (z : ℂ) :
    ∑ p ∈ Finset.range N ×ˢ Finset.range N, (if ((p.1 : ℤ) - p.2 = 0) then z else 0) =
      N * z := by
  rw [Finset.sum_product]
  have h : ∀ i ∈ Finset.range N,
      ∑ k ∈ Finset.range N, (if ((i : ℤ) - k = 0) then z else 0) = z := by
    intro i hi
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk
      rw [if_neg]
      intro h
      exact hk (by omega)
    · intro h
      exact absurd hi h
  rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

open Classical in
/-- The main term of one cell at norm level `X`:
`#R · [c generates a/qa] / #genGrid · X / h_K`. -/
noncomputable def cellMain {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) (c : ι → ℤ)
    (R : Finset (𝓞 K)ˣ) (X : ℝ) : ℝ :=
  (R.card : ℝ) *
    (if Ideal.span {pt β c} ⊔ Ideal.span {(q : 𝓞 K)} * a = a then 1 else 0) /
    ((genGrid β q).card : ℝ) * X / (classNumber K : ℝ)

lemma cellMain_nonneg {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) (c : ι → ℤ)
    (R : Finset (𝓞 K)ˣ) {X : ℝ} (hX : 0 ≤ X) : 0 ≤ cellMain β q c R X := by
  unfold cellMain
  have h : (0 : ℝ) ≤
      (if Ideal.span {pt β c} ⊔ Ideal.span {(q : 𝓞 K)} * a = a then (1 : ℝ) else 0) := by
    split_ifs <;> norm_num
  positivity

open Classical in
/-- **Main term of a smooth cell.** If no nonzero `Σ m_j T_j` is of norm type, only the diagonal
frequencies contribute, and the main term is `(∏ μ(S_j)) · cellMain`. -/
theorem sum_cellCoeff_heckeMain {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) {q : ℕ} (hq : 1 ≤ q)
    (c : ι → ℤ) (R : Finset (𝓞 K)ˣ) {d : ℕ} (T : Fin d → InfType K)
    (hind : ∀ m : Fin d → ℤ, (∃ t : ℝ, (InfType.lin T m).IsNormType t) → m = 0)
    {N : ℕ} (hN : 0 < N) (S : Fin d → Set UnitAddCircle) (X : ℝ) :
    ∑ f ∈ cellIdx d N, cellCoeff N S f *
        heckeMain β q (unitAvg β R (classInd q c) (InfType.lin T (cellFreq f)))
          (InfType.lin T (cellFreq f)) X =
      (((∏ j, (haarAddCircle : Measure UnitAddCircle).real (S j)) * cellMain β q c R X : ℝ) : ℂ) := by
  have hM : (R.card : ℂ) *
        (if Ideal.span {pt β c} ⊔ Ideal.span {(q : 𝓞 K)} * a = a then 1 else 0) /
        ((genGrid β q).card : ℂ) * (X : ℂ) / (classNumber K : ℂ) =
      ((cellMain β q c R X : ℝ) : ℂ) := by
    unfold cellMain
    split_ifs <;> push_cast <;> ring
  have hterm : ∀ f ∈ cellIdx d N, cellCoeff N S f *
        heckeMain β q (unitAvg β R (classInd q c) (InfType.lin T (cellFreq f)))
          (InfType.lin T (cellFreq f)) X =
      (∏ j, (if (((f j).1 : ℤ) - (f j).2 = 0) then fejerCoeff N (S j) 0 else 0)) *
        ((cellMain β q c R X : ℝ) : ℂ) := by
    intro f _
    by_cases hf : cellFreq f = 0
    · have hall : ∀ j, ((f j).1 : ℤ) - (f j).2 = 0 := fun j => congrFun hf j
      have hnt : (InfType.lin T (cellFreq f)).IsNormType 0 := by
        rw [hf]; exact InfType.lin_zero_isNormType T
      have hev : ∑ η ∈ R, (InfType.lin T (cellFreq f)).eval ((η : 𝓞 K) : K) = (R.card : ℂ) := by
        rw [Finset.sum_congr rfl fun η _ =>
          InfType.eval_eq_one_of_isNormType_zero hnt _ (BoxFourier.unit_coe_ne_zero η)]
        simp
      have hc : cellCoeff N S f =
          ∏ j, (if (((f j).1 : ℤ) - (f j).2 = 0) then fejerCoeff N (S j) 0 else 0) := by
        unfold cellCoeff
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [if_pos (hall j)]
        exact congrArg _ (congrFun hf j)
      rw [heckeMain_of_isNormType_zero β q _ hnt X, genAvg_unitAvg_classInd β hq c R, hev, hc,
        ← hM]
    · have hno : ¬ ∃ t : ℝ, (InfType.lin T (cellFreq f)).IsNormType t := fun h => hf (hind _ h)
      obtain ⟨j, hj⟩ : ∃ j, ¬ (((f j).1 : ℤ) - (f j).2 = 0) := by
        by_contra hcon
        push_neg at hcon
        exact hf (funext hcon)
      rw [heckeMain_of_not_normType_box β q _ hno X, mul_zero,
        Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj), zero_mul]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  unfold cellIdx
  rw [← Finset.prod_univ_sum
    (f := fun (j : Fin d) (p : ℕ × ℕ) =>
      if ((p.1 : ℤ) - p.2 = 0) then fejerCoeff N (S j) 0 else 0),
    Complex.ofReal_mul, Complex.ofReal_prod]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [BoxGlue.sum_diag_const, fejerCoeff_zero, ← mul_assoc, mul_inv_cancel₀ hN0, one_mul]

open Classical in
/-- **One smooth cell, element form.** `P` is any finite `H`-fundamental set of the nonzero
`x ∈ a` with `N((x)/a) ≤ X`. -/
theorem smooth_cell_sum (hH : HeckePrimeSumError)
    (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (a : Ideal (𝓞 K)) (ha : a ≠ ⊥) (β : Basis ι ℤ a) (A B : ℝ) (hA : 1 < A) (hB : 0 < B) :
    ∃ C X₀ : ℝ, 0 ≤ C ∧ ∀ X : ℝ, X₀ ≤ X → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ (H : Subgroup (𝓞 K)ˣ) (R : Finset (𝓞 K)ˣ), IsUnitTransversal H R →
      (∀ h : (𝓞 K)ˣ, h ∈ H → ∃ y : 𝓞 K, (h : 𝓞 K) = 1 + (q : ℤ) • y) →
      ∀ (c : ι → ℤ) (d : ℕ) (T : Fin d → InfType K),
        (∀ j, ∀ h : (𝓞 K)ˣ, h ∈ H → (T j).eval ((h : 𝓞 K) : K) = 1) →
        (∀ m : Fin d → ℤ, (∃ t : ℝ, (InfType.lin T m).IsNormType t) → m = 0) →
      ∀ N : ℕ, 0 < N → (N : ℝ) * ∑ j, (T j).size ≤ Real.log X ^ B →
      ∀ P : Finset (𝓞 K),
        (∀ x ∈ P, x ∈ a ∧ x ≠ 0 ∧ idealOf a x ∈ idealsUpTo K X) →
        (∀ x : 𝓞 K, x ∈ a → x ≠ 0 → idealOf a x ∈ idealsUpTo K X →
          ∃! h : (𝓞 K)ˣ, h ∈ H ∧ (h : 𝓞 K) * x ∈ P) →
      ∀ S : Fin d → Set UnitAddCircle,
        |∑ x ∈ P, vonMangoldtA a x *
            ((if x - pt β c ∈ Ideal.span {(q : 𝓞 K)} * a then 1 else 0) *
              ∏ j, fejerSmooth N (S j) ((T j).angle (x : K))) -
          (∏ j, (haarAddCircle : Measure UnitAddCircle).real (S j)) * cellMain β q c R X| ≤
          C * (R.card : ℝ) * (N : ℝ) ^ d * X * Real.log X ^ (-A) := by
  obtain ⟨C, X₀, hC, h⟩ := smooth_cell_heckeSum_error hH K a ha β A B hA hB
  refine ⟨C, X₀, hC, fun X hX q hq hqB H R hR hHq c d T hT hind N hN hNs P hP1 hP2 S => ?_⟩
  have hΦ : QPeriodic q (classInd q c) := qPeriodic_classInd q c
  have hb := h X hX q hq hqB H R hR hHq (classInd q c) hΦ (norm_classInd_le q c) d T hT N S hNs
  have hF : ∀ h : (𝓞 K)ˣ, h ∈ H → ∀ y : 𝓞 K, y ∈ a → y ≠ 0 →
      (fun x : 𝓞 K => resPart β (classInd q c) x *
        ∏ j, (fejerSmooth N (S j) ((T j).angle (x : K)) : ℂ)) ((h : 𝓞 K) * y) =
      (fun x : 𝓞 K => resPart β (classInd q c) x *
        ∏ j, (fejerSmooth N (S j) ((T j).angle (x : K)) : ℂ)) y := by
    intro h hh y hy hy0
    obtain ⟨y', hy'⟩ := hHq h hh
    have e1 : (h : 𝓞 K) * y = y + (q : ℤ) • (y' * y) := by
      rw [hy', add_mul, one_mul, smul_mul_assoc]
    have e2 : ((((h : 𝓞 K) * y : 𝓞 K)) : K) = ((h : 𝓞 K) : K) * (y : K) := map_mul _ _ _
    have e3 : ∀ j, (T j).angle ((((h : 𝓞 K) * y : 𝓞 K)) : K) = (T j).angle (y : K) := fun j => by
      unfold InfType.angle
      rw [e2, (T j).eval_mul _ _ (BoxFourier.unit_coe_ne_zero h)
        (RingOfIntegers.coe_ne_zero_iff.2 hy0), hT j h hh, one_mul]
    have e4 : resPart β (classInd q c) ((h : 𝓞 K) * y) = resPart β (classInd q c) y := by
      rw [e1, BoxFourier.resPart_add_zsmul β hΦ hy (a.mul_mem_left _ hy)]
    show resPart β (classInd q c) ((h : 𝓞 K) * y) *
        ∏ j, (fejerSmooth N (S j) ((T j).angle ((((h : 𝓞 K) * y : 𝓞 K)) : K)) : ℂ) =
      resPart β (classInd q c) y * ∏ j, (fejerSmooth N (S j) ((T j).angle (y : K)) : ℂ)
    rw [e4]
    exact congrArg _ (Finset.prod_congr rfl fun j _ => by rw [e3 j])
  have h1 : ∑ x ∈ P, (vonMangoldtA a x : ℂ) * (resPart β (classInd q c) x *
        ∏ j, (fejerSmooth N (S j) ((T j).angle (x : K)) : ℂ)) =
      ((∑ x ∈ P, vonMangoldtA a x *
            ((if x - pt β c ∈ Ideal.span {(q : 𝓞 K)} * a then 1 else 0) *
              ∏ j, fejerSmooth N (S j) ((T j).angle (x : K))) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [classInd_resPart β q c (hP1 x hx).1]
    split_ifs <;> simp
  rw [← sum_fundamental_eq_orbit ha hR X P hP1 hP2 _ hF, h1,
    sum_cellCoeff_heckeMain β hq c R T hind hN S X, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs] at hb
  exact hb

/-! ## Sharp cells -/

/-- `S'` contains the open chord-`δ`-neighbourhood of `S`. -/
def ChordNbhd (δ : ℝ) (S S' : Set UnitAddCircle) : Prop :=
  ∀ θ ∈ S, ∀ u : UnitAddCircle, ‖(fourier 1 (θ - u) : ℂ) - 1‖ < δ → u ∈ S'

lemma chordNbhd_univ (δ : ℝ) (S : Set UnitAddCircle) : ChordNbhd δ S Set.univ :=
  fun _ _ _ _ => Set.mem_univ _

lemma prod_fejerSmooth_ge {d : ℕ} {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ)
    (hε : 4 / ((N : ℝ) * δ ^ 2) ≤ 1) {S S' : Fin d → Set UnitAddCircle}
    (hS' : ∀ j, MeasurableSet (S' j)) (hnb : ∀ j, ChordNbhd δ (S j) (S' j))
    (θ : Fin d → UnitAddCircle) (hθ : ∀ j, θ j ∈ S j) :
    (1 - 4 / ((N : ℝ) * δ ^ 2)) ^ d ≤ ∏ j, fejerSmooth N (S' j) (θ j) := by
  have h0 : (0 : ℝ) ≤ 1 - 4 / ((N : ℝ) * δ ^ 2) := by linarith
  have h := Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin d)))
    (f := fun _ => 1 - 4 / ((N : ℝ) * δ ^ 2)) (g := fun j => fejerSmooth N (S' j) (θ j))
    (fun _ _ => h0)
    (fun j _ => one_sub_le_fejerSmooth N hN (hS' j) (θ j) hδ (hnb j (θ j) (hθ j)))
  simpa using h

lemma prod_fejerSmooth_le_one {d : ℕ} {N : ℕ} (hN : 0 < N) (S : Fin d → Set UnitAddCircle)
    (θ : Fin d → UnitAddCircle) : ∏ j, fejerSmooth N (S j) (θ j) ≤ 1 :=
  (Finset.prod_le_prod₀ (fun j _ => fejerSmooth_nonneg N (S j) (θ j))
    (fun j _ => fejerSmooth_le_one N hN (S j) (θ j))).trans (le_of_eq Finset.prod_const_one)

lemma prod_fejerSmooth_nonneg {d : ℕ} (N : ℕ) (S : Fin d → Set UnitAddCircle)
    (θ : Fin d → UnitAddCircle) : 0 ≤ ∏ j, fejerSmooth N (S j) (θ j) :=
  Finset.prod_nonneg fun j _ => fejerSmooth_nonneg N (S j) (θ j)

lemma prod_fejerSmooth_le {d : ℕ} {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ)
    {S S' : Fin d → Set UnitAddCircle}
    (hS : ∀ j, MeasurableSet (S j)) (hnb : ∀ j, ChordNbhd δ (S j) (S' j))
    (θ : Fin d → UnitAddCircle) (hθ : ¬ ∀ j, θ j ∈ S' j) :
    ∏ j, fejerSmooth N (S j) (θ j) ≤ 4 / ((N : ℝ) * δ ^ 2) := by
  classical
  push_neg at hθ
  obtain ⟨j0, hj0⟩ := hθ
  have hfar : ∀ u ∈ S j0, δ ≤ ‖(fourier 1 (θ j0 - u) : ℂ) - 1‖ := by
    intro u hu
    by_contra hlt
    push_neg at hlt
    refine hj0 (hnb j0 u hu (θ j0) ?_)
    rw [norm_fourier_sub_one, norm_sub_rev, ← norm_fourier_sub_one]
    exact hlt
  have h1 : fejerSmooth N (S j0) (θ j0) ≤ 4 / ((N : ℝ) * δ ^ 2) :=
    fejerSmooth_le_of_far N hN (hS j0) (θ j0) hδ hfar
  have h2 : ∏ j ∈ (Finset.univ : Finset (Fin d)).erase j0, fejerSmooth N (S j) (θ j) ≤ 1 :=
    (Finset.prod_le_prod₀ (fun j _ => fejerSmooth_nonneg N (S j) (θ j))
      (fun j _ => fejerSmooth_le_one N hN (S j) (θ j))).trans (le_of_eq Finset.prod_const_one)
  have h3 : 0 ≤ ∏ j ∈ (Finset.univ : Finset (Fin d)).erase j0, fejerSmooth N (S j) (θ j) :=
    Finset.prod_nonneg fun j _ => fejerSmooth_nonneg N (S j) (θ j)
  rw [← Finset.mul_prod_erase Finset.univ (fun j => fejerSmooth N (S j) (θ j))
    (Finset.mem_univ j0)]
  calc fejerSmooth N (S j0) (θ j0) *
        ∏ j ∈ (Finset.univ : Finset (Fin d)).erase j0, fejerSmooth N (S j) (θ j)
      ≤ 4 / ((N : ℝ) * δ ^ 2) * 1 :=
        mul_le_mul h1 h2 h3 (le_trans (fejerSmooth_nonneg N (S j0) (θ j0)) h1)
    _ = 4 / ((N : ℝ) * δ ^ 2) := mul_one _

open Classical in
/-- Sharp `≤` smooth of the enlargement, up to `(1−ε)^d`. -/
lemma sum_sharp_le_smooth {α : Type*} (P : Finset α) (W : α → ℝ) (hW : ∀ x ∈ P, 0 ≤ W x)
    {d : ℕ} (θ : α → Fin d → UnitAddCircle) {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ)
    (hε : 4 / ((N : ℝ) * δ ^ 2) ≤ 1) {S S' : Fin d → Set UnitAddCircle}
    (hS' : ∀ j, MeasurableSet (S' j)) (hnb : ∀ j, ChordNbhd δ (S j) (S' j)) :
    (1 - 4 / ((N : ℝ) * δ ^ 2)) ^ d *
        ∑ x ∈ P, W x * (if ∀ j, θ x j ∈ S j then 1 else 0) ≤
      ∑ x ∈ P, W x * ∏ j, fejerSmooth N (S' j) (θ x j) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  by_cases h : ∀ j, θ x j ∈ S j
  · rw [if_pos h, mul_one, mul_comm]
    exact mul_le_mul_of_nonneg_left (prod_fejerSmooth_ge hN hδ hε hS' hnb (θ x) h) (hW x hx)
  · rw [if_neg h, mul_zero, mul_zero]
    exact mul_nonneg (hW x hx) (prod_fejerSmooth_nonneg N S' (θ x))

open Classical in
/-- Smooth of the shrinking `≤` sharp, up to `ε Σ W`. -/
lemma sum_smooth_le_sharp {α : Type*} (P : Finset α) (W : α → ℝ) (hW : ∀ x ∈ P, 0 ≤ W x)
    {d : ℕ} (θ : α → Fin d → UnitAddCircle) {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ)
    {S S' : Fin d → Set UnitAddCircle}
    (hS : ∀ j, MeasurableSet (S j)) (hnb : ∀ j, ChordNbhd δ (S j) (S' j)) :
    ∑ x ∈ P, W x * ∏ j, fejerSmooth N (S j) (θ x j) ≤
      ∑ x ∈ P, W x * (if ∀ j, θ x j ∈ S' j then 1 else 0) +
        4 / ((N : ℝ) * δ ^ 2) * ∑ x ∈ P, W x := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x hx => ?_
  have hε0 : 0 ≤ 4 / ((N : ℝ) * δ ^ 2) := by positivity
  by_cases h : ∀ j, θ x j ∈ S' j
  · rw [if_pos h, mul_one]
    have h1 := mul_le_mul_of_nonneg_left (prod_fejerSmooth_le_one hN S (θ x)) (hW x hx)
    have h2 := mul_nonneg hε0 (hW x hx)
    linarith
  · rw [if_neg h, mul_zero, zero_add, mul_comm]
    exact mul_le_mul_of_nonneg_right (prod_fejerSmooth_le hN hδ hS hnb (θ x) h) (hW x hx)

open Classical in
/-- **One sharp polar cell.** With `ε = 4/(N δ²) ≤ 1`, `E = C · #R · N^d · X (log X)^{-A}`,
`M = cellMain β q c R X`, `W(x) = Λ^a(x) 1[x ≡ c]`, and measurable `S⁻, S⁺` such that `S`
contains the chord-`δ`-neighbourhood of `S⁻` and `S⁺` that of `S`:

* `(1−ε)^d Σ_{x ∈ P} W(x) 1[angle x ∈ S] ≤ (∏ μ(S⁺_j)) M + E`,
* `(∏ μ(S⁻_j)) M − E ≤ Σ_{x ∈ P} W(x) 1[angle x ∈ S] + ε Σ_{x ∈ P} W(x)`,
* `(1−ε)^d Σ_{x ∈ P} W(x) ≤ M + E`. -/
theorem sharp_cell_sum (hH : HeckePrimeSumError)
    (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (a : Ideal (𝓞 K)) (ha : a ≠ ⊥) (β : Basis ι ℤ a) (A B : ℝ) (hA : 1 < A) (hB : 0 < B) :
    ∃ C X₀ : ℝ, 0 ≤ C ∧ ∀ X : ℝ, X₀ ≤ X → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ (H : Subgroup (𝓞 K)ˣ) (R : Finset (𝓞 K)ˣ), IsUnitTransversal H R →
      (∀ h : (𝓞 K)ˣ, h ∈ H → ∃ y : 𝓞 K, (h : 𝓞 K) = 1 + (q : ℤ) • y) →
      ∀ (c : ι → ℤ) (d : ℕ) (T : Fin d → InfType K),
        (∀ j, ∀ h : (𝓞 K)ˣ, h ∈ H → (T j).eval ((h : 𝓞 K) : K) = 1) →
        (∀ m : Fin d → ℤ, (∃ t : ℝ, (InfType.lin T m).IsNormType t) → m = 0) →
      ∀ N : ℕ, 0 < N → (N : ℝ) * ∑ j, (T j).size ≤ Real.log X ^ B →
      ∀ P : Finset (𝓞 K),
        (∀ x ∈ P, x ∈ a ∧ x ≠ 0 ∧ idealOf a x ∈ idealsUpTo K X) →
        (∀ x : 𝓞 K, x ∈ a → x ≠ 0 → idealOf a x ∈ idealsUpTo K X →
          ∃! h : (𝓞 K)ˣ, h ∈ H ∧ (h : 𝓞 K) * x ∈ P) →
      ∀ (δ : ℝ), 0 < δ → 4 / ((N : ℝ) * δ ^ 2) ≤ 1 →
      ∀ (Sm S Sp : Fin d → Set UnitAddCircle),
        (∀ j, MeasurableSet (Sm j)) → (∀ j, MeasurableSet (Sp j)) →
        (∀ j, ChordNbhd δ (Sm j) (S j)) → (∀ j, ChordNbhd δ (S j) (Sp j)) →
        (1 - 4 / ((N : ℝ) * δ ^ 2)) ^ d *
            ∑ x ∈ P, vonMangoldtA a x *
              (if x - pt β c ∈ Ideal.span {(q : 𝓞 K)} * a then 1 else 0) *
              (if ∀ j, (T j).angle (x : K) ∈ S j then 1 else 0) ≤
          (∏ j, (haarAddCircle : Measure UnitAddCircle).real (Sp j)) * cellMain β q c R X +
            C * (R.card : ℝ) * (N : ℝ) ^ d * X * Real.log X ^ (-A) ∧
        (∏ j, (haarAddCircle : Measure UnitAddCircle).real (Sm j)) * cellMain β q c R X -
            C * (R.card : ℝ) * (N : ℝ) ^ d * X * Real.log X ^ (-A) ≤
          ∑ x ∈ P, vonMangoldtA a x *
              (if x - pt β c ∈ Ideal.span {(q : 𝓞 K)} * a then 1 else 0) *
              (if ∀ j, (T j).angle (x : K) ∈ S j then 1 else 0) +
            4 / ((N : ℝ) * δ ^ 2) * ∑ x ∈ P, vonMangoldtA a x *
              (if x - pt β c ∈ Ideal.span {(q : 𝓞 K)} * a then 1 else 0) ∧
        (1 - 4 / ((N : ℝ) * δ ^ 2)) ^ d *
            ∑ x ∈ P, vonMangoldtA a x *
              (if x - pt β c ∈ Ideal.span {(q : 𝓞 K)} * a then 1 else 0) ≤
          cellMain β q c R X + C * (R.card : ℝ) * (N : ℝ) ^ d * X * Real.log X ^ (-A) := by
  obtain ⟨C, X₀, hC, h⟩ := smooth_cell_sum hH K a ha β A B hA hB
  refine ⟨C, X₀, hC, fun X hX q hq hqB H R hR hHq c d T hT hind N hN hNs P hP1 hP2 δ hδ hε
    Sm S Sp hSm hSp hnbm hnbp => ?_⟩
  have hsm := fun S' => h X hX q hq hqB H R hR hHq c d T hT hind N hN hNs P hP1 hP2 S'
  have hW : ∀ x ∈ P, 0 ≤ vonMangoldtA a x *
      (if x - pt β c ∈ Ideal.span {(q : 𝓞 K)} * a then (1 : ℝ) else 0) := fun x _ => by
    have := vonMangoldtA_nonneg a x
    split_ifs <;> simp [this]
  have hre : ∀ S' : Fin d → Set UnitAddCircle,
      ∑ x ∈ P, vonMangoldtA a x *
          ((if x - pt β c ∈ Ideal.span {(q : 𝓞 K)} * a then 1 else 0) *
            ∏ j, fejerSmooth N (S' j) ((T j).angle (x : K))) =
      ∑ x ∈ P, vonMangoldtA a x *
          (if x - pt β c ∈ Ideal.span {(q : 𝓞 K)} * a then 1 else 0) *
          ∏ j, fejerSmooth N (S' j) ((T j).angle (x : K)) :=
    fun S' => Finset.sum_congr rfl fun x _ => (mul_assoc _ _ _).symm
  have hU := sum_sharp_le_smooth P _ hW (fun x j => (T j).angle (x : K)) hN hδ hε hSp hnbp
  have hL := sum_smooth_le_sharp P _ hW (fun x j => (T j).angle (x : K)) hN hδ hSm hnbm
  have hT' := sum_sharp_le_smooth P _ hW (fun x j => (T j).angle (x : K)) hN hδ hε
    (S := fun _ => Set.univ) (S' := fun _ => Set.univ) (fun _ => MeasurableSet.univ)
    (fun _ => chordNbhd_univ δ _)
  have hp := abs_le.1 (hsm Sp)
  have hm := abs_le.1 (hsm Sm)
  have hu := abs_le.1 (hsm fun _ => Set.univ)
  rw [hre] at hp hm hu
  have huniv : (∏ _j : Fin d, (haarAddCircle : Measure UnitAddCircle).real Set.univ) = 1 := by
    simp
  rw [huniv, one_mul] at hu
  have hT'' : (1 - 4 / ((N : ℝ) * δ ^ 2)) ^ d *
      ∑ x ∈ P, vonMangoldtA a x *
        (if x - pt β c ∈ Ideal.span {(q : 𝓞 K)} * a then 1 else 0) ≤
      ∑ x ∈ P, vonMangoldtA a x *
          (if x - pt β c ∈ Ideal.span {(q : 𝓞 K)} * a then 1 else 0) *
          ∏ j : Fin d, fejerSmooth N (Set.univ) ((T j).angle (x : K)) := by
    refine le_trans (le_of_eq ?_) hT'
    congr 1
    exact Finset.sum_congr rfl fun x _ => by simp
  refine ⟨?_, ?_, ?_⟩
  · linarith [hp.2]
  · linarith [hm.1]
  · linarith [hu.2]

end ManinKP.Kai
