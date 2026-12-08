module

public import Mathproof.Manin72Full.Kai.BoxGlueCell

@[expose] public section

/-! # F10: cells with exact sign detection

`smooth_cell_sum` / `sharp_cell_sum` (F8) need `hind`, which fails for characters of finite order
(signs at real places). Here the sign pattern is detected exactly:
`1[λ_{U_j}(x) = s_j ∀ j] = ∏_j (1 + s_j λ_{U_j}(x))/2` for characters `U_j` with values `±1`.

* `detector_cell_sum`: element form of `detector_heckeSum_error` for a real-valued finite
  character combination `g`, with main term `(Σ_{norm-type k} c_k) · cellMain`.
* `signed_smooth_cell_sum`, `signed_sharp_cell_sum`: the analogues of F8's theorems with the
  extra factor `1[signs]` and main term `2^{-d'} (∏ μ(S_j)) cellMain`.
-/

namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField Module Finset NumberField.InfinitePlace MeasureTheory AddCircle

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

open Classical in
/-- Element form of the detector bound, for the class indicator and a real-valued finite
character combination `g`. Only the norm-type members (`s0`) contribute to the main term. -/
theorem detector_cell_sum (hH : HeckePrimeSumError)
    (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (a : Ideal (𝓞 K)) (ha : a ≠ ⊥) (β : Basis ι ℤ a) (A B : ℝ) (hA : 1 < A) (hB : 0 < B) :
    ∃ C X₀ : ℝ, 0 ≤ C ∧ ∀ X : ℝ, X₀ ≤ X → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ (H : Subgroup (𝓞 K)ˣ) (R : Finset (𝓞 K)ˣ), IsUnitTransversal H R →
      (∀ h : (𝓞 K)ˣ, h ∈ H → ∃ y : 𝓞 K, (h : 𝓞 K) = 1 + (q : ℤ) • y) →
      ∀ (c : ι → ℤ) (κ : Type) (s s0 : Finset κ) (Tf : κ → InfType K) (cf : κ → ℂ),
        s0 ⊆ s →
        (∀ k ∈ s, (Tf k).size ≤ Real.log X ^ B) →
        (∀ k ∈ s, ∀ h : (𝓞 K)ˣ, h ∈ H → (Tf k).eval ((h : 𝓞 K) : K) = 1) →
        (∀ k ∈ s0, (Tf k).IsNormType 0) →
        (∀ k ∈ s, k ∉ s0 → ¬ ∃ t : ℝ, (Tf k).IsNormType t) →
      ∀ P : Finset (𝓞 K),
        (∀ x ∈ P, x ∈ a ∧ x ≠ 0 ∧ idealOf a x ∈ idealsUpTo K X) →
        (∀ x : 𝓞 K, x ∈ a → x ≠ 0 → idealOf a x ∈ idealsUpTo K X →
          ∃! h : (𝓞 K)ˣ, h ∈ H ∧ (h : 𝓞 K) * x ∈ P) →
      ∀ g : 𝓞 K → ℝ,
        (∀ x : 𝓞 K, x ≠ 0 → (g x : ℂ) = ∑ k ∈ s, cf k * (Tf k).eval (x : K)) →
        |∑ x ∈ P, vonMangoldtA a x *
            ((if x - pt β c ∈ Ideal.span {(q : 𝓞 K)} * a then 1 else 0) * g x) -
          (∑ k ∈ s0, cf k).re * cellMain β q c R X| ≤
          C * (R.card : ℝ) * (∑ k ∈ s, ‖cf k‖) * X * Real.log X ^ (-A) := by
  obtain ⟨C, X₀, hC, h⟩ := detector_heckeSum_error hH K a ha β A B hA hB
  refine ⟨C, X₀, hC, fun X hX q hq hqB H R hR hHq c κ s s0 Tf cf hs0 hsz htriv hnt hnn
    P hP1 hP2 g hg => ?_⟩
  have hΦ : QPeriodic q (classInd q c) := qPeriodic_classInd q c
  have hb := h X hX q hq hqB H R hR (classInd q c) hΦ (norm_classInd_le q c) κ s Tf cf
    (fun k hk => ⟨hsz k hk, subgroupTwisted_of_eval_one β hΦ hHq (htriv k hk)⟩)
  have hF : ∀ h : (𝓞 K)ˣ, h ∈ H → ∀ y : 𝓞 K, y ∈ a → y ≠ 0 →
      (fun x : 𝓞 K => resPart β (classInd q c) x *
        ∑ k ∈ s, cf k * (Tf k).eval (x : K)) ((h : 𝓞 K) * y) =
      (fun x : 𝓞 K => resPart β (classInd q c) x *
        ∑ k ∈ s, cf k * (Tf k).eval (x : K)) y := by
    intro h hh y hy hy0
    obtain ⟨y', hy'⟩ := hHq h hh
    have e1 : (h : 𝓞 K) * y = y + (q : ℤ) • (y' * y) := by
      rw [hy', add_mul, one_mul, smul_mul_assoc]
    have e2 : ((((h : 𝓞 K) * y : 𝓞 K)) : K) = ((h : 𝓞 K) : K) * (y : K) := map_mul _ _ _
    have e4 : resPart β (classInd q c) ((h : 𝓞 K) * y) = resPart β (classInd q c) y := by
      rw [e1, BoxFourier.resPart_add_zsmul β hΦ hy (a.mul_mem_left _ hy)]
    show resPart β (classInd q c) ((h : 𝓞 K) * y) *
        ∑ k ∈ s, cf k * (Tf k).eval ((((h : 𝓞 K) * y : 𝓞 K)) : K) =
      resPart β (classInd q c) y * ∑ k ∈ s, cf k * (Tf k).eval (y : K)
    rw [e4]
    refine congrArg _ (Finset.sum_congr rfl fun k hk => ?_)
    rw [e2, (Tf k).eval_mul _ _ (BoxFourier.unit_coe_ne_zero h)
      (RingOfIntegers.coe_ne_zero_iff.2 hy0), htriv k hk h hh, one_mul]
  have h1 : ∑ x ∈ P, (vonMangoldtA a x : ℂ) * (resPart β (classInd q c) x *
        ∑ k ∈ s, cf k * (Tf k).eval (x : K)) =
      ((∑ x ∈ P, vonMangoldtA a x *
            ((if x - pt β c ∈ Ideal.span {(q : 𝓞 K)} * a then 1 else 0) * g x) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [classInd_resPart β q c (hP1 x hx).1, ← hg x (hP1 x hx).2.1]
    split_ifs <;> simp
  have hM : (R.card : ℂ) *
        (if Ideal.span {pt β c} ⊔ Ideal.span {(q : 𝓞 K)} * a = a then 1 else 0) /
        ((genGrid β q).card : ℂ) * (X : ℂ) / (classNumber K : ℂ) =
      ((cellMain β q c R X : ℝ) : ℂ) := by
    unfold cellMain
    split_ifs <;> push_cast <;> ring
  have hmain : ∑ k ∈ s, cf k * heckeMain β q (unitAvg β R (classInd q c) (Tf k)) (Tf k) X =
      (∑ k ∈ s0, cf k) * ((cellMain β q c R X : ℝ) : ℂ) := by
    rw [← Finset.sum_subset hs0 (fun k hk hk0 => by
      rw [heckeMain_of_not_normType_box β q _ (hnn k hk hk0) X, mul_zero]), Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hev : ∑ η ∈ R, (Tf k).eval ((η : 𝓞 K) : K) = (R.card : ℂ) := by
      rw [Finset.sum_congr rfl fun η _ =>
        InfType.eval_eq_one_of_isNormType_zero (hnt k hk) _ (BoxFourier.unit_coe_ne_zero η)]
      simp
    rw [heckeMain_of_isNormType_zero β q _ (hnt k hk) X, genAvg_unitAvg_classInd β hq c R, hev,
      hM]
  rw [← sum_fundamental_eq_orbit ha hR X P hP1 hP2 _ hF, h1, hmain] at hb
  refine le_trans ?_ hb
  have hre := Complex.abs_re_le_norm
    (((∑ x ∈ P, vonMangoldtA a x *
        ((if x - pt β c ∈ Ideal.span {(q : 𝓞 K)} * a then 1 else 0) * g x) : ℝ) : ℂ) -
      (∑ k ∈ s0, cf k) * ((cellMain β q c R X : ℝ) : ℂ))
  rw [Complex.sub_re, Complex.ofReal_re, Complex.re_mul_ofReal] at hre
  exact hre

/-- The diagonal coefficients of the Fejér product sum to `∏ μ(S_j)`. -/
lemma sum_diag_cellCoeff {d : ℕ} {N : ℕ} (hN : 0 < N) (S : Fin d → Set UnitAddCircle) :
    ∑ f ∈ (cellIdx d N).filter (fun f => cellFreq f = 0), cellCoeff N S f =
      ((∏ j, (haarAddCircle : Measure UnitAddCircle).real (S j) : ℝ) : ℂ) := by
  classical
  rw [Finset.sum_filter]
  have hterm : ∀ f : Fin d → ℕ × ℕ, (if cellFreq f = 0 then cellCoeff N S f else 0) =
      ∏ j, (if (((f j).1 : ℤ) - (f j).2 = 0) then fejerCoeff N (S j) 0 else 0) := by
    intro f
    by_cases hf : cellFreq f = 0
    · have hall : ∀ j, ((f j).1 : ℤ) - (f j).2 = 0 := fun j => congrFun hf j
      rw [if_pos hf]
      unfold cellCoeff
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [if_pos (hall j)]
      exact congrArg _ (congrFun hf j)
    · obtain ⟨j, hj⟩ : ∃ j, ¬ (((f j).1 : ℤ) - (f j).2 = 0) := by
        by_contra hcon
        push_neg at hcon
        exact hf (funext hcon)
      rw [if_neg hf, Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)]
  rw [Finset.sum_congr rfl fun f _ => hterm f]
  unfold cellIdx
  rw [← Finset.prod_univ_sum
    (f := fun (j : Fin d) (p : ℕ × ℕ) =>
      if ((p.1 : ℤ) - p.2 = 0) then fejerCoeff N (S j) 0 else 0),
    Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [BoxGlue.sum_diag_const, fejerCoeff_zero, ← mul_assoc, mul_inv_cancel₀ hN0, one_mul]

/-- Indicator vector of a finset, as an integer frequency. -/
def indVec {d' : ℕ} (As : Finset (Fin d')) : Fin d' → ℤ := fun j => if j ∈ As then 1 else 0

/-- Exact sign detection: for `z_j, s_j ∈ {±1}`,
`2^{-d'} Σ_A ∏_{j ∈ A} s_j z_j = 1[z = s]`. -/
lemma sum_powerset_sign {d' : ℕ} (z : Fin d' → ℂ) (sg : Fin d' → ℤ)
    (hz : ∀ j, z j = 1 ∨ z j = -1) (hsg : ∀ j, sg j = 1 ∨ sg j = -1) :
    ∑ As ∈ (Finset.univ : Finset (Fin d')).powerset,
        (1 / 2 : ℂ) ^ d' * (∏ j ∈ As, (sg j : ℂ)) * ∏ j ∈ As, z j =
      if ∀ j, z j = (sg j : ℂ) then 1 else 0 := by
  have h1 : ∑ As ∈ (Finset.univ : Finset (Fin d')).powerset,
        (1 / 2 : ℂ) ^ d' * (∏ j ∈ As, (sg j : ℂ)) * ∏ j ∈ As, z j =
      (1 / 2 : ℂ) ^ d' * ∏ j, ((sg j : ℂ) * z j + 1) := by
    rw [Finset.prod_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun As _ => ?_
    rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, mul_assoc]
  rw [h1]
  split_ifs with h
  · have h2 : ∀ j, (sg j : ℂ) * z j + 1 = 2 := by
      intro j
      rw [h j]
      rcases hsg j with e | e <;> rw [e] <;> push_cast <;> ring
    rw [Finset.prod_congr rfl fun j _ => h2 j, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← mul_pow]
    norm_num
  · push_neg at h
    obtain ⟨j, hj⟩ := h
    have h2 : (sg j : ℂ) * z j + 1 = 0 := by
      rcases hsg j with e | e <;> rcases hz j with e' | e'
      · exact absurd (by rw [e', e]; norm_num) hj
      · rw [e, e']; norm_num
      · rw [e, e']; norm_num
      · exact absurd (by rw [e', e]; norm_num) hj
    rw [Finset.prod_eq_zero (Finset.mem_univ j) h2, mul_zero]

lemma InfType.eval_lin_indVec {d' : ℕ} (U : Fin d' → InfType K) (As : Finset (Fin d')) (x : K)
    (hx : x ≠ 0) : (InfType.lin U (indVec As)).eval x = ∏ j ∈ As, (U j).eval x := by
  classical
  rw [InfType.eval_lin U _ x hx]
  have h : ∀ j, (U j).eval x ^ indVec As j = if j ∈ As then (U j).eval x else 1 := by
    intro j
    unfold indVec
    split_ifs <;> simp
  rw [Finset.prod_congr rfl fun j _ => h j, Finset.prod_ite_mem, Finset.univ_inter]

lemma InfType.size_lin_indVec_le {d' : ℕ} (U : Fin d' → InfType K) (As : Finset (Fin d')) :
    (InfType.lin U (indVec As)).size ≤ ∑ j, (U j).size := by
  refine (InfType.size_lin_le U _).trans (Finset.sum_le_sum fun j _ => ?_)
  have h : |((indVec As j : ℤ) : ℝ)| ≤ 1 := by
    unfold indVec
    split_ifs <;> simp
  calc |((indVec As j : ℤ) : ℝ)| * (U j).size ≤ 1 * (U j).size :=
        mul_le_mul_of_nonneg_right h (U j).size_nonneg
    _ = (U j).size := one_mul _

lemma InfType.size_lin_cellFreq_le {d : ℕ} (T : Fin d → InfType K) {N : ℕ}
    {f : Fin d → ℕ × ℕ} (hf : f ∈ cellIdx d N) :
    (InfType.lin T (cellFreq f)).size ≤ (N : ℝ) * ∑ j, (T j).size := by
  refine (InfType.size_lin_le T (cellFreq f)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (T j).size_nonneg
  have hfj := Finset.mem_product.1 (Fintype.mem_piFinset.1 hf j)
  have h1 : (f j).1 < N := Finset.mem_range.1 hfj.1
  have h2 : (f j).2 < N := Finset.mem_range.1 hfj.2
  have h3 : |(((f j).1 : ℤ) - (f j).2)| ≤ (N : ℤ) := by
    rw [abs_le]; constructor <;> omega
  have : ((|(((f j).1 : ℤ) - (f j).2)| : ℤ) : ℝ) ≤ ((N : ℤ) : ℝ) := by exact_mod_cast h3
  simpa [cellFreq] using this

open Classical in
/-- **One smooth cell with exact signs, element form.** `U_j` are `±1`-valued characters
(signs), `T_j` the Fejér-detected ones; the only norm-type combination
`Σ_{j ∈ A} U_j + Σ m_j T_j` is the trivial one. -/
theorem signed_smooth_cell_sum (hH : HeckePrimeSumError)
    (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (a : Ideal (𝓞 K)) (ha : a ≠ ⊥) (β : Basis ι ℤ a) (A B : ℝ) (hA : 1 < A) (hB : 0 < B) :
    ∃ C X₀ : ℝ, 0 ≤ C ∧ ∀ X : ℝ, X₀ ≤ X → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ (H : Subgroup (𝓞 K)ˣ) (R : Finset (𝓞 K)ˣ), IsUnitTransversal H R →
      (∀ h : (𝓞 K)ˣ, h ∈ H → ∃ y : 𝓞 K, (h : 𝓞 K) = 1 + (q : ℤ) • y) →
      ∀ (c : ι → ℤ) (d' d : ℕ) (U : Fin d' → InfType K) (T : Fin d → InfType K),
        (∀ j, ∀ h : (𝓞 K)ˣ, h ∈ H → (U j).eval ((h : 𝓞 K) : K) = 1) →
        (∀ j, ∀ h : (𝓞 K)ˣ, h ∈ H → (T j).eval ((h : 𝓞 K) : K) = 1) →
        (∀ j, ∀ x : K, x ≠ 0 → (U j).eval x = 1 ∨ (U j).eval x = -1) →
        (∀ (As : Finset (Fin d')) (m : Fin d → ℤ),
          (∃ t : ℝ, ((InfType.lin U (indVec As)).add (InfType.lin T m)).IsNormType t) →
            As = ∅ ∧ m = 0) →
      ∀ N : ℕ, 0 < N →
        (∑ j, (U j).size) + (N : ℝ) * ∑ j, (T j).size ≤ Real.log X ^ B →
      ∀ P : Finset (𝓞 K),
        (∀ x ∈ P, x ∈ a ∧ x ≠ 0 ∧ idealOf a x ∈ idealsUpTo K X) →
        (∀ x : 𝓞 K, x ∈ a → x ≠ 0 → idealOf a x ∈ idealsUpTo K X →
          ∃! h : (𝓞 K)ˣ, h ∈ H ∧ (h : 𝓞 K) * x ∈ P) →
      ∀ (sg : Fin d' → ℤ), (∀ j, sg j = 1 ∨ sg j = -1) →
      ∀ S : Fin d → Set UnitAddCircle,
        |∑ x ∈ P, vonMangoldtA a x *
            ((if x - pt β c ∈ Ideal.span {(q : 𝓞 K)} * a then 1 else 0) *
              ((if ∀ j, (U j).eval (x : K) = (sg j : ℂ) then 1 else 0) *
                ∏ j, fejerSmooth N (S j) ((T j).angle (x : K)))) -
          (1 / 2 : ℝ) ^ d' * (∏ j, (haarAddCircle : Measure UnitAddCircle).real (S j)) *
            cellMain β q c R X| ≤
          C * (R.card : ℝ) * (N : ℝ) ^ d * X * Real.log X ^ (-A) := by
  obtain ⟨C, X₀, hC, h⟩ := detector_cell_sum hH K a ha β A B hA hB
  refine ⟨C, max X₀ 1, hC, fun X hX q hq hqB H R hR hHq c d' d U T hU hT hU2 hind N hN hNs
    P hP1 hP2 sg hsg S => ?_⟩
  have hX0 : X₀ ≤ X := le_trans (le_max_left _ _) hX
  have hX1 : (1 : ℝ) ≤ X := le_trans (le_max_right _ _) hX
  have hlog : 0 ≤ Real.log X := Real.log_nonneg hX1
  let Tf : Finset (Fin d') × (Fin d → ℕ × ℕ) → InfType K :=
    fun k => (InfType.lin U (indVec k.1)).add (InfType.lin T (cellFreq k.2))
  let cf : Finset (Fin d') × (Fin d → ℕ × ℕ) → ℂ :=
    fun k => (1 / 2 : ℂ) ^ d' * (∏ j ∈ k.1, (sg j : ℂ)) * cellCoeff N S k.2
  let s : Finset (Finset (Fin d') × (Fin d → ℕ × ℕ)) :=
    (Finset.univ : Finset (Fin d')).powerset ×ˢ cellIdx d N
  let s0 : Finset (Finset (Fin d') × (Fin d → ℕ × ℕ)) :=
    ({∅} : Finset (Finset (Fin d'))) ×ˢ (cellIdx d N).filter (fun f => cellFreq f = 0)
  have hs0 : s0 ⊆ s := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_product.1 hk
    exact Finset.mem_product.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ _),
      (Finset.mem_filter.1 hk2).1⟩
  have hUs : 0 ≤ ∑ j, (U j).size := Finset.sum_nonneg fun j _ => (U j).size_nonneg
  have hTs : 0 ≤ (N : ℝ) * ∑ j, (T j).size :=
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun j _ => (T j).size_nonneg)
  have hsz : ∀ k ∈ s, (Tf k).size ≤ Real.log X ^ B := by
    intro k hk
    have hk2 := (Finset.mem_product.1 hk).2
    exact ((InfType.size_add_le _ _).trans
      (add_le_add (InfType.size_lin_indVec_le U k.1) (InfType.size_lin_cellFreq_le T hk2))).trans
      hNs
  have hsgn : ∀ j, (sg j : ℂ) ≠ 0 := by
    intro j
    rcases hsg j with e | e <;> rw [e] <;> norm_num
  have htriv : ∀ k ∈ s, ∀ h : (𝓞 K)ˣ, h ∈ H → (Tf k).eval ((h : 𝓞 K) : K) = 1 := by
    intro k _ h hh
    show ((InfType.lin U (indVec k.1)).add (InfType.lin T (cellFreq k.2))).eval _ = 1
    rw [InfType.eval_add _ _ _ (BoxFourier.unit_coe_ne_zero h),
      InfType.eval_lin U _ _ (BoxFourier.unit_coe_ne_zero h),
      InfType.eval_lin T _ _ (BoxFourier.unit_coe_ne_zero h),
      Finset.prod_eq_one fun j _ => by rw [hU j h hh, one_zpow],
      Finset.prod_eq_one fun j _ => by rw [hT j h hh, one_zpow], one_mul]
  have hnt : ∀ k ∈ s0, (Tf k).IsNormType 0 := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_product.1 hk
    have e1 : k.1 = ∅ := Finset.mem_singleton.1 hk1
    have e2 : cellFreq k.2 = 0 := (Finset.mem_filter.1 hk2).2
    intro w
    refine ⟨?_, fun _ => ?_, fun _ => ?_⟩
    · show (∑ j, ((indVec k.1 j : ℤ) : ℝ) * (U j).t w) +
          ∑ j, ((cellFreq k.2 j : ℤ) : ℝ) * (T j).t w = 0 * (mult w : ℝ)
      rw [e1, e2]
      simp [indVec]
    · show Even ((∑ j, indVec k.1 j * (U j).k w) + ∑ j, cellFreq k.2 j * (T j).k w)
      rw [e1, e2]
      simp [indVec]
    · show (∑ j, indVec k.1 j * (U j).k w) + ∑ j, cellFreq k.2 j * (T j).k w = 0
      rw [e1, e2]
      simp [indVec]
  have hnn : ∀ k ∈ s, k ∉ s0 → ¬ ∃ t : ℝ, (Tf k).IsNormType t := by
    intro k hk hk0 hex
    obtain ⟨e1, e2⟩ := hind k.1 (cellFreq k.2) hex
    exact hk0 (Finset.mem_product.2 ⟨Finset.mem_singleton.2 e1,
      Finset.mem_filter.2 ⟨(Finset.mem_product.1 hk).2, e2⟩⟩)
  have hg : ∀ x : 𝓞 K, x ≠ 0 →
      (((if ∀ j, (U j).eval (x : K) = (sg j : ℂ) then (1 : ℝ) else 0) *
          ∏ j, fejerSmooth N (S j) ((T j).angle (x : K)) : ℝ) : ℂ) =
        ∑ k ∈ s, cf k * (Tf k).eval (x : K) := by
    intro x hx0
    have hxK : (x : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 hx0
    show _ = ∑ k ∈ (Finset.univ : Finset (Fin d')).powerset ×ˢ cellIdx d N,
      (1 / 2 : ℂ) ^ d' * (∏ j ∈ k.1, (sg j : ℂ)) * cellCoeff N S k.2 *
        ((InfType.lin U (indVec k.1)).add (InfType.lin T (cellFreq k.2))).eval (x : K)
    rw [Finset.sum_product]
    have hterm : ∀ As ∈ (Finset.univ : Finset (Fin d')).powerset, ∀ f ∈ cellIdx d N,
        (1 / 2 : ℂ) ^ d' * (∏ j ∈ As, (sg j : ℂ)) * cellCoeff N S f *
          ((InfType.lin U (indVec As)).add (InfType.lin T (cellFreq f))).eval (x : K) =
        ((1 / 2 : ℂ) ^ d' * (∏ j ∈ As, (sg j : ℂ)) * ∏ j ∈ As, (U j).eval (x : K)) *
          (cellCoeff N S f * (InfType.lin T (cellFreq f)).eval (x : K)) := by
      intro As _ f _
      rw [InfType.eval_add _ _ _ hxK, InfType.eval_lin_indVec U As _ hxK]
      ring
    rw [Finset.sum_congr rfl fun As hAs => Finset.sum_congr rfl fun f hf => hterm As hAs f hf]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, ← prod_fejerSmooth_eval T N S (x : K) hxK,
      sum_powerset_sign (fun j => (U j).eval (x : K)) sg (fun j => hU2 j _ hxK) hsg]
    push_cast
    split_ifs <;> simp
  have hb := h X hX0 q hq hqB H R hR hHq c _ s s0 Tf cf hs0 hsz htriv hnt hnn P hP1 hP2
    (fun x => (if ∀ j, (U j).eval (x : K) = (sg j : ℂ) then (1 : ℝ) else 0) *
          ∏ j, fejerSmooth N (S j) ((T j).angle (x : K))) hg
  have hmainc : ∑ k ∈ s0, cf k =
      (((1 / 2 : ℝ) ^ d' * ∏ j, (haarAddCircle : Measure UnitAddCircle).real (S j) : ℝ) : ℂ) := by
    show ∑ k ∈ ({∅} : Finset (Finset (Fin d'))) ×ˢ
        (cellIdx d N).filter (fun f => cellFreq f = 0),
      (1 / 2 : ℂ) ^ d' * (∏ j ∈ k.1, (sg j : ℂ)) * cellCoeff N S k.2 = _
    rw [Finset.sum_product, Finset.sum_singleton]
    simp_rw [Finset.prod_empty, mul_one]
    rw [← Finset.mul_sum, sum_diag_cellCoeff hN S]
    push_cast
    ring
  have hmass : ∑ k ∈ s, ‖cf k‖ ≤ (N : ℝ) ^ d := by
    show ∑ k ∈ (Finset.univ : Finset (Fin d')).powerset ×ˢ cellIdx d N,
      ‖(1 / 2 : ℂ) ^ d' * (∏ j ∈ k.1, (sg j : ℂ)) * cellCoeff N S k.2‖ ≤ _
    rw [Finset.sum_product]
    have hn : ∀ As : Finset (Fin d'), ∀ f : Fin d → ℕ × ℕ,
        ‖(1 / 2 : ℂ) ^ d' * (∏ j ∈ As, (sg j : ℂ)) * cellCoeff N S f‖ =
          (1 / 2 : ℝ) ^ d' * ‖cellCoeff N S f‖ := by
      intro As f
      have hp : ‖∏ j ∈ As, (sg j : ℂ)‖ = 1 := by
        rw [norm_prod]
        refine Finset.prod_eq_one fun j _ => ?_
        rcases hsg j with e | e <;> rw [e] <;> simp
      rw [norm_mul, norm_mul, hp, mul_one, norm_pow]
      norm_num
    simp_rw [hn, ← Finset.mul_sum]
    rw [Finset.sum_const, Finset.card_powerset, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h2 : (((2 ^ d' : ℕ) : ℝ)) * ((1 / 2 : ℝ) ^ d') = 1 := by
      push_cast
      rw [← mul_pow]
      norm_num
    calc (1 / 2 : ℝ) ^ d' * (((2 ^ d' : ℕ) : ℝ) * ∑ f ∈ cellIdx d N, ‖cellCoeff N S f‖)
        = ∑ f ∈ cellIdx d N, ‖cellCoeff N S f‖ := by
          rw [← mul_assoc, mul_comm ((1 / 2 : ℝ) ^ d'), h2, one_mul]
      _ ≤ (N : ℝ) ^ d := sum_norm_cellCoeff_le N S
  rw [hmainc, Complex.ofReal_re] at hb
  refine hb.trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmass (mul_nonneg hC (Nat.cast_nonneg _)))
      (by linarith))
    (Real.rpow_nonneg hlog _)

open Classical in
/-- The weight `Λ^a(x) · 1[x ≡ c mod q] · 1[λ_{U_j}(x) = s_j ∀ j]`. -/
noncomputable def signW {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) (c : ι → ℤ) {d' : ℕ}
    (U : Fin d' → InfType K) (sg : Fin d' → ℤ) (x : 𝓞 K) : ℝ :=
  vonMangoldtA a x * (if x - pt β c ∈ Ideal.span {(q : 𝓞 K)} * a then 1 else 0) *
    (if ∀ j, (U j).eval (x : K) = (sg j : ℂ) then 1 else 0)

lemma signW_nonneg {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) (c : ι → ℤ) {d' : ℕ}
    (U : Fin d' → InfType K) (sg : Fin d' → ℤ) (x : 𝓞 K) : 0 ≤ signW β q c U sg x := by
  unfold signW
  have := vonMangoldtA_nonneg a x
  split_ifs <;> simp [this]

open Classical in
/-- **One sharp polar cell with exact signs.** With `ε = 4/(N δ²) ≤ 1`,
`E = C · #R · N^d · X (log X)^{-A}`, `M = 2^{-d'} cellMain β q c R X`, `W = signW`:

* `(1−ε)^d Σ_P W · 1[angle ∈ S] ≤ (∏ μ(S⁺_j)) M + E`,
* `(∏ μ(S⁻_j)) M − E ≤ Σ_P W · 1[angle ∈ S] + ε Σ_P W`,
* `(1−ε)^d Σ_P W ≤ M + E`. -/
theorem signed_sharp_cell_sum (hH : HeckePrimeSumError)
    (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (a : Ideal (𝓞 K)) (ha : a ≠ ⊥) (β : Basis ι ℤ a) (A B : ℝ) (hA : 1 < A) (hB : 0 < B) :
    ∃ C X₀ : ℝ, 0 ≤ C ∧ ∀ X : ℝ, X₀ ≤ X → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ (H : Subgroup (𝓞 K)ˣ) (R : Finset (𝓞 K)ˣ), IsUnitTransversal H R →
      (∀ h : (𝓞 K)ˣ, h ∈ H → ∃ y : 𝓞 K, (h : 𝓞 K) = 1 + (q : ℤ) • y) →
      ∀ (c : ι → ℤ) (d' d : ℕ) (U : Fin d' → InfType K) (T : Fin d → InfType K),
        (∀ j, ∀ h : (𝓞 K)ˣ, h ∈ H → (U j).eval ((h : 𝓞 K) : K) = 1) →
        (∀ j, ∀ h : (𝓞 K)ˣ, h ∈ H → (T j).eval ((h : 𝓞 K) : K) = 1) →
        (∀ j, ∀ x : K, x ≠ 0 → (U j).eval x = 1 ∨ (U j).eval x = -1) →
        (∀ (As : Finset (Fin d')) (m : Fin d → ℤ),
          (∃ t : ℝ, ((InfType.lin U (indVec As)).add (InfType.lin T m)).IsNormType t) →
            As = ∅ ∧ m = 0) →
      ∀ N : ℕ, 0 < N →
        (∑ j, (U j).size) + (N : ℝ) * ∑ j, (T j).size ≤ Real.log X ^ B →
      ∀ P : Finset (𝓞 K),
        (∀ x ∈ P, x ∈ a ∧ x ≠ 0 ∧ idealOf a x ∈ idealsUpTo K X) →
        (∀ x : 𝓞 K, x ∈ a → x ≠ 0 → idealOf a x ∈ idealsUpTo K X →
          ∃! h : (𝓞 K)ˣ, h ∈ H ∧ (h : 𝓞 K) * x ∈ P) →
      ∀ (sg : Fin d' → ℤ), (∀ j, sg j = 1 ∨ sg j = -1) →
      ∀ (δ : ℝ), 0 < δ → 4 / ((N : ℝ) * δ ^ 2) ≤ 1 →
      ∀ (Sm S Sp : Fin d → Set UnitAddCircle),
        (∀ j, MeasurableSet (Sm j)) → (∀ j, MeasurableSet (Sp j)) →
        (∀ j, ChordNbhd δ (Sm j) (S j)) → (∀ j, ChordNbhd δ (S j) (Sp j)) →
        (1 - 4 / ((N : ℝ) * δ ^ 2)) ^ d *
            ∑ x ∈ P, signW β q c U sg x *
              (if ∀ j, (T j).angle (x : K) ∈ S j then 1 else 0) ≤
          (∏ j, (haarAddCircle : Measure UnitAddCircle).real (Sp j)) *
              ((1 / 2 : ℝ) ^ d' * cellMain β q c R X) +
            C * (R.card : ℝ) * (N : ℝ) ^ d * X * Real.log X ^ (-A) ∧
        (∏ j, (haarAddCircle : Measure UnitAddCircle).real (Sm j)) *
              ((1 / 2 : ℝ) ^ d' * cellMain β q c R X) -
            C * (R.card : ℝ) * (N : ℝ) ^ d * X * Real.log X ^ (-A) ≤
          ∑ x ∈ P, signW β q c U sg x *
              (if ∀ j, (T j).angle (x : K) ∈ S j then 1 else 0) +
            4 / ((N : ℝ) * δ ^ 2) * ∑ x ∈ P, signW β q c U sg x ∧
        (1 - 4 / ((N : ℝ) * δ ^ 2)) ^ d * ∑ x ∈ P, signW β q c U sg x ≤
          (1 / 2 : ℝ) ^ d' * cellMain β q c R X +
            C * (R.card : ℝ) * (N : ℝ) ^ d * X * Real.log X ^ (-A) := by
  obtain ⟨C, X₀, hC, h⟩ := signed_smooth_cell_sum hH K a ha β A B hA hB
  refine ⟨C, X₀, hC, fun X hX q hq hqB H R hR hHq c d' d U T hU hT hU2 hind N hN hNs P hP1 hP2
    sg hsg δ hδ hε Sm S Sp hSm hSp hnbm hnbp => ?_⟩
  have hsm := fun S' => h X hX q hq hqB H R hR hHq c d' d U T hU hT hU2 hind N hN hNs P hP1 hP2
    sg hsg S'
  have hW : ∀ x ∈ P, 0 ≤ signW β q c U sg x := fun x _ => signW_nonneg β q c U sg x
  have hre : ∀ S' : Fin d → Set UnitAddCircle,
      ∑ x ∈ P, vonMangoldtA a x *
          ((if x - pt β c ∈ Ideal.span {(q : 𝓞 K)} * a then 1 else 0) *
            ((if ∀ j, (U j).eval (x : K) = (sg j : ℂ) then 1 else 0) *
              ∏ j, fejerSmooth N (S' j) ((T j).angle (x : K)))) =
      ∑ x ∈ P, signW β q c U sg x * ∏ j, fejerSmooth N (S' j) ((T j).angle (x : K)) :=
    fun S' => Finset.sum_congr rfl fun x _ => by unfold signW; ring
  have hU' := sum_sharp_le_smooth P _ hW (fun x j => (T j).angle (x : K)) hN hδ hε hSp hnbp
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
  rw [huniv, mul_one] at hu
  have hT'' : (1 - 4 / ((N : ℝ) * δ ^ 2)) ^ d * ∑ x ∈ P, signW β q c U sg x ≤
      ∑ x ∈ P, signW β q c U sg x *
          ∏ j : Fin d, fejerSmooth N (Set.univ) ((T j).angle (x : K)) := by
    refine le_trans (le_of_eq ?_) hT'
    congr 1
    exact Finset.sum_congr rfl fun x _ => by simp
  refine ⟨?_, ?_, ?_⟩
  · linarith [hp.2]
  · linarith [hm.1]
  · linarith [hu.2]

end ManinKP.Kai
