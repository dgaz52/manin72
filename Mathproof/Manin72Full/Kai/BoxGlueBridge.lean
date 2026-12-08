module

public import Mathlib
public import Mathproof.Manin72Full.Kai.BoxGlueUnits
public import Mathproof.Manin72Full.Kai.BoxGluePolar

@[expose] public section

/-! # F10: field elements in a polar cell, in terms of the unit characters

For `a : K`, `a ≠ 0`, membership of `mixedEmbedding K a` in `polarCell K M Y₁ Y₂ sg κ m` is
expressed through the characters fed to `signed_sharp_cell_sum`:

* the window `Y₁ < |N a| ≤ Y₂`;
* `(kType K w).eval a = sg w` at the real places (`kType_eval_eq_sign_iff`);
* `(angType K w).angle a ∈ arc (κ w / M) ((κ w + 1) / M)` at the complex places;
* `unitCoord K a l ∈ [m l / M, (m l + 1) / M)`, which, on the fundamental range
  `unitCoord K a l ∈ [m l / M, m l / M + e)`, is the same as
  `(radChar K e l).angle a ∈ arc (m l / (M e)) ((m l + 1) / (M e))` (`radChar_angle_mem_iff`).
-/

namespace ManinKP.Kai

open NumberField NumberField.Units NumberField.InfinitePlace NumberField.mixedEmbedding Finset
open NumberField.Units.dirichletUnitTheorem Module
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

/-- The angle of the radial character is the unit coordinate divided by `e`. -/
theorem radChar_angle {e : ℕ} (he : 0 < e) (l : Fin (rank K)) (a : K) :
    (radChar K e l).angle a = ((unitCoord K a l / e : ℝ) : UnitAddCircle) := by
  have he' : (e : ℝ) ≠ 0 := by exact_mod_cast he.ne'
  show angOf ((radType K (fun i => if i = l then 2 * Real.pi / e else 0)).eval a) = _
  rw [radType_eval, angOf_exp, radLog_eq_sum_coord, Finset.sum_eq_single l]
  · rw [if_pos rfl]
    congr 1
    field_simp
  · intro l' _ hl'
    rw [if_neg hl', mul_zero]
  · intro hc; exact absurd (Finset.mem_univ l) hc

/-- On the fundamental range, the radial angular window is the unit-coordinate window. -/
theorem radChar_angle_mem_iff {e M : ℕ} (he : 0 < e) (hM : 0 < M) (l : Fin (rank K)) (a : K)
    (k : ℤ) (hfund : unitCoord K a l ∈ Set.Ico ((k : ℝ) / M) ((k : ℝ) / M + e)) :
    (radChar K e l).angle a ∈
        arc ((k : ℝ) / ((M : ℝ) * e)) (((k : ℝ) + 1) / ((M : ℝ) * e)) ↔
      unitCoord K a l ∈ Set.Ico ((k : ℝ) / M) (((k : ℝ) + 1) / M) := by
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have e1 : (k : ℝ) / ((M : ℝ) * e) = (k : ℝ) / M / e := by field_simp
  have e2 : ((k : ℝ) + 1) / ((M : ℝ) * e) = ((k : ℝ) + 1) / M / e := by field_simp
  rw [radChar_angle he, e1, e2]
  constructor
  · rintro ⟨t, ht, htu⟩
    have h0 : (((unitCoord K a l / e - t : ℝ)) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub]
      show ((unitCoord K a l / e : ℝ) : UnitAddCircle) - (fun t : ℝ => (t : UnitAddCircle)) t = 0
      rw [htu, sub_self]
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff _).1 h0
    rw [zsmul_eq_mul, mul_one] at hn
    have hu1 : (k : ℝ) / M / e ≤ unitCoord K a l / e := div_le_div_of_nonneg_right hfund.1 he'.le
    have hu2 : unitCoord K a l / e < (k : ℝ) / M / e + 1 := by
      have := div_lt_div_of_pos_right hfund.2 he'
      rwa [add_div, div_self he'.ne'] at this
    have ht2 : t < (k : ℝ) / M / e + 1 := by
      have h1 : ((k : ℝ) + 1) / M / e = (k : ℝ) / M / e + 1 / M / e := by ring
      have h2 : 1 / (M : ℝ) / e ≤ 1 := by
        rw [div_div, div_le_one (by positivity)]
        have : (1 : ℝ) ≤ e := by exact_mod_cast he
        nlinarith
      linarith [ht.2]
    have hn0 : n = 0 := by
      have h1 : ((n : ℤ) : ℝ) < 1 := by rw [hn]; linarith [ht.1]
      have h2 : (-1 : ℝ) < ((n : ℤ) : ℝ) := by rw [hn]; linarith
      have h3 : n < 1 := by exact_mod_cast h1
      have h4 : -1 < n := by exact_mod_cast h2
      omega
    rw [hn0, Int.cast_zero] at hn
    have htt : unitCoord K a l / e = t := by linarith
    rw [← htt] at ht
    constructor
    · have := ht.1
      rwa [div_le_div_iff_of_pos_right he'] at this
    · have := ht.2
      rwa [div_lt_div_iff_of_pos_right he'] at this
  · intro hu
    exact ⟨unitCoord K a l / e, ⟨div_le_div_of_nonneg_right hu.1 he'.le,
      div_lt_div_of_pos_right hu.2 he'⟩, rfl⟩

/-- The sign condition at a real place, through `kType`. -/
theorem kType_eval_eq_sign_iff (w : {w : InfinitePlace K // IsReal w}) {a : K} (ha : a ≠ 0)
    (s : ℤˣ) :
    (kType K w.1).eval a = (((s : ℤ) : ℂ)) ↔
      0 < (((s : ℤ) : ℝ)) * (mixedEmbedding K a).1 w := by
  have hr : (((mixedEmbedding K a).1 w : ℝ) : ℂ) = w.1.embedding a :=
    embedding_of_isReal_apply w.2 a
  have h0 : w.1.embedding a ≠ 0 := (map_ne_zero _).2 ha
  rw [kType_eval, ← hr] at *
  set r : ℝ := (mixedEmbedding K a).1 w with hrdef
  have hr0 : r ≠ 0 := by exact_mod_cast h0
  have hrc : (r : ℂ) ≠ 0 := h0
  rw [Complex.norm_real, Real.norm_eq_abs]
  have hneq : (1 : ℂ) ≠ -1 := by norm_num
  rcases lt_or_gt_of_ne hr0 with h | h
  · have e : (r : ℂ) / ((|r| : ℝ) : ℂ) = -1 := by
      rw [abs_of_neg h]; push_cast; field_simp
    rw [e]
    rcases Int.units_eq_one_or s with hs | hs
    · rw [hs]
      simp only [Units.val_one, Int.cast_one, one_mul]
      exact ⟨fun h' => absurd h'.symm hneq, fun h' => absurd h' (not_lt.2 h.le)⟩
    · rw [hs]
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
      exact ⟨fun _ => by linarith, fun _ => trivial⟩
  · have e : (r : ℂ) / ((|r| : ℝ) : ℂ) = 1 := by
      rw [abs_of_pos h]; field_simp
    rw [e]
    rcases Int.units_eq_one_or s with hs | hs
    · rw [hs]
      simp only [Units.val_one, Int.cast_one, one_mul]
      exact ⟨fun _ => h, fun _ => trivial⟩
    · rw [hs]
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
      exact ⟨fun h' => absurd h' hneq, fun h' => absurd h' (by linarith)⟩

/-- **Field elements in a polar cell.** -/
theorem mixedEmbedding_mem_polarCell_iff {M : ℕ} {Y₁ Y₂ : ℝ}
    {sg : {w : InfinitePlace K // IsReal w} → ℤˣ}
    {κ : {w : InfinitePlace K // IsComplex w} → ℤ} {m : Fin (rank K) → ℤ} {a : K} (ha : a ≠ 0) :
    mixedEmbedding K a ∈ polarCell K M Y₁ Y₂ sg κ m ↔
      (Y₁ < |Algebra.norm ℚ a| ∧ |Algebra.norm ℚ a| ≤ Y₂) ∧
      (∀ w : {w : InfinitePlace K // IsReal w}, (kType K w.1).eval a = (((sg w : ℤ) : ℂ))) ∧
      (∀ w : {w : InfinitePlace K // IsComplex w},
        (angType K w.1).angle a ∈ arc ((κ w : ℝ) / M) (((κ w : ℝ) + 1) / M)) ∧
      ∀ l, unitCoord K a l ∈ Set.Ico ((m l : ℝ) / M) (((m l : ℝ) + 1) / M) := by
  rw [mem_polarCell, norm_eq_norm]
  simp only [angE_mixedEmbedding ha, ucE_mixedEmbedding ha, kType_eval_eq_sign_iff _ ha]

end ManinKP.Kai
