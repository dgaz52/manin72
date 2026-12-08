module

public import Mathlib
public import Mathproof.Manin72Full.Kai.BoxGluePolar
public import Mathproof.Manin72Full.Kai.BoxGlueCell

@[expose] public section

/-! # F10: arcs, chord neighbourhoods and their Haar measure

The sharp cell theorem `signed_sharp_cell_sum` wants, for each angular window `S`, an inner set
`Sm` and an outer set `Sp` with `ChordNbhd δ Sm S` and `ChordNbhd δ S Sp`.  For `S = arc a b`
(the image of `[a, b)`), closed balls about the midpoint do the job:

* `chordNbhd_arc_outer : ChordNbhd δ (arc a b) (closedBall mid ((b - a)/2 + δ/4))`;
* `chordNbhd_arc_inner : ChordNbhd δ (closedBall mid ((b - a)/2 - δ/2)) (arc a b)`;
* `haar_real_closedBall : haar (closedBall x ε) = min 1 (2 ε)`.

The input is Jordan's inequality in the form `4 ‖t‖ ≤ |e(t) − 1|`.
-/

namespace ManinKP.Kai

open MeasureTheory AddCircle

lemma exists_rep (t : UnitAddCircle) :
    ∃ r : ℝ, ((r : ℝ) : UnitAddCircle) = t ∧ |r| = ‖t‖ ∧ |r| ≤ 1 / 2 := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
  refine ⟨x - round x, ?_, ?_, abs_sub_round x⟩
  · rw [AddCircle.coe_sub, sub_eq_self, AddCircle.coe_eq_zero_iff]
    exact ⟨round x, by simp⟩
  · exact (UnitAddCircle.norm_eq).symm

lemma norm_coe_le_abs (x : ℝ) : ‖((x : ℝ) : UnitAddCircle)‖ ≤ |x| := by
  rw [UnitAddCircle.norm_eq]
  have h := round_le x 0
  simpa using h

/-- Jordan's inequality on the circle: the chord is at least four times the arc distance. -/
theorem four_mul_norm_le_chord (t : UnitAddCircle) : 4 * ‖t‖ ≤ ‖(fourier 1 t : ℂ) - 1‖ := by
  obtain ⟨r, hr, hr1, hr2⟩ := exists_rep t
  have key : ∀ s : ℝ, 0 ≤ s → s ≤ 1 / 2 → 2 * s ≤ Real.sin (Real.pi * s) := by
    intro s h0 h1
    have h := Real.mul_le_sin (x := Real.pi * s) (by positivity)
      (by nlinarith [Real.pi_pos])
    have e : 2 / Real.pi * (Real.pi * s) = 2 * s := by
      field_simp
    rw [e] at h
    exact h
  have hsin : 2 * |r| ≤ |Real.sin (Real.pi * r)| := by
    rcases le_total 0 r with h | h
    · rw [abs_of_nonneg h] at hr2 ⊢
      exact (key r h hr2).trans (le_abs_self _)
    · rw [abs_of_nonpos h] at hr2 ⊢
      have h1 := key (-r) (by linarith) hr2
      have e : Real.pi * -r = -(Real.pi * r) := by ring
      rw [e, Real.sin_neg] at h1
      exact h1.trans (neg_le_abs _)
  have hexp : (fourier 1 t : ℂ) = Complex.exp (Complex.I * ((2 * Real.pi * r : ℝ) : ℂ)) := by
    rw [← hr, fourier_coe_apply]
    congr 1
    push_cast
    ring
  rw [hexp, Complex.norm_exp_I_mul_ofReal_sub_one, ← hr1]
  have e : 2 * Real.pi * r / 2 = Real.pi * r := by ring
  rw [e, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

lemma arc_subset_closedBall {a b : ℝ} :
    arc a b ⊆ Metric.closedBall ((((a + b) / 2 : ℝ)) : UnitAddCircle) ((b - a) / 2) := by
  rintro _ ⟨t, ht, rfl⟩
  rw [Metric.mem_closedBall, dist_eq_norm, ← AddCircle.coe_sub]
  refine (norm_coe_le_abs _).trans ?_
  rw [abs_le]
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

lemma closedBall_subset_arc {a b r : ℝ} (hr : r < (b - a) / 2) :
    Metric.closedBall ((((a + b) / 2 : ℝ)) : UnitAddCircle) r ⊆ arc a b := by
  intro u hu
  rw [Metric.mem_closedBall, dist_eq_norm] at hu
  obtain ⟨s, hs, hs1, -⟩ := exists_rep (u - (((a + b) / 2 : ℝ) : UnitAddCircle))
  have hs2 : |s| < (b - a) / 2 := by rw [hs1]; exact lt_of_le_of_lt hu hr
  rw [abs_lt] at hs2
  refine ⟨(a + b) / 2 + s, ⟨by linarith [hs2.1], by linarith [hs2.2]⟩, ?_⟩
  show (((a + b) / 2 + s : ℝ) : UnitAddCircle) = u
  rw [AddCircle.coe_add, hs]
  abel

theorem chordNbhd_arc_outer (δ a b : ℝ) :
    ChordNbhd δ (arc a b)
      (Metric.closedBall ((((a + b) / 2 : ℝ)) : UnitAddCircle) ((b - a) / 2 + δ / 4)) := by
  intro θ hθ u hu
  have h1 := four_mul_norm_le_chord (θ - u)
  have h2 := arc_subset_closedBall hθ
  rw [Metric.mem_closedBall, dist_eq_norm] at h2 ⊢
  have h3 : u - (((a + b) / 2 : ℝ) : UnitAddCircle) =
      (θ - (((a + b) / 2 : ℝ) : UnitAddCircle)) - (θ - u) := by abel
  rw [h3]
  refine (norm_sub_le _ _).trans ?_
  linarith

theorem chordNbhd_arc_inner {δ : ℝ} (hδ : 0 < δ) (a b : ℝ) :
    ChordNbhd δ
      (Metric.closedBall ((((a + b) / 2 : ℝ)) : UnitAddCircle) ((b - a) / 2 - δ / 2))
      (arc a b) := by
  intro θ hθ u hu
  have h1 := four_mul_norm_le_chord (θ - u)
  refine closedBall_subset_arc (r := (b - a) / 2 - δ / 4) (by linarith) ?_
  rw [Metric.mem_closedBall, dist_eq_norm] at hθ ⊢
  have h3 : u - (((a + b) / 2 : ℝ) : UnitAddCircle) =
      (θ - (((a + b) / 2 : ℝ) : UnitAddCircle)) - (θ - u) := by abel
  rw [h3]
  refine (norm_sub_le _ _).trans ?_
  linarith

theorem haar_real_closedBall (x : UnitAddCircle) {ε : ℝ} (hε : 0 ≤ ε) :
    (haarAddCircle : Measure UnitAddCircle).real (Metric.closedBall x ε) = min 1 (2 * ε) := by
  have hv : (volume : Measure UnitAddCircle) = haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    simp
  have h := AddCircle.volume_closedBall (T := (1 : ℝ)) (x := x) ε
  rw [Measure.real, ← hv, h, ENNReal.toReal_ofReal (le_min zero_le_one (by linarith))]

lemma measurableSet_closedBall_circle (x : UnitAddCircle) (ε : ℝ) :
    MeasurableSet (Metric.closedBall x ε) :=
  Metric.isClosed_closedBall.measurableSet

end ManinKP.Kai
