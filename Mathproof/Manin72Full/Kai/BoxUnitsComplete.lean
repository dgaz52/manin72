module

public import Mathproof.Manin72Full.Kai.BoxUnitsChar

import all Mathlib.Data.Real.Basic
@[expose] public section

/-! # F5-3: completeness of `unitChars K e`, quantitative form

* `log_place_eq`: for every `a : K` and every infinite place `w`,
  `log |a|_w = logNorm a / n + Σ_l unitCoord a l · log |ε_l|_w`
  (coordinates of the log vector of `a` in the basis `logEmbedding ε_l`).
* `radLog_eq_sum_coord`: `radLog K c a = Σ_l unitCoord a l · c_l`.
* `near_one_of_coords`: if `logNorm z`, the coordinates of `z` and the angular characters of `z`
  are `η`-small then every `σ_w z` is within `unitCellConst K · η` of `1`.
* `unitChars_complete`: if all `unitChars K e` agree on `x, y` up to `δ` and
  `|log|N y| − log|N x|| ≤ δ` then `y = h x z`, `h ∈ H_e`, `‖σ_w z − 1‖ ≤ unitCellConst K · e · δ`.
-/

namespace ManinKP.Kai

open NumberField NumberField.Units NumberField.InfinitePlace Finset
open NumberField.Units.dirichletUnitTheorem

variable (K : Type*) [Field K] [NumberField K]

/-- `Σ_w mult(w) log |a|_w` (`= log |N a|` for `a ≠ 0`). -/
noncomputable def logNorm (a : K) : ℝ :=
  ∑ w : InfinitePlace K, (mult w : ℝ) * Real.log (w a)

theorem logNorm_eq (a : K) (ha : a ≠ 0) :
    logNorm K a = Real.log |((Algebra.norm ℚ a : ℚ) : ℝ)| := by
  have h1 : |((Algebra.norm ℚ a : ℚ) : ℝ)| = ∏ w : InfinitePlace K, w a ^ mult w := by
    rw [prod_eq_abs_norm]
    exact (Rat.cast_abs _).symm
  rw [h1, Real.log_prod (fun w _ => pow_ne_zero _ (pos_iff.2 ha).ne')]
  unfold logNorm
  exact Finset.sum_congr rfl fun w _ => (Real.log_pow _ _).symm

theorem logNorm_mul (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    logNorm K (a * b) = logNorm K a + logNorm K b := by
  unfold logNorm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [map_mul, Real.log_mul (pos_iff.2 ha).ne' (pos_iff.2 hb).ne', mul_add]

theorem logNorm_unit (u : (𝓞 K)ˣ) : logNorm K ((u : 𝓞 K) : K) = 0 :=
  sum_mult_mul_log u

theorem radLog_mul (c : Fin (rank K) → ℝ) (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    radLog K c (a * b) = radLog K c a + radLog K c b := by
  unfold radLog
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [map_mul, Real.log_mul (pos_iff.2 ha).ne' (pos_iff.2 hb).ne', mul_add]

theorem radLog_fundProd (c : Fin (rank K) → ℝ) (n : Fin (rank K) → ℤ) :
    radLog K c (((fundProd K n : (𝓞 K)ˣ) : 𝓞 K) : K) = ∑ i, (n i : ℝ) * c i := by
  rw [radLog_unit]
  have h : Additive.ofMul (fundProd K n) = ∑ i, n i • Additive.ofMul (fundSystem K i) := by
    unfold fundProd
    rw [ofMul_prod]
    exact Finset.sum_congr rfl fun i _ => ofMul_zpow _ _
  rw [h, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, map_zsmul, logFun_basis, zsmul_eq_mul]

/-- The normalised log vector of `a`: `w ↦ mult(w) (log |a|_w − logNorm a / n)`, `w ≠ w₀`. -/
noncomputable def logVec (a : K) : logSpace K :=
  fun w => (mult w.1 : ℝ) * (Real.log (w.1 a) - logNorm K a / (Module.finrank ℚ K : ℝ))

/-- Coordinates of `logVec K a` in the basis `logEmbedding ε_l`. -/
noncomputable def unitCoord (a : K) (l : Fin (rank K)) : ℝ :=
  (logBasis K).equivFun (logVec K a) l

open Classical in
theorem radLog_eq_logFun (c : Fin (rank K) → ℝ) (a : K) :
    radLog K c a = logFun K c (logVec K a) := by
  have hz : logCoef K c (w₀ : InfinitePlace K) = 0 := by
    unfold logCoef
    rw [dif_neg (not_not.2 rfl)]
  have h2 : logFun K c (logVec K a) = ∑ w : InfinitePlace K,
      (mult w : ℝ) * (Real.log (w a) - logNorm K a / (Module.finrank ℚ K : ℝ)) *
        logCoef K c w := by
    rw [logFun_eq_sum, Fintype.sum_eq_add_sum_subtype_ne _ (w₀ : InfinitePlace K), hz, mul_zero,
      zero_add]
    exact Finset.sum_congr rfl fun w _ => rfl
  have h1 : radLog K c a =
      ∑ w : InfinitePlace K, (mult w : ℝ) * logCoef K c w * Real.log (w a) -
        radMean K c * logNorm K a := by
    unfold radLog logNorm
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    show (mult w : ℝ) * (logCoef K c w - radMean K c) * _ = _
    ring
  have h3 : ∑ w : InfinitePlace K,
      (mult w : ℝ) * (Real.log (w a) - logNorm K a / (Module.finrank ℚ K : ℝ)) *
        logCoef K c w =
      ∑ w : InfinitePlace K, (mult w : ℝ) * logCoef K c w * Real.log (w a) -
        logNorm K a / (Module.finrank ℚ K : ℝ) *
          ∑ w : InfinitePlace K, (mult w : ℝ) * logCoef K c w := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring
  rw [h2, h1, h3]
  unfold radMean
  ring

theorem radLog_eq_sum_coord (c : Fin (rank K) → ℝ) (a : K) :
    radLog K c a = ∑ l, unitCoord K a l * c l := by
  rw [radLog_eq_logFun]
  show (logBasis K).constr ℝ c (logVec K a) = _
  rw [Module.Basis.constr_apply_fintype]
  rfl

open Classical in
/-- `log |a|_w = logNorm a / n + Σ_l unitCoord a l · log |ε_l|_w`. -/
theorem log_place_eq (a : K) (w : InfinitePlace K) :
    Real.log (w a) = logNorm K a / (Module.finrank ℚ K : ℝ) +
      ∑ l, unitCoord K a l * Real.log (w (((fundSystem K l : (𝓞 K)ˣ) : 𝓞 K) : K)) := by
  have hn : (Module.finrank ℚ K : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'
  have hs : ∑ w : InfinitePlace K, (mult w : ℝ) = (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast sum_mult_eq (K := K)
  obtain ⟨G, hG⟩ : ∃ G : InfinitePlace K → ℝ, ∀ w, G w =
      (mult w : ℝ) * (Real.log (w a) - logNorm K a / (Module.finrank ℚ K : ℝ)) -
        ∑ l, unitCoord K a l *
          ((mult w : ℝ) * Real.log (w (((fundSystem K l : (𝓞 K)ˣ) : 𝓞 K) : K))) :=
    ⟨_, fun _ => rfl⟩
  have h1 : ∀ w' : {w : InfinitePlace K // w ≠ w₀}, G w'.1 = 0 := by
    intro w'
    have h := congrFun ((logBasis K).sum_equivFun (logVec K a)) w'
    rw [Finset.sum_apply] at h
    rw [hG, sub_eq_zero]
    refine Eq.trans ?_ (h.symm.trans (Finset.sum_congr rfl fun l _ => ?_))
    · rfl
    · rw [Pi.smul_apply, logBasis_apply, logEmbedding_component, smul_eq_mul]
      rfl
  have h2 : ∑ w, G w = 0 := by
    simp_rw [hG]
    rw [Finset.sum_sub_distrib, Finset.sum_comm]
    have e1 : ∑ w : InfinitePlace K,
        (mult w : ℝ) * (Real.log (w a) - logNorm K a / (Module.finrank ℚ K : ℝ)) = 0 := by
      have e0 : ∑ w : InfinitePlace K, (mult w : ℝ) * Real.log (w a) = logNorm K a := rfl
      have e00 : (Module.finrank ℚ K : ℝ) * (logNorm K a / (Module.finrank ℚ K : ℝ)) =
          logNorm K a := by field_simp
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hs, e0, e00, sub_self]
    have e2 : ∀ l : Fin (rank K), ∑ w : InfinitePlace K, unitCoord K a l *
        ((mult w : ℝ) * Real.log (w (((fundSystem K l : (𝓞 K)ˣ) : 𝓞 K) : K))) = 0 := by
      intro l
      have h0 : ∑ w : InfinitePlace K,
          (mult w : ℝ) * Real.log (w (((fundSystem K l : (𝓞 K)ˣ) : 𝓞 K) : K)) = 0 :=
        sum_mult_mul_log (fundSystem K l)
      rw [← Finset.mul_sum, h0, mul_zero]
    rw [e1, Finset.sum_eq_zero (fun l _ => e2 l), sub_zero]
  have h3 : G (w₀ : InfinitePlace K) = 0 := by
    have h := Fintype.sum_eq_add_sum_subtype_ne G (w₀ : InfinitePlace K)
    rw [h2, Finset.sum_eq_zero (fun w' _ => h1 w'), add_zero] at h
    exact h.symm
  have hall : G w = 0 := by
    by_cases hw : w = w₀
    · rw [hw]; exact h3
    · exact h1 ⟨w, hw⟩
  have hm : (mult w : ℝ) ≠ 0 := by exact_mod_cast (mult_pos (w := w)).ne'
  rw [hG] at hall
  have h5 : ∑ l, unitCoord K a l *
      ((mult w : ℝ) * Real.log (w (((fundSystem K l : (𝓞 K)ˣ) : 𝓞 K) : K))) =
      (mult w : ℝ) *
        ∑ l, unitCoord K a l * Real.log (w (((fundSystem K l : (𝓞 K)ˣ) : 𝓞 K) : K)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [h5, ← mul_sub, mul_eq_zero] at hall
  rcases hall with h4 | h4
  · exact absurd h4 hm
  · linarith

/-- If `‖e^{iθ} − 1‖ ≤ δ` then `θ` is within `πδ/2` of `2πℤ`. -/
lemma BoxFourier.exists_int_near (θ δ : ℝ)
    (h : ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ δ) :
    ∃ n : ℤ, |θ - 2 * Real.pi * n| ≤ Real.pi / 2 * δ := by
  have hpi := Real.pi_pos
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = round (θ / (2 * Real.pi)) := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ, φ = θ - 2 * Real.pi * n := ⟨_, rfl⟩
  refine ⟨n, ?_⟩
  rw [← hφ]
  have hφπ : |φ| ≤ Real.pi := by
    have h1 := abs_sub_round (θ / (2 * Real.pi))
    rw [← hn] at h1
    have h2 : φ = (θ / (2 * Real.pi) - n) * (2 * Real.pi) := by
      rw [hφ]; field_simp
    rw [h2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    nlinarith [abs_nonneg (θ / (2 * Real.pi) - n)]
  have he : Complex.exp (Complex.I * (θ : ℂ)) = Complex.exp (Complex.I * (φ : ℂ)) := by
    have e1 : Complex.I * (θ : ℂ) =
        Complex.I * (φ : ℂ) + (n : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [hφ]; push_cast; ring
    rw [e1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [he, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (two_pos : (0 : ℝ) < 2)] at h
  have hs : 2 / Real.pi * (|φ| / 2) ≤ |Real.sin (φ / 2)| := by
    rcases le_total 0 φ with h0 | h0
    · rw [abs_of_nonneg h0] at hφπ ⊢
      exact (Real.mul_le_sin (by linarith) (by linarith)).trans (le_abs_self _)
    · rw [abs_of_nonpos h0] at hφπ ⊢
      have h5 := Real.mul_le_sin (x := -φ / 2) (by linarith) (by linarith)
      rw [neg_div, Real.sin_neg] at h5
      rw [neg_div]
      exact h5.trans (neg_le_abs _)
  have h3 : |φ| / Real.pi * 2 ≤ δ := by
    have e2 : |φ| / Real.pi * 2 = 2 * (2 / Real.pi * (|φ| / 2)) := by field_simp
    rw [e2]; linarith
  calc |φ| = |φ| / Real.pi * 2 * (Real.pi / 2) := by field_simp
    _ ≤ δ * (Real.pi / 2) := mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = Real.pi / 2 * δ := by ring

/-- Constant of `K` alone: `3(1 + r) + 2(1 + Σ_w Σ_l |log |ε_l|_w|)`. -/
noncomputable def unitCellConst : ℝ :=
  3 * (1 + (rank K : ℝ)) +
    2 * (1 + ∑ w : InfinitePlace K, ∑ l : Fin (rank K),
      |Real.log (w (((fundSystem K l : (𝓞 K)ˣ) : 𝓞 K) : K))|)

theorem one_le_unitCellConst : 1 ≤ unitCellConst K := by
  have hB : 0 ≤ ∑ w : InfinitePlace K, ∑ l : Fin (rank K),
      |Real.log (w (((fundSystem K l : (𝓞 K)ˣ) : 𝓞 K) : K))| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hr : (0 : ℝ) ≤ rank K := Nat.cast_nonneg _
  unfold unitCellConst
  linarith

/-- If the log-norm, the unit coordinates and the angular characters of `z` are `η`-small,
then every `σ_w z` is within `unitCellConst K · η` of `1`. -/
theorem near_one_of_coords {z : K} (hz : z ≠ 0) {η : ℝ} (hη : unitCellConst K * η ≤ 1)
    (hν : |logNorm K z| ≤ η) (hs : ∀ l, |unitCoord K z l| ≤ η / 4)
    (hang : ∀ w, ‖(angType K w).eval z - 1‖ ≤ η) (w : InfinitePlace K) :
    ‖w.embedding z - 1‖ ≤ unitCellConst K * η := by
  have hη0 : 0 ≤ η := (abs_nonneg _).trans hν
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ∑ w : InfinitePlace K, ∑ l : Fin (rank K),
      |Real.log (w (((fundSystem K l : (𝓞 K)ˣ) : 𝓞 K) : K))| := ⟨_, rfl⟩
  have hC : unitCellConst K = 3 * (1 + (rank K : ℝ)) + 2 * (1 + B) := by
    rw [hB]; rfl
  have hB0 : 0 ≤ B := by
    rw [hB]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hr0 : (0 : ℝ) ≤ rank K := Nat.cast_nonneg _
  have hηB : 0 ≤ η * B := mul_nonneg hη0 hB0
  have hηr : 0 ≤ η * (rank K : ℝ) := mul_nonneg hη0 hr0
  rw [hC] at hη ⊢
  have hBw : ∑ l : Fin (rank K),
      |Real.log (w (((fundSystem K l : (𝓞 K)ˣ) : 𝓞 K) : K))| ≤ B := by
    rw [hB]
    exact Finset.single_le_sum
      (f := fun w : InfinitePlace K => ∑ l : Fin (rank K),
        |Real.log (w (((fundSystem K l : (𝓞 K)ˣ) : 𝓞 K) : K))|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ w)
  have hn1 : (1 : ℝ) ≤ Module.finrank ℚ K := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  -- the modulus
  have hL : |Real.log (w z)| ≤ η + η / 4 * B := by
    rw [log_place_eq K z w]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < Module.finrank ℚ K)]
      exact (div_le_self (abs_nonneg _) hn1).trans hν
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun l : Fin (rank K) =>
        η / 4 * |Real.log (w (((fundSystem K l : (𝓞 K)ˣ) : 𝓞 K) : K))|) fun l _ => ?_).trans ?_
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hs l) (abs_nonneg _)
      · rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hBw (by positivity)
  have hL1 : |Real.log (w z)| ≤ 1 := by linarith
  have hwz : 0 < w z := pos_iff.2 hz
  have hmod : |w z - 1| ≤ 2 * |Real.log (w z)| := by
    have h := Real.abs_exp_sub_one_le hL1
    rwa [Real.exp_log hwz] at h
  have hwz3 : w z ≤ 3 := by
    have h := (abs_le.1 hmod).2
    linarith
  -- the direction
  obtain ⟨c, hc⟩ : ∃ c : Fin (rank K) → ℝ, c = fun i =>
      -Complex.arg (w.embedding (((fundSystem K i : (𝓞 K)ˣ) : 𝓞 K) : K)) := ⟨_, rfl⟩
  have hρ : |radLog K c z| ≤ (rank K : ℝ) * η := by
    rw [radLog_eq_sum_coord]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ : Fin (rank K) => η) fun l _ => ?_).trans ?_
    · rw [abs_mul]
      have h1 : |c l| ≤ Real.pi := by
        rw [hc, abs_neg]
        exact Complex.abs_arg_le_pi _
      have h2 : |unitCoord K z l| * |c l| ≤ η / 4 * Real.pi :=
        mul_le_mul (hs l) h1 (abs_nonneg _) (by positivity)
      have h3 := Real.pi_le_four
      nlinarith
    · simp
  have hσ0 : w.embedding z ≠ 0 := (map_ne_zero _).2 hz
  have hnσ : ((‖w.embedding z‖ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast norm_ne_zero_iff.2 hσ0
  obtain ⟨d, hd⟩ : ∃ d : ℂ, d = w.embedding z / (‖w.embedding z‖ : ℂ) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℂ, E = Complex.exp (Complex.I * (radLog K c z : ℂ)) := ⟨_, rfl⟩
  have hEn : ‖E‖ = 1 := by rw [hE]; exact Complex.norm_exp_I_mul_ofReal _
  have hE1 : ‖E - 1‖ ≤ (rank K : ℝ) * η := by
    rw [hE]
    exact (Real.norm_exp_I_mul_ofReal_sub_one_le).trans (by rw [Real.norm_eq_abs]; exact hρ)
  have hdE : ‖d * E - 1‖ ≤ η := by
    have h := hang w
    rw [angType_eval K w z hz, ← hc, ← hd, ← hE] at h
    exact h
  have hd1 : ‖d - 1‖ ≤ η + (rank K : ℝ) * η := by
    have e1 : ‖d - 1‖ = ‖(d - 1) * E‖ := by rw [norm_mul, hEn, mul_one]
    have e2 : (d - 1) * E = (d * E - 1) - (E - 1) := by ring
    rw [e1, e2]
    exact (norm_sub_le _ _).trans (add_le_add hdE hE1)
  have hσ : w.embedding z = ((w z : ℝ) : ℂ) * d := by
    rw [hd, ← norm_embedding_eq]
    field_simp
  have e3 : w.embedding z - 1 = ((w z : ℝ) : ℂ) * (d - 1) + (((w z : ℝ) : ℂ) - 1) := by
    rw [hσ]; ring
  have e4 : ‖(((w z : ℝ) : ℂ) - 1)‖ = |w z - 1| := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have e5 : ‖((w z : ℝ) : ℂ)‖ = w z := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hwz]
  have e6 : w z * ‖d - 1‖ ≤ 3 * (η + (rank K : ℝ) * η) :=
    mul_le_mul hwz3 hd1 (norm_nonneg _) (by norm_num)
  rw [e3]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, e4, e5]
  linarith

/-- **Completeness of `unitChars K e`, quantitative form.** -/
theorem unitChars_complete {e : ℕ} (he : 0 < e) {δ : ℝ}
    (hδ : unitCellConst K * e * δ ≤ 1) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (hχ : ∀ j, ‖(unitChars K e j).eval y - (unitChars K e j).eval x‖ ≤ δ)
    (hN : abs (Real.log |((Algebra.norm ℚ y : ℚ) : ℝ)| -
      Real.log |((Algebra.norm ℚ x : ℚ) : ℝ)|) ≤ δ) :
    ∃ h ∈ unitPowSubgroup K e, ∃ z : K, y = ((h : 𝓞 K) : K) * x * z ∧
      ∀ w : InfinitePlace K, ‖w.embedding z - 1‖ ≤ unitCellConst K * e * δ := by
  obtain ⟨u, hu0, rfl⟩ : ∃ u : K, u ≠ 0 ∧ y = x * u :=
    ⟨y / x, div_ne_zero hy hx, by field_simp⟩
  have hδ0 : 0 ≤ δ :=
    (norm_nonneg _).trans (hχ (Sum.inl (Classical.arbitrary (InfinitePlace K))))
  have he1 : (1 : ℝ) ≤ e := by exact_mod_cast he
  have he' : (0 : ℝ) < e := by linarith
  have he0 : (e : ℝ) ≠ 0 := he'.ne'
  have hpi := Real.pi_pos
  have hδe : δ ≤ e * δ := le_mul_of_one_le_left hδ0 he1
  have hχu : ∀ T : InfType K, ‖T.eval (x * u) - T.eval x‖ = ‖T.eval u - 1‖ := by
    intro T
    rw [T.eval_mul x u hx hu0, ← mul_sub_one, norm_mul, T.norm_eval x hx, one_mul]
  have hrad : ∀ l : Fin (rank K), ∃ n : ℤ,
      |radLog K (fun i => if i = l then 2 * Real.pi / e else 0) u - 2 * Real.pi * n| ≤
        Real.pi / 2 * δ := by
    intro l
    refine BoxFourier.exists_int_near _ _ ?_
    rw [← radType_eval, ← hχu]
    exact hχ (Sum.inr l)
  choose n hn using hrad
  obtain ⟨h, hh⟩ : ∃ h : (𝓞 K)ˣ, h = fundProd K ((e : ℤ) • n) := ⟨_, rfl⟩
  have hH : h ∈ unitPowSubgroup K e := (mem_unitPowSubgroup K).2 ⟨n, hh⟩
  have hK0 : ((h : 𝓞 K) : K) ≠ 0 := BoxFourier.unit_coe_ne_zero h
  obtain ⟨z, hz0, huz⟩ : ∃ z : K, z ≠ 0 ∧ u = ((h : 𝓞 K) : K) * z :=
    ⟨u / ((h : 𝓞 K) : K), div_ne_zero hu0 hK0, by field_simp⟩
  refine ⟨h, hH, z, by rw [huz]; ring, ?_⟩
  have hν' : |logNorm K z| ≤ e * δ := by
    have h1 : logNorm K u = logNorm K z := by
      rw [huz, logNorm_mul K _ _ hK0 hz0, logNorm_unit, zero_add]
    rw [← logNorm_eq K _ (mul_ne_zero hx hu0), ← logNorm_eq K _ hx, logNorm_mul K _ _ hx hu0,
      add_sub_cancel_left, h1] at hN
    exact hN.trans hδe
  have hs' : ∀ l, |unitCoord K z l| ≤ e * δ / 4 := by
    intro l
    obtain ⟨c, hc⟩ : ∃ c : Fin (rank K) → ℝ,
        c = fun i => if i = l then 2 * Real.pi / e else 0 := ⟨_, rfl⟩
    have h1 : radLog K c u = radLog K c ((h : 𝓞 K) : K) + radLog K c z := by
      rw [huz]
      exact radLog_mul K c _ _ hK0 hz0
    have h2 : radLog K c ((h : 𝓞 K) : K) = 2 * Real.pi * n l := by
      rw [hh, radLog_fundProd, Finset.sum_eq_single l]
      · simp only [hc, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
        push_cast
        field_simp
      · intro i _ hi
        simp only [hc, if_neg hi, mul_zero]
      · intro hl
        exact absurd (Finset.mem_univ l) hl
    have h3 : radLog K c z = unitCoord K z l * (2 * Real.pi / e) := by
      rw [radLog_eq_sum_coord, Finset.sum_eq_single l]
      · simp only [hc, ↓reduceIte]
      · intro i _ hi
        simp only [hc, if_neg hi, mul_zero]
      · intro hl
        exact absurd (Finset.mem_univ l) hl
    have h4 : |unitCoord K z l * (2 * Real.pi / e)| ≤ Real.pi / 2 * δ := by
      have h5 := hn l
      rw [← hc, h1, h2, add_sub_cancel_left, h3] at h5
      exact h5
    have hp : (0 : ℝ) < 2 * Real.pi / e := div_pos (by positivity) he'
    have hq : (0 : ℝ) < e / (2 * Real.pi) := div_pos he' (by positivity)
    rw [abs_mul, abs_of_pos hp] at h4
    calc |unitCoord K z l|
        = |unitCoord K z l| * (2 * Real.pi / e) * (e / (2 * Real.pi)) := by field_simp
      _ ≤ Real.pi / 2 * δ * (e / (2 * Real.pi)) := mul_le_mul_of_nonneg_right h4 hq.le
      _ = e * δ / 4 := by field_simp <;> ring
  have hang' : ∀ w, ‖(angType K w).eval z - 1‖ ≤ e * δ := by
    intro w
    have h1 : (angType K w).eval u = (angType K w).eval z := by
      have ht : (angType K w).eval ((h : 𝓞 K) : K) = 1 :=
        unitChars_trivial K he (Sum.inl w) h hH
      rw [huz, (angType K w).eval_mul _ _ hK0 hz0, ht, one_mul]
    rw [← h1, ← hχu]
    exact (hχ (Sum.inl w)).trans hδe
  have key := near_one_of_coords K hz0 (η := (e : ℝ) * δ)
    (by rw [← mul_assoc]; exact hδ) hν' hs' hang'
  intro w
  rw [mul_assoc]
  exact key w

end ManinKP.Kai
