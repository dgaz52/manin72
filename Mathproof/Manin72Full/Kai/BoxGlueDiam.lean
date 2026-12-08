module

public import Mathlib
public import Mathproof.Manin72Full.Kai.BoxGluePolar

@[expose] public section

/-! # F10: the diameter of a polar cell (on the mixed space)

* `log_normAtPlace_eq`: `log |x|_w = log (norm x) / n + Σ_l ucE x l · log |ε_l|_w` for every
  `x : mixedSpace K` with `norm x ≠ 0` (the `E`-version of F5-3's `log_place_eq`).
* `norm_sub_le_of_mem_polarCell`: two points `x, y` of one polar cell with window ratio
  `≤ 1 + 1/M` satisfy `‖y − x‖ ≤ polarConst K / M · ‖x‖`, provided `polarConst K ≤ M`.
-/

namespace ManinKP.Kai

open NumberField NumberField.Units NumberField.InfinitePlace NumberField.mixedEmbedding Finset
open NumberField.Units.dirichletUnitTheorem MeasureTheory AddCircle Module
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

theorem log_normAtPlace_eq {x : mixedSpace K} (hx : mixedEmbedding.norm x ≠ 0)
    (w : InfinitePlace K) :
    Real.log (normAtPlace w x) = Real.log (mixedEmbedding.norm x) / (finrank ℚ K : ℝ) +
      ∑ l, ucE K x l * Real.log (w (((fundSystem K l : (𝓞 K)ˣ) : 𝓞 K) : K)) := by
  have hn : (finrank ℚ K : ℝ) ≠ 0 := by
    exact_mod_cast (finrank_pos (R := ℚ) (M := K)).ne'
  have hs : ∑ w : InfinitePlace K, (mult w : ℝ) = (finrank ℚ K : ℝ) := by
    exact_mod_cast sum_mult_eq (K := K)
  have hlogν : Real.log (mixedEmbedding.norm x) =
      ∑ w : InfinitePlace K, (mult w : ℝ) * Real.log (normAtPlace w x) := by
    rw [mixedEmbedding.norm_apply,
      Real.log_prod (fun w _ => pow_ne_zero _ (mixedEmbedding.norm_ne_zero_iff.1 hx w))]
    exact Finset.sum_congr rfl fun w _ => Real.log_pow _ _
  have hexp : logMap x = ∑ l, ucE K x l • logBasis K l :=
    ((logBasis K).sum_equivFun (logMap x)).symm
  obtain ⟨G, hG⟩ : ∃ G : InfinitePlace K → ℝ, ∀ w, G w =
      (mult w : ℝ) * (Real.log (normAtPlace w x) -
          Real.log (mixedEmbedding.norm x) / (finrank ℚ K : ℝ)) -
        ∑ l, ucE K x l *
          ((mult w : ℝ) * Real.log (w (((fundSystem K l : (𝓞 K)ˣ) : 𝓞 K) : K))) :=
    ⟨_, fun _ => rfl⟩
  have h1 : ∀ w' : {w : InfinitePlace K // w ≠ w₀}, G w'.1 = 0 := by
    intro w'
    have h := congrFun hexp w'
    rw [logMap_apply, Finset.sum_apply] at h
    rw [hG, div_eq_mul_inv, h, sub_eq_zero]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Pi.smul_apply, logBasis_apply, logEmbedding_component, smul_eq_mul]
  have h2 : ∑ w : InfinitePlace K, G w = 0 := by
    simp_rw [hG]
    rw [Finset.sum_sub_distrib]
    have ha : ∑ w : InfinitePlace K, (mult w : ℝ) * (Real.log (normAtPlace w x) -
        Real.log (mixedEmbedding.norm x) / (finrank ℚ K : ℝ)) = 0 := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← hlogν, ← Finset.sum_mul, hs]
      have : (finrank ℚ K : ℝ) * (Real.log (mixedEmbedding.norm x) / (finrank ℚ K : ℝ)) =
          Real.log (mixedEmbedding.norm x) := by field_simp
      rw [this, sub_self]
    have hb : ∑ w : InfinitePlace K, ∑ l, ucE K x l *
        ((mult w : ℝ) * Real.log (w (((fundSystem K l : (𝓞 K)ˣ) : 𝓞 K) : K))) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [← Finset.mul_sum, sum_mult_mul_log (fundSystem K l), mul_zero]
    rw [ha, hb, sub_zero]
  have h3 : G w₀ = 0 := by
    rw [Fintype.sum_eq_add_sum_subtype_ne G (w₀ : InfinitePlace K),
      Finset.sum_eq_zero (fun w' _ => h1 w'), add_zero] at h2
    exact h2
  have h4 : G w = 0 := by
    by_cases hw : w = w₀
    · rw [hw]; exact h3
    · exact h1 ⟨w, hw⟩
  rw [hG] at h4
  have hm : (mult w : ℝ) ≠ 0 := by exact_mod_cast (mult_pos (w := w)).ne'
  have hsum : ∑ l, ucE K x l *
      ((mult w : ℝ) * Real.log (w (((fundSystem K l : (𝓞 K)ˣ) : 𝓞 K) : K))) =
      (mult w : ℝ) * ∑ l, ucE K x l * Real.log (w (((fundSystem K l : (𝓞 K)ˣ) : 𝓞 K) : K)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  have h5 : (mult w : ℝ) * (Real.log (normAtPlace w x) -
      Real.log (mixedEmbedding.norm x) / (finrank ℚ K : ℝ) -
      ∑ l, ucE K x l * Real.log (w (((fundSystem K l : (𝓞 K)ˣ) : 𝓞 K) : K))) = 0 := by
    rw [mul_sub, ← hsum]; exact h4
  have h6 := (mul_eq_zero.1 h5).resolve_left hm
  linarith

variable (K)

/-- `1 + Σ_w Σ_l |log |ε_l|_w|`. -/
noncomputable def polarB : ℝ :=
  1 + ∑ w : InfinitePlace K, ∑ l : Fin (rank K),
    |Real.log (w (((fundSystem K l : (𝓞 K)ˣ) : 𝓞 K) : K))|

/-- The diameter constant of polar cells. -/
noncomputable def polarConst : ℝ := 2 * polarB K + Real.pi * (2 + (rank K : ℝ))

lemma one_le_polarB : 1 ≤ polarB K := by
  unfold polarB
  have : 0 ≤ ∑ w : InfinitePlace K, ∑ l : Fin (rank K),
      |Real.log (w (((fundSystem K l : (𝓞 K)ˣ) : 𝓞 K) : K))| :=
    Finset.sum_nonneg fun w _ => Finset.sum_nonneg fun l _ => abs_nonneg _
  linarith

lemma polarB_le_polarConst : polarB K ≤ polarConst K := by
  unfold polarConst
  have h1 := one_le_polarB K
  have h2 : 0 ≤ Real.pi * (2 + (rank K : ℝ)) := by positivity
  linarith

variable {K}

lemma norm_exp_I_sub_exp_I_le (α β : ℝ) :
    ‖Complex.exp (Complex.I * (α : ℂ)) - Complex.exp (Complex.I * (β : ℂ))‖ ≤ |α - β| := by
  have h : Complex.exp (Complex.I * (α : ℂ)) - Complex.exp (Complex.I * (β : ℂ)) =
      Complex.exp (Complex.I * (β : ℂ)) *
        (Complex.exp (Complex.I * ((α - β : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [h, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans (le_of_eq (Real.norm_eq_abs _))

/-- Moduli of two points of one cell. -/
theorem abs_log_normAtPlace_sub_le {M : ℕ} (hM : 0 < M) {Y₁ Y₂ : ℝ} (hY₁ : 0 < Y₁)
    (hY₂ : Y₂ ≤ (1 + 1 / (M : ℝ)) * Y₁)
    {sg : {w : InfinitePlace K // IsReal w} → ℤˣ}
    {κ : {w : InfinitePlace K // IsComplex w} → ℤ} {m : Fin (rank K) → ℤ}
    {x y : mixedSpace K} (hx : x ∈ polarCell K M Y₁ Y₂ sg κ m)
    (hy : y ∈ polarCell K M Y₁ Y₂ sg κ m) (w : InfinitePlace K) :
    |Real.log (normAtPlace w y) - Real.log (normAtPlace w x)| ≤ polarB K / M := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  obtain ⟨⟨hx1, hx2⟩, -, -, hxu⟩ := mem_polarCell.1 hx
  obtain ⟨⟨hy1, hy2⟩, -, -, hyu⟩ := mem_polarCell.1 hy
  have hx0 : 0 < mixedEmbedding.norm x := hY₁.trans hx1
  have hy0 : 0 < mixedEmbedding.norm y := hY₁.trans hy1
  have hn1 : (1 : ℝ) ≤ (finrank ℚ K : ℝ) := by
    exact_mod_cast (finrank_pos (R := ℚ) (M := K))
  -- log norms
  have hlog : ∀ {a b : ℝ}, Y₁ < a → b ≤ Y₂ → 0 < b → Real.log b - Real.log a ≤ 1 / (M : ℝ) := by
    intro a b ha hb hb0
    have ha0 : 0 < a := hY₁.trans ha
    have h1 : b / a ≤ 1 + 1 / (M : ℝ) := by
      rw [div_le_iff₀ ha0]
      have : (1 + 1 / (M : ℝ)) * Y₁ ≤ (1 + 1 / (M : ℝ)) * a :=
        mul_le_mul_of_nonneg_left ha.le (by positivity)
      linarith
    have h2 := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
    rw [Real.log_div hb0.ne' ha0.ne'] at h2
    linarith
  have hν : |Real.log (mixedEmbedding.norm y) - Real.log (mixedEmbedding.norm x)| ≤
      1 / (M : ℝ) := by
    rw [abs_le]
    have h1 := hlog hx1 hy2 hy0
    have h2 := hlog hy1 hx2 hx0
    exact ⟨by linarith, h1⟩
  have hu : ∀ l, |ucE K y l - ucE K x l| ≤ 1 / (M : ℝ) := by
    intro l
    have h1 := hxu l
    have h2 := hyu l
    have e : ((m l : ℝ) + 1) / M = (m l : ℝ) / M + 1 / M := by ring
    rw [e] at h1 h2
    rw [abs_le]
    exact ⟨by linarith [h1.2, h2.1], by linarith [h1.1, h2.2]⟩
  rw [log_normAtPlace_eq hy0.ne' w, log_normAtPlace_eq hx0.ne' w]
  have e : Real.log (mixedEmbedding.norm y) / (finrank ℚ K : ℝ) +
        ∑ l, ucE K y l * Real.log (w (((fundSystem K l : (𝓞 K)ˣ) : 𝓞 K) : K)) -
      (Real.log (mixedEmbedding.norm x) / (finrank ℚ K : ℝ) +
        ∑ l, ucE K x l * Real.log (w (((fundSystem K l : (𝓞 K)ˣ) : 𝓞 K) : K))) =
      (Real.log (mixedEmbedding.norm y) - Real.log (mixedEmbedding.norm x)) /
          (finrank ℚ K : ℝ) +
        ∑ l, (ucE K y l - ucE K x l) *
          Real.log (w (((fundSystem K l : (𝓞 K)ˣ) : 𝓞 K) : K)) := by
    rw [sub_div, ← sub_eq_zero]
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib]
    ring
  rw [e]
  have t1 : |(Real.log (mixedEmbedding.norm y) - Real.log (mixedEmbedding.norm x)) /
      (finrank ℚ K : ℝ)| ≤ 1 / (M : ℝ) := by
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < (finrank ℚ K : ℝ))]
    exact (div_le_self (abs_nonneg _) hn1).trans hν
  have t2 : |∑ l, (ucE K y l - ucE K x l) *
      Real.log (w (((fundSystem K l : (𝓞 K)ˣ) : 𝓞 K) : K))| ≤
      1 / (M : ℝ) * ∑ l : Fin (rank K),
        |Real.log (w (((fundSystem K l : (𝓞 K)ˣ) : 𝓞 K) : K))| := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hu l) (abs_nonneg _)
  have t3 : ∑ l : Fin (rank K), |Real.log (w (((fundSystem K l : (𝓞 K)ˣ) : 𝓞 K) : K))| ≤
      ∑ w : InfinitePlace K, ∑ l : Fin (rank K),
        |Real.log (w (((fundSystem K l : (𝓞 K)ˣ) : 𝓞 K) : K))| :=
    Finset.single_le_sum
      (f := fun w : InfinitePlace K => ∑ l : Fin (rank K),
        |Real.log (w (((fundSystem K l : (𝓞 K)ˣ) : 𝓞 K) : K))|)
      (fun w _ => Finset.sum_nonneg fun l _ => abs_nonneg _) (Finset.mem_univ w)
  have t4 : 1 / (M : ℝ) * ∑ l : Fin (rank K),
        |Real.log (w (((fundSystem K l : (𝓞 K)ˣ) : 𝓞 K) : K))| ≤
      1 / (M : ℝ) * ∑ w : InfinitePlace K, ∑ l : Fin (rank K),
        |Real.log (w (((fundSystem K l : (𝓞 K)ˣ) : 𝓞 K) : K))| :=
    mul_le_mul_of_nonneg_left t3 (by positivity)
  have t5 : polarB K / M = 1 / (M : ℝ) + 1 / (M : ℝ) * ∑ w : InfinitePlace K,
      ∑ l : Fin (rank K), |Real.log (w (((fundSystem K l : (𝓞 K)ˣ) : 𝓞 K) : K))| := by
    unfold polarB; ring
  rw [t5]
  exact (abs_add_le _ _).trans (add_le_add t1 (t2.trans t4))

/-- `|normAtPlace w y − normAtPlace w x| ≤ 2 polarB / M · normAtPlace w x`. -/
theorem abs_normAtPlace_sub_le {M : ℕ} (hM : polarB K ≤ M) {Y₁ Y₂ : ℝ} (hY₁ : 0 < Y₁)
    (hY₂ : Y₂ ≤ (1 + 1 / (M : ℝ)) * Y₁)
    {sg : {w : InfinitePlace K // IsReal w} → ℤˣ}
    {κ : {w : InfinitePlace K // IsComplex w} → ℤ} {m : Fin (rank K) → ℤ}
    {x y : mixedSpace K} (hx : x ∈ polarCell K M Y₁ Y₂ sg κ m)
    (hy : y ∈ polarCell K M Y₁ Y₂ sg κ m) (w : InfinitePlace K) :
    |normAtPlace w y - normAtPlace w x| ≤ 2 * polarB K / M * normAtPlace w x := by
  have hMr : (0 : ℝ) < M := lt_of_lt_of_le (by linarith [one_le_polarB K]) hM
  have hM0 : 0 < M := by exact_mod_cast hMr
  have hD := abs_log_normAtPlace_sub_le hM0 hY₁ hY₂ hx hy w
  have hx0 : mixedEmbedding.norm x ≠ 0 := (hY₁.trans (mem_polarCell.1 hx).1.1).ne'
  have hy0 : mixedEmbedding.norm y ≠ 0 := (hY₁.trans (mem_polarCell.1 hy).1.1).ne'
  have hax : 0 < normAtPlace w x :=
    lt_of_le_of_ne (normAtPlace_nonneg w x) (Ne.symm (mixedEmbedding.norm_ne_zero_iff.1 hx0 w))
  have hay : 0 < normAtPlace w y :=
    lt_of_le_of_ne (normAtPlace_nonneg w y) (Ne.symm (mixedEmbedding.norm_ne_zero_iff.1 hy0 w))
  set D := Real.log (normAtPlace w y) - Real.log (normAtPlace w x) with hDdef
  have hD1 : |D| ≤ 1 := hD.trans ((div_le_one hMr).2 hM)
  have hexp : normAtPlace w y = normAtPlace w x * Real.exp D := by
    rw [hDdef, Real.exp_sub, Real.exp_log hay, Real.exp_log hax]
    field_simp
  have h1 := Real.abs_exp_sub_one_le hD1
  have e : normAtPlace w y - normAtPlace w x = normAtPlace w x * (Real.exp D - 1) := by
    rw [hexp]; ring
  rw [e, abs_mul, abs_of_pos hax, mul_comm]
  refine mul_le_mul_of_nonneg_right (h1.trans ?_) hax.le
  have : 2 * |D| ≤ 2 * (polarB K / M) := by linarith
  calc 2 * |D| ≤ 2 * (polarB K / M) := this
    _ = 2 * polarB K / M := by ring

/-- Twisted directions of two points of one cell. -/
theorem norm_twE_sub_le {M : ℕ} (hM : 0 < M) {Y₁ Y₂ : ℝ} (hY₁ : 0 < Y₁)
    {sg : {w : InfinitePlace K // IsReal w} → ℤˣ}
    {κ : {w : InfinitePlace K // IsComplex w} → ℤ} {m : Fin (rank K) → ℤ}
    {x y : mixedSpace K} (hx : x ∈ polarCell K M Y₁ Y₂ sg κ m)
    (hy : y ∈ polarCell K M Y₁ Y₂ sg κ m) (w : {w : InfinitePlace K // IsComplex w}) :
    ‖twE K w y - twE K w x‖ ≤ 2 * Real.pi / M := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  obtain ⟨⟨hx1, -⟩, -, hxa, -⟩ := mem_polarCell.1 hx
  obtain ⟨⟨hy1, -⟩, -, hya, -⟩ := mem_polarCell.1 hy
  have hx0 : mixedEmbedding.norm x ≠ 0 := (hY₁.trans hx1).ne'
  have hy0 : mixedEmbedding.norm y ≠ 0 := (hY₁.trans hy1).ne'
  obtain ⟨θ, hθ, eθ⟩ := hxa w
  obtain ⟨θ', hθ', eθ'⟩ := hya w
  have key : ∀ {z : mixedSpace K} {t : ℝ}, mixedEmbedding.norm z ≠ 0 →
      ((t : ℝ) : UnitAddCircle) = angE K w z →
      twE K w z = Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ)) := by
    intro z t hz ht
    have h1 := fourier_angOf (norm_twE hz w)
    have h2 : (fourier 1 ((t : ℝ) : UnitAddCircle) : ℂ) = twE K w z := by
      rw [ht]; exact h1
    rw [← h2, fourier_coe_apply]
    congr 1
    push_cast
    ring
  rw [key hx0 eθ, key hy0 eθ']
  refine (norm_exp_I_sub_exp_I_le _ _).trans ?_
  have e : ((κ w : ℝ) + 1) / M = (κ w : ℝ) / M + 1 / M := by ring
  rw [e] at hθ hθ'
  have h1 : |θ' - θ| ≤ 1 / (M : ℝ) := by
    rw [abs_le]
    exact ⟨by linarith [hθ.2, hθ'.1], by linarith [hθ.1, hθ'.2]⟩
  have e2 : 2 * Real.pi * θ' - 2 * Real.pi * θ = 2 * Real.pi * (θ' - θ) := by ring
  rw [e2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  calc 2 * Real.pi * |θ' - θ| ≤ 2 * Real.pi * (1 / (M : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 2 * Real.pi / M := by ring

/-- The untwisted directions at a complex place. -/
theorem norm_dir_sub_le {M : ℕ} (hM : 0 < M) {Y₁ Y₂ : ℝ} (hY₁ : 0 < Y₁)
    {sg : {w : InfinitePlace K // IsReal w} → ℤˣ}
    {κ : {w : InfinitePlace K // IsComplex w} → ℤ} {m : Fin (rank K) → ℤ}
    {x y : mixedSpace K} (hx : x ∈ polarCell K M Y₁ Y₂ sg κ m)
    (hy : y ∈ polarCell K M Y₁ Y₂ sg κ m) (w : {w : InfinitePlace K // IsComplex w}) :
    ‖y.2 w / (‖y.2 w‖ : ℂ) - x.2 w / (‖x.2 w‖ : ℂ)‖ ≤ Real.pi * (2 + (rank K : ℝ)) / M := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have htw := norm_twE_sub_le hM hY₁ hx hy w
  obtain ⟨⟨hx1, -⟩, -, -, hxu⟩ := mem_polarCell.1 hx
  obtain ⟨⟨hy1, -⟩, -, -, hyu⟩ := mem_polarCell.1 hy
  have hx0 : mixedEmbedding.norm x ≠ 0 := (hY₁.trans hx1).ne'
  have hy0 : mixedEmbedding.norm y ≠ 0 := (hY₁.trans hy1).ne'
  set Sx : ℝ := ∑ l, ucE K x l * argCoef K w.1 l with hSx
  set Sy : ℝ := ∑ l, ucE K y l * argCoef K w.1 l with hSy
  have hdir : ∀ (z : mixedSpace K), z.2 w / (‖z.2 w‖ : ℂ) =
      twE K w z * Complex.exp (Complex.I * ((-(∑ l, ucE K z l * argCoef K w.1 l) : ℝ) : ℂ)) := by
    intro z
    unfold twE
    rw [mul_assoc, ← Complex.exp_add]
    have : Complex.I * ((∑ l, ucE K z l * argCoef K w.1 l : ℝ) : ℂ) +
        Complex.I * ((-(∑ l, ucE K z l * argCoef K w.1 l) : ℝ) : ℂ) = 0 := by
      push_cast; ring
    rw [this, Complex.exp_zero, mul_one]
  rw [hdir y, hdir x]
  have e : twE K w y * Complex.exp (Complex.I * ((-Sy : ℝ) : ℂ)) -
      twE K w x * Complex.exp (Complex.I * ((-Sx : ℝ) : ℂ)) =
      (twE K w y - twE K w x) * Complex.exp (Complex.I * ((-Sy : ℝ) : ℂ)) +
        twE K w x * (Complex.exp (Complex.I * ((-Sy : ℝ) : ℂ)) -
          Complex.exp (Complex.I * ((-Sx : ℝ) : ℂ))) := by ring
  rw [e]
  have n1 : ‖Complex.exp (Complex.I * ((-Sy : ℝ) : ℂ))‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
  have hS : |-Sy - -Sx| ≤ Real.pi * (rank K : ℝ) / M := by
    have e1 : -Sy - -Sx = ∑ l, (ucE K x l - ucE K y l) * argCoef K w.1 l := by
      rw [hSx, hSy]
      simp_rw [sub_mul]
      rw [Finset.sum_sub_distrib]
      ring
    rw [e1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ l ∈ (Finset.univ : Finset (Fin (rank K))),
        |(ucE K x l - ucE K y l) * argCoef K w.1 l| ≤ 1 / (M : ℝ) * Real.pi := by
      intro l _
      have h1 := hxu l
      have h2 := hyu l
      have e' : ((m l : ℝ) + 1) / M = (m l : ℝ) / M + 1 / M := by ring
      rw [e'] at h1 h2
      have h3 : |ucE K x l - ucE K y l| ≤ 1 / (M : ℝ) := by
        rw [abs_le]
        exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
      have h4 : |argCoef K w.1 l| ≤ Real.pi := by
        unfold argCoef
        rw [abs_neg]
        exact Complex.abs_arg_le_pi _
      rw [abs_mul]
      exact mul_le_mul h3 h4 (abs_nonneg _) (by positivity)
    refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  calc ‖(twE K w y - twE K w x) * Complex.exp (Complex.I * ((-Sy : ℝ) : ℂ)) +
        twE K w x * (Complex.exp (Complex.I * ((-Sy : ℝ) : ℂ)) -
          Complex.exp (Complex.I * ((-Sx : ℝ) : ℂ)))‖
      ≤ ‖twE K w y - twE K w x‖ * 1 + 1 * |-Sy - -Sx| := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, n1]
        · rw [norm_mul, norm_twE hx0 w]
          exact mul_le_mul_of_nonneg_left (norm_exp_I_sub_exp_I_le _ _) zero_le_one
    _ ≤ 2 * Real.pi / M + Real.pi * (rank K : ℝ) / M := by
        rw [mul_one, one_mul]; exact add_le_add htw hS
    _ = Real.pi * (2 + (rank K : ℝ)) / M := by ring

/-- **Diameter of a polar cell**, placewise. -/
theorem polarCell_close {M : ℕ} (hM : polarConst K ≤ M) {Y₁ Y₂ : ℝ} (hY₁ : 0 < Y₁)
    (hY₂ : Y₂ ≤ (1 + 1 / (M : ℝ)) * Y₁)
    {sg : {w : InfinitePlace K // IsReal w} → ℤˣ}
    {κ : {w : InfinitePlace K // IsComplex w} → ℤ} {m : Fin (rank K) → ℤ}
    {x y : mixedSpace K} (hx : x ∈ polarCell K M Y₁ Y₂ sg κ m)
    (hy : y ∈ polarCell K M Y₁ Y₂ sg κ m) :
    (∀ w : {w : InfinitePlace K // IsReal w},
      |y.1 w - x.1 w| ≤ 2 * polarConst K / M * |x.1 w|) ∧
    (∀ w : {w : InfinitePlace K // IsComplex w},
      ‖y.2 w - x.2 w‖ ≤ 2 * polarConst K / M * ‖x.2 w‖) := by
  have hB : polarB K ≤ M := (polarB_le_polarConst K).trans hM
  have hMr : (0 : ℝ) < M := lt_of_lt_of_le (by linarith [one_le_polarB K]) hB
  have hM0 : 0 < M := by exact_mod_cast hMr
  have hpc : 2 * polarB K / M ≤ polarConst K / M := by
    unfold polarConst
    have : 0 ≤ Real.pi * (2 + (rank K : ℝ)) := by positivity
    exact div_le_div_of_nonneg_right (by linarith) hMr.le
  have hpc1 : polarConst K / M ≤ 1 := (div_le_one hMr).2 hM
  have hpc0 : 0 ≤ polarConst K / M := le_trans (by
    have := one_le_polarB K
    positivity) hpc
  obtain ⟨-, hxs, -, -⟩ := mem_polarCell.1 hx
  obtain ⟨-, hys, -, -⟩ := mem_polarCell.1 hy
  have hx0 : mixedEmbedding.norm x ≠ 0 := (hY₁.trans (mem_polarCell.1 hx).1.1).ne'
  have hy0 : mixedEmbedding.norm y ≠ 0 := (hY₁.trans (mem_polarCell.1 hy).1.1).ne'
  refine ⟨fun w => ?_, fun w => ?_⟩
  · have h := abs_normAtPlace_sub_le hB hY₁ hY₂ hx hy w.1
    rw [normAtPlace_apply_of_isReal w.2, normAtPlace_apply_of_isReal w.2, Real.norm_eq_abs,
      Real.norm_eq_abs] at h
    have h1 := hxs w
    have h2 := hys w
    have hsame : |y.1 w - x.1 w| = |(|y.1 w| - |x.1 w|)| := by
      rcases Int.units_eq_one_or (sg w) with e | e
      · rw [e] at h1 h2
        simp only [Units.val_one, Int.cast_one, one_mul] at h1 h2
        rw [abs_of_pos h1, abs_of_pos h2]
      · rw [e] at h1 h2
        simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
          Left.neg_pos_iff] at h1 h2
        rw [abs_of_neg h1, abs_of_neg h2]
        have : -y.1 w - -x.1 w = -(y.1 w - x.1 w) := by ring
        rw [this, abs_neg]
    rw [hsame]
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    calc 2 * polarB K / M ≤ polarConst K / M := hpc
      _ ≤ 2 * polarConst K / M := by
          rw [mul_div_assoc]; linarith
  · have h := abs_normAtPlace_sub_le hB hY₁ hY₂ hx hy w.1
    rw [normAtPlace_apply_of_isComplex w.2, normAtPlace_apply_of_isComplex w.2] at h
    have hd := norm_dir_sub_le hM0 hY₁ hx hy w
    have hxw : (‖x.2 w‖ : ℂ) ≠ 0 := by
      exact_mod_cast norm_ne_zero_iff.2 (snd_ne_zero_of_norm_ne_zero hx0 w)
    have hyw : (‖y.2 w‖ : ℂ) ≠ 0 := by
      exact_mod_cast norm_ne_zero_iff.2 (snd_ne_zero_of_norm_ne_zero hy0 w)
    have e : y.2 w - x.2 w =
        (((‖y.2 w‖ - ‖x.2 w‖ : ℝ)) : ℂ) * (y.2 w / (‖y.2 w‖ : ℂ)) +
          (‖x.2 w‖ : ℂ) * (y.2 w / (‖y.2 w‖ : ℂ) - x.2 w / (‖x.2 w‖ : ℂ)) := by
      push_cast
      field_simp
      ring
    have ndir : ‖y.2 w / (‖y.2 w‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, norm_norm,
        div_self (norm_ne_zero_iff.2 (snd_ne_zero_of_norm_ne_zero hy0 w))]
    have hfin : ‖y.2 w - x.2 w‖ ≤
        2 * polarB K / M * ‖x.2 w‖ + ‖x.2 w‖ * (Real.pi * (2 + (rank K : ℝ)) / M) := by
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, ndir, mul_one, Complex.norm_real, Real.norm_eq_abs]
        exact h
      · rw [norm_mul, Complex.norm_real, norm_norm]
        exact mul_le_mul_of_nonneg_left hd (norm_nonneg _)
    refine hfin.trans (le_of_eq ?_ |>.trans (mul_le_mul_of_nonneg_right
      (by rw [mul_div_assoc]; linarith : polarConst K / M ≤ 2 * polarConst K / M) (norm_nonneg _)))
    unfold polarConst
    ring

/-- **Diameter of a polar cell**, in the norm of `mixedSpace K`. -/
theorem norm_sub_le_of_mem_polarCell {M : ℕ} (hM : polarConst K ≤ M) {Y₁ Y₂ : ℝ} (hY₁ : 0 < Y₁)
    (hY₂ : Y₂ ≤ (1 + 1 / (M : ℝ)) * Y₁)
    {sg : {w : InfinitePlace K // IsReal w} → ℤˣ}
    {κ : {w : InfinitePlace K // IsComplex w} → ℤ} {m : Fin (rank K) → ℤ}
    {x y : mixedSpace K} (hx : x ∈ polarCell K M Y₁ Y₂ sg κ m)
    (hy : y ∈ polarCell K M Y₁ Y₂ sg κ m) :
    ‖y - x‖ ≤ 2 * polarConst K / M * ‖x‖ := by
  obtain ⟨hr, hc⟩ := polarCell_close hM hY₁ hY₂ hx hy
  have hB : polarB K ≤ M := (polarB_le_polarConst K).trans hM
  have hMr : (0 : ℝ) < M := lt_of_lt_of_le (by linarith [one_le_polarB K]) hB
  have hc0 : 0 ≤ 2 * polarConst K / M := by
    have := (one_le_polarB K).trans (polarB_le_polarConst K)
    positivity
  have hR : 0 ≤ 2 * polarConst K / M * ‖x‖ := mul_nonneg hc0 (norm_nonneg _)
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg hR]
    intro w
    show ‖y.1 w - x.1 w‖ ≤ _
    rw [Real.norm_eq_abs]
    refine (hr w).trans (mul_le_mul_of_nonneg_left ?_ hc0)
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm x.1 w).trans (by rw [Prod.norm_def]; exact le_max_left _ _)
  · rw [pi_norm_le_iff_of_nonneg hR]
    intro w
    show ‖y.2 w - x.2 w‖ ≤ _
    refine (hc w).trans (mul_le_mul_of_nonneg_left ?_ hc0)
    exact (norm_le_pi_norm x.2 w).trans (by rw [Prod.norm_def]; exact le_max_right _ _)

end ManinKP.Kai
