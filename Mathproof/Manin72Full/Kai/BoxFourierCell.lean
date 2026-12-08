module

public import Mathproof.Manin72Full.Kai.BoxFourierFund
public import Mathproof.Manin72Full.Kai.BoxFourierType

@[expose] public section

/-! # F5 (step 3 + 4 assembled): smooth polar cells from `HeckePrimeSumError`

Fix characters `λ_{T_1}, …, λ_{T_d}` of `K_ℝ^×` that are trivial on a subgroup `H ≤ 𝓞_K^×` with
`H ≡ 1 (mod q)`, measurable sets `S_j ⊆ ℝ/ℤ` and a degree `N`. The smooth cell weight

  `w(x) = Φ(x) · ∏_j fejerSmooth N S_j (angle of λ_{T_j}(x))`

is an exact finite combination of the characters `λ_{Σ_j m_j T_j}`, `|m_j| < N`
(`prod_fejerSmooth_eval`), with coefficients `cellCoeff` of total mass `≤ N^d`
(`sum_norm_cellCoeff_le`) and sizes `≤ N Σ_j size T_j` (`InfType.size_lin_le`).
`smooth_cell_heckeSum_error` is the resulting statement: the `Λ_K`-sum over `N J ≤ X` of the
`R`-orbit sums of `w` equals `Σ_f cellCoeff f · heckeMain(…)` up to
`C · #R · N^d · X (log X)^{-A}`.
-/

namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField Module Finset NumberField.InfinitePlace

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The angle `θ ∈ ℝ/ℤ` of the unit complex number `λ_T(x)`. -/
noncomputable def InfType.angle (T : InfType K) (x : K) : UnitAddCircle :=
  ((Complex.arg (T.eval x) / (2 * Real.pi) : ℝ) : UnitAddCircle)

theorem InfType.fourier_angle (T : InfType K) (x : K) (hx : x ≠ 0) (m : ℤ) :
    (fourier m (T.angle x) : ℂ) = T.eval x ^ m :=
  fourier_arg_eq_zpow _ (T.norm_eval x hx) m

theorem InfType.size_nonneg (T : InfType K) : 0 ≤ T.size := by
  unfold InfType.size
  exact Finset.sum_nonneg fun w _ => add_nonneg (abs_nonneg _) (abs_nonneg _)

/-- `Σ_j m_j T_j`. -/
def InfType.lin {d : ℕ} (T : Fin d → InfType K) (m : Fin d → ℤ) : InfType K :=
  ⟨fun w => ∑ j, m j * (T j).k w, fun w => ∑ j, (m j : ℝ) * (T j).t w⟩

lemma BoxFourier.zpow_sum₀ {α : Type*} {a : ℂ} (ha : a ≠ 0) (s : Finset α) (n : α → ℤ) :
    a ^ (∑ i ∈ s, n i) = ∏ i ∈ s, a ^ n i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add₀ ha, ih]

/-- `λ_{Σ m_j T_j} = ∏_j λ_{T_j}^{m_j}` on `K^×`. -/
theorem InfType.eval_lin {d : ℕ} (T : Fin d → InfType K) (m : Fin d → ℤ) (x : K) (hx : x ≠ 0) :
    (InfType.lin T m).eval x = ∏ j, (T j).eval x ^ m j := by
  have h1 : ∀ j, (T j).eval x ^ m j = ∏ w : InfinitePlace K,
      ((w.embedding x / (‖w.embedding x‖ : ℂ)) ^ (T j).k w *
        Complex.exp (Complex.I * (((T j).t w * Real.log ‖w.embedding x‖ : ℝ) : ℂ))) ^ m j :=
    fun j => by
      unfold InfType.eval
      rw [Finset.prod_zpow]
  simp_rw [h1]
  rw [Finset.prod_comm]
  unfold InfType.eval
  refine Finset.prod_congr rfl fun w _ => ?_
  have h0 : w.embedding x ≠ 0 := (map_ne_zero _).2 hx
  have hb : w.embedding x / (‖w.embedding x‖ : ℂ) ≠ 0 :=
    div_ne_zero h0 (by exact_mod_cast norm_ne_zero_iff.2 h0)
  show (w.embedding x / (‖w.embedding x‖ : ℂ)) ^ (∑ j, m j * (T j).k w) *
      Complex.exp (Complex.I *
        (((∑ j, (m j : ℝ) * (T j).t w) * Real.log ‖w.embedding x‖ : ℝ) : ℂ)) =
    ∏ j, ((w.embedding x / (‖w.embedding x‖ : ℂ)) ^ (T j).k w *
        Complex.exp (Complex.I * (((T j).t w * Real.log ‖w.embedding x‖ : ℝ) : ℂ))) ^ m j
  have e : Complex.I * (((∑ j, (m j : ℝ) * (T j).t w) * Real.log ‖w.embedding x‖ : ℝ) : ℂ) =
      ∑ j, (m j : ℂ) * (Complex.I * (((T j).t w * Real.log ‖w.embedding x‖ : ℝ) : ℂ)) := by
    push_cast
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e, Complex.exp_sum, BoxFourier.zpow_sum₀ hb, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [mul_zpow, mul_comm (m j) ((T j).k w), zpow_mul, Complex.exp_int_mul]

theorem InfType.size_lin_le {d : ℕ} (T : Fin d → InfType K) (m : Fin d → ℤ) :
    (InfType.lin T m).size ≤ ∑ j, |(m j : ℝ)| * (T j).size := by
  unfold InfType.size
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun w _ => ?_
  show |((∑ j, m j * (T j).k w : ℤ) : ℝ)| + |∑ j, (m j : ℝ) * (T j).t w| ≤
    ∑ j, |(m j : ℝ)| * (|((T j).k w : ℝ)| + |(T j).t w|)
  have h1 : |((∑ j, m j * (T j).k w : ℤ) : ℝ)| ≤ ∑ j, |(m j : ℝ)| * |((T j).k w : ℝ)| := by
    push_cast
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (le_of_eq (Finset.sum_congr rfl fun j _ => abs_mul _ _))
  have h2 : |∑ j, (m j : ℝ) * (T j).t w| ≤ ∑ j, |(m j : ℝ)| * |(T j).t w| :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (le_of_eq (Finset.sum_congr rfl fun j _ => abs_mul _ _))
  calc |((∑ j, m j * (T j).k w : ℤ) : ℝ)| + |∑ j, (m j : ℝ) * (T j).t w|
      ≤ (∑ j, |(m j : ℝ)| * |((T j).k w : ℝ)|) + ∑ j, |(m j : ℝ)| * |(T j).t w| :=
        add_le_add h1 h2
    _ = ∑ j, |(m j : ℝ)| * (|((T j).k w : ℝ)| + |(T j).t w|) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring

/-- Index set of the product detector: pairs `(i_j, i'_j)` with `i_j, i'_j < N` for each `j`. -/
def cellIdx (d N : ℕ) : Finset (Fin d → ℕ × ℕ) :=
  Fintype.piFinset fun _ => Finset.range N ×ˢ Finset.range N

/-- The frequency `m_j = i_j − i'_j`. -/
def cellFreq {d : ℕ} (f : Fin d → ℕ × ℕ) : Fin d → ℤ := fun j => ((f j).1 : ℤ) - (f j).2

/-- The coefficient `∏_j fejerCoeff N S_j (m_j)`. -/
noncomputable def cellCoeff {d : ℕ} (N : ℕ) (S : Fin d → Set UnitAddCircle)
    (f : Fin d → ℕ × ℕ) : ℂ :=
  ∏ j, fejerCoeff N (S j) (cellFreq f j)

/-- **The product detector is an exact finite character combination.** -/
theorem prod_fejerSmooth_eval {d : ℕ} (T : Fin d → InfType K) (N : ℕ)
    (S : Fin d → Set UnitAddCircle) (x : K) (hx : x ≠ 0) :
    ∏ j, (fejerSmooth N (S j) ((T j).angle x) : ℂ) =
      ∑ f ∈ cellIdx d N, cellCoeff N S f * (InfType.lin T (cellFreq f)).eval x := by
  have h1 : ∀ j, (fejerSmooth N (S j) ((T j).angle x) : ℂ) =
      ∑ p ∈ Finset.range N ×ˢ Finset.range N,
        fejerCoeff N (S j) ((p.1 : ℤ) - p.2) * (T j).eval x ^ ((p.1 : ℤ) - p.2) := fun j => by
    rw [fejerSmooth_eq_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [InfType.fourier_angle (T j) x hx]
  simp_rw [h1]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.prod_mul_distrib, InfType.eval_lin T _ x hx]
  rfl

theorem sum_norm_cellCoeff_le {d : ℕ} (N : ℕ) (S : Fin d → Set UnitAddCircle) :
    ∑ f ∈ cellIdx d N, ‖cellCoeff N S f‖ ≤ (N : ℝ) ^ d := by
  have h1 : ∀ f : Fin d → ℕ × ℕ, ‖cellCoeff N S f‖ =
      ∏ j, ‖fejerCoeff N (S j) (((f j).1 : ℤ) - (f j).2)‖ := fun f => by
    unfold cellCoeff cellFreq
    rw [norm_prod]
  simp_rw [h1]
  unfold cellIdx
  rw [← Finset.prod_univ_sum
    (f := fun (j : Fin d) (p : ℕ × ℕ) => ‖fejerCoeff N (S j) ((p.1 : ℤ) - p.2)‖)]
  have h2 : ∀ j : Fin d, ∑ p ∈ Finset.range N ×ˢ Finset.range N,
      ‖fejerCoeff N (S j) ((p.1 : ℤ) - p.2)‖ ≤ (N : ℝ) := by
    intro j
    calc ∑ p ∈ Finset.range N ×ˢ Finset.range N, ‖fejerCoeff N (S j) ((p.1 : ℤ) - p.2)‖
        ≤ ∑ _p ∈ Finset.range N ×ˢ Finset.range N, (N : ℝ)⁻¹ :=
          Finset.sum_le_sum fun p _ => norm_fejerCoeff_le N (S j) _
      _ = (N : ℝ) := by
          rw [Finset.sum_const, Finset.card_product, Finset.card_range, nsmul_eq_mul,
            Nat.cast_mul]
          by_cases hN : (N : ℝ) = 0
          · rw [hN]; simp
          · field_simp
  calc ∏ j : Fin d, ∑ p ∈ Finset.range N ×ˢ Finset.range N,
        ‖fejerCoeff N (S j) ((p.1 : ℤ) - p.2)‖
      ≤ ∏ _j : Fin d, (N : ℝ) :=
        Finset.prod_le_prod₀ (fun j _ => Finset.sum_nonneg fun p _ => norm_nonneg _)
          (fun j _ => h2 j)
    _ = (N : ℝ) ^ d := by simp

lemma BoxFourier.vonMangoldtK_mul_orbitVal_congr {a : Ideal (𝓞 K)} (ha : a ≠ ⊥)
    (R : Finset (𝓞 K)ˣ) {f g : 𝓞 K → ℂ} (hfg : ∀ x : 𝓞 K, x ≠ 0 → f x = g x)
    (J : Ideal (𝓞 K)) :
    (vonMangoldtK J : ℂ) * orbitVal a R f J = (vonMangoldtK J : ℂ) * orbitVal a R g J := by
  by_cases hJ : J = ⊥
  · subst hJ
    simp [vonMangoldtK_bot]
  congr 1
  unfold orbitVal
  split_ifs with hP
  · have hg0 : @Submodule.IsPrincipal.generator _ _ _ _ _ (a * J) hP ≠ 0 := by
      intro h0
      have hbot : a * J = ⊥ :=
        (@Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero _ _ _ _ _ (a * J) hP).2 h0
      rcases mul_eq_zero.1 hbot with h | h
      · exact ha h
      · exact hJ h
    exact Finset.sum_congr rfl fun η _ => hfg _ (mul_ne_zero η.ne_zero hg0)
  · rfl

/-- **Steps 3 + 4: smooth polar cells.** Let `H ≡ 1 (mod q)` with transversal `R`, `Φ` a
`q`-periodic function with `|Φ| ≤ 1`, and `λ_{T_1}, …, λ_{T_d}` trivial on `H` with
`N · Σ_j size T_j ≤ (log X)^B`. Then the `Λ_K`-sum over `N J ≤ X` of the `R`-orbit sums of
`Φ(x) ∏_j fejerSmooth N S_j (angle λ_{T_j}(x))` is
`Σ_f cellCoeff f · heckeMain(unitAvg Φ (Σ m_j T_j), Σ m_j T_j, X)` up to
`C · #R · N^d · X (log X)^{-A}`, with `C, X₀` depending only on `K, a, β, A, B`. -/
theorem smooth_cell_heckeSum_error (hH : HeckePrimeSumError)
    (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (a : Ideal (𝓞 K)) (ha : a ≠ ⊥) (β : Basis ι ℤ a) (A B : ℝ) (hA : 1 < A) (hB : 0 < B) :
    ∃ C X₀ : ℝ, 0 ≤ C ∧ ∀ X : ℝ, X₀ ≤ X → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ (H : Subgroup (𝓞 K)ˣ) (R : Finset (𝓞 K)ˣ), IsUnitTransversal H R →
      (∀ h : (𝓞 K)ˣ, h ∈ H → ∃ y : 𝓞 K, (h : 𝓞 K) = 1 + (q : ℤ) • y) →
      ∀ Φ : (ι → ℤ) → ℂ, QPeriodic q Φ → (∀ v, ‖Φ v‖ ≤ 1) →
      ∀ (d : ℕ) (T : Fin d → InfType K),
        (∀ j, ∀ h : (𝓞 K)ˣ, h ∈ H → (T j).eval ((h : 𝓞 K) : K) = 1) →
      ∀ (N : ℕ) (S : Fin d → Set UnitAddCircle),
        (N : ℝ) * ∑ j, (T j).size ≤ Real.log X ^ B →
        ‖∑ J ∈ idealsUpTo K X, (vonMangoldtK J : ℂ) *
            orbitVal a R (fun x => resPart β Φ x *
              ∏ j, (fejerSmooth N (S j) ((T j).angle (x : K)) : ℂ)) J -
          ∑ f ∈ cellIdx d N, cellCoeff N S f *
            heckeMain β q (unitAvg β R Φ (InfType.lin T (cellFreq f)))
              (InfType.lin T (cellFreq f)) X‖ ≤
          C * (R.card : ℝ) * (N : ℝ) ^ d * X * Real.log X ^ (-A) := by
  obtain ⟨C, X₀, hC, h⟩ := detector_heckeSum_error hH K a ha β A B hA hB
  refine ⟨C, max X₀ 1, hC, fun X hX q hq hqB H R hR hHq Φ hΦ hΦ1 d T hT N S hN => ?_⟩
  have hX0 : X₀ ≤ X := le_trans (le_max_left _ _) hX
  have hX1 : (1 : ℝ) ≤ X := le_trans (le_max_right _ _) hX
  have hlog : 0 ≤ Real.log X := Real.log_nonneg hX1
  have hcond : ∀ f ∈ cellIdx d N, (InfType.lin T (cellFreq f)).size ≤ Real.log X ^ B ∧
      SubgroupTwisted H β Φ (InfType.lin T (cellFreq f)) := by
    intro f hf
    refine ⟨?_, ?_⟩
    · refine (InfType.size_lin_le T (cellFreq f)).trans (le_trans ?_ hN)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (T j).size_nonneg
      have hfj := Finset.mem_product.1 (Fintype.mem_piFinset.1 hf j)
      have h1 : (f j).1 < N := Finset.mem_range.1 hfj.1
      have h2 : (f j).2 < N := Finset.mem_range.1 hfj.2
      have h3 : |(((f j).1 : ℤ) - (f j).2)| ≤ (N : ℤ) := by
        rw [abs_le]; constructor <;> omega
      have h4 : |((cellFreq f j : ℤ) : ℝ)| ≤ (N : ℝ) := by
        have : ((|(((f j).1 : ℤ) - (f j).2)| : ℤ) : ℝ) ≤ ((N : ℤ) : ℝ) := by exact_mod_cast h3
        simpa [cellFreq] using this
      exact h4
    · refine subgroupTwisted_of_eval_one β hΦ hHq (fun h hh => ?_)
      rw [InfType.eval_lin T _ _ (BoxFourier.unit_coe_ne_zero h)]
      exact Finset.prod_eq_one fun j _ => by rw [hT j h hh, one_zpow]
  have hb := h X hX0 q hq hqB H R hR Φ hΦ hΦ1 (Fin d → ℕ × ℕ) (cellIdx d N)
    (fun f => InfType.lin T (cellFreq f)) (cellCoeff N S) hcond
  have hsum : ∑ J ∈ idealsUpTo K X, (vonMangoldtK J : ℂ) *
        orbitVal a R (fun x => resPart β Φ x *
          ∏ j, (fejerSmooth N (S j) ((T j).angle (x : K)) : ℂ)) J =
      ∑ J ∈ idealsUpTo K X, (vonMangoldtK J : ℂ) *
        orbitVal a R (fun x => resPart β Φ x *
          ∑ f ∈ cellIdx d N, cellCoeff N S f * (InfType.lin T (cellFreq f)).eval (x : K)) J :=
    Finset.sum_congr rfl fun J _ =>
      BoxFourier.vonMangoldtK_mul_orbitVal_congr ha R (fun x hx0 => by
        rw [prod_fejerSmooth_eval T N S (x : K) (RingOfIntegers.coe_ne_zero_iff.2 hx0)]) J
  rw [hsum]
  refine hb.trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sum_norm_cellCoeff_le N S)
        (mul_nonneg hC (Nat.cast_nonneg _)))
      (by linarith))
    (Real.rpow_nonneg hlog _)

end ManinKP.Kai
