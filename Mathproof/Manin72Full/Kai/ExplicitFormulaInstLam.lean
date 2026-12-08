module

public import Mathproof.Manin72Full.Kai.ZeroFreePos
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.ResidueDegree
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.ResidueDegree
public import Mathlib.Analysis.SpecialFunctions.Log.Monotone

@[expose] public section

/-!
# Instances for the abstract explicit formula: the coefficient sequence `lam` and the bound `M`

For a unitary ideal weight `w` of a number field `K` with `d.coeff = normCoeff K w`:

* `lamOf w n = ∑_{N(P)^(k+1) = n} log N(P) · w(P)^(k+1)` (the von Mangoldt-weighted prime-power
  sum, regrouped by norm);
* `lseriesSummable_lamOf`, `LSeries_lamOf` : for `Re s > 1`, `LSeries (lamOf w) s = -L'/L(s)`;
* `norm_logDeriv_normCoeff_two_le` : `|L'/L(2)| ≤ [K:ℚ] · hlConst`, with the absolute constant
  `hlConst = (4/3) · ∑_m log m / m^2`, uniformly in `w`.
-/

open Complex
open TauCeti TauCeti.LFunctions
open IsDedekindDomain
open scoped NumberField

namespace ManinKP.Kai

section Lam

variable {K : Type*} [Field K] [NumberField K]

/-- The norm of the prime power `P^(k+1)`. -/
noncomputable def ppNorm (pe : HeightOneSpectrum (𝓞 K) × ℕ) : ℕ :=
  Ideal.absNorm pe.1.asIdeal ^ (pe.2 + 1)

/-- The von Mangoldt-weighted coefficient `log N(P) · w(P)^(k+1)` of the prime power `P^(k+1)`. -/
noncomputable def ppCoeff (w : MultiplicativeIdealWeight K)
    (pe : HeightOneSpectrum (𝓞 K) × ℕ) : ℂ :=
  Complex.log (Ideal.absNorm pe.1.asIdeal : ℂ) * w pe.1.asIdeal ^ (pe.2 + 1)

/-- The Dirichlet coefficients of `-L'/L` for the weight `w`:
`lamOf w n = ∑_{N(P)^(k+1) = n} log N(P) · w(P)^(k+1)`. -/
noncomputable def lamOf (w : MultiplicativeIdealWeight K) (n : ℕ) : ℂ :=
  ∑' pe : (ppNorm (K := K) ⁻¹' {n}), ppCoeff w pe.1

theorem ppNorm_pos (pe : HeightOneSpectrum (𝓞 K) × ℕ) : 0 < ppNorm pe :=
  pow_pos (absNorm_pos_zf pe.1) _

theorem natCast_pow_cpow (N k : ℕ) (s : ℂ) : (((N ^ k : ℕ) : ℂ)) ^ s = ((N : ℂ) ^ s) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Nat.cast_mul, Complex.natCast_mul_natCast_cpow, ih, pow_succ]

theorem ppTerm_eq (w : MultiplicativeIdealWeight K) (s : ℂ)
    (pe : HeightOneSpectrum (𝓞 K) × ℕ) :
    ppTerm w s pe = -(ppCoeff w pe / ((ppNorm pe : ℕ) : ℂ) ^ s) := by
  unfold ppTerm ppCoeff ppNorm
  rw [natCast_pow_cpow, div_pow, mul_div_assoc]

theorem term_lamOf (w : MultiplicativeIdealWeight K) (s : ℂ) (n : ℕ) :
    LSeries.term (lamOf w) s n = ∑' pe : (ppNorm (K := K) ⁻¹' {n}), -ppTerm w s pe.1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [LSeries.term_zero]
    haveI : IsEmpty (ppNorm (K := K) ⁻¹' {0}) :=
      ⟨fun pe ↦ (ppNorm_pos pe.1).ne' pe.2⟩
    rw [tsum_empty]
  · rw [LSeries.term_of_ne_zero hn.ne', lamOf, ← tsum_div_const]
    refine tsum_congr fun pe ↦ ?_
    have h : ppNorm pe.1 = n := pe.2
    rw [ppTerm_eq, neg_neg, h]

/-- The Dirichlet series of `lamOf w` converges absolutely to `-L'/L` on `Re s > 1`. -/
theorem hasSum_term_lamOf (w : UnitaryIdealWeight K) {s : ℂ} (hs : 1 < s.re) :
    HasSum (LSeries.term (lamOf w.1) s)
      (-logDeriv (LSeries (normCoeff K w.1.toIdealArithmeticFunction)) s) := by
  have h0 : HasSum (fun pe ↦ -ppTerm w.1 s pe) (-∑' pe, ppTerm w.1 s pe) :=
    (summable_ppTerm w hs).hasSum.neg
  have h1 := h0.tsum_fiberwise (ppNorm (K := K))
  rw [logDeriv_normCoeff_eq_tsum w hs]
  convert h1 using 1
  funext n
  exact term_lamOf w.1 s n

theorem lseriesSummable_lamOf (w : UnitaryIdealWeight K) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (lamOf w.1) s :=
  (hasSum_term_lamOf w hs).summable

theorem LSeries_lamOf (w : UnitaryIdealWeight K) {s : ℂ} (hs : 1 < s.re) :
    LSeries (lamOf w.1) s = -logDeriv (LSeries (normCoeff K w.1.toIdealArithmeticFunction)) s :=
  (hasSum_term_lamOf w hs).tsum_eq

/-- The form consumed by `explicit_formula_exact`: the identity on the line `Re s = 2`. -/
theorem LSeries_lamOf_two_line (w : UnitaryIdealWeight K) (t : ℝ) :
    LSeries (lamOf w.1) (2 + t * I) =
      -logDeriv (LSeries (normCoeff K w.1.toIdealArithmeticFunction)) (2 + t * I) :=
  LSeries_lamOf w (by simp)

theorem lseriesSummable_lamOf_two (w : UnitaryIdealWeight K) :
    LSeriesSummable (lamOf w.1) 2 :=
  lseriesSummable_lamOf w (by norm_num)

/-! ### The uniform bound for `L'/L(2)` -/

/-- `log m / m^2`. -/
noncomputable def hlG (m : ℕ) : ℝ := Real.log m / (m : ℝ) ^ (2 : ℝ)

/-- The absolute constant `(4/3) · ∑_m log m / m^2`. -/
noncomputable def hlConst : ℝ := 4 / 3 * ∑' m : ℕ, hlG m

theorem hlG_nonneg (m : ℕ) : 0 ≤ hlG m :=
  div_nonneg (Real.log_natCast_nonneg m) (Real.rpow_nonneg (Nat.cast_nonneg m) _)

theorem summable_hlG : Summable hlG := by
  have hs : Summable fun m : ℕ ↦ 2 * (m : ℝ) ^ (-(3 / 2) : ℝ) :=
    (Real.summable_nat_rpow.2 (by norm_num)).mul_left 2
  refine Summable.of_nonneg_of_le hlG_nonneg (fun m ↦ ?_) hs
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [hlG, Nat.cast_zero, Real.log_zero, zero_div]
    positivity
  · have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hl := Real.log_le_rpow_div hm'.le (by norm_num : (0 : ℝ) < 1 / 2)
    have hp : 0 < (m : ℝ) ^ (2 : ℝ) := Real.rpow_pos_of_pos hm' _
    unfold hlG
    rw [div_le_iff₀ hp]
    have e : (m : ℝ) ^ (-(3 / 2) : ℝ) * (m : ℝ) ^ (2 : ℝ) = (m : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hm']; norm_num
    calc Real.log m ≤ (m : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) := hl
      _ = 2 * (m : ℝ) ^ (-(3 / 2) : ℝ) * (m : ℝ) ^ (2 : ℝ) := by rw [mul_assoc, e]; ring

theorem hlConst_nonneg : 0 ≤ hlConst :=
  mul_nonneg (by norm_num) (tsum_nonneg hlG_nonneg)

theorem exp_half_le_two : Real.exp (2 : ℝ)⁻¹ ≤ 2 := by
  refine (Real.le_log_iff_exp_le two_pos).1 ?_
  have := Real.log_two_gt_d9
  norm_num at this ⊢
  linarith

theorem rationalPrimeBelow_le_absNorm (P : HeightOneSpectrum (𝓞 K)) :
    rationalPrimeBelow P ≤ Ideal.absNorm P.asIdeal := by
  have h := absNorm_eq_rationalPrimeBelow_pow P
  have h1 := NumberField.HeightOneSpectrum.one_lt_absNorm P
  rw [h] at h1 ⊢
  exact Nat.le_self_pow (fun h0 ↦ by rw [h0, pow_zero] at h1; exact lt_irrefl _ h1) _

theorem hl_aux (N p k : ℕ) (hp2 : 2 ≤ p) (hpN : p ≤ N) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    Real.log N * ‖z / (N : ℂ) ^ (2 : ℂ)‖ ^ (k + 1) ≤ hlG p * (1 / 4 : ℝ) ^ k := by
  have hN0 : 0 < N := by omega
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  have hNR : (p : ℝ) ≤ N := by exact_mod_cast hpN
  have hN2 : (2 : ℝ) ≤ N := hpR.trans hNR
  have hnorm : ‖((N : ℂ)) ^ (2 : ℂ)‖ = (N : ℝ) ^ (2 : ℝ) := by
    rw [Complex.norm_natCast_cpow_of_pos hN0]; simp
  have hNpow : 0 < (N : ℝ) ^ (2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have h4 : (4 : ℝ) ≤ (N : ℝ) ^ (2 : ℝ) := by rw [Real.rpow_two]; nlinarith
  have hr0 : 0 ≤ ((N : ℝ) ^ (2 : ℝ))⁻¹ := (inv_pos.2 hNpow).le
  have hr4 : ((N : ℝ) ^ (2 : ℝ))⁻¹ ≤ 1 / 4 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) h4
  have hlog0 : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hzr : ‖z / (N : ℂ) ^ (2 : ℂ)‖ ≤ ((N : ℝ) ^ (2 : ℝ))⁻¹ := by
    rw [norm_div, hnorm, div_eq_mul_inv]
    exact mul_le_of_le_one_left hr0 hz
  have hanti : Real.log N * ((N : ℝ) ^ (2 : ℝ))⁻¹ ≤ hlG p := by
    have h := Real.log_div_self_rpow_antitoneOn (a := 2) two_pos
      (show (p : ℝ) ∈ Set.Ici (Real.exp (2 : ℝ)⁻¹) from exp_half_le_two.trans hpR)
      (show (N : ℝ) ∈ Set.Ici (Real.exp (2 : ℝ)⁻¹) from exp_half_le_two.trans hN2) hNR
    rw [← div_eq_mul_inv]; exact h
  calc Real.log N * ‖z / (N : ℂ) ^ (2 : ℂ)‖ ^ (k + 1)
      ≤ Real.log N * (((N : ℝ) ^ (2 : ℝ))⁻¹) ^ (k + 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hzr _) hlog0
    _ = (Real.log N * ((N : ℝ) ^ (2 : ℝ))⁻¹) * (((N : ℝ) ^ (2 : ℝ))⁻¹) ^ k := by ring
    _ ≤ hlG p * (1 / 4 : ℝ) ^ k :=
        mul_le_mul hanti (pow_le_pow_left₀ hr0 hr4 _) (pow_nonneg hr0 _) (hlG_nonneg p)

theorem norm_ppTerm_two_le (w : UnitaryIdealWeight K) (pe : HeightOneSpectrum (𝓞 K) × ℕ) :
    ‖ppTerm w.1 2 pe‖ ≤ hlG (rationalPrimeBelow pe.1) * (1 / 4 : ℝ) ^ pe.2 := by
  have hterm : ‖ppTerm w.1 2 pe‖ = Real.log (Ideal.absNorm pe.1.asIdeal : ℝ) *
      ‖w.1 pe.1.asIdeal / ((Ideal.absNorm pe.1.asIdeal : ℕ) : ℂ) ^ (2 : ℂ)‖ ^ (pe.2 + 1) := by
    unfold ppTerm
    rw [norm_neg, norm_mul, norm_pow, log_absNorm_eq, Complex.norm_real,
      Real.norm_of_nonneg (log_absNorm_nonneg pe.1)]
  rw [hterm]
  exact hl_aux _ _ _ (prime_rationalPrimeBelow pe.1).two_le (rationalPrimeBelow_le_absNorm pe.1) _
    (w.norm_le_one _)

/-- **Uniform bound for `L'/L(2)`**: for every unitary ideal weight `w` of `K`,
`|L'/L(2)| ≤ [K:ℚ] · hlConst`, with `hlConst = (4/3) ∑_m log m / m^2` absolute. -/
theorem norm_logDeriv_normCoeff_two_le (w : UnitaryIdealWeight K) :
    ‖logDeriv (LSeries (normCoeff K w.1.toIdealArithmeticFunction)) 2‖ ≤
      (Module.finrank ℚ K : ℝ) * hlConst := by
  have h2 : 1 < (2 : ℂ).re := by norm_num
  rw [logDeriv_normCoeff_eq_tsum w h2]
  have hsn := (summable_ppTerm w h2).norm
  refine (norm_tsum_le_tsum_norm hsn).trans ?_
  have hS0 : 0 ≤ ∑' m, hlG m := tsum_nonneg hlG_nonneg
  refine Real.tsum_le_of_sum_le (fun pe ↦ norm_nonneg _) fun u ↦ ?_
  classical
  have hsub : u ⊆ (u.image Prod.fst) ×ˢ (u.image Prod.snd) := fun pe hpe ↦
    Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hpe, Finset.mem_image_of_mem _ hpe⟩
  have hgeo : ∑ k ∈ u.image Prod.snd, (1 / 4 : ℝ) ^ k ≤ 4 / 3 := by
    have h := sum_le_hasSum (u.image Prod.snd) (fun k _ ↦ by positivity)
      (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num))
    have e : (1 - (1 / 4 : ℝ))⁻¹ = 4 / 3 := by norm_num
    rw [e] at h
    exact h
  have hF := sum_comp_rationalPrimeBelow_le_finrank_mul_tsum hlG_nonneg summable_hlG
    (u.image Prod.fst)
  calc ∑ pe ∈ u, ‖ppTerm w.1 2 pe‖
      ≤ ∑ pe ∈ u, hlG (rationalPrimeBelow pe.1) * (1 / 4 : ℝ) ^ pe.2 :=
        Finset.sum_le_sum fun pe _ ↦ norm_ppTerm_two_le w pe
    _ ≤ ∑ pe ∈ (u.image Prod.fst) ×ˢ (u.image Prod.snd),
          hlG (rationalPrimeBelow pe.1) * (1 / 4 : ℝ) ^ pe.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun pe _ _ ↦
          mul_nonneg (hlG_nonneg _) (by positivity)
    _ = (∑ P ∈ u.image Prod.fst, hlG (rationalPrimeBelow P)) *
          ∑ k ∈ u.image Prod.snd, (1 / 4 : ℝ) ^ k := by
        rw [Finset.sum_product, Finset.sum_mul_sum]
    _ ≤ ((Module.finrank ℚ K : ℝ) * ∑' m, hlG m) * (4 / 3) :=
        mul_le_mul hF hgeo (Finset.sum_nonneg fun _ _ ↦ by positivity)
          (mul_nonneg (Nat.cast_nonneg _) hS0)
    _ = (Module.finrank ℚ K : ℝ) * hlConst := by unfold hlConst; ring

end Lam

end ManinKP.Kai
