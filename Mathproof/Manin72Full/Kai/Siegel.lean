module

public import Mathproof.Manin72Full.Kai.SiegelLang
public import Mathproof.Manin72Full.Kai.SiegelPos
public import Mathproof.Manin72Full.Kai.SiegelBounds
public import PaperLib.NumberTheory.ClassFieldHecke.ArtinLFunction
import all PaperLib.NumberTheory.ClassFieldHecke.ArtinLFunction
public import PaperLib.NumberTheory.ClassFieldHecke.SiegelLowerBound
import all PaperLib.NumberTheory.ClassFieldHecke.SiegelLowerBound

@[expose] public section

/-!
# K2: Siegel's theorem for real ray class characters of a number field

`siegel_zero_free`: for every number field `K` and every `ε > 0` there is an (ineffective)
`c = c(K, ε) > 0` such that for every modulus `𝔪` and every ray class character `χ` mod `𝔪` with
`χ ≠ 1` and `χ² = 1`, the Hecke `L`-function `L(χ, s)` (TauCeti's `heckeLFunctionC`, the
continuation of the Dirichlet series of `χ` presented at `𝔪`) has no zero in the real interval
`(1 - c N(𝔪)^{-ε}, 1)`.

Proof (Goldfeld/Lang): `F = ζ_K E₀ L(χ₁) L(χ₂) L(χ₁χ₂)` at a common modulus has nonnegative
Dirichlet coefficients (`SiegelPos`); the Siegel–Lang Taylor argument (`SiegelLang`) at a zero
`β₁` of a fixed exceptional `χ₁` gives `F'(1) ≥ c(β₁) N^{-33(1-β₁)}`; the three-lines bounds of
`SiegelBounds` give `F'(1) ≪ N^{15δ} (1 - β)` if `L(χ₂, β) = 0`.
-/

namespace ManinKP.Kai

open Complex Set Metric Filter Topology TauCeti TauCeti.GlobalNumberFields TauCeti.LFunctions
open NumberField.BrauerSiegel NumberField.Hecke
open scoped NumberField

variable {K : Type} [Field K] [NumberField K]

/-- A common multiple of two moduli, of norm `N(𝔪₁) N(𝔪₂)`. -/
noncomputable def mulMod (𝔪₁ 𝔪₂ : Modulus K) : Modulus K := by
  classical
  exact
    { finitePart := 𝔪₁.finitePart * 𝔪₂.finitePart
      finitePart_ne_bot := by
        rw [Ne, Ideal.mul_eq_bot, not_or]
        exact ⟨𝔪₁.finitePart_ne_bot, 𝔪₂.finitePart_ne_bot⟩
      infinitePart := 𝔪₁.infinitePart ∪ 𝔪₂.infinitePart }

theorem dvd_mulMod_left (𝔪₁ 𝔪₂ : Modulus K) : 𝔪₁ ∣ mulMod 𝔪₁ 𝔪₂ :=
  by classical exact Modulus.dvd_iff.mpr ⟨dvd_mul_right _ _, Finset.subset_union_left⟩

theorem dvd_mulMod_right (𝔪₁ 𝔪₂ : Modulus K) : 𝔪₂ ∣ mulMod 𝔪₁ 𝔪₂ :=
  by classical exact Modulus.dvd_iff.mpr ⟨dvd_mul_left _ _, Finset.subset_union_right⟩

theorem mN_mulMod (𝔪₁ 𝔪₂ : Modulus K) : mN (mulMod 𝔪₁ 𝔪₂) = mN 𝔪₁ * mN 𝔪₂ := by
  simp only [mN, mulMod, map_mul, Nat.cast_mul]

/-- The Euler factor removing the primes of `𝔪` from `ζ_K`. -/
noncomputable abbrev E0 (𝔪 : Modulus K) : ℂ → ℂ :=
  (1 : RayClassCharacter (Modulus.one K)).eulerCorrection 𝔪

theorem LSeries_wt_one (𝔪 : Modulus K) {s : ℂ} (hs : 1 < s.re) :
    LSeries (normCoeff K (wt (1 : RayClassCharacter 𝔪))) s =
      NumberField.dedekindZeta K s * E0 𝔪 s := by
  have h1 : (1 : RayClassCharacter 𝔪) =
      (1 : RayClassCharacter (Modulus.one K)).induced (Modulus.one_dvd 𝔪) := (map_one _).symm
  rw [h1, RayClassCharacter.LSeries_induced _ _ hs,
    RayClassCharacter.toUnitaryIdealWeight_one_modulus_one,
    UnitaryIdealWeight.toIdealArithmeticFunction_one,
    dedekindZeta_eq_LSeries_normCoeff_one]

theorem heckeLFunctionC_two_ne_zero {𝔪 : Modulus K} (χ : RayClassCharacter 𝔪) :
    heckeLFunctionC χ 2 ≠ 0 := by
  have hs : (1 : ℝ) < (2 : ℂ).re := by norm_num
  rw [heckeLFunctionC_eq_LSeries χ hs]
  have hsum : Summable (idealTerm K χ.toMultiplicativeIdealWeight.toIdealArithmeticFunction 2) := by
    rw [← RayClassCharacter.val_toUnitaryIdealWeight,
      ← UnitaryIdealWeight.toIdealArithmeticFunction_eq_val]
    exact summable_idealTerm_of_unitary_of_one_lt_re χ.toUnitaryIdealWeight hs
  have := χ.toMultiplicativeIdealWeight.LSeries_ne_zero_of_summable_idealTerm hsum
  rwa [← RayClassCharacter.val_toUnitaryIdealWeight,
    ← UnitaryIdealWeight.toIdealArithmeticFunction_eq_val] at this

/-- Zeros of a fixed nontrivial `L(χ, s)` do not accumulate at `s = 1` from the left. -/
theorem exists_zero_free_left_of_one {𝔪 : Modulus K} (χ : RayClassCharacter 𝔪) (hχ : χ ≠ 1) :
    ∃ η > (0 : ℝ), ∀ β : ℝ, 1 - η < β → β < 1 → heckeLFunctionC χ β ≠ 0 := by
  have hL := differentiable_heckeLFunctionC hχ
  have han : AnalyticOnNhd ℂ (heckeLFunctionC χ) univ :=
    hL.differentiableOn.analyticOnNhd isOpen_univ
  rcases (han 1 (mem_univ _)).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exfalso
    have := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (mem_univ (1 : ℂ)) h (mem_univ (2 : ℂ))
    exact heckeLFunctionC_two_ne_zero χ this
  · obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
    refine ⟨η, hη, fun β hβ1 hβ2 ↦ ?_⟩
    have hd : dist (β : ℂ) 1 = 1 - β := by
      rw [dist_eq_norm, show (β : ℂ) - 1 = ((β - 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
      ring
    refine hball (by rw [hd]; linarith) ?_
    intro h1
    have := congrArg Complex.re (Set.mem_singleton_iff.mp h1)
    simp at this
    linarith

/-- The Goldfeld–Lang lower bound for the four-fold product at a common modulus. -/
theorem exists_fourProduct_lower (K : Type) [Field K] [NumberField K] :
    ∃ B₀ ≥ (1 : ℝ), ∀ (𝔪 : Modulus K) (χ₁ χ₂ : RayClassCharacter 𝔪), χ₁ ≠ 1 → χ₂ ≠ 1 →
      χ₁ * χ₂ ≠ 1 → χ₁ ^ 2 = 1 → χ₂ ^ 2 = 1 →
      ∀ β : ℝ, 3 / 4 ≤ β → β < 1 → heckeLFunctionC χ₁ β = 0 →
      ((1 - β) / (2 * Real.exp 1)) * (48 * (B₀ * mN 𝔪 ^ (11 / 2 : ℝ))) ^ (-6 * (1 - β)) ≤
        ‖dedekindZetaMulSubOne K 1‖ * (‖heckeLFunctionC χ₁ 1‖ *
          (‖heckeLFunctionC χ₂ 1‖ * ‖heckeLFunctionC (χ₁ * χ₂) 1‖)) := by
  obtain ⟨CZ, hCZ, hZ⟩ := exists_norm_dedekindZetaMulSubOne_le
  obtain ⟨M, hM, hball⟩ := exists_ball_bound K
  set n := Module.finrank ℚ K
  set CZ' : ℝ := CZ ^ n * ((NumberField.discr K).natAbs : ℝ) ^ 2
  have hCZ' : 1 ≤ CZ' := by
    have h1 : 1 ≤ CZ ^ n := one_le_pow₀ (by linarith)
    have h2 : (1 : ℝ) ≤ ((NumberField.discr K).natAbs : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ ((NumberField.discr K).natAbs : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr
          (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K))
      nlinarith
    exact one_le_mul_of_one_le_of_one_le h1 h2
  refine ⟨CZ' * M ^ 3, one_le_mul_of_one_le_of_one_le hCZ' (one_le_pow₀ hM),
    fun 𝔪 χ₁ χ₂ h₁ h₂ h₁₂ hr₁ hr₂ β hβlo hβhi hzero ↦ ?_⟩
  set N := mN 𝔪
  have hN1 : 1 ≤ N := one_le_mN 𝔪
  set f : ℂ → ℂ := fun s ↦ dedekindZetaMulSubOne K s * E0 𝔪 s *
    (heckeLFunctionC χ₁ s * (heckeLFunctionC χ₂ s * heckeLFunctionC (χ₁ * χ₂) s))
  have hd1 := differentiable_heckeLFunctionC h₁
  have hd2 := differentiable_heckeLFunctionC h₂
  have hd12 := differentiable_heckeLFunctionC h₁₂
  have hf_diff : DifferentiableOn ℂ f {s : ℂ | 0 < s.re} :=
    ((differentiableOn_dedekindZetaMulSubOne (K := K)).mul
      ((1 : RayClassCharacter (Modulus.one K)).differentiable_eulerCorrection 𝔪).differentiableOn).mul
      ((hd1.mul (hd2.mul hd12)).differentiableOn)
  have hfL : ∀ s : ℂ, 1 < s.re →
      f s = (s - 1) * LSeries (normCoeff K (fourFn χ₁ χ₂)) s := by
    intro s hs
    have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
    have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
    simp only [f]
    rw [LSeries_fourFn_eq χ₁ χ₂ hs, LSeries_wt_one 𝔪 hs,
      dedekindZetaMulSubOne_eq_mul (K := K) hs0 hs1,
      dedekindZetaCont_eq_dedekindZeta_of_one_lt_re (K := K) hs, heckeLFunctionC_eq_LSeries χ₁ hs,
      heckeLFunctionC_eq_LSeries χ₂ hs, heckeLFunctionC_eq_LSeries (χ₁ * χ₂) hs]
    ring
  set B : ℝ := CZ' * M ^ 3 * N ^ (11 / 2 : ℝ)
  have hB1 : 1 ≤ B := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hCZ' (one_le_pow₀ hM)) (Real.one_le_rpow hN1 (by norm_num))
  have hB : ∀ s ∈ closedBall (2 : ℂ) (3 / 2), ‖f s‖ ≤ B := by
    intro s hs
    have hds : ‖s - 2‖ ≤ 3 / 2 := by rw [← dist_eq_norm]; exact mem_closedBall.mp hs
    have hre : |(s - 2).re| ≤ 3 / 2 := (Complex.abs_re_le_norm _).trans hds
    rw [Complex.sub_re, abs_le] at hre
    have hre2 : (2 : ℂ).re = 2 := by norm_num
    rw [hre2] at hre
    have e1 := hZ K s hs
    have e2 := norm_eulerCorrection_le (1 : RayClassCharacter (Modulus.one K)) 𝔪 (s := s)
      (by linarith)
    have l1 := hball 𝔪 χ₁ h₁ s hs
    have l2 := hball 𝔪 χ₂ h₂ s hs
    have l3 := hball 𝔪 (χ₁ * χ₂) h₁₂ s hs
    have hpow : N ^ (11 / 2 : ℝ) = N * (N ^ (3 / 2 : ℝ)) ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
        show (11 / 2 : ℝ) = 1 + 3 / 2 * ((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_add (by linarith), Real.rpow_one]
    simp only [f]
    simp only [norm_mul]
    have hP : 0 ≤ N ^ (3 / 2 : ℝ) := by positivity
    calc ‖dedekindZetaMulSubOne K s‖ * ‖E0 𝔪 s‖ *
          (‖heckeLFunctionC χ₁ s‖ * (‖heckeLFunctionC χ₂ s‖ * ‖heckeLFunctionC (χ₁ * χ₂) s‖))
        ≤ CZ' * N * ((M * N ^ (3 / 2 : ℝ)) * ((M * N ^ (3 / 2 : ℝ)) * (M * N ^ (3 / 2 : ℝ)))) := by
          gcongr
      _ = B := by simp only [B]; rw [hpow]; ring
  have hfβ : 0 ≤ (f β).re := by
    simp only [f]; rw [hzero]; simp
  have hSL := siegelLang_abstract (normCoeff_fourFn_nonneg hr₁ hr₂) (abscissa_fourFn_lt_two χ₁ χ₂)
    (one_le_re_LSeries_fourFn_two hr₁ hr₂) hf_diff hfL hB1 hB hβlo hβhi hfβ
  refine hSL.trans ((Complex.re_le_norm _).trans ?_)
  simp only [f]
  rw [norm_mul, norm_mul]
  have hE := norm_eulerCorrection_one_one_le 𝔪
  calc ‖dedekindZetaMulSubOne K 1‖ * ‖E0 𝔪 1‖ *
        ‖heckeLFunctionC χ₁ 1 * (heckeLFunctionC χ₂ 1 * heckeLFunctionC (χ₁ * χ₂) 1)‖
      ≤ ‖dedekindZetaMulSubOne K 1‖ * 1 *
        ‖heckeLFunctionC χ₁ 1 * (heckeLFunctionC χ₂ 1 * heckeLFunctionC (χ₁ * χ₂) 1)‖ := by
        gcongr
    _ = _ := by rw [norm_mul, norm_mul]; ring

theorem induced_sq_eq_one {𝔪 𝔫 : Modulus K} (h : 𝔪 ∣ 𝔫) {χ : RayClassCharacter 𝔪}
    (hχ : χ ^ 2 = 1) : (χ.induced h) ^ 2 = 1 := by
  rw [← map_pow, hχ, map_one]

theorem eq_of_mul_eq_one_of_sq {𝔪 : Modulus K} {ψ₁ ψ₂ : RayClassCharacter 𝔪} (h₁ : ψ₁ ^ 2 = 1)
    (h : ψ₁ * ψ₂ = 1) : ψ₂ = ψ₁ := by
  refine MonoidHom.ext fun c ↦ ?_
  have e1 : ψ₁ c * ψ₂ c = 1 := by simpa using DFunLike.congr_fun h c
  have e2 : ψ₁ c * ψ₁ c = 1 := by
    have := DFunLike.congr_fun h₁ c
    rw [sq] at this
    simpa using this
  calc ψ₂ c = (ψ₁ c * ψ₁ c) * ψ₂ c := by rw [e2, one_mul]
    _ = ψ₁ c * (ψ₁ c * ψ₂ c) := mul_assoc _ _ _
    _ = ψ₁ c := by rw [e1, mul_one]

/-- Zeros of `L(χ↑𝔫)` in `(0, 1)` are zeros of `L(χ)`. -/
theorem heckeLFunctionC_eq_zero_of_induced {𝔪 𝔫 : Modulus K} (h : 𝔪 ∣ 𝔫)
    {χ : RayClassCharacter 𝔪} (hχ : χ ≠ 1) {β : ℝ} (hβ : 0 < β)
    (hz : heckeLFunctionC (χ.induced h) β = 0) : heckeLFunctionC χ β = 0 := by
  rw [heckeLFunctionC_induced h χ hχ] at hz
  rcases mul_eq_zero.mp hz with h0 | h0
  · exact h0
  · exact absurd h0 (χ.eulerCorrection_ne_zero 𝔫 (by simpa using hβ.ne'))

/-- **Siegel's theorem** (ineffective) for real ray class characters of a number field. -/
theorem siegel_zero_free (K : Type) [Field K] [NumberField K] {ε : ℝ} (hε : 0 < ε) :
    ∃ c > (0 : ℝ), ∀ (𝔪 : Modulus K) (χ : RayClassCharacter 𝔪), χ ≠ 1 → χ ^ 2 = 1 →
      ∀ β : ℝ, 1 - c * mN 𝔪 ^ (-ε) < β → β < 1 → heckeLFunctionC χ β ≠ 0 := by
  set δ : ℝ := min (ε / 30) (1 / 4)
  set η₀ : ℝ := min (ε / 66) (1 / 4)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ4 : δ ≤ 1 / 4 := min_le_right _ _
  have hδε : δ ≤ ε / 30 := min_le_left _ _
  have hη : 0 < η₀ := lt_min (by linarith) (by norm_num)
  have hη4 : η₀ ≤ 1 / 4 := min_le_right _ _
  have hηε : η₀ ≤ ε / 66 := min_le_left _ _
  have hNε : ∀ 𝔪 : Modulus K, mN 𝔪 ^ (-ε) ≤ 1 := fun 𝔪 ↦
    Real.rpow_le_one_of_one_le_of_nonpos (one_le_mN 𝔪) (by linarith)
  have hNε0 : ∀ 𝔪 : Modulus K, 0 < mN 𝔪 ^ (-ε) := fun 𝔪 ↦ Real.rpow_pos_of_pos (mN_pos 𝔪) _
  by_cases hA : ∀ (𝔪 : Modulus K) (χ : RayClassCharacter 𝔪), χ ≠ 1 → χ ^ 2 = 1 →
      ∀ β : ℝ, 1 - η₀ ≤ β → β < 1 → heckeLFunctionC χ β ≠ 0
  · refine ⟨η₀, hη, fun 𝔪 χ hχ hr β hβ1 hβ2 ↦ hA 𝔪 χ hχ hr β ?_ hβ2⟩
    have := mul_le_mul_of_nonneg_left (hNε 𝔪) hη.le
    linarith
  push Not at hA
  obtain ⟨𝔪₁, χ₁, h₁, hr₁, β₁, hβ₁lo, hβ₁hi, hβ₁z⟩ := hA
  obtain ⟨η₁, hη₁, hfree₁⟩ := exists_zero_free_left_of_one χ₁ h₁
  obtain ⟨M, hM, hnear⟩ := exists_near_one_bounds K hδ hδ4
  obtain ⟨B₀, hB₀, hfour⟩ := exists_fourProduct_lower K
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = 1 - β₁ := ⟨_, rfl⟩
  have hγ0 : 0 < γ := by rw [hγ]; linarith
  have hγη : γ ≤ η₀ := by rw [hγ]; linarith
  obtain ⟨CZ, hCZdef⟩ : ∃ CZ : ℝ, CZ = max ‖dedekindZetaMulSubOne K 1‖ 1 := ⟨_, rfl⟩
  have hCZ : 0 < CZ := by rw [hCZdef]; exact lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨Lc, hLcdef⟩ : ∃ Lc : ℝ, Lc = (γ / (2 * Real.exp 1)) * (48 * B₀) ^ (-6 * γ) :=
    ⟨_, rfl⟩
  have hLc : 0 < Lc := by
    rw [hLcdef]
    exact mul_pos (div_pos hγ0 (by positivity)) (Real.rpow_pos_of_pos (by linarith) _)
  obtain ⟨Kc, hKcdef⟩ : ∃ Kc : ℝ, Kc = CZ * M ^ 3 := ⟨_, rfl⟩
  have hKc : 0 < Kc := by rw [hKcdef]; exact mul_pos hCZ (pow_pos (by linarith) 3)
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = min (min η₁ δ) (Lc / Kc * mN 𝔪₁ ^ (-ε)) := ⟨_, rfl⟩
  have hc : 0 < c := by
    rw [hcdef]; exact lt_min (lt_min hη₁ hδ) (mul_pos (div_pos hLc hKc) (hNε0 𝔪₁))
  refine ⟨c, hc, fun 𝔪₂ χ₂ h₂ hr₂ β hβ1 hβ2 hz ↦ ?_⟩
  have hcN : c * mN 𝔪₂ ^ (-ε) ≤ c := by
    have := mul_le_mul_of_nonneg_left (hNε 𝔪₂) hc.le; linarith
  have hβη₁ : 1 - η₁ < β := by
    have : c ≤ η₁ := by rw [hcdef]; exact (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hβδ : 1 - δ ≤ β := by
    have : c ≤ δ := by rw [hcdef]; exact (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hβpos : 0 < β := by linarith
  set 𝔪 := mulMod 𝔪₁ 𝔪₂
  set ψ₁ := χ₁.induced (dvd_mulMod_left 𝔪₁ 𝔪₂)
  set ψ₂ := χ₂.induced (dvd_mulMod_right 𝔪₁ 𝔪₂)
  have hψ₁ : ψ₁ ≠ 1 := induced_ne_one _ h₁
  have hψ₂ : ψ₂ ≠ 1 := induced_ne_one _ h₂
  have hrψ₁ : ψ₁ ^ 2 = 1 := induced_sq_eq_one _ hr₁
  have hrψ₂ : ψ₂ ^ 2 = 1 := induced_sq_eq_one _ hr₂
  have hzψ₂ : heckeLFunctionC ψ₂ β = 0 := by
    show heckeLFunctionC (χ₂.induced (dvd_mulMod_right 𝔪₁ 𝔪₂)) β = 0
    rw [heckeLFunctionC_induced _ χ₂ h₂, hz, zero_mul]
  by_cases h12 : ψ₁ * ψ₂ = 1
  · -- same character at `𝔪`: then `β` is a zero of `L(χ₁)` close to `1`
    have heq : ψ₂ = ψ₁ := eq_of_mul_eq_one_of_sq hrψ₁ h12
    rw [heq] at hzψ₂
    exact hfree₁ β hβη₁ hβ2 (heckeLFunctionC_eq_zero_of_induced _ h₁ hβpos hzψ₂)
  · have hzψ₁ : heckeLFunctionC ψ₁ β₁ = 0 := by
      show heckeLFunctionC (χ₁.induced (dvd_mulMod_left 𝔪₁ 𝔪₂)) β₁ = 0
      rw [heckeLFunctionC_induced _ χ₁ h₁, hβ₁z, zero_mul]
    have hlow := hfour 𝔪 ψ₁ ψ₂ hψ₁ hψ₂ h12 hrψ₁ hrψ₂ β₁ (by linarith) hβ₁hi hzψ₁
    set N := mN 𝔪
    have hN1 : 1 ≤ N := one_le_mN 𝔪
    have hN0 : 0 < N := mN_pos 𝔪
    obtain ⟨u1, -⟩ := hnear 𝔪 ψ₁ hψ₁
    obtain ⟨u12, -⟩ := hnear 𝔪 (ψ₁ * ψ₂) h12
    obtain ⟨-, u2⟩ := hnear 𝔪 ψ₂ hψ₂
    have u2' := u2 β hβδ hβ2.le
    rw [hzψ₂, sub_zero] at u2'
    -- left side: `Lc · N^{-33γ}`
    have hlhs : ((1 - β₁) / (2 * Real.exp 1)) *
        (48 * (B₀ * N ^ (11 / 2 : ℝ))) ^ (-6 * (1 - β₁)) = Lc * N ^ (-33 * γ) := by
      rw [hLcdef, ← hγ, show 48 * (B₀ * N ^ (11 / 2 : ℝ)) = (48 * B₀) * N ^ (11 / 2 : ℝ) by ring,
        Real.mul_rpow (by linarith) (Real.rpow_nonneg hN0.le _), ← Real.rpow_mul hN0.le,
        show (11 / 2 : ℝ) * (-6 * γ) = -33 * γ by ring]
      ring
    rw [hlhs] at hlow
    -- right side: `≤ Kc · N^{15δ} (1 - β)`
    have hZ1 : ‖dedekindZetaMulSubOne K 1‖ ≤ CZ := by rw [hCZdef]; exact le_max_left _ _
    have hrhs : ‖dedekindZetaMulSubOne K 1‖ * (‖heckeLFunctionC ψ₁ 1‖ *
        (‖heckeLFunctionC ψ₂ 1‖ * ‖heckeLFunctionC (ψ₁ * ψ₂) 1‖)) ≤
        Kc * N ^ (15 * δ) * (1 - β) := by
      have hsplit : N ^ (15 * δ) = N ^ (3 * δ) * (N ^ (9 * δ) * N ^ (3 * δ)) := by
        rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]; congr 1; ring
      calc _ ≤ CZ * ((M * N ^ (3 * δ)) * ((M * N ^ (9 * δ) * (1 - β)) * (M * N ^ (3 * δ)))) := by
            gcongr
        _ = Kc * N ^ (15 * δ) * (1 - β) := by rw [hKcdef, hsplit]; ring
    have hmain : Lc * N ^ (-33 * γ) ≤ Kc * N ^ (15 * δ) * (1 - β) := hlow.trans hrhs
    -- hence `Lc N^{-ε} ≤ Kc (1 - β)`
    have hexp : -ε ≤ -33 * γ - 15 * δ := by nlinarith
    have hNe : N ^ (-ε) * N ^ (15 * δ) ≤ N ^ (-33 * γ) := by
      rw [← Real.rpow_add hN0]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have hpos15 : 0 < N ^ (15 * δ) := Real.rpow_pos_of_pos hN0 _
    have hkey : Lc * N ^ (-ε) ≤ Kc * (1 - β) := by
      have h1 : Lc * N ^ (-ε) * N ^ (15 * δ) ≤ Kc * (1 - β) * N ^ (15 * δ) := by
        calc Lc * N ^ (-ε) * N ^ (15 * δ) = Lc * (N ^ (-ε) * N ^ (15 * δ)) := by ring
          _ ≤ Lc * N ^ (-33 * γ) := mul_le_mul_of_nonneg_left hNe hLc.le
          _ ≤ Kc * N ^ (15 * δ) * (1 - β) := hmain
          _ = Kc * (1 - β) * N ^ (15 * δ) := by ring
      exact le_of_mul_le_mul_right h1 hpos15
    have hNsplit : N ^ (-ε) = mN 𝔪₁ ^ (-ε) * mN 𝔪₂ ^ (-ε) := by
      show mN (mulMod 𝔪₁ 𝔪₂) ^ (-ε) = _
      rw [mN_mulMod, Real.mul_rpow (mN_pos 𝔪₁).le (mN_pos 𝔪₂).le]
    have hc2 : c ≤ Lc / Kc * mN 𝔪₁ ^ (-ε) := by rw [hcdef]; exact min_le_right _ _
    have h1β : 1 - β < c * mN 𝔪₂ ^ (-ε) := by linarith
    have : Lc / Kc * mN 𝔪₁ ^ (-ε) * mN 𝔪₂ ^ (-ε) ≤ 1 - β := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hKc, mul_assoc, ← hNsplit]
      linarith
    have := mul_le_mul_of_nonneg_right hc2 (hNε0 𝔪₂).le
    linarith

end ManinKP.Kai
