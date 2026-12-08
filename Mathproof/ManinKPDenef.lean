module

public import Mathproof.ManinKPSpan
public import Mathproof.ManinKPTransitivity
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.ConvexBody
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.Algebra.QuadraticAlgebra.Basic

@[expose] public section

open scoped BigOperators ENNReal NNReal NumberField

namespace ManinKP.Denef

open NumberField InfinitePlace NumberField.mixedEmbedding

variable {K : Type*} [Field K] [NumberField K]

/-- The asymmetric integral parameter used in Denef's Pell argument. The bound at
the distinguished place and the common bound at the remaining places are independent. -/
theorem exists_ringOfIntegers_large_at_place (w₀ : InfinitePlace K)
    (B ε : ℝ) (hε : 0 < ε) :
    ∃ a : 𝓞 K, B < w₀ a ∧ ∀ w : InfinitePlace K, w ≠ w₀ → w a < ε := by
  classical
  obtain ⟨q, hq⟩ := exists_nat_gt (max B 1)
  have hq₁ : (1 : ℝ) < q := (le_max_right B 1).trans_lt hq
  have hqpos : (0 : ℝ) < q := zero_lt_one.trans hq₁
  let η : ℝ≥0 := ⟨min (1 / 2) (ε / q), le_of_lt (lt_min (by norm_num) (div_pos hε hqpos))⟩
  have hη : 0 < η := by
    apply NNReal.coe_pos.mp
    exact lt_min (by norm_num) (div_pos hε hqpos)
  obtain ⟨A, hA⟩ : ∃ A : ℕ,
      minkowskiBound K 1 < (convexBodyLTFactor K) * A := by
    conv => congr; ext; rw [mul_comm]
    exact ENNReal.exists_nat_mul_gt
      (ENNReal.coe_ne_zero.mpr (convexBodyLTFactor_ne_zero K))
      (ne_of_lt (minkowskiBound_lt_top K 1))
  obtain ⟨g, hg, hprod⟩ := adjust_f (K := K) (f := fun _ => η) (w₁ := w₀)
    (A : ℝ≥0) (fun _ _ => hη.ne')
  have hvol : minkowskiBound K 1 < MeasureTheory.volume (convexBodyLT K g) := by
    rw [convexBodyLT_volume]
    convert! hA
    exact congrArg ((↑) : ℝ≥0 → ℝ≥0∞) hprod
  obtain ⟨x, hx, hbounds⟩ := exists_ne_zero_mem_ringOfIntegers_lt K hvol
  have hηone : (η : ℝ) < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hlarge : 1 ≤ w₀ x := InfinitePlace.one_le_of_lt_one hx fun w hw =>
    (hbounds w).trans_le (by rw [hg w hw]; exact hηone.le)
  refine ⟨(q : 𝓞 K) * x, ?_, fun w hw => ?_⟩
  · change B < w₀ ((q : K) * (x : K))
    rw [map_mul]
    have he : w₀ (q : K) = q := w₀.map_natCast q
    rw [he]
    calc
      B < (q : ℝ) := (le_max_left B 1).trans_lt hq
      _ = q * 1 := by rw [mul_one]
      _ ≤ q * w₀ x := mul_le_mul_of_nonneg_left hlarge hqpos.le
  · change w ((q : K) * (x : K)) < ε
    rw [map_mul]
    have he : w (q : K) = q := w.map_natCast q
    rw [he]
    have hsmall : w x < ε / q := (hbounds w).trans_le (by rw [hg w hw]; exact min_le_right _ _)
    simpa [mul_comm] using (lt_div_iff₀ hqpos).mp hsmall

/-- Choose the sign so that the distinguished real embedding is large and positive. -/
theorem exists_ringOfIntegers_large_at_real_embedding (w₀ : InfinitePlace K)
    (hw₀ : IsReal w₀) (B ε : ℝ) (hε : 0 < ε) :
    ∃ a : 𝓞 K, B < w₀.embedding_of_isReal hw₀ a ∧
      ∀ w : InfinitePlace K, w ≠ w₀ → w a < ε := by
  obtain ⟨a, hlarge, hsmall⟩ := exists_ringOfIntegers_large_at_place w₀ B ε hε
  let f := w₀.embedding_of_isReal hw₀
  have hlarge' : B < |f a| := by
    rw [← Real.norm_eq_abs, InfinitePlace.norm_embedding_of_isReal hw₀]
    exact hlarge
  by_cases hs : 0 ≤ f a
  · exact ⟨a, (abs_of_nonneg hs) ▸ hlarge', hsmall⟩
  · refine ⟨-a, ?_, fun w hw => ?_⟩
    · change B < f ((-a : 𝓞 K) : K)
      change B < f (-(a : K))
      rw [map_neg, ← abs_of_neg (lt_of_not_ge hs)]
      exact hlarge'
    · change w.1 (-(a : K)) < ε
      rw [w.1.map_neg]
      exact hsmall w hw

/-- Two integers of a number field whose difference is divisible by an element of
larger absolute norm must coincide. -/
theorem eq_of_dvd_sub_of_abs_norm_lt {a b d : 𝓞 K}
    (hdiv : d ∣ a - b)
    (hnorm : |Algebra.norm ℤ (a - b)| < |Algebra.norm ℤ d|) : a = b := by
  by_contra hab
  obtain ⟨q, hq⟩ := hdiv
  have hq₀ : q ≠ 0 := by
    intro hz
    apply hab
    exact sub_eq_zero.mp (by simp [hq, hz])
  have hnormq : 1 ≤ |Algebra.norm ℤ q| :=
    Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr hq₀)
  rw [hq, map_mul, abs_mul] at hnorm
  have hle : |Algebra.norm ℤ d| ≤ |Algebra.norm ℤ d| * |Algebra.norm ℤ q| := by
    simpa using mul_le_mul_of_nonneg_left hnormq (abs_nonneg (Algebra.norm ℤ d))
  exact (not_lt_of_ge hle) hnorm

/-- An archimedean upper bound implies an upper bound on the integer norm. -/
theorem abs_norm_le_of_infinitePlace_le {x : 𝓞 K} {M : ℝ}
    (hx : ∀ w : InfinitePlace K, w x ≤ M) :
    |(Algebra.norm ℤ x : ℝ)| ≤ M ^ Module.finrank ℚ K := by
  classical
  rw [← Rat.cast_intCast, Algebra.coe_norm_int, ← Rat.cast_abs, ← prod_eq_abs_norm]
  calc
    ∏ w : InfinitePlace K, w x ^ mult w ≤ ∏ w : InfinitePlace K, M ^ mult w := by
      exact Finset.prod_le_prod₀ (fun w _ => pow_nonneg (apply_nonneg w _) _)
        (fun w _ => pow_le_pow_left₀ (apply_nonneg w _) (hx w) _)
    _ = M ^ Module.finrank ℚ K := by rw [Finset.prod_pow_eq_pow_sum, sum_mult_eq]

/-- The strong vertical congruence step of Denef and Lipshitz, with an explicit norm
threshold for the modulus. -/
theorem eq_of_archimedean_bounds_and_large_congruence {a b d : 𝓞 K} {M : ℝ}
    (ha : ∀ w : InfinitePlace K, w a ≤ M) (hb : ∀ w : InfinitePlace K, w b ≤ M)
    (hdiv : d ∣ a - b)
    (hd : (2 * M) ^ Module.finrank ℚ K < |(Algebra.norm ℤ d : ℝ)|) : a = b := by
  apply eq_of_dvd_sub_of_abs_norm_lt hdiv
  have hsub : ∀ w : InfinitePlace K, w (a - b : 𝓞 K) ≤ 2 * M := by
    intro w
    change w ((a : K) - (b : K)) ≤ 2 * M
    rw [two_mul]
    exact (map_sub_le_add w.1 _ _).trans (add_le_add (ha w) (hb w))
  have hnorm := abs_norm_le_of_infinitePlace_le hsub
  exact_mod_cast hnorm.trans_lt hd

/-- If a unary Diophantine definition captures all natural integers and no
nonintegers, differences of two independently witnessed elements define the integers. -/
theorem systemDiophantine_integers_of_naturals_subset
    {R : Type*} [CommRing R] {S : Set R}
    (hS : SystemDiophantine.{_, 0} S)
    (hNat : Set.range (Nat.cast : ℕ → R) ⊆ S)
    (hInt : S ⊆ ManinKP.integerImage R) :
    SystemDiophantine.{_, 0} (ManinKP.integerImage R) := by
  classical
  let b : Bool → R := fun i => if i then 1 else -1
  have h := ManinKP.systemDiophantine_linearCombination b hS
  have eq : {x | ∃ c : Bool → R, (∀ i, c i ∈ S) ∧ ∑ i, c i * b i = x} =
      ManinKP.integerImage R := by
    ext x
    have hs (c : Bool → R) : ∑ i, c i * b i = c true - c false := by
      simp [b, sub_eq_add_neg]
    constructor
    · rintro ⟨c, hc, hx⟩
      obtain ⟨z, hz⟩ := hInt (hc true)
      obtain ⟨w, hw⟩ := hInt (hc false)
      refine ⟨z - w, ?_⟩
      change ((z - w : ℤ) : R) = x
      change (z : R) = c true at hz
      change (w : R) = c false at hw
      rw [Int.cast_sub, hz, hw, ← hs, hx]
    · rintro ⟨z, rfl⟩
      let c : Bool → R := fun i => if i then (z.toNat : R) else ((-z).toNat : R)
      refine ⟨c, ?_, ?_⟩
      · intro i
        cases i
        · exact hNat ⟨(-z).toNat, rfl⟩
        · exact hNat ⟨z.toNat, rfl⟩
      · rw [hs]
        change (z.toNat : R) - ((-z).toNat : R) = (z : R)
        simpa only [Int.cast_sub, Int.cast_natCast] using
          congrArg (Int.cast : ℤ → R) (Int.toNat_sub_toNat_neg z)
  rw [← eq]
  exact h

section PellPolynomials

open Polynomial
open Polynomial.Chebyshev

variable {R : Type*} [CommRing R]

/-- The two Chebyshev evaluations are the coordinates of the Pell power. -/
theorem chebyshev_pell_power (a : R) (n : ℕ) :
    (⟨a, 1⟩ : QuadraticAlgebra R (a ^ 2 - 1) 0) ^ n =
      ⟨(T R (n : ℤ)).eval a, (U R ((n : ℤ) - 1)).eval a⟩ := by
  induction n with
  | zero =>
    rw [pow_zero]
    apply QuadraticAlgebra.ext
    · change (1 : R) = _
      simp
    · change (0 : R) = _
      simp
  | succ n ih =>
    have hT := congrArg (Polynomial.eval a) (T_eq_X_mul_T_sub_pol_U R ((n : ℤ) - 1))
    have hU := congrArg (Polynomial.eval a) (U_eq_X_mul_U_add_T R ((n : ℤ) - 1))
    simp only [sub_add_cancel, show (n : ℤ) - 1 + 2 = (n : ℤ) + 1 by omega,
      eval_sub, eval_mul, eval_add, eval_one, eval_pow, eval_X] at hT hU
    rw [pow_succ (⟨a, 1⟩ : QuadraticAlgebra R (a ^ 2 - 1) 0) n, ih]
    apply QuadraticAlgebra.ext
    · simp only [QuadraticAlgebra.re_mul, Nat.cast_succ]
      rw [hT]
      ring
    · simp only [QuadraticAlgebra.im_mul, Nat.cast_succ, add_sub_cancel_right]
      rw [hU]
      ring

/-- The Chebyshev evaluations satisfy the Pell equation over any commutative ring. -/
theorem chebyshev_pell_equation (a : R) (n : ℕ) :
    ((T R (n : ℤ)).eval a) ^ 2 -
      (a ^ 2 - 1) * ((U R ((n : ℤ) - 1)).eval a) ^ 2 = 1 := by
  have hz : (⟨a, 1⟩ : QuadraticAlgebra R (a ^ 2 - 1) 0).norm = 1 := by
    simp [QuadraticAlgebra.norm_def]
    ring
  have h := congrArg QuadraticAlgebra.norm (chebyshev_pell_power a n)
  rw [map_pow, hz, one_pow] at h
  simpa [QuadraticAlgebra.norm_def, pow_two, mul_assoc] using h.symm

/-- Reducing the Pell parameter to 1 reads the index in the second coordinate. -/
theorem sub_one_dvd_chebyshev_pell_im_sub_index (a : R) (n : ℕ) :
    a - 1 ∣ (U R ((n : ℤ) - 1)).eval a - (n : R) := by
  have h := Polynomial.sub_dvd_eval_sub a 1 (U R ((n : ℤ) - 1))
  simpa [U_eval_one] using h

end PellPolynomials

section TotallyReal

variable [IsTotallyReal K]

/-- A nonzero integer cannot be tiny at one place and at most 2 at every other
place. The degree counts the places because the field is totally real. -/
theorem eq_zero_of_one_place_small {w₀ : InfinitePlace K} {x : 𝓞 K}
    (h₀ : w₀ x ≤ ((2 : ℝ) ^ Module.finrank ℚ K)⁻¹)
    (h : ∀ w : InfinitePlace K, w ≠ w₀ → w x ≤ 2) :
    x = 0 := by
  classical
  by_contra hx
  have hnorm : (1 : ℝ) ≤ |(Algebra.norm ℤ x : ℝ)| := by
    exact_mod_cast Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr hx)
  rw [← Rat.cast_intCast, Algebra.coe_norm_int, ← Rat.cast_abs, ← prod_eq_abs_norm] at hnorm
  simp only [IsTotallyReal.mult_eq, pow_one] at hnorm
  let places := Finset.univ.erase w₀
  have hcard : Fintype.card (InfinitePlace K) = Module.finrank ℚ K := by
    rw [card_eq_nrRealPlaces_add_nrComplexPlaces, IsTotallyReal.nrComplexPlaces_eq_zero, add_zero,
      IsTotallyReal.finrank]
  have hplaces : places.card + 1 = Module.finrank ℚ K := by
    dsimp [places]
    rw [Finset.card_erase_add_one (Finset.mem_univ _), Finset.card_univ, hcard]
  rw [← Finset.mul_prod_erase Finset.univ (fun w : InfinitePlace K => w (x : K))
    (Finset.mem_univ w₀)] at hnorm
  have hprod : (∏ w ∈ places, w (x : K)) ≤ (2 : ℝ) ^ places.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun w _ => apply_nonneg w _)
      (fun w hw => h w (Finset.ne_of_mem_erase hw))
  have hupper : w₀ x * (∏ w ∈ places, w (x : K)) ≤ (1 : ℝ) / 2 := calc
    _ ≤ ((2 : ℝ) ^ Module.finrank ℚ K)⁻¹ * (2 : ℝ) ^ places.card :=
      mul_le_mul h₀ hprod (Finset.prod_nonneg fun w _ => apply_nonneg w _) (by positivity)
    _ = 1 / 2 := by
      rw [← hplaces, pow_succ]
      field_simp
  linarith

/-- The gap at the bottom of the positive Pell solutions over a totally real field.
When the parameter is large at one place and small at the others, no solution has
distinguished second coordinate strictly between 0 and 1. -/
theorem pell_im_eq_zero_of_nonneg_lt_one {w₀ : InfinitePlace K} {a x y : 𝓞 K}
    (hA : (2 : ℝ) ^ (2 * Module.finrank ℚ K) ≤
      w₀.embedding_of_isReal (IsTotallyReal.isReal w₀) a)
    (hsmall : ∀ w : InfinitePlace K, w ≠ w₀ → w a ≤ 1 / 2)
    (hpell : x ^ 2 - (a ^ 2 - 1) * y ^ 2 = 1)
    (hx : 0 ≤ w₀.embedding_of_isReal (IsTotallyReal.isReal w₀) x)
    (hy : 0 ≤ w₀.embedding_of_isReal (IsTotallyReal.isReal w₀) y)
    (hy₁ : w₀.embedding_of_isReal (IsTotallyReal.isReal w₀) y < 1) :
    y = 0 := by
  let f (w : InfinitePlace K) : 𝓞 K →+* ℝ :=
    (w.embedding_of_isReal (IsTotallyReal.isReal w)).comp (algebraMap (𝓞 K) K)
  change _ ≤ f w₀ a at hA
  change 0 ≤ f w₀ x at hx
  change 0 ≤ f w₀ y at hy
  change f w₀ y < 1 at hy₁
  have hf (w : InfinitePlace K) (z : 𝓞 K) : |f w z| = w z := by
    rw [← Real.norm_eq_abs]
    exact norm_embedding_of_isReal (IsTotallyReal.isReal w) z
  have hp (w : InfinitePlace K) :
      f w x ^ 2 - (f w a ^ 2 - 1) * f w y ^ 2 = 1 := by
    simpa only [map_sub, map_mul, map_pow, map_one] using congrArg (f w) hpell
  have hrest (w : InfinitePlace K) (hw : w ≠ w₀) : w x ≤ 1 ∧ w y ≤ 2 := by
    have ha := hsmall w hw
    rw [← hf] at ha
    have ha₂ : f w a ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [← sq_abs (f w a)]
      exact pow_le_pow_left₀ (abs_nonneg _) ha _
    have hy₂ : (3 / 4 : ℝ) * f w y ^ 2 ≤ (1 - f w a ^ 2) * f w y ^ 2 :=
      mul_le_mul_of_nonneg_right (by norm_num at ha₂ ⊢; linarith) (sq_nonneg _)
    have hx₂ : f w x ^ 2 ≤ (1 : ℝ) ^ 2 := by
      nlinarith only [hp w, hy₂, sq_nonneg (f w y)]
    have hy₄ : f w y ^ 2 ≤ (2 : ℝ) ^ 2 := by
      nlinarith only [hp w, hy₂, sq_nonneg (f w x)]
    refine ⟨?_, ?_⟩
    · rw [← hf]
      exact (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by rwa [sq_abs])
    · rw [← hf]
      exact (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)).mp (by rwa [sq_abs])
  let C : ℝ := 2 ^ Module.finrank ℚ K
  have hC : 0 < C := by dsimp [C]; positivity
  have haC : C * C ≤ f w₀ a := by
    simpa only [C, ← pow_add, two_mul] using hA
  by_cases hcase : f w₀ y ≤ C⁻¹
  · apply eq_zero_of_one_place_small (w₀ := w₀)
    · rwa [← hf, abs_of_nonneg hy]
    · exact fun w hw => (hrest w hw).2
  have hAy : C < f w₀ a * f w₀ y := calc
    C = C * C * C⁻¹ := by field_simp
    _ < C * C * f w₀ y := mul_lt_mul_of_pos_left (lt_of_not_ge hcase) (mul_pos hC hC)
    _ ≤ f w₀ a * f w₀ y := mul_le_mul_of_nonneg_right haC hy
  have hxpy : C < f w₀ x + f w₀ a * f w₀ y := hAy.trans_le (le_add_of_nonneg_left hx)
  have hfact : (f w₀ x - f w₀ a * f w₀ y) * (f w₀ x + f w₀ a * f w₀ y) =
      1 - f w₀ y ^ 2 := by
    nlinarith only [hp w₀]
  have hYsq : f w₀ y ^ 2 < 1 := by
    simpa using (pow_lt_pow_left₀ hy₁ hy (by decide : (2 : ℕ) ≠ 0))
  have hdiff : 0 ≤ f w₀ x - f w₀ a * f w₀ y := by
    by_contra! hneg
    have hnegprod := mul_neg_of_neg_of_pos hneg (hC.trans hxpy)
    linarith
  have hdiff_le : f w₀ x - f w₀ a * f w₀ y ≤ C⁻¹ := by
    by_contra! hlarge
    have hprod₁ : 1 < C⁻¹ * (f w₀ x + f w₀ a * f w₀ y) := by
      calc
        1 = C⁻¹ * C := (inv_mul_cancel₀ hC.ne').symm
        _ < _ := mul_lt_mul_of_pos_left hxpy (inv_pos.mpr hC)
    have hprod₂ := mul_lt_mul_of_pos_right hlarge (hC.trans hxpy)
    linarith only [hfact, hprod₁, hprod₂, sq_nonneg (f w₀ y)]
  have hz : x - a * y = 0 := by
    apply eq_zero_of_one_place_small (w₀ := w₀)
    · rwa [← hf, map_sub, map_mul, abs_of_nonneg hdiff]
    · intro w hw
      calc
        _ ≤ w x + w (a * y : 𝓞 K) := map_sub_le_add w.1 _ _
        _ = w x + w a * w y := by
          change w x + w ((a : K) * (y : K)) = _
          rw [map_mul]
        _ ≤ 1 + (1 / 2) * 2 := add_le_add (hrest w hw).1 <|
          mul_le_mul (hsmall w hw) (hrest w hw).2 (apply_nonneg w _) (by norm_num)
        _ = 2 := by norm_num
  have hzero : f w₀ x - f w₀ a * f w₀ y = 0 := by
    simpa only [map_sub, map_mul, map_zero] using congrArg (f w₀) hz
  rw [hzero, zero_mul] at hfact
  linarith

end TotallyReal

end ManinKP.Denef



