module

public import Mathproof.Manin72Full.Kai.GrossenLFEDual

import all PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.GrossencharacterTheta
@[expose] public section

/-!
# Grössencharacter functional equation, step 3: the conjugate infinity type  (lane F9)

The infinity type `(p, -m, -v)` produced on the dual side is the complex conjugate of `(p, m, v)`:

* `conj_harmonicPoly`, `conj_archChar`: `conj (archChar p m v x) = archChar p (-m) (-v) x`;
* `conj_heckeGammaFactor`: `conj (heckeGammaFactor p m v (conj s)) = heckeGammaFactor p (-m) (-v) s`;
* `archChar_smul_pos`: `archChar` is invariant under positive real scalings (when `Σ mult·v = 0`).

So the Dirichlet series of `mellin_weightedDualMellinKernel_sub_const` is the conjugate of a series
of the original type at `conj s`, the shape `HasFunctionalEquation` asks for.
-/

open Complex Filter MeasureTheory NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
  Set Submodule TauCeti TauCeti.NumberField.mixedEmbedding TauCeti.LFunctions Topology
open scoped BigOperators ComplexConjugate ComplexOrder NumberField Pointwise nonZeroDivisors

namespace ManinKP.Kai

noncomputable section

attribute [local instance] Classical.propDecidable

variable {K : Type*} [Field K] [NumberField K]

theorem conj_harmonicPoly
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ) (x : mixedSpace K) :
    conj (harmonicPoly p m x) = harmonicPoly p (-m) x := by
  rw [harmonicPoly_def, harmonicPoly_def, map_mul, map_prod, map_prod]
  congr 1
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    by_cases h : p w <;> simp [h]
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    rcases lt_trichotomy (m w) 0 with h | h | h
    · have h1 : ¬ 0 ≤ m w := not_le.mpr h
      simp [h1, h.le]
    · simp [h]
    · have h1 : 0 ≤ m w := h.le
      simp [h1, not_le.mpr h]

theorem conj_ofReal_cpow {r : ℝ} (hr : 0 ≤ r) (z : ℂ) :
    conj ((r : ℂ) ^ z) = (r : ℂ) ^ conj z := by
  have harg : (r : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hr]; exact Real.pi_ne_zero.symm
  have h := Complex.cpow_conj (r : ℂ) z harg
  rw [Complex.conj_ofReal] at h
  exact h.symm

theorem conj_archChar
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (x : mixedSpace K) :
    conj (archChar p m v x) = archChar p (-m) (-v) x := by
  let F : InfinitePlace K → ℂ := fun w ↦ ((normAtPlace w x : ℝ) : ℂ) ^
    (-(harmonicPlaceDeg p m w : ℂ) + Complex.I * (mult w : ℂ) * (v w : ℂ))
  let G : InfinitePlace K → ℂ := fun w ↦ ((normAtPlace w x : ℝ) : ℂ) ^
    (-(harmonicPlaceDeg p (-m) w : ℂ) + Complex.I * (mult w : ℂ) * (((-v) w : ℝ) : ℂ))
  have h1 : archChar p m v x = harmonicPoly p m x * ∏ w : InfinitePlace K, F w :=
    archChar_def p m v x
  have h2 : archChar p (-m) (-v) x = harmonicPoly p (-m) x * ∏ w : InfinitePlace K, G w :=
    archChar_def p (-m) (-v) x
  have hfac (w : InfinitePlace K) : conj (F w) = G w := by
    simp only [F, G]
    rw [conj_ofReal_cpow (normAtPlace_nonneg w x), harmonicPlaceDeg_neg]
    congr 1
    simp only [map_add, map_neg, map_mul, Complex.conj_I, Complex.conj_natCast,
      Complex.conj_ofReal, Pi.neg_apply, Complex.ofReal_neg]
    ring
  calc conj (archChar p m v x)
      = conj (harmonicPoly p m x * ∏ w : InfinitePlace K, F w) := congrArg (starRingEnd ℂ) h1
    _ = conj (harmonicPoly p m x) * conj (∏ w : InfinitePlace K, F w) :=
        map_mul (starRingEnd ℂ) _ _
    _ = harmonicPoly p (-m) x * ∏ w : InfinitePlace K, conj (F w) :=
        congrArg₂ (· * ·) (conj_harmonicPoly p m x) (map_prod (starRingEnd ℂ) _ _)
    _ = harmonicPoly p (-m) x * ∏ w : InfinitePlace K, G w :=
        congrArg _ (Finset.prod_congr rfl fun w _ ↦ hfac w)
    _ = archChar p (-m) (-v) x := h2.symm

theorem Gammaℝ_conj' (z : ℂ) : Complex.Gammaℝ (conj z) = conj (Complex.Gammaℝ z) := by
  have h2 : conj (2 : ℂ) = 2 := by rw [← Complex.ofReal_ofNat, Complex.conj_ofReal]
  rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def, map_mul, ← Complex.Gamma_conj,
    conj_ofReal_cpow Real.pi_pos.le, map_div₀, map_div₀, map_neg, h2]

theorem conj_heckeGammaFactor
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (s : ℂ) :
    conj (heckeGammaFactor p m v (conj s)) = heckeGammaFactor p (-m) (-v) s := by
  rw [heckeGammaFactor_def, heckeGammaFactor_def, map_prod]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  rw [← Gammaℝ_conj', harmonicPlaceDeg_neg]
  congr 1
  simp only [map_add, map_mul, map_sub, Complex.conj_conj, Complex.conj_I, Complex.conj_natCast,
    Complex.conj_ofReal, Pi.neg_apply, Complex.ofReal_neg]
  ring

/-- `archChar` is homogeneous of degree `0` for positive real scalings. -/
theorem archChar_smul_pos
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (hv : ∑ w : InfinitePlace K, (mult w : ℝ) * v w = 0)
    {r : ℝ} (hr : 0 < r) (x : mixedSpace K) :
    archChar p m v (r • x) = archChar p m v x := by
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hsum : ∑ w : InfinitePlace K,
      (-(harmonicPlaceDeg p m w : ℂ) + Complex.I * (mult w : ℂ) * (v w : ℂ)) =
        -(harmonicDeg p m : ℂ) := by
    have h1 : ∑ w : InfinitePlace K, Complex.I * (mult w : ℂ) * (v w : ℂ) =
        Complex.I * ((∑ w : InfinitePlace K, (mult w : ℝ) * v w : ℝ) : ℂ) := by
      push_cast
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ ↦ by ring
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, h1, hv, harmonicDeg, Nat.cast_sum]
    simp
  have hprod : ∏ w : InfinitePlace K,
      (r : ℂ) ^ (-(harmonicPlaceDeg p m w : ℂ) + Complex.I * (mult w : ℂ) * (v w : ℂ)) =
        ((r : ℂ) ^ harmonicDeg p m)⁻¹ := by
    simp_rw [Complex.cpow_def_of_ne_zero hr0]
    rw [← Complex.exp_sum, ← Finset.mul_sum, hsum, ← Complex.cpow_def_of_ne_zero hr0,
      Complex.cpow_neg, Complex.cpow_natCast]
  have hfac (w : InfinitePlace K) :
      ((normAtPlace w (r • x) : ℝ) : ℂ) ^
          (-(harmonicPlaceDeg p m w : ℂ) + Complex.I * (mult w : ℂ) * (v w : ℂ)) =
        (r : ℂ) ^ (-(harmonicPlaceDeg p m w : ℂ) + Complex.I * (mult w : ℂ) * (v w : ℂ)) *
          ((normAtPlace w x : ℝ) : ℂ) ^
            (-(harmonicPlaceDeg p m w : ℂ) + Complex.I * (mult w : ℂ) * (v w : ℂ)) := by
    rw [normAtPlace_smul, abs_of_pos hr, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg hr.le (normAtPlace_nonneg w x)]
  have hpow : (r : ℂ) ^ harmonicDeg p m ≠ 0 := pow_ne_zero _ hr0
  rw [archChar_def, archChar_def, harmonicPoly_smul, Finset.prod_congr rfl (fun w _ ↦ hfac w),
    Finset.prod_mul_distrib, hprod]
  field_simp

/-- The Euclidean pairing against `scaleTrace` is the trace form (the phases of `cosetDualWeight`
on the dual lattice are `exp(2πi · r · Tr(q b))`). -/
theorem mixedInner_mixedEmbedding_scaleTrace (r : ℝ) (q b : K) :
    mixedInner K (mixedEmbedding K q) (scaleTrace K r (mixedEmbedding K b)) =
      r * (Algebra.trace ℚ K (q * b) : ℝ) := by
  rw [scaleTrace_apply, ← mixedInnerBilin_apply, map_smul, smul_eq_mul, mixedInnerBilin_apply,
    mixedInner_mixedEmbedding_traceToEuclidean]

end

end ManinKP.Kai
