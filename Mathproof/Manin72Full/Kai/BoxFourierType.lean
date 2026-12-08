module

public import Mathproof.Manin72Full.Kai.BoxDetectChar
public import Mathproof.Manin72Full.Kai.BoxFourierFejer

@[expose] public section

/-! # F5: the group of infinity types, and one-variable detectors as character combinations

* `InfType.zsmul`, `InfType.add`: `λ_{mT} = λ_T^m` (`InfType.eval_zsmul`), `λ_{T+T'} = λ_T λ_{T'}`
  on `K^×` (`InfType.eval_add`), with `size (mT) = |m| size T`, `size (T+T') ≤ size T + size T'`.
* `fejerSmooth_eval`: for `x ≠ 0` there is `θ` with `e(θ) = λ_T(x)` and
  `fejerSmooth N S θ = Σ_{i,j<N} fejerCoeff N S (i−j) · λ_{(i−j)T}(x)`.
  So a Fejér-smoothed arc condition on `λ_T(x)` is an exact finite combination of the characters
  `λ_{mT}`, `|m| < N`, of size `≤ N · size T`.
-/

namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField Module Finset NumberField.InfinitePlace

variable {K : Type*} [Field K] [NumberField K]

/-- `m • T`. -/
def InfType.zsmul (T : InfType K) (m : ℤ) : InfType K :=
  ⟨fun w => m * T.k w, fun w => (m : ℝ) * T.t w⟩

/-- `T + T'`. -/
def InfType.add (T T' : InfType K) : InfType K :=
  ⟨fun w => T.k w + T'.k w, fun w => T.t w + T'.t w⟩

/-- `λ_{mT} = λ_T^m`. -/
theorem InfType.eval_zsmul (T : InfType K) (m : ℤ) (x : K) :
    (T.zsmul m).eval x = T.eval x ^ m := by
  unfold InfType.eval
  rw [← Finset.prod_zpow]
  refine Finset.prod_congr rfl fun w _ => ?_
  have e : Complex.I * ((((m : ℝ) * T.t w) * Real.log ‖w.embedding x‖ : ℝ) : ℂ) =
      (m : ℂ) * (Complex.I * ((T.t w * Real.log ‖w.embedding x‖ : ℝ) : ℂ)) := by
    push_cast; ring
  show (w.embedding x / (‖w.embedding x‖ : ℂ)) ^ (m * T.k w) *
      Complex.exp (Complex.I * ((((m : ℝ) * T.t w) * Real.log ‖w.embedding x‖ : ℝ) : ℂ)) =
    ((w.embedding x / (‖w.embedding x‖ : ℂ)) ^ T.k w *
      Complex.exp (Complex.I * ((T.t w * Real.log ‖w.embedding x‖ : ℝ) : ℂ))) ^ m
  rw [e, mul_zpow, mul_comm m (T.k w), zpow_mul, Complex.exp_int_mul]

/-- `λ_{T+T'} = λ_T λ_{T'}` on `K^×`. -/
theorem InfType.eval_add (T T' : InfType K) (x : K) (hx : x ≠ 0) :
    (T.add T').eval x = T.eval x * T'.eval x := by
  unfold InfType.eval
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  have h0 : w.embedding x ≠ 0 := (map_ne_zero _).2 hx
  have hb : w.embedding x / (‖w.embedding x‖ : ℂ) ≠ 0 :=
    div_ne_zero h0 (by exact_mod_cast norm_ne_zero_iff.2 h0)
  have e : Complex.I * (((T.t w + T'.t w) * Real.log ‖w.embedding x‖ : ℝ) : ℂ) =
      Complex.I * ((T.t w * Real.log ‖w.embedding x‖ : ℝ) : ℂ) +
        Complex.I * ((T'.t w * Real.log ‖w.embedding x‖ : ℝ) : ℂ) := by
    push_cast; ring
  show (w.embedding x / (‖w.embedding x‖ : ℂ)) ^ (T.k w + T'.k w) *
      Complex.exp (Complex.I * (((T.t w + T'.t w) * Real.log ‖w.embedding x‖ : ℝ) : ℂ)) =
    ((w.embedding x / (‖w.embedding x‖ : ℂ)) ^ T.k w *
      Complex.exp (Complex.I * ((T.t w * Real.log ‖w.embedding x‖ : ℝ) : ℂ))) *
    ((w.embedding x / (‖w.embedding x‖ : ℂ)) ^ T'.k w *
      Complex.exp (Complex.I * ((T'.t w * Real.log ‖w.embedding x‖ : ℝ) : ℂ)))
  rw [e, zpow_add₀ hb, Complex.exp_add]; ring

theorem InfType.size_zsmul (T : InfType K) (m : ℤ) : (T.zsmul m).size = |(m : ℝ)| * T.size := by
  unfold InfType.size
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  show |((m * T.k w : ℤ) : ℝ)| + |(m : ℝ) * T.t w| = |(m : ℝ)| * (|(T.k w : ℝ)| + |T.t w|)
  rw [Int.cast_mul, abs_mul, abs_mul]; ring

theorem InfType.size_add_le (T T' : InfType K) : (T.add T').size ≤ T.size + T'.size := by
  unfold InfType.size
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun w _ => ?_
  show |((T.k w + T'.k w : ℤ) : ℝ)| + |T.t w + T'.t w| ≤
    (|(T.k w : ℝ)| + |T.t w|) + (|(T'.k w : ℝ)| + |T'.t w|)
  rw [Int.cast_add]
  linarith [abs_add_le (T.k w : ℝ) (T'.k w : ℝ), abs_add_le (T.t w) (T'.t w)]

/-- **One-variable detector as a character combination.** For `x ≠ 0` there is `θ ∈ ℝ/ℤ` with
`e(mθ) = λ_T(x)^m` for all `m`, and the Fejér-smoothed indicator of `S` at `θ` is the finite
combination `Σ_{i,j<N} fejerCoeff N S (i−j) · λ_{(i−j)T}(x)`. -/
theorem fejerSmooth_eval (T : InfType K) (x : K) (hx : x ≠ 0) :
    ∃ θ : UnitAddCircle, (∀ m : ℤ, (fourier m θ : ℂ) = T.eval x ^ m) ∧
      ∀ (N : ℕ) (S : Set UnitAddCircle), (fejerSmooth N S θ : ℂ) =
        ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
          fejerCoeff N S ((i : ℤ) - j) * (T.zsmul ((i : ℤ) - j)).eval x := by
  obtain ⟨θ, hθ⟩ := exists_fourier_eq_zpow (T.eval x) (T.norm_eval x hx)
  refine ⟨θ, hθ, fun N S => ?_⟩
  rw [fejerSmooth_eq_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hθ, InfType.eval_zsmul]

end ManinKP.Kai
