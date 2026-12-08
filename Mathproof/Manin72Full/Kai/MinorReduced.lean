module

public import Mathproof.Manin72Full.Kai.MinorUnits

@[expose] public section

/-! # K3: toward uniform reduced bases of ideals (Kai Prop. 3.1)

Unconditional.

* `absNorm_rpow_le_canNorm`: every nonzero `x ∈ a` has `‖x‖_can ≥ N(a)^{1/n}` (first successive
  minimum, uniformly in `a`).
* `exists_unit_balanced`: there is `C` (depending on `K` only) such that every nonzero `x ∈ 𝓞_K`
  has an associate `xu` with `|log w(xu) − (1/n) log |N(x)|| ≤ C` at every infinite place `w`
  (Dirichlet's unit theorem: the unit lattice is cocompact in the trace-zero hyperplane).

Why these are needed (see LEDGER "K3-3"): `exists_normLengthCompatible` (P4f) gives a constant
`CK` that depends on the ideal, so it does NOT give `box radius ≍ N / N𝔡^{1/n}` uniformly in `𝔡`.
Uniformity follows from these two lemmas plus finiteness of the class group: write
`a𝔡 = γ · 𝔟_j` with `𝔟_j` one of finitely many class representatives and `γ` balanced.
-/

namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField Module NumberField.InfinitePlace NumberField.Units Finset
open NumberField.Units.dirichletUnitTheorem

variable {K : Type*} [Field K] [NumberField K]

/-- **First minimum.** `N(a)^{1/n} ≤ ‖x‖_can` for every nonzero `x ∈ a`. -/
theorem absNorm_rpow_le_canNorm {a : Ideal (𝓞 K)} {x : 𝓞 K} (hx : x ∈ a) (hx0 : x ≠ 0) :
    (Ideal.absNorm a : ℝ) ^ ((1 : ℝ) / finrank ℚ K) ≤ canNorm (x : K) := by
  have hle : Ideal.span {x} ≤ a := (Ideal.span_singleton_le_iff_mem a).mpr hx
  have hdvd := Ideal.absNorm_dvd_absNorm_of_le hle
  have hspan0 : Ideal.absNorm (Ideal.span {x}) ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]; exact hx0
  have h0 : (Ideal.absNorm a : ℝ) ≤ Ideal.absNorm (Ideal.span {x}) := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hspan0) hdvd
  have h1 : (Ideal.absNorm a : ℝ) ≤ canNorm (x : K) ^ finrank ℚ K :=
    h0.trans (absNorm_span_le x _ le_rfl)
  have hn : (0 : ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hc := canNorm_nonneg (x : K)
  calc (Ideal.absNorm a : ℝ) ^ ((1 : ℝ) / finrank ℚ K)
      ≤ (canNorm (x : K) ^ finrank ℚ K) ^ ((1 : ℝ) / finrank ℚ K) :=
        Real.rpow_le_rpow (by positivity) h1 (by positivity)
    _ = canNorm (x : K) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hc, mul_one_div_cancel hn.ne', Real.rpow_one]

open scoped Classical in
/-- **Balanced generators.** -/
theorem exists_unit_balanced : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : 𝓞 K, x ≠ 0 → ∃ u : (𝓞 K)ˣ,
    ∀ w : InfinitePlace K, |Real.log (w ((x : K) * ((u : 𝓞 K) : K))) -
      Real.log |(Algebra.norm ℚ (x : K) : ℝ)| / finrank ℚ K| ≤ C := by
  let B := (basisUnitLattice K).ofZLatticeBasis ℝ (unitLattice K)
  set C0 : ℝ := ∑ i, ‖B i‖ with hC0def
  have hC0 : 0 ≤ C0 := by positivity
  refine ⟨Fintype.card (InfinitePlace K) * C0, by positivity, fun x hx0 => ?_⟩
  have hx0' : (x : K) ≠ 0 := by exact_mod_cast hx0
  set n : ℝ := (finrank ℚ K : ℝ) with hn_def
  have hn : 0 < n := by rw [hn_def]; exact_mod_cast Module.finrank_pos
  set L : ℝ := Real.log |(Algebra.norm ℚ (x : K) : ℝ)| / n with hL
  let v : logSpace K := fun w => -((mult w.val : ℝ) * (Real.log (w.val (x : K)) - L))
  let k : Fin (rank K) → ℤ := fun i => round (B.repr v i)
  let u : (𝓞 K)ˣ := ∏ i, (fundSystem K i) ^ (k i)
  refine ⟨u, ?_⟩
  have hlogu : logEmbedding K (Additive.ofMul u) = ∑ i, (k i : ℝ) • B i := by
    simp only [u, ofMul_prod, ofMul_zpow, map_sum, map_zsmul, logEmbedding_fundSystem]
    refine sum_congr rfl fun i _ => ?_
    rw [Module.Basis.ofZLatticeBasis_apply, Int.cast_smul_eq_zsmul]
  have hdiff : ‖logEmbedding K (Additive.ofMul u) - v‖ ≤ C0 := by
    have hv : v = ∑ i, B.repr v i • B i := (B.sum_repr v).symm
    rw [hlogu, hv, ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    have : |(k i : ℝ) - B.repr v i| ≤ 1 := by
      have h := abs_sub_round (B.repr v i)
      rw [abs_sub_comm]; simp only [k]; linarith
    calc |(k i : ℝ) - B.repr v i| * ‖B i‖ ≤ 1 * ‖B i‖ :=
          mul_le_mul_of_nonneg_right this (norm_nonneg _)
      _ = ‖B i‖ := one_mul _
  -- the defect function
  let f : InfinitePlace K → ℝ := fun w =>
    (mult w : ℝ) * (Real.log (w ((x : K) * ((u : 𝓞 K) : K))) - L)
  have hu0 : ((u : 𝓞 K) : K) ≠ 0 := by exact_mod_cast u.ne_zero
  have hsplit : ∀ w : InfinitePlace K, Real.log (w ((x : K) * ((u : 𝓞 K) : K))) =
      Real.log (w (x : K)) + Real.log (w ((u : 𝓞 K) : K)) := by
    intro w
    rw [map_mul, Real.log_mul (w.pos_iff.2 hx0').ne' (w.pos_iff.2 hu0).ne']
  have hf_ne : ∀ w : {w : InfinitePlace K // w ≠ w₀}, |f w.val| ≤ C0 := by
    intro w
    have hcomp : f w.val = (logEmbedding K (Additive.ofMul u) - v) w := by
      simp only [f, Pi.sub_apply, logEmbedding_component, v, hsplit]; ring
    rw [hcomp, ← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ w).trans hdiff
  have hsum : ∑ w, f w = 0 := by
    have h1 : ∑ w : InfinitePlace K, (mult w : ℝ) * Real.log (w (x : K)) =
        Real.log |(Algebra.norm ℚ (x : K) : ℝ)| := by
      have := congrArg Real.log (prod_eq_abs_norm (x : K))
      rw [Real.log_prod (fun w _ => pow_ne_zero _ (w.pos_iff.2 hx0').ne')] at this
      simp only [Real.log_pow] at this
      rw [this, Rat.cast_abs]
    have h2 := sum_mult_mul_log u
    have h3 : ∑ w : InfinitePlace K, (mult w : ℝ) = n := by
      rw [hn_def]; exact_mod_cast sum_mult_eq
    simp only [f, hsplit, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, ← sum_mul]
    rw [h1, h2, h3, hL]
    field_simp
    ring
  have hf0 : |f w₀| ≤ (Fintype.card (InfinitePlace K) : ℝ) * C0 := by
    rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀] at hsum
    have : f w₀ = -∑ w : {w : InfinitePlace K // w ≠ w₀}, f w.val := by linarith
    rw [this, abs_neg]
    calc |∑ w : {w : InfinitePlace K // w ≠ w₀}, f w.val|
        ≤ ∑ w : {w : InfinitePlace K // w ≠ w₀}, |f w.val| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _w : {w : InfinitePlace K // w ≠ w₀}, C0 := sum_le_sum fun w _ => hf_ne w
      _ = (Fintype.card {w : InfinitePlace K // w ≠ w₀} : ℝ) * C0 := by
          rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ hC0
          exact_mod_cast Fintype.card_subtype_le _
  intro w
  have hfw : |f w| ≤ (Fintype.card (InfinitePlace K) : ℝ) * C0 := by
    by_cases hw : w = w₀
    · rw [hw]; exact hf0
    · refine (hf_ne ⟨w, hw⟩).trans ?_
      have : (1 : ℝ) ≤ Fintype.card (InfinitePlace K) := by
        exact_mod_cast Fintype.card_pos
      nlinarith
  have hm : (1 : ℝ) ≤ mult w := one_le_mult
  have : |Real.log (w ((x : K) * ((u : 𝓞 K) : K))) - L| ≤ |f w| := by
    simp only [f, abs_mul, Nat.abs_cast]
    nlinarith [abs_nonneg (Real.log (w ((x : K) * ((u : 𝓞 K) : K))) - L)]
  exact this.trans hfw

end ManinKP.Kai
