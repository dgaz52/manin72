module

public import Mathproof.Manin72Full.Kai.BoxUnitsGroup
public import Mathproof.Manin72Full.Kai.BoxFourierCell

@[expose] public section

/-! # F5-2: concrete unit data, character part

With `ε_i = Units.fundSystem K`, `H_e = unitPowSubgroup K e`:

* `radType K c` (`c : Fin r → ℝ`): the radial infinity type (`k = 0`, `Σ_w t_w = 0`) with
  `λ(x) = exp(i · radLog K c x)`, `radLog K c x = Σ_w t_w log |x|_w`, and `radLog K c ε_i = c_i`
  (dual basis to `logEmbedding (ε_i)`, via `Basis.constr` on Mathlib's real basis of the log space).
* `radChar K e l = radType K (2π/e · δ_l)`: `λ(ε_i)^e = 1`.
* `angType K w = kType K w + radType K (−arg σ_w(ε_i))_i`: the angular character at `w`
  (`x ↦ σ_w x/|σ_w x|`, which at a real place is the sign), corrected so that `λ(ε_i) = 1`.
* `unitChars K e : InfinitePlace K ⊕ Fin r → InfType K`, every member trivial on `H_e`
  (`unitChars_trivial`) and with total size `≤ unitCharBound K`, a constant of `K` alone
  (`sum_size_unitChars_le`).
-/

namespace ManinKP.Kai

open NumberField NumberField.Units NumberField.InfinitePlace Finset
open NumberField.Units.dirichletUnitTheorem

variable (K : Type*) [Field K] [NumberField K]

open Classical in
/-- Mathlib's real basis `logEmbedding(ε_i)` of the log space. -/
noncomputable def logBasis : Module.Basis (Fin (rank K)) ℝ (logSpace K) :=
  (basisUnitLattice K).ofZLatticeBasis ℝ (unitLattice K)

lemma logBasis_apply (i : Fin (rank K)) :
    logBasis K i = logEmbedding K (Additive.ofMul (fundSystem K i)) := by
  rw [logEmbedding_fundSystem]
  simp [logBasis]

/-- The linear functional on the log space with value `c_i` at `logEmbedding(ε_i)`. -/
noncomputable def logFun (c : Fin (rank K) → ℝ) : logSpace K →ₗ[ℝ] ℝ :=
  (logBasis K).constr ℝ c

lemma logFun_basis (c : Fin (rank K) → ℝ) (i : Fin (rank K)) :
    logFun K c (logEmbedding K (Additive.ofMul (fundSystem K i))) = c i := by
  rw [← logBasis_apply]
  exact (logBasis K).constr_basis ℝ c i

lemma logFun_smul (s : ℝ) (c : Fin (rank K) → ℝ) : logFun K (s • c) = s • logFun K c := by
  unfold logFun
  exact map_smul ((logBasis K).constr ℝ) s c

open Classical in
/-- Coordinates of `logFun K c`, extended by `0` at `w₀`. -/
noncomputable def logCoef (c : Fin (rank K) → ℝ) (w : InfinitePlace K) : ℝ :=
  if h : w ≠ w₀ then
    logFun K c (fun j => if (⟨w, h⟩ : {w : InfinitePlace K // w ≠ w₀}) = j then 1 else 0)
  else 0

lemma logCoef_smul (s : ℝ) (c : Fin (rank K) → ℝ) (w : InfinitePlace K) :
    logCoef K (s • c) w = s * logCoef K c w := by
  unfold logCoef
  split_ifs
  · rw [logFun_smul]; rfl
  · simp

open Classical in
lemma logFun_eq_sum (c : Fin (rank K) → ℝ) (v : logSpace K) :
    logFun K c v = ∑ w : {w : InfinitePlace K // w ≠ w₀}, v w * logCoef K c w.1 := by
  rw [LinearMap.pi_apply_eq_sum_univ (logFun K c) v]
  refine Finset.sum_congr rfl fun w _ => ?_
  unfold logCoef
  rw [dif_pos w.2, smul_eq_mul]

/-- The mean `Σ_w mult(w) logCoef(w) / n`. -/
noncomputable def radMean (c : Fin (rank K) → ℝ) : ℝ :=
  (∑ w : InfinitePlace K, (mult w : ℝ) * logCoef K c w) / (Module.finrank ℚ K : ℝ)

/-- The radial infinity type attached to `c`. -/
noncomputable def radType (c : Fin (rank K) → ℝ) : InfType K :=
  ⟨fun _ => 0, fun w => (mult w : ℝ) * (logCoef K c w - radMean K c)⟩

/-- `radLog K c x = Σ_w t_w log |x|_w`. -/
noncomputable def radLog (c : Fin (rank K) → ℝ) (x : K) : ℝ :=
  ∑ w : InfinitePlace K, (radType K c).t w * Real.log (w x)

theorem radType_eval (c : Fin (rank K) → ℝ) (x : K) :
    (radType K c).eval x = Complex.exp (Complex.I * (radLog K c x : ℂ)) := by
  unfold InfType.eval radLog
  rw [Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun w _ => ?_
  show (w.embedding x / (‖w.embedding x‖ : ℂ)) ^ (0 : ℤ) *
      Complex.exp (Complex.I * (((radType K c).t w * Real.log ‖w.embedding x‖ : ℝ) : ℂ)) = _
  rw [zpow_zero, one_mul, norm_embedding_eq]

/-- `Σ_w t_w = 0`: `radType` is invariant under positive real scaling. -/
theorem sum_radType_t (c : Fin (rank K) → ℝ) : ∑ w : InfinitePlace K, (radType K c).t w = 0 := by
  have hn : (Module.finrank ℚ K : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'
  have hs : ∑ w : InfinitePlace K, (mult w : ℝ) = (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast sum_mult_eq (K := K)
  show ∑ w : InfinitePlace K, (mult w : ℝ) * (logCoef K c w - radMean K c) = 0
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hs]
  unfold radMean
  field_simp
  ring

open Classical in
theorem radLog_unit (c : Fin (rank K) → ℝ) (u : (𝓞 K)ˣ) :
    radLog K c ((u : 𝓞 K) : K) = logFun K c (logEmbedding K (Additive.ofMul u)) := by
  have h0 : ∑ w : InfinitePlace K, (mult w : ℝ) * Real.log (w ((u : 𝓞 K) : K)) = 0 :=
    sum_mult_mul_log u
  have h1 : radLog K c ((u : 𝓞 K) : K) =
      ∑ w : InfinitePlace K, logCoef K c w * ((mult w : ℝ) * Real.log (w ((u : 𝓞 K) : K))) -
        radMean K c * ∑ w : InfinitePlace K, (mult w : ℝ) * Real.log (w ((u : 𝓞 K) : K)) := by
    unfold radLog
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    show (mult w : ℝ) * (logCoef K c w - radMean K c) * _ = _
    ring
  rw [h1, h0, mul_zero, sub_zero, logFun_eq_sum,
    Fintype.sum_eq_add_sum_subtype_ne _ (w₀ : InfinitePlace K)]
  have hz : logCoef K c (w₀ : InfinitePlace K) = 0 := by
    unfold logCoef
    rw [dif_neg (not_not.2 rfl)]
  rw [hz, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [logEmbedding_component]
  ring

theorem radLog_fund (c : Fin (rank K) → ℝ) (i : Fin (rank K)) :
    radLog K c (((fundSystem K i : (𝓞 K)ˣ) : 𝓞 K) : K) = c i := by
  rw [radLog_unit, logFun_basis]

theorem radType_eval_fund (c : Fin (rank K) → ℝ) (i : Fin (rank K)) :
    (radType K c).eval (((fundSystem K i : (𝓞 K)ˣ) : 𝓞 K) : K) =
      Complex.exp (Complex.I * (c i : ℂ)) := by
  rw [radType_eval, radLog_fund]

theorem size_radType_smul (s : ℝ) (c : Fin (rank K) → ℝ) :
    (radType K (s • c)).size = |s| * (radType K c).size := by
  have hm : radMean K (s • c) = s * radMean K c := by
    unfold radMean
    simp_rw [logCoef_smul]
    rw [← mul_div_assoc, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun w _ => by ring
  unfold InfType.size
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  show |((0 : ℤ) : ℝ)| + |(mult w : ℝ) * (logCoef K (s • c) w - radMean K (s • c))| =
    |s| * (|((0 : ℤ) : ℝ)| + |(mult w : ℝ) * (logCoef K c w - radMean K c)|)
  rw [logCoef_smul, hm, ← mul_sub, mul_left_comm, abs_mul s]
  simp

variable {K}

theorem InfType.eval_one_box (T : InfType K) : T.eval 1 = 1 := by
  unfold InfType.eval
  simp

/-- `u ↦ λ_T(u)` as a monoid homomorphism on units. -/
noncomputable def InfType.unitHom (T : InfType K) : (𝓞 K)ˣ →* ℂ where
  toFun u := T.eval ((u : 𝓞 K) : K)
  map_one' := by
    have h : (((1 : (𝓞 K)ˣ) : 𝓞 K) : K) = 1 := by rw [Units.val_one]; exact map_one _
    rw [h, InfType.eval_one_box]
  map_mul' u v := by
    have h : (((u * v : (𝓞 K)ˣ) : 𝓞 K) : K) = ((u : 𝓞 K) : K) * ((v : 𝓞 K) : K) := by
      rw [Units.val_mul]; exact map_mul _ _ _
    rw [h, T.eval_mul _ _ (BoxFourier.unit_coe_ne_zero u) (BoxFourier.unit_coe_ne_zero v)]

variable (K)

theorem InfType.eval_fundProd (T : InfType K) (n : Fin (rank K) → ℤ) :
    T.eval (((fundProd K n : (𝓞 K)ˣ) : 𝓞 K) : K) =
      ∏ i, T.eval (((fundSystem K i : (𝓞 K)ˣ) : 𝓞 K) : K) ^ n i := by
  show T.unitHom (fundProd K n) = ∏ i, T.unitHom (fundSystem K i) ^ n i
  unfold fundProd
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ => map_zpow _ _ _

/-- If `λ_T(ε_i)^e = 1` for all `i`, then `λ_T` is trivial on `H_e`. -/
theorem eval_one_of_mem_unitPow (T : InfType K) {e : ℕ}
    (hT : ∀ i, T.eval (((fundSystem K i : (𝓞 K)ˣ) : 𝓞 K) : K) ^ e = 1)
    (h : (𝓞 K)ˣ) (hh : h ∈ unitPowSubgroup K e) : T.eval ((h : 𝓞 K) : K) = 1 := by
  obtain ⟨n, rfl⟩ := hh
  rw [InfType.eval_fundProd]
  refine Finset.prod_eq_one fun i _ => ?_
  show _ ^ ((e : ℤ) * n i) = 1
  rw [zpow_mul, zpow_natCast, hT i, one_zpow]

/-- The radial character of order `e` in the `l`-th fundamental direction. -/
noncomputable def radChar (e : ℕ) (l : Fin (rank K)) : InfType K :=
  radType K (fun i => if i = l then 2 * Real.pi / e else 0)

theorem radChar_pow {e : ℕ} (he : 0 < e) (l i : Fin (rank K)) :
    (radChar K e l).eval (((fundSystem K i : (𝓞 K)ˣ) : 𝓞 K) : K) ^ e = 1 := by
  have he' : (e : ℂ) ≠ 0 := by exact_mod_cast he.ne'
  unfold radChar
  rw [radType_eval_fund, ← Complex.exp_nat_mul]
  by_cases h : i = l
  · rw [if_pos h]
    have e1 : (e : ℂ) * (Complex.I * ((2 * Real.pi / e : ℝ) : ℂ)) = 2 * Real.pi * Complex.I := by
      push_cast; field_simp
    rw [e1]; exact Complex.exp_two_pi_mul_I
  · rw [if_neg h]; simp

theorem size_radChar_le {e : ℕ} (he : 0 < e) (l : Fin (rank K)) :
    (radChar K e l).size ≤ (radType K (fun i => if i = l then 2 * Real.pi else 0)).size := by
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have h1 : (fun i : Fin (rank K) => if i = l then 2 * Real.pi / e else 0) =
      ((e : ℝ)⁻¹) • (fun i : Fin (rank K) => if i = l then 2 * Real.pi else 0) := by
    funext i
    by_cases h : i = l
    · simp [h]; ring
    · simp [h]
  unfold radChar
  rw [h1, size_radType_smul, abs_of_pos (inv_pos.2 he')]
  have h2 : (e : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast he)
  exact mul_le_of_le_one_left
    (radType K (fun i : Fin (rank K) => if i = l then 2 * Real.pi else 0)).size_nonneg h2

open Classical in
/-- The pure angular type at `w`: `k = δ_w`, `t = 0`; `λ(x) = σ_w x/|σ_w x|`. -/
noncomputable def kType (w : InfinitePlace K) : InfType K :=
  ⟨fun w' => if w' = w then 1 else 0, fun _ => 0⟩

theorem kType_eval (w : InfinitePlace K) (x : K) :
    (kType K w).eval x = w.embedding x / (‖w.embedding x‖ : ℂ) := by
  classical
  unfold InfType.eval
  rw [Finset.prod_eq_single w]
  · show (w.embedding x / (‖w.embedding x‖ : ℂ)) ^ (if w = w then (1 : ℤ) else 0) *
        Complex.exp (Complex.I * (((0 : ℝ) * Real.log ‖w.embedding x‖ : ℝ) : ℂ)) = _
    simp
  · intro w' _ hw'
    show (w'.embedding x / (‖w'.embedding x‖ : ℂ)) ^ (if w' = w then (1 : ℤ) else 0) *
        Complex.exp (Complex.I * (((0 : ℝ) * Real.log ‖w'.embedding x‖ : ℝ) : ℂ)) = 1
    rw [if_neg hw']; simp
  · intro h; exact absurd (Finset.mem_univ w) h

theorem size_kType (w : InfinitePlace K) : (kType K w).size = 1 := by
  classical
  unfold InfType.size
  rw [Finset.sum_eq_single w]
  · show |((if w = w then (1 : ℤ) else 0 : ℤ) : ℝ)| + |(0 : ℝ)| = 1
    simp
  · intro w' _ hw'
    show |((if w' = w then (1 : ℤ) else 0 : ℤ) : ℝ)| + |(0 : ℝ)| = 0
    rw [if_neg hw']; simp
  · intro h; exact absurd (Finset.mem_univ w) h

/-- The angular character at `w`, corrected to be trivial on the fundamental units. -/
noncomputable def angType (w : InfinitePlace K) : InfType K :=
  (kType K w).add
    (radType K (fun i => -Complex.arg (w.embedding (((fundSystem K i : (𝓞 K)ˣ) : 𝓞 K) : K))))

theorem angType_eval (w : InfinitePlace K) (x : K) (hx : x ≠ 0) :
    (angType K w).eval x = w.embedding x / (‖w.embedding x‖ : ℂ) *
      Complex.exp (Complex.I * (radLog K
        (fun i => -Complex.arg (w.embedding (((fundSystem K i : (𝓞 K)ˣ) : 𝓞 K) : K))) x : ℂ)) := by
  unfold angType
  rw [InfType.eval_add _ _ x hx, kType_eval, radType_eval]

lemma BoxFourier.dir_mul_exp_neg_arg (z : ℂ) (hz : z ≠ 0) :
    z / (‖z‖ : ℂ) * Complex.exp (Complex.I * ((-Complex.arg z : ℝ) : ℂ)) = 1 := by
  have h := Complex.norm_mul_exp_arg_mul_I z
  have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hz
  have e1 : Complex.exp (Complex.I * ((-Complex.arg z : ℝ) : ℂ)) =
      (Complex.exp (Complex.arg z * Complex.I))⁻¹ := by
    rw [← Complex.exp_neg]; congr 1; push_cast; ring
  rw [e1, div_mul_eq_mul_div, div_eq_one_iff_eq hn,
    mul_inv_eq_iff_eq_mul₀ (Complex.exp_ne_zero _)]
  exact h.symm

theorem angType_eval_fund (w : InfinitePlace K) (i : Fin (rank K)) :
    (angType K w).eval (((fundSystem K i : (𝓞 K)ˣ) : 𝓞 K) : K) = 1 := by
  rw [angType_eval K w _ (BoxFourier.unit_coe_ne_zero _), radLog_fund]
  exact BoxFourier.dir_mul_exp_neg_arg _ ((map_ne_zero _).2 (BoxFourier.unit_coe_ne_zero _))

/-- The family of characters of `K_ℝ^×/H_e`: angular at each infinite place, radial of order
`e` in each fundamental direction. -/
noncomputable def unitChars (e : ℕ) : InfinitePlace K ⊕ Fin (rank K) → InfType K :=
  Sum.elim (angType K) (radChar K e)

/-- Every member of `unitChars K e` is trivial on `H_e`. -/
theorem unitChars_trivial {e : ℕ} (he : 0 < e) (j : InfinitePlace K ⊕ Fin (rank K))
    (h : (𝓞 K)ˣ) (hh : h ∈ unitPowSubgroup K e) :
    (unitChars K e j).eval ((h : 𝓞 K) : K) = 1 := by
  cases j with
  | inl w =>
    exact eval_one_of_mem_unitPow K (angType K w)
      (fun i => by rw [angType_eval_fund, one_pow]) h hh
  | inr l =>
    exact eval_one_of_mem_unitPow K (radChar K e l) (fun i => radChar_pow K he l i) h hh

/-- A bound, depending on `K` only, for the total size of `unitChars K e`. -/
noncomputable def unitCharBound : ℝ :=
  ∑ w : InfinitePlace K, (1 + (radType K
      (fun i => -Complex.arg (w.embedding (((fundSystem K i : (𝓞 K)ˣ) : 𝓞 K) : K)))).size) +
    ∑ l : Fin (rank K), (radType K (fun i => if i = l then 2 * Real.pi else 0)).size

theorem sum_size_unitChars_le {e : ℕ} (he : 0 < e) :
    ∑ j, (unitChars K e j).size ≤ unitCharBound K := by
  rw [Fintype.sum_sum_type]
  unfold unitCharBound
  refine add_le_add (Finset.sum_le_sum fun w _ => ?_) (Finset.sum_le_sum fun l _ => ?_)
  · show (angType K w).size ≤ _
    unfold angType
    refine (InfType.size_add_le _ _).trans ?_
    rw [size_kType]
  · exact size_radChar_le K he l

end ManinKP.Kai
