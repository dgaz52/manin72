module

public import Mathproof.Manin72Full.Kai.TypeIIIdealFinal
public import Mathproof.Manin72Full.Kai.MinorTypeIMain
public import Mathproof.Manin72Full.Kai.MinorAssemblyAbel

@[expose] public section

/-! # F11 (KaiCor92U2 campaign): the non-bilinear Vaughan terms

Unconditional. `R` is the box radius, `B' = {v ∈ S ∩ [−R,R]^ι : v ≠ 0}`, `J(v) = quoI β v`.
`T` is any Type I majorant: `|Σ_{v ∈ S' ∩ box, pt β v ∈ 𝔡a} e(⟨θ,v⟩)| ≤ T 𝔡` for all convex `S'`.

* `norm_tail_le`: a sum over `{v ≠ 0, pt β v ∈ J, v ∉ P}` is a difference of two Type I sums
  (over `S` and `S ∩ P`) plus the `v = 0` term.
* `log_absNorm_quoI`: `log N J(v) = Σ_w mult(w) log w(pt β v) − log N a`.
* `norm_sum_log_le`: the log-weighted Type I sum for one `𝔡`, by exact Abel summation in each
  `w(pt β v)`; the sets `{x : w(Σ x_i β_i) < t}` are convex.
* `term1_le`, `term2_le`, `term3_le`: the three terms of `vaughanRest`.
* `vaughanRest_sum_le`: their sum.
-/

set_option linter.unusedSectionVars false

namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField Module Finset NumberField.InfinitePlace

open scoped Classical

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {a : Ideal (𝓞 K)}

/-! ## Coordinates -/

lemma pt_zero (β : Basis ι ℤ a) : pt β (0 : ι → ℤ) = 0 := by
  unfold pt; simp

lemma pt_eq_zero_iff (β : Basis ι ℤ a) {v : ι → ℤ} : pt β v = 0 ↔ v = 0 :=
  ⟨fun h => TypeII.pt_injective β (h.trans (pt_zero β).symm), fun h => h ▸ pt_zero β⟩

lemma dvd_quoI_iff (ha : a ≠ ⊥) (β : Basis ι ℤ a) (v : ι → ℤ) (d : Ideal (𝓞 K)) :
    d ∣ TypeII.quoI β v ↔ pt β v ∈ d * a := by
  rw [← Ideal.span_singleton_le_iff_mem, ← Ideal.dvd_iff_le, TypeII.span_pt_eq β v, mul_comm d a]
  exact (mul_dvd_mul_iff_left (show a ≠ 0 from ha)).symm

/-- The real-linear extension of `v ↦ σ_w(pt β v)`. -/
noncomputable def embLin (β : Basis ι ℤ a) (w : InfinitePlace K) : (ι → ℝ) →ₗ[ℝ] ℂ where
  toFun x := ∑ i, (x i : ℂ) * w.embedding (((β i : a) : 𝓞 K) : K)
  map_add' x y := by simp [add_mul, sum_add_distrib]
  map_smul' r x := by simp [mul_sum, mul_assoc]

lemma place_pt (β : Basis ι ℤ a) (w : InfinitePlace K) (v : ι → ℤ) :
    w ((pt β v : 𝓞 K) : K) = ‖embLin β w (fun i => (v i : ℝ))‖ := by
  rw [← InfinitePlace.norm_embedding_eq]
  congr 1
  let f : a →+ ℂ :=
    (w.embedding.toAddMonoidHom.comp (algebraMap (𝓞 K) K).toAddMonoidHom).comp
      (a.subtype.toAddMonoidHom)
  have hf : ∀ y : a, f y = w.embedding (((y : a) : 𝓞 K) : K) := fun _ => rfl
  have hp : pt β v = ((∑ i, v i • β i : a) : 𝓞 K) := by
    unfold pt; rw [Basis.equivFun_symm_apply]
  rw [hp, ← hf, map_sum]
  show _ = ∑ i, (((v i : ℤ) : ℝ) : ℂ) * w.embedding (((β i : a) : 𝓞 K) : K)
  refine sum_congr rfl fun i _ => ?_
  rw [map_zsmul, hf, zsmul_eq_mul]
  push_cast
  rfl

lemma convex_embLin_lt (β : Basis ι ℤ a) (w : InfinitePlace K) (t : ℝ) :
    Convex ℝ {x : ι → ℝ | ‖embLin β w x‖ < t} := by
  have h : {x : ι → ℝ | ‖embLin β w x‖ < t} = embLin β w ⁻¹' Metric.ball 0 t := by
    ext x; simp [Metric.mem_ball, dist_zero_right]
  rw [h]
  exact (convex_ball (0 : ℂ) t).linear_preimage (embLin β w)

lemma convex_embLin_le (β : Basis ι ℤ a) (w : InfinitePlace K) (t : ℝ) :
    Convex ℝ {x : ι → ℝ | ‖embLin β w x‖ ≤ t} := by
  have h : {x : ι → ℝ | ‖embLin β w x‖ ≤ t} = embLin β w ⁻¹' Metric.closedBall 0 t := by
    ext x; simp [Metric.mem_closedBall, dist_zero_right]
  rw [h]
  exact (convex_closedBall (0 : ℂ) t).linear_preimage (embLin β w)

/-! ## Tails as differences of Type I sums -/

lemma norm_tail_le (β : Basis ι ℤ a) (J : Ideal (𝓞 K)) (R : ℤ) (θ : ι → ℝ)
    {S P : Set (ι → ℝ)} (Td : ℝ)
    (hTS : ‖∑ v ∈ (latticeIn S R).filter (fun v => pt β v ∈ J), eK (ph θ v)‖ ≤ Td)
    (hTP : ‖∑ v ∈ (latticeIn (S ∩ P) R).filter (fun v => pt β v ∈ J), eK (ph θ v)‖ ≤ Td)
    (q : (ι → ℤ) → Prop) (hq : ∀ v, q v ↔ (fun j => (v j : ℝ)) ∉ P) :
    ‖∑ v ∈ ((latticeIn S R).filter (fun v => pt β v ∈ J ∧ pt β v ≠ 0)).filter q,
        eK (ph θ v)‖ ≤ 2 * Td + 1 := by
  obtain ⟨F, hF⟩ : ∃ F, F = (latticeIn S R).filter (fun v => pt β v ∈ J) := ⟨_, rfl⟩
  have e1 : ((latticeIn S R).filter (fun v => pt β v ∈ J ∧ pt β v ≠ 0)).filter q =
      (F.filter q).filter (fun v => pt β v ≠ 0) := by
    ext v; simp only [hF, mem_filter]; tauto
  have e2 : F.filter (fun v => ¬ q v) =
      (latticeIn (S ∩ P) R).filter (fun v => pt β v ∈ J) := by
    ext v
    simp only [hF, mem_filter, mem_latticeIn, Set.mem_inter_iff, hq, not_not]
    tauto
  have h1 := sum_filter_add_sum_filter_not F q (fun v => eK (ph θ v))
  have h2 := sum_filter_add_sum_filter_not (F.filter q) (fun v => pt β v ≠ 0)
    (fun v => eK (ph θ v))
  have hZ : ‖∑ v ∈ (F.filter q).filter (fun v => ¬ pt β v ≠ 0), eK (ph θ v)‖ ≤ 1 := by
    refine (norm_sum_eK_le_card _ _).trans ?_
    have : ((F.filter q).filter (fun v => ¬ pt β v ≠ 0)).card ≤ 1 := by
      refine card_le_one.mpr fun x hx y hy => ?_
      have hx0 := (pt_eq_zero_iff β).mp (not_not.mp (mem_filter.mp hx).2)
      have hy0 := (pt_eq_zero_iff β).mp (not_not.mp (mem_filter.mp hy).2)
      rw [hx0, hy0]
    exact_mod_cast this
  have hTS' : ‖∑ v ∈ F, eK (ph θ v)‖ ≤ Td := by rw [hF]; exact hTS
  have hTP' : ‖∑ v ∈ F.filter (fun v => ¬ q v), eK (ph θ v)‖ ≤ Td := by rw [e2]; exact hTP
  have key : ∑ v ∈ (F.filter q).filter (fun v => pt β v ≠ 0), eK (ph θ v) =
      ∑ v ∈ F, eK (ph θ v) - ∑ v ∈ F.filter (fun v => ¬ q v), eK (ph θ v)
        - ∑ v ∈ (F.filter q).filter (fun v => ¬ pt β v ≠ 0), eK (ph θ v) := by
    rw [← h1, ← h2]; ring
  rw [e1, key]
  have n1 := norm_sub_le (∑ v ∈ F, eK (ph θ v) - ∑ v ∈ F.filter (fun v => ¬ q v), eK (ph θ v))
    (∑ v ∈ (F.filter q).filter (fun v => ¬ pt β v ≠ 0), eK (ph θ v))
  have n2 := norm_sub_le (∑ v ∈ F, eK (ph θ v)) (∑ v ∈ F.filter (fun v => ¬ q v), eK (ph θ v))
  linarith

lemma norm_sum_nonzero_le (β : Basis ι ℤ a) (J : Ideal (𝓞 K)) (R : ℤ) (θ : ι → ℝ)
    {S : Set (ι → ℝ)} (Td : ℝ)
    (hTS : ‖∑ v ∈ (latticeIn S R).filter (fun v => pt β v ∈ J), eK (ph θ v)‖ ≤ Td)
    (hTE : ‖∑ v ∈ (latticeIn (S ∩ ∅) R).filter (fun v => pt β v ∈ J), eK (ph θ v)‖ ≤ Td) :
    ‖∑ v ∈ (latticeIn S R).filter (fun v => pt β v ∈ J ∧ pt β v ≠ 0), eK (ph θ v)‖ ≤
      2 * Td + 1 := by
  have := norm_tail_le β J R θ (P := ∅) Td hTS hTE (fun _ => True) (fun v => by simp)
  refine le_of_eq_of_le ?_ this
  congr 2
  ext v
  simp only [mem_filter, and_true]

/-! ## The log weight -/

lemma log_absNorm_quoI (ha : a ≠ ⊥) (β : Basis ι ℤ a) {v : ι → ℤ} (hv : pt β v ≠ 0) :
    Real.log (Ideal.absNorm (TypeII.quoI β v)) =
      ∑ w : InfinitePlace K, (mult w : ℝ) * Real.log (w ((pt β v : 𝓞 K) : K))
        - Real.log (Ideal.absNorm a) := by
  have hq := TypeII.quoI_ne_bot β hv
  have h1 : (Ideal.absNorm (Ideal.span {pt β v}) : ℝ) =
      (Ideal.absNorm a : ℝ) * Ideal.absNorm (TypeII.quoI β v) := by
    rw [TypeII.span_pt_eq β v, map_mul, Nat.cast_mul]
  have ha' : (Ideal.absNorm a : ℝ) ≠ 0 := by exact_mod_cast (absNorm_pos ha).ne'
  have hq' : (Ideal.absNorm (TypeII.quoI β v) : ℝ) ≠ 0 := by
    exact_mod_cast (absNorm_pos hq).ne'
  have hvK : ((pt β v : 𝓞 K) : K) ≠ 0 := by exact_mod_cast hv
  have h2 : (Ideal.absNorm (Ideal.span {pt β v}) : ℝ) =
      ∏ w : InfinitePlace K, w ((pt β v : 𝓞 K) : K) ^ mult w := by
    rw [TypeII.absNorm_span_singleton_real, prod_eq_abs_norm, Rat.cast_abs]
  have h3 : Real.log (∏ w : InfinitePlace K, w ((pt β v : 𝓞 K) : K) ^ mult w) =
      ∑ w : InfinitePlace K, (mult w : ℝ) * Real.log (w ((pt β v : 𝓞 K) : K)) := by
    rw [Real.log_prod]
    · exact sum_congr rfl fun w _ => Real.log_pow _ _
    · intro w _; exact pow_ne_zero _ ((w.pos_iff.2 hvK).ne')
  rw [← h3, ← h2, h1, Real.log_mul ha' hq']; ring

/-- **Log-weighted Type I sum for one `𝔡`.** -/
lemma norm_sum_log_le (ha : a ≠ ⊥) (β : Basis ι ℤ a) (d : Ideal (𝓞 K)) (R : ℤ)
    {S : Set (ι → ℝ)} (hS : Convex ℝ S) (θ : ι → ℝ) (Td : ℝ)
    (hT : ∀ S' : Set (ι → ℝ), Convex ℝ S' →
      ‖∑ v ∈ (latticeIn S' R).filter (fun v => pt β v ∈ d * a), eK (ph θ v)‖ ≤ Td)
    (Rc : ℝ) (hRc1 : 1 ≤ Rc)
    (hRc : ∀ v ∈ latticeIn S R, canNorm ((pt β v : 𝓞 K) : K) ≤ Rc) :
    ‖∑ v ∈ (latticeIn S R).filter (fun v => pt β v ∈ d * a ∧ pt β v ≠ 0),
        eK (ph θ v) * (((Real.log (Ideal.absNorm (TypeII.quoI β v)) -
          Real.log (Ideal.absNorm d) : ℝ)) : ℂ)‖ ≤
      (2 * Td + 1) * (3 * finrank ℚ K * (finrank ℚ K * Real.log Rc)
        + Real.log (Ideal.absNorm a) + Real.log (Ideal.absNorm d)) := by
  obtain ⟨s, hs⟩ : ∃ s, s = (latticeIn S R).filter (fun v => pt β v ∈ d * a ∧ pt β v ≠ 0) :=
    ⟨_, rfl⟩
  obtain ⟨Λ₀, hΛ⟩ : ∃ Λ₀ : ℝ, Λ₀ = finrank ℚ K * Real.log Rc := ⟨_, rfl⟩
  rw [← hs, ← hΛ]
  have hΛ0 : 0 ≤ Λ₀ := by rw [hΛ]; exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hRc1)
  have hTd : 0 ≤ Td := (norm_nonneg _).trans (hT S hS)
  have hmem : ∀ v ∈ s, v ∈ latticeIn S R ∧ pt β v ≠ 0 := fun v hv => by
    rw [hs] at hv; exact ⟨(mem_filter.mp hv).1, (mem_filter.mp hv).2.2⟩
  have htot : ‖∑ v ∈ s, eK (ph θ v)‖ ≤ 2 * Td + 1 := by
    rw [hs]
    exact norm_sum_nonzero_le β (d * a) R θ Td (hT S hS) (hT _ (hS.inter convex_empty))
  have hw : ∀ w : InfinitePlace K,
      ‖∑ v ∈ s, eK (ph θ v) * ((Real.log (w ((pt β v : 𝓞 K) : K)) : ℝ) : ℂ)‖ ≤
        (2 * Td + 1) * (3 * Λ₀) := by
    intro w
    obtain ⟨ε, hε⟩ : ∃ ε, ε = Real.exp (-Λ₀) := ⟨_, rfl⟩
    have hεpos : 0 < ε := by rw [hε]; exact Real.exp_pos _
    have hfm : Monotone (fun t : ℝ => Real.log (max t ε)) := fun x z hxz =>
      Real.log_le_log (lt_max_of_lt_right hεpos) (max_le_max_right ε hxz)
    have hy : ∀ v ∈ s, ε ≤ w ((pt β v : 𝓞 K) : K) ∧
        w ((pt β v : 𝓞 K) : K) ≤ Real.exp Λ₀ := by
      intro v hv
      obtain ⟨hvB, hv0⟩ := hmem v hv
      have hvK : ((pt β v : 𝓞 K) : K) ≠ 0 := by exact_mod_cast hv0
      have hpos := w.pos_iff.2 hvK
      have hl := abs_le.mp (abs_log_place_le (pt β v) hv0 Rc hRc1 (hRc v hvB) w)
      rw [← hΛ] at hl
      constructor
      · rw [hε, ← Real.exp_log hpos]; exact Real.exp_le_exp.mpr hl.1
      · rw [← Real.exp_log hpos]; exact Real.exp_le_exp.mpr hl.2
    have hab : ε ≤ Real.exp Λ₀ := by rw [hε]; exact Real.exp_le_exp.mpr (by linarith)
    have hge : ∀ t : ℝ, ‖∑ v ∈ s.filter (fun v => t ≤ w ((pt β v : 𝓞 K) : K)),
        eK (ph θ v)‖ ≤ 2 * Td + 1 := by
      intro t
      rw [hs]
      exact norm_tail_le β (d * a) R θ (P := {x | ‖embLin β w x‖ < t}) Td (hT S hS)
        (hT _ (hS.inter (convex_embLin_lt β w t))) _
        (fun v => by rw [place_pt β w v]; exact not_lt.symm)
    have hgt : ∀ t : ℝ, ‖∑ v ∈ s.filter (fun v => t < w ((pt β v : 𝓞 K) : K)),
        eK (ph θ v)‖ ≤ 2 * Td + 1 := by
      intro t
      rw [hs]
      exact norm_tail_le β (d * a) R θ (P := {x | ‖embLin β w x‖ ≤ t}) Td (hT S hS)
        (hT _ (hS.inter (convex_embLin_le β w t))) _
        (fun v => by rw [place_pt β w v]; exact not_le.symm)
    have hA := norm_sum_mul_monotone_le s (fun v => eK (ph θ v))
      (fun v => w ((pt β v : 𝓞 K) : K)) (fun t : ℝ => Real.log (max t ε)) hfm (2 * Td + 1) ε
      (Real.exp Λ₀) hab (fun v hv => (hy v hv).1) (fun v hv => (hy v hv).2) hge hgt
    have hfa : Real.log (max ε ε) = -Λ₀ := by rw [max_self, hε, Real.log_exp]
    have hfb : Real.log (max (Real.exp Λ₀) ε) = Λ₀ := by rw [max_eq_left hab, Real.log_exp]
    simp only [hfa, hfb, abs_neg, abs_of_nonneg hΛ0] at hA
    have hcong : ∑ v ∈ s, eK (ph θ v) * ((Real.log (w ((pt β v : 𝓞 K) : K)) : ℝ) : ℂ) =
        ∑ v ∈ s, eK (ph θ v) * ((Real.log (max (w ((pt β v : 𝓞 K) : K)) ε) : ℝ) : ℂ) := by
      refine sum_congr rfl fun v hv => ?_
      rw [max_eq_left (hy v hv).1]
    rw [hcong]
    refine hA.trans (le_of_eq ?_)
    ring
  have hexp : ∑ v ∈ s, eK (ph θ v) * (((Real.log (Ideal.absNorm (TypeII.quoI β v)) -
          Real.log (Ideal.absNorm d) : ℝ)) : ℂ) =
      ∑ w : InfinitePlace K, ((mult w : ℝ) : ℂ) *
          ∑ v ∈ s, eK (ph θ v) * ((Real.log (w ((pt β v : 𝓞 K) : K)) : ℝ) : ℂ)
        - ((Real.log (Ideal.absNorm a) + Real.log (Ideal.absNorm d) : ℝ) : ℂ) *
          ∑ v ∈ s, eK (ph θ v) := by
    simp_rw [mul_sum]
    rw [sum_comm, ← sum_sub_distrib]
    refine sum_congr rfl fun v hv => ?_
    rw [log_absNorm_quoI ha β (hmem v hv).2]
    have hsw : ∑ w : InfinitePlace K, ((mult w : ℝ) : ℂ) *
        (eK (ph θ v) * ((Real.log (w ((pt β v : 𝓞 K) : K)) : ℝ) : ℂ)) =
        eK (ph θ v) * ∑ w : InfinitePlace K, ((mult w : ℝ) : ℂ) *
          ((Real.log (w ((pt β v : 𝓞 K) : K)) : ℝ) : ℂ) := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    rw [hsw]
    simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul]
    ring
  rw [hexp]
  refine (norm_sub_le _ _).trans ?_
  have hsum : ‖∑ w : InfinitePlace K, ((mult w : ℝ) : ℂ) *
      ∑ v ∈ s, eK (ph θ v) * ((Real.log (w ((pt β v : 𝓞 K) : K)) : ℝ) : ℂ)‖ ≤
      ∑ w : InfinitePlace K, (mult w : ℝ) * ((2 * Td + 1) * (3 * Λ₀)) := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun w _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hw w) (Nat.cast_nonneg _)
  rw [← sum_mul, ← Nat.cast_sum, sum_mult_eq] at hsum
  have hla : 0 ≤ Real.log (Ideal.absNorm a) := Real.log_natCast_nonneg _
  have hld : 0 ≤ Real.log (Ideal.absNorm d) := Real.log_natCast_nonneg _
  have h2 : ‖((Real.log (Ideal.absNorm a) + Real.log (Ideal.absNorm d) : ℝ) : ℂ) *
      ∑ v ∈ s, eK (ph θ v)‖ ≤
      (Real.log (Ideal.absNorm a) + Real.log (Ideal.absNorm d)) * (2 * Td + 1) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_left htot (by linarith)
  refine (add_le_add hsum h2).trans (le_of_eq ?_)
  ring

/-! ## Truncations -/

lemma truncLe_of_lt {U : ℝ} (f : Ideal (𝓞 K) → ℝ) {d : Ideal (𝓞 K)}
    (h : U < (Ideal.absNorm d : ℝ)) : truncLe U f d = 0 := by
  unfold truncLe; rw [ite_eq_right (not_le.mpr h)]

lemma truncLe_of_le {U : ℝ} (f : Ideal (𝓞 K) → ℝ) {d : Ideal (𝓞 K)}
    (h : (Ideal.absNorm d : ℝ) ≤ U) : truncLe U f d = f d := by
  unfold truncLe; rw [ite_eq_left h]

lemma sum_idealDivs_eq {c : Ideal (𝓞 K)} (hc : c ≠ ⊥) {U : ℝ} (hU : 0 ≤ U)
    (H H' : Ideal (𝓞 K) → ℝ)
    (h0 : ∀ d, d ∣ c → U < (Ideal.absNorm d : ℝ) → H d = 0)
    (h1 : ∀ d, ¬ d ∣ c → H d = 0) (h2 : ∀ d ∈ idealsNormLe K U, H d = H' d) :
    ∑ d ∈ idealDivs c, H d = ∑ d ∈ idealsNormLe K U, H' d := by
  refine (sum_eq_of_support H (fun d hd hdU => ?_) (fun d _ hdc => ?_)).trans (sum_congr rfl h2)
  · have hdc := (mem_idealDivs hc).mp hd
    refine h0 d hdc ?_
    by_contra hle
    exact hdU ((mem_idealsNormLe hU).mpr ⟨ne_bot_of_dvd hc hdc, not_lt.mp hle⟩)
  · exact h1 d fun h => hdc ((mem_idealDivs hc).mpr h)

lemma sum_idealDivs_truncLe {c : Ideal (𝓞 K)} (hc : c ≠ ⊥) {U : ℝ} (hU : 0 ≤ U)
    (f g : Ideal (𝓞 K) → ℝ) :
    ∑ d ∈ idealDivs c, truncLe U f d * g d =
      ∑ d ∈ idealsNormLe K U, if d ∣ c then f d * g d else 0 := by
  have h : ∑ d ∈ idealDivs c, truncLe U f d * g d =
      ∑ d ∈ idealDivs c, if d ∣ c then truncLe U f d * g d else 0 :=
    sum_congr rfl fun d hd => (ite_eq_left ((mem_idealDivs hc).mp hd)).symm
  rw [h]
  refine sum_idealDivs_eq hc hU _ _ (fun d _ hlt => ?_) (fun d hn => ?_) (fun d hd => ?_)
  · rw [truncLe_of_lt f hlt, zero_mul, ite_self]
  · rw [ite_eq_right hn]
  · rw [truncLe_of_le f ((mem_idealsNormLe hU).mp hd).2]

lemma conv3_trunc_eq {c : Ideal (𝓞 K)} (hc : c ≠ ⊥) {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) :
    conv3 c (truncLe U mobiusK) (truncLe V vonMangoldtK) =
      ∑ d ∈ idealsNormLe K U, ∑ e ∈ idealsNormLe K V,
        if d * e ∣ c then mobiusK d * vonMangoldtK e else 0 := by
  have inner : ∀ d : Ideal (𝓞 K),
      ∑ e ∈ idealDivs c,
          (if d * e ∣ c then truncLe U mobiusK d * truncLe V vonMangoldtK e else 0) =
        ∑ e ∈ idealsNormLe K V,
          (if d * e ∣ c then truncLe U mobiusK d * vonMangoldtK e else 0) := by
    intro d
    refine sum_idealDivs_eq hc hV _ _ (fun e _ hlt => ?_) (fun e hn => ?_) (fun e he => ?_)
    · rw [truncLe_of_lt vonMangoldtK hlt, mul_zero, ite_self]
    · rw [ite_eq_right fun h => hn (dvd_of_mul_left_dvd h)]
    · rw [truncLe_of_le vonMangoldtK ((mem_idealsNormLe hV).mp he).2]
  have outer : ∑ d ∈ idealDivs c, ∑ e ∈ idealsNormLe K V,
        (if d * e ∣ c then truncLe U mobiusK d * vonMangoldtK e else 0) =
      ∑ d ∈ idealsNormLe K U, ∑ e ∈ idealsNormLe K V,
        (if d * e ∣ c then mobiusK d * vonMangoldtK e else 0) := by
    refine sum_idealDivs_eq hc hU _ _ (fun d _ hlt => ?_) (fun d hn => ?_) (fun d hd => ?_)
    · simp only [truncLe_of_lt mobiusK hlt, zero_mul, ite_self, sum_const_zero]
    · exact sum_eq_zero fun e _ => ite_eq_right fun h => hn (dvd_of_mul_right_dvd h)
    · rw [truncLe_of_le mobiusK ((mem_idealsNormLe hU).mp hd).2]
  unfold conv3
  rw [sum_congr rfl fun d _ => inner d]
  exact outer

/-! ## The three terms -/

/-- Generators of one ideal inside the box. -/
lemma exists_card_gen_le (β : Basis ι ℤ a) : ∃ C : ℝ, 0 ≤ C ∧ ∀ Rc : ℝ, 1 ≤ Rc →
    ∀ F : Finset (ι → ℤ), (∀ v ∈ F, canNorm ((pt β v : 𝓞 K) : K) ≤ Rc) →
    ∀ J : Ideal (𝓞 K), J ≠ ⊥ →
      ((F.filter (fun v => Ideal.span {pt β v} = J)).card : ℝ) ≤
        Nat.card (NumberField.Units.torsion K) *
          (2 * C * Real.log Rc + 1) ^ NumberField.Units.rank K := by
  obtain ⟨C, hC, h⟩ := card_fibre_span_le (K := K)
  refine ⟨C, hC, fun Rc hRc F hF J hJ => ?_⟩
  have := h Rc hRc (F.image (pt β)) J hJ (fun x hx => by
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hx; exact hF v hv)
  rw [filter_image, card_image_of_injective _ (TypeII.pt_injective β)] at this
  exact this

/-- **The `Λ_{≤V}` term.** -/
theorem term1_le (β : Basis ι ℤ a) (R : ℤ) (S : Set (ι → ℝ)) (θ : ι → ℝ) {V : ℝ} (hV : 1 ≤ V)
    (G : ℝ) (hG : ∀ c : Ideal (𝓞 K), c ≠ ⊥ →
      (((latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * c)).card : ℝ) ≤ G) :
    ‖∑ v ∈ (latticeIn S R).filter (fun v => pt β v ≠ 0),
        ((truncLe V vonMangoldtK (TypeII.quoI β v) : ℝ) : ℂ) * eK (ph θ v)‖ ≤
      Real.log V * (((idealsNormLe K V).card : ℝ) * G) := by
  have hV0 : 0 ≤ V := by linarith
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ v ∈ (latticeIn S R).filter (fun v => pt β v ≠ 0),
      ‖((truncLe V vonMangoldtK (TypeII.quoI β v) : ℝ) : ℂ) * eK (ph θ v)‖ ≤
        if (Ideal.absNorm (TypeII.quoI β v) : ℝ) ≤ V then Real.log V else 0 := by
    intro v hv
    have hc := TypeII.quoI_ne_bot β (mem_filter.mp hv).2
    rw [norm_mul, norm_eK, mul_one, Complex.norm_real, Real.norm_eq_abs]
    by_cases h : (Ideal.absNorm (TypeII.quoI β v) : ℝ) ≤ V
    · rw [ite_eq_left h, truncLe_of_le _ h, abs_of_nonneg (TypeII.vonMangoldtK_nonneg _)]
      exact (TypeII.vonMangoldtK_le_log hc).trans
        (Real.log_le_log (by exact_mod_cast absNorm_pos hc) h)
    · rw [ite_eq_right h, truncLe_of_lt _ (not_le.mp h), abs_zero]
  refine (sum_le_sum hterm).trans ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Real.log_nonneg hV)
  have hsub : ((latticeIn S R).filter (fun v => pt β v ≠ 0)).filter
        (fun v => (Ideal.absNorm (TypeII.quoI β v) : ℝ) ≤ V) ⊆
      (idealsNormLe K V).biUnion
        (fun c => (latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * c)) := by
    intro v hv
    obtain ⟨hvB, hle⟩ := mem_filter.mp hv
    obtain ⟨hvL, hv0⟩ := mem_filter.mp hvB
    exact mem_biUnion.mpr ⟨TypeII.quoI β v,
      (mem_idealsNormLe hV0).mpr ⟨TypeII.quoI_ne_bot β hv0, hle⟩,
      mem_filter.mpr ⟨hvL, TypeII.span_pt_eq β v⟩⟩
  calc ((((latticeIn S R).filter (fun v => pt β v ≠ 0)).filter
        (fun v => (Ideal.absNorm (TypeII.quoI β v) : ℝ) ≤ V)).card : ℝ)
      ≤ (((idealsNormLe K V).biUnion
        (fun c => (latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * c))).card : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ ∑ c ∈ idealsNormLe K V,
          (((latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * c)).card : ℝ) := by
        exact_mod_cast card_biUnion_le
    _ ≤ ∑ c ∈ idealsNormLe K V, G :=
        sum_le_sum fun c hc => hG c ((mem_idealsNormLe hV0).mp hc).1
    _ = ((idealsNormLe K V).card : ℝ) * G := by rw [sum_const, nsmul_eq_mul]

/-- **The log-weighted Type I term.** -/
theorem term2_le (ha : a ≠ ⊥) (β : Basis ι ℤ a) (R : ℤ) {S : Set (ι → ℝ)} (hS : Convex ℝ S)
    (θ : ι → ℝ) {U : ℝ} (hU : 1 ≤ U) (T : Ideal (𝓞 K) → ℝ)
    (hT : ∀ d ∈ idealsNormLe K U, ∀ S' : Set (ι → ℝ), Convex ℝ S' →
      ‖∑ v ∈ (latticeIn S' R).filter (fun v => pt β v ∈ d * a), eK (ph θ v)‖ ≤ T d)
    (Rc : ℝ) (hRc1 : 1 ≤ Rc)
    (hRc : ∀ v ∈ latticeIn S R, canNorm ((pt β v : 𝓞 K) : K) ≤ Rc) :
    ‖∑ v ∈ (latticeIn S R).filter (fun v => pt β v ≠ 0),
        ((∑ d ∈ idealDivs (TypeII.quoI β v), truncLe U mobiusK d *
          (Real.log (Ideal.absNorm (TypeII.quoI β v)) - Real.log (Ideal.absNorm d)) : ℝ) : ℂ) *
          eK (ph θ v)‖ ≤
      ∑ d ∈ idealsNormLe K U, (2 * T d + 1) *
        (3 * finrank ℚ K * (finrank ℚ K * Real.log Rc)
          + Real.log (Ideal.absNorm a) + Real.log U) := by
  have hU0 : 0 ≤ U := by linarith
  have hv : ∀ v ∈ (latticeIn S R).filter (fun v => pt β v ≠ 0),
      ((∑ d ∈ idealDivs (TypeII.quoI β v), truncLe U mobiusK d *
          (Real.log (Ideal.absNorm (TypeII.quoI β v)) - Real.log (Ideal.absNorm d)) : ℝ) : ℂ) *
          eK (ph θ v) =
      ∑ d ∈ idealsNormLe K U, if pt β v ∈ d * a then (mobiusK d : ℂ) * (eK (ph θ v) *
        ((Real.log (Ideal.absNorm (TypeII.quoI β v)) - Real.log (Ideal.absNorm d) : ℝ) : ℂ))
        else 0 := by
    intro v hvB
    have hc := TypeII.quoI_ne_bot β (mem_filter.mp hvB).2
    rw [show (∑ d ∈ idealDivs (TypeII.quoI β v), truncLe U mobiusK d *
          (Real.log (Ideal.absNorm (TypeII.quoI β v)) - Real.log (Ideal.absNorm d))) =
        ∑ d ∈ idealsNormLe K U, if d ∣ TypeII.quoI β v then mobiusK d *
          (Real.log (Ideal.absNorm (TypeII.quoI β v)) - Real.log (Ideal.absNorm d)) else 0
        from sum_idealDivs_truncLe hc hU0 mobiusK _]
    rw [Complex.ofReal_sum, sum_mul]
    refine sum_congr rfl fun d _ => ?_
    by_cases h : pt β v ∈ d * a
    · rw [ite_eq_left h, ite_eq_left ((dvd_quoI_iff ha β v d).mpr h), Complex.ofReal_mul]; ring
    · rw [ite_eq_right h, ite_eq_right (mt (dvd_quoI_iff ha β v d).mp h), Complex.ofReal_zero, zero_mul]
  rw [sum_congr rfl hv, sum_comm]
  have hd : ∀ d ∈ idealsNormLe K U,
      ∑ v ∈ (latticeIn S R).filter (fun v => pt β v ≠ 0),
        (if pt β v ∈ d * a then (mobiusK d : ℂ) * (eK (ph θ v) *
          ((Real.log (Ideal.absNorm (TypeII.quoI β v)) - Real.log (Ideal.absNorm d) : ℝ) : ℂ))
          else 0) =
      (mobiusK d : ℂ) *
        ∑ v ∈ (latticeIn S R).filter (fun v => pt β v ∈ d * a ∧ pt β v ≠ 0),
          eK (ph θ v) *
          ((Real.log (Ideal.absNorm (TypeII.quoI β v)) - Real.log (Ideal.absNorm d) : ℝ) : ℂ) := by
    intro d _
    rw [← sum_filter, mul_sum, filter_filter]
    exact sum_congr (filter_congr fun v _ => and_comm) fun _ _ => rfl
  rw [sum_congr rfl hd]
  refine (norm_sum_le _ _).trans (sum_le_sum fun d hdU => ?_)
  have hdm := (mem_idealsNormLe hU0).mp hdU
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h1 := norm_sum_log_le ha β d R hS θ (T d) (hT d hdU) Rc hRc1 hRc
  have hTd : 0 ≤ T d := (norm_nonneg _).trans (hT d hdU S hS)
  have hlog : Real.log (Ideal.absNorm d) ≤ Real.log U :=
    Real.log_le_log (by exact_mod_cast absNorm_pos hdm.1) hdm.2
  refine (mul_le_mul (abs_mobiusK_le d) h1 (norm_nonneg _) zero_le_one).trans ?_
  rw [one_mul]
  exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)

lemma sum_vonMangoldt_regroup {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) (F : Ideal (𝓞 K) → ℝ)
    (hF : ∀ m ∈ idealsNormLe K (U * V), 0 ≤ F m) :
    ∑ d ∈ idealsNormLe K U, ∑ e ∈ idealsNormLe K V, vonMangoldtK e * F (d * e) ≤
      ∑ m ∈ idealsNormLe K (U * V), F m * Real.log (Ideal.absNorm m) := by
  have hUV : 0 ≤ U * V := mul_nonneg hU hV
  rw [sum_comm]
  have step1 : ∀ e ∈ idealsNormLe K V,
      ∑ d ∈ idealsNormLe K U, vonMangoldtK e * F (d * e) ≤
        ∑ m ∈ idealsNormLe K (U * V), if e ∣ m then vonMangoldtK e * F m else 0 := by
    intro e he
    have hem := (mem_idealsNormLe hV).mp he
    rw [← sum_filter, ← mul_sum, ← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (TypeII.vonMangoldtK_nonneg e)
    have hinj : Set.InjOn (fun d : Ideal (𝓞 K) => d * e)
        (idealsNormLe K U : Set (Ideal (𝓞 K))) :=
      fun x _ y _ h => mul_right_cancel₀ (show e ≠ 0 from hem.1) h
    rw [← sum_image (f := F) hinj]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun m hm _ => hF m (mem_filter.mp hm).1)
    intro m hm
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hm
    have hdm := (mem_idealsNormLe hU).mp hd
    refine mem_filter.mpr ⟨(mem_idealsNormLe hUV).mpr ⟨mul_ne_zero hdm.1 hem.1, ?_⟩,
      dvd_mul_left e d⟩
    rw [map_mul, Nat.cast_mul]
    exact mul_le_mul hdm.2 hem.2 (Nat.cast_nonneg _) hU
  refine (sum_le_sum step1).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun m hm => ?_
  have hmm := (mem_idealsNormLe hUV).mp hm
  rw [← sum_idealDivs_vonMangoldtK m hmm.1, mul_sum, ← sum_filter]
  calc ∑ e ∈ (idealsNormLe K V).filter (fun e => e ∣ m), vonMangoldtK e * F m
      ≤ ∑ e ∈ idealDivs m, vonMangoldtK e * F m :=
        sum_le_sum_of_subset_of_nonneg
          (fun e he => (mem_idealDivs hmm.1).mpr (mem_filter.mp he).2)
          (fun e _ _ => mul_nonneg (TypeII.vonMangoldtK_nonneg e) (hF m hm))
    _ = ∑ e ∈ idealDivs m, F m * vonMangoldtK e := sum_congr rfl fun _ _ => mul_comm _ _

/-- **The `conv3` Type I term.** -/
theorem term3_le (ha : a ≠ ⊥) (β : Basis ι ℤ a) (R : ℤ) {S : Set (ι → ℝ)} (hS : Convex ℝ S)
    (θ : ι → ℝ) {U V : ℝ} (hU : 1 ≤ U) (hV : 1 ≤ V) (T : Ideal (𝓞 K) → ℝ)
    (hT : ∀ m ∈ idealsNormLe K (U * V), ∀ S' : Set (ι → ℝ), Convex ℝ S' →
      ‖∑ v ∈ (latticeIn S' R).filter (fun v => pt β v ∈ m * a), eK (ph θ v)‖ ≤ T m) :
    ‖∑ v ∈ (latticeIn S R).filter (fun v => pt β v ≠ 0),
        ((conv3 (TypeII.quoI β v) (truncLe U mobiusK) (truncLe V vonMangoldtK) : ℝ) : ℂ) *
          eK (ph θ v)‖ ≤
      Real.log (U * V) * ∑ m ∈ idealsNormLe K (U * V), (2 * T m + 1) := by
  have hU0 : 0 ≤ U := by linarith
  have hV0 : 0 ≤ V := by linarith
  have hUV0 : 0 ≤ U * V := mul_nonneg hU0 hV0
  have hTm : ∀ m ∈ idealsNormLe K (U * V), 0 ≤ T m := fun m hm =>
    (norm_nonneg _).trans (hT m hm S hS)
  have hv : ∀ v ∈ (latticeIn S R).filter (fun v => pt β v ≠ 0),
      ((conv3 (TypeII.quoI β v) (truncLe U mobiusK) (truncLe V vonMangoldtK) : ℝ) : ℂ) *
          eK (ph θ v) =
      ∑ d ∈ idealsNormLe K U, ∑ e ∈ idealsNormLe K V,
        if pt β v ∈ d * e * a then (mobiusK d : ℂ) * (vonMangoldtK e : ℂ) * eK (ph θ v)
        else 0 := by
    intro v hvB
    have hc := TypeII.quoI_ne_bot β (mem_filter.mp hvB).2
    rw [conv3_trunc_eq hc hU0 hV0, Complex.ofReal_sum, sum_mul]
    refine sum_congr rfl fun d _ => ?_
    rw [Complex.ofReal_sum, sum_mul]
    refine sum_congr rfl fun e _ => ?_
    by_cases h : pt β v ∈ d * e * a
    · rw [ite_eq_left h, ite_eq_left ((dvd_quoI_iff ha β v (d * e)).mpr h), Complex.ofReal_mul]
    · rw [ite_eq_right h, ite_eq_right (mt (dvd_quoI_iff ha β v (d * e)).mp h), Complex.ofReal_zero,
        zero_mul]
  rw [sum_congr rfl hv, sum_comm]
  have hde : ∀ d ∈ idealsNormLe K U, ∀ e ∈ idealsNormLe K V,
      ‖∑ v ∈ (latticeIn S R).filter (fun v => pt β v ≠ 0),
        (if pt β v ∈ d * e * a then (mobiusK d : ℂ) * (vonMangoldtK e : ℂ) * eK (ph θ v)
          else 0)‖ ≤ vonMangoldtK e * (2 * T (d * e) + 1) := by
    intro d hd e he
    have hdm := (mem_idealsNormLe hU0).mp hd
    have hem := (mem_idealsNormLe hV0).mp he
    have hmem : d * e ∈ idealsNormLe K (U * V) := by
      refine (mem_idealsNormLe hUV0).mpr ⟨mul_ne_zero hdm.1 hem.1, ?_⟩
      rw [map_mul, Nat.cast_mul]
      exact mul_le_mul hdm.2 hem.2 (Nat.cast_nonneg _) hU0
    have hrw : ∑ v ∈ (latticeIn S R).filter (fun v => pt β v ≠ 0),
        (if pt β v ∈ d * e * a then (mobiusK d : ℂ) * (vonMangoldtK e : ℂ) * eK (ph θ v)
          else 0) =
        ((mobiusK d : ℂ) * (vonMangoldtK e : ℂ)) *
          ∑ v ∈ (latticeIn S R).filter (fun v => pt β v ∈ d * e * a ∧ pt β v ≠ 0),
            eK (ph θ v) := by
      rw [← sum_filter, mul_sum, filter_filter]
      exact sum_congr (filter_congr fun v _ => and_comm) fun _ _ => rfl
    rw [hrw, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (TypeII.vonMangoldtK_nonneg e)]
    have h1 := norm_sum_nonzero_le β (d * e * a) R θ (T (d * e)) (hT _ hmem S hS)
      (hT _ hmem _ (hS.inter convex_empty))
    have hΛ := TypeII.vonMangoldtK_nonneg e
    have hμ := abs_mobiusK_le d
    have hT0 := hTm _ hmem
    calc |mobiusK d| * vonMangoldtK e *
          ‖∑ v ∈ (latticeIn S R).filter (fun v => pt β v ∈ d * e * a ∧ pt β v ≠ 0),
            eK (ph θ v)‖
        ≤ 1 * vonMangoldtK e * (2 * T (d * e) + 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hμ hΛ) h1 (norm_nonneg _)
            (by rw [one_mul]; exact hΛ)
      _ = vonMangoldtK e * (2 * T (d * e) + 1) := by ring
  have hstep : ‖∑ d ∈ idealsNormLe K U, ∑ v ∈ (latticeIn S R).filter (fun v => pt β v ≠ 0),
      ∑ e ∈ idealsNormLe K V,
        (if pt β v ∈ d * e * a then (mobiusK d : ℂ) * (vonMangoldtK e : ℂ) * eK (ph θ v)
          else 0)‖ ≤
      ∑ d ∈ idealsNormLe K U, ∑ e ∈ idealsNormLe K V,
        vonMangoldtK e * (2 * T (d * e) + 1) := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun d hd => ?_)
    rw [sum_comm]
    exact (norm_sum_le _ _).trans (sum_le_sum fun e he => hde d hd e he)
  refine hstep.trans ?_
  refine (sum_vonMangoldt_regroup hU0 hV0 (fun m => 2 * T m + 1)
    (fun m hm => by have := hTm m hm; linarith)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun m hm => ?_
  have hmm := (mem_idealsNormLe hUV0).mp hm
  have h0 := hTm m hm
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right
    (Real.log_le_log (by exact_mod_cast absNorm_pos hmm.1) hmm.2) (by linarith)

/-- **The non-bilinear Vaughan terms.** -/
theorem vaughanRest_sum_le (ha : a ≠ ⊥) (β : Basis ι ℤ a) (R : ℤ) {S : Set (ι → ℝ)}
    (hS : Convex ℝ S) (θ : ι → ℝ) {U V : ℝ} (hU : 1 ≤ U) (hV : 1 ≤ V)
    (T : Ideal (𝓞 K) → ℝ)
    (hT : ∀ m ∈ idealsNormLe K (U * V), ∀ S' : Set (ι → ℝ), Convex ℝ S' →
      ‖∑ v ∈ (latticeIn S' R).filter (fun v => pt β v ∈ m * a), eK (ph θ v)‖ ≤ T m)
    (Rc : ℝ) (hRc1 : 1 ≤ Rc)
    (hRc : ∀ v ∈ latticeIn S R, canNorm ((pt β v : 𝓞 K) : K) ≤ Rc)
    (G : ℝ) (hG : ∀ c : Ideal (𝓞 K), c ≠ ⊥ →
      (((latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * c)).card : ℝ) ≤ G) :
    ‖∑ v ∈ (latticeIn S R).filter (fun v => pt β v ≠ 0),
        ((TypeII.vaughanRest U V (TypeII.quoI β v) : ℝ) : ℂ) * eK (ph θ v)‖ ≤
      Real.log V * (((idealsNormLe K V).card : ℝ) * G)
        + ∑ d ∈ idealsNormLe K U, (2 * T d + 1) *
            (3 * finrank ℚ K * (finrank ℚ K * Real.log Rc)
              + Real.log (Ideal.absNorm a) + Real.log U)
        + Real.log (U * V) * ∑ m ∈ idealsNormLe K (U * V), (2 * T m + 1) := by
  have hU0 : 0 ≤ U := by linarith
  have hsub : idealsNormLe K U ⊆ idealsNormLe K (U * V) :=
    TypeII.idealsNormLe_mono hU0 (le_mul_of_one_le_right hU0 hV)
  have hsplit : ∑ v ∈ (latticeIn S R).filter (fun v => pt β v ≠ 0),
        ((TypeII.vaughanRest U V (TypeII.quoI β v) : ℝ) : ℂ) * eK (ph θ v) =
      ∑ v ∈ (latticeIn S R).filter (fun v => pt β v ≠ 0),
          ((truncLe V vonMangoldtK (TypeII.quoI β v) : ℝ) : ℂ) * eK (ph θ v)
        + ∑ v ∈ (latticeIn S R).filter (fun v => pt β v ≠ 0),
          ((∑ d ∈ idealDivs (TypeII.quoI β v), truncLe U mobiusK d *
            (Real.log (Ideal.absNorm (TypeII.quoI β v)) - Real.log (Ideal.absNorm d)) : ℝ) : ℂ) *
            eK (ph θ v)
        - ∑ v ∈ (latticeIn S R).filter (fun v => pt β v ≠ 0),
          ((conv3 (TypeII.quoI β v) (truncLe U mobiusK) (truncLe V vonMangoldtK) : ℝ) : ℂ) *
            eK (ph θ v) := by
    rw [← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun v _ => ?_
    simp only [TypeII.vaughanRest, Complex.ofReal_sub, Complex.ofReal_add]
    ring
  rw [hsplit]
  have t1 := term1_le β R S θ hV G hG
  have t2 := term2_le ha β R hS θ hU T (fun d hd => hT d (hsub hd)) Rc hRc1 hRc
  have t3 := term3_le ha β R hS θ hU hV T hT
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add ((norm_add_le _ _).trans (add_le_add t1 t2)) t3)

end ManinKP.Kai
