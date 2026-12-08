module

public import Mathproof.Manin72Full.Kai.TypeIIIdealGen
public import Mathproof.Manin72Full.Kai.MinorUniformBasis

@[expose] public section

/-! # F2 (KaiCor92U2 campaign): box sizes for the Type II sums (fundamental domain for units)

Discharges the three size hypotheses of `typeII_ideal_sq_le` (`hGbox`, `hzbox`, `hW`), uniformly
in the ideals `𝔪`, `𝔢`. `n = [K : ℚ]`.

* `exists_unit_balanced_sigma`: every `x ≠ 0` has an associate all of whose conjugates are
  `≍ N(x)^{1/n}` (from K3's `exists_unit_balanced`).
* `exists_typeII_generator`: there is `C` such that every nonzero `𝔪` with `𝔪 b` principal has a
  generator `y` of `𝔪 b` with `γ`-coordinates `≤ C N𝔪^{1/n}`, and such that `y z / g ∈ [−R, R]^ι`
  forces the `δ`-coordinates of `z` to be `≤ C R / N𝔪^{1/n}`.
* `exists_typeII_fibre`: generators of a fixed ideal in the box `[−R₂, R₂]^μ` number at most
  `|μ_K| (2 C log(C' R₂) + 1)^r` (K3/P4f `card_fibre_span_le`).
-/

set_option linter.unusedSectionVars false

namespace ManinKP.Kai.TypeII

open ManinKP.PrimeAP3 NumberField Module Finset NumberField.InfinitePlace

open scoped Classical

variable {K : Type*} [Field K] [NumberField K]
variable {κ μ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
  [Fintype ι] [DecidableEq ι]

lemma absNorm_span_singleton_real (x : 𝓞 K) :
    (Ideal.absNorm (Ideal.span {x}) : ℝ) = |(Algebra.norm ℚ (x : K) : ℝ)| := by
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, ← Algebra.coe_norm_int]
  simp only [Rat.cast_abs, Int.cast_abs, Rat.cast_intCast]

lemma norm_le_canNorm (σ : K →+* ℂ) (x : K) : ‖σ x‖ ≤ canNorm x :=
  le_ciSup (f := fun σ : K →+* ℂ => ‖σ x‖) (Set.finite_range _).bddAbove σ

/-- **Balanced generators, in terms of embeddings.** -/
theorem exists_unit_balanced_sigma : ∃ D : ℝ, 1 ≤ D ∧ ∀ x : 𝓞 K, x ≠ 0 → ∃ u : (𝓞 K)ˣ,
    ∀ σ : K →+* ℂ,
      D⁻¹ * (Ideal.absNorm (Ideal.span {x}) : ℝ) ^ ((1 : ℝ) / finrank ℚ K) ≤
          ‖σ ((x : K) * ((u : 𝓞 K) : K))‖ ∧
        ‖σ ((x : K) * ((u : 𝓞 K) : K))‖ ≤
          D * (Ideal.absNorm (Ideal.span {x}) : ℝ) ^ ((1 : ℝ) / finrank ℚ K) := by
  obtain ⟨C, hC, h⟩ := exists_unit_balanced (K := K)
  refine ⟨Real.exp C, Real.one_le_exp hC, fun x hx => ?_⟩
  obtain ⟨u, hu⟩ := h x hx
  refine ⟨u, fun σ => ?_⟩
  have hx' : (x : K) ≠ 0 := by exact_mod_cast hx
  have hu' : ((u : 𝓞 K) : K) ≠ 0 := by
    have := u.ne_zero; exact_mod_cast this
  set t : ℝ := ‖σ ((x : K) * ((u : 𝓞 K) : K))‖ with ht
  have htw : InfinitePlace.mk σ ((x : K) * ((u : 𝓞 K) : K)) = t := InfinitePlace.apply σ _
  have htpos : 0 < t := by
    rw [ht, norm_pos_iff, map_ne_zero]; exact mul_ne_zero hx' hu'
  set T : ℝ := (Ideal.absNorm (Ideal.span {x}) : ℝ) with hT
  have hTpos : 0 < T := by
    rw [hT]
    exact_mod_cast absNorm_pos (c := Ideal.span {x}) (by rwa [Ne, Ideal.span_singleton_eq_bot])
  have hkey := hu (InfinitePlace.mk σ)
  rw [htw, ← absNorm_span_singleton_real, ← hT] at hkey
  have hTn : T ^ ((1 : ℝ) / finrank ℚ K) = Real.exp (Real.log T / finrank ℚ K) := by
    rw [Real.rpow_def_of_pos hTpos]; congr 1; ring
  rw [hTn]
  obtain ⟨h1, h2⟩ := abs_le.mp hkey
  constructor
  · rw [← Real.exp_neg, ← Real.exp_add]
    calc Real.exp (-C + Real.log T / finrank ℚ K) ≤ Real.exp (Real.log t) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = t := Real.exp_log htpos
  · rw [← Real.exp_add]
    calc t = Real.exp (Real.log t) := (Real.exp_log htpos).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

/-! ## Coordinates versus canonical norm -/

lemma repr_pt {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (v : ι → ℤ) (i : ι) :
    β.repr ⟨pt β v, pt_mem β v⟩ i = v i := by
  show β.equivFun (β.equivFun.symm v) i = v i
  rw [LinearEquiv.apply_symm_apply]

lemma abs_coord_le {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (v : ι → ℤ) (i : ι) :
    |(v i : ℝ)| ≤ basisSupNorm β ⟨pt β v, pt_mem β v⟩ := by
  have h := abs_repr_le_basisSupNorm β ⟨pt β v, pt_mem β v⟩ i
  rwa [repr_pt] at h

lemma basisSupNorm_pt_le {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (v : ι → ℤ) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ i, |(v i : ℝ)| ≤ R) : basisSupNorm β ⟨pt β v, pt_mem β v⟩ ≤ R := by
  unfold basisSupNorm
  refine Real.iSup_le (fun i => ?_) hR
  rw [repr_pt]; exact h i

lemma canNorm_pt_le {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (v : ι → ℤ) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ i, |(v i : ℝ)| ≤ R) :
    canNorm ((pt β v : 𝓞 K) : K) ≤ (∑ i, ‖cvec β i‖) * R :=
  (canNorm_le_basisSupNorm β ⟨pt β v, pt_mem β v⟩).trans
    (mul_le_mul_of_nonneg_left (basisSupNorm_pt_le β v hR h)
      (Finset.sum_nonneg fun _ _ => norm_nonneg _))

lemma abs_cast_le_of_mem_boxZ {R : ℤ} {v : ι → ℤ} (h : v ∈ (boxZ R : Finset (ι → ℤ))) (i : ι) :
    |(v i : ℝ)| ≤ (R : ℝ) := by
  have := mem_boxZ.mp h i
  exact_mod_cast this

/-! ## The generator of `𝔪 b` and the two boxes -/

/-- **Balanced generators in coordinates** (the fundamental domain for units, in boxes). -/
theorem exists_typeII_generator {a b c : Ideal (𝓞 K)} {g : 𝓞 K} (hb : b ≠ ⊥) (hc : c ≠ ⊥)
    (γ : Basis κ ℤ b) (δ : Basis μ ℤ c) (β : Basis ι ℤ a)
    (m : (κ → ℤ) →ₗ[ℤ] (μ → ℤ) →ₗ[ℤ] (ι → ℤ))
    (hm : ∀ y z, g * pt β (m y z) = pt γ y * pt δ z) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ 𝔪 : Ideal (𝓞 K), 𝔪 ≠ ⊥ → Submodule.IsPrincipal (𝔪 * b) →
      ∃ y : κ → ℤ, Ideal.span {pt γ y} = 𝔪 * b ∧
        (∀ k, |(y k : ℝ)| ≤ C * (Ideal.absNorm 𝔪 : ℝ) ^ ((1 : ℝ) / finrank ℚ K)) ∧
        ∀ R : ℤ, 0 ≤ R → ∀ z : μ → ℤ, m y z ∈ (boxZ R : Finset (ι → ℤ)) →
          ∀ j, |(z j : ℝ)| ≤ C * R / (Ideal.absNorm 𝔪 : ℝ) ^ ((1 : ℝ) / finrank ℚ K) := by
  obtain ⟨D, hD, hbal⟩ := exists_unit_balanced_sigma (K := K)
  obtain ⟨C1, hC1, h1⟩ := basisSupNorm_le_canNorm hb γ
  obtain ⟨C1', hC1', h1'⟩ := basisSupNorm_le_canNorm hc δ
  have hD0 : 0 < D := lt_of_lt_of_le one_pos hD
  set C2 : ℝ := ∑ i, ‖cvec β i‖ with hC2
  have hC2nn : 0 ≤ C2 := Finset.sum_nonneg fun _ _ => norm_nonneg _
  set cg : ℝ := canNorm (g : K) with hcg
  have hcgnn : 0 ≤ cg := canNorm_nonneg _
  set e : ℝ := (1 : ℝ) / finrank ℚ K with he
  have hepos : 0 < e := by
    rw [he]
    have : (0 : ℝ) < finrank ℚ K := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K))
    positivity
  set nb : ℝ := (Ideal.absNorm b : ℝ) ^ e with hnb
  have hNb : (1 : ℝ) ≤ Ideal.absNorm b := by exact_mod_cast absNorm_pos hb
  have hnb1 : 1 ≤ nb := Real.one_le_rpow hNb hepos.le
  set Ca : ℝ := C1 * D * nb with hCa
  set Cb : ℝ := C1' * (cg * C2 * D) with hCb
  have hCann : 0 ≤ Ca := by positivity
  have hCbnn : 0 ≤ Cb := by positivity
  refine ⟨1 + Ca + Cb, by linarith, fun 𝔪 h𝔪 hP => ?_⟩
  haveI := hP
  set y0 : 𝓞 K := Submodule.IsPrincipal.generator (𝔪 * b) with hy0def
  have hy0 : Ideal.span {y0} = 𝔪 * b := Ideal.span_singleton_generator _
  have hmb : 𝔪 * b ≠ ⊥ := mul_ne_zero h𝔪 hb
  have hy0ne : y0 ≠ 0 := by
    intro h0
    rw [h0, Ideal.span_singleton_eq_bot.mpr rfl] at hy0
    exact hmb hy0.symm
  obtain ⟨u, hu⟩ := hbal y0 hy0ne
  have hspan1 : Ideal.span {y0 * (u : 𝓞 K)} = 𝔪 * b := by
    rw [Ideal.span_singleton_mul_right_unit u.isUnit, hy0]
  have hy1b : y0 * (u : 𝓞 K) ∈ b := by
    have h2 : y0 * (u : 𝓞 K) ∈ 𝔪 * b := by
      rw [← hspan1]; exact Ideal.mem_span_singleton_self _
    have hle : 𝔪 * b ≤ b := Ideal.mul_le_right
    exact hle h2
  obtain ⟨y, hy⟩ := exists_pt_eq γ hy1b
  have hyK : ((pt γ y : 𝓞 K) : K) = (y0 : K) * ((u : 𝓞 K) : K) := by
    rw [hy]; exact map_mul (algebraMap (𝓞 K) K) y0 (u : 𝓞 K)
  set tm : ℝ := (Ideal.absNorm 𝔪 : ℝ) ^ e with htm
  have hNm : (1 : ℝ) ≤ Ideal.absNorm 𝔪 := by exact_mod_cast absNorm_pos h𝔪
  have htm1 : 1 ≤ tm := Real.one_le_rpow hNm hepos.le
  have htm0 : 0 < tm := lt_of_lt_of_le one_pos htm1
  have hT : (Ideal.absNorm (Ideal.span {y0}) : ℝ) ^ e = tm * nb := by
    rw [hy0, map_mul, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
  have hlow : ∀ σ : K →+* ℂ, D⁻¹ * tm ≤ ‖σ ((pt γ y : 𝓞 K) : K)‖ := by
    intro σ
    rw [hyK]
    refine le_trans ?_ (hu σ).1
    rw [hT]
    have : tm ≤ tm * nb := le_mul_of_one_le_right htm0.le hnb1
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have hup : canNorm ((pt γ y : 𝓞 K) : K) ≤ D * (tm * nb) := by
    refine ciSup_le fun σ => ?_
    rw [hyK, ← hT]
    exact (hu σ).2
  refine ⟨y, by rw [hy, hspan1], fun k => ?_, fun R hR z hz j => ?_⟩
  · calc |(y k : ℝ)| ≤ basisSupNorm γ ⟨pt γ y, pt_mem γ y⟩ := abs_coord_le γ y k
      _ ≤ C1 * canNorm ((pt γ y : 𝓞 K) : K) := h1 ⟨pt γ y, pt_mem γ y⟩
      _ ≤ C1 * (D * (tm * nb)) := mul_le_mul_of_nonneg_left hup hC1
      _ = Ca * tm := by rw [hCa]; ring
      _ ≤ (1 + Ca + Cb) * tm := by
          apply mul_le_mul_of_nonneg_right _ htm0.le
          linarith
  · have hRr : (0 : ℝ) ≤ R := by exact_mod_cast hR
    have hx : canNorm ((pt β (m y z) : 𝓞 K) : K) ≤ C2 * R :=
      canNorm_pt_le β (m y z) hRr (abs_cast_le_of_mem_boxZ hz)
    have hK : ((g : 𝓞 K) : K) * ((pt β (m y z) : 𝓞 K) : K) =
        ((pt γ y : 𝓞 K) : K) * ((pt δ z : 𝓞 K) : K) := by
      exact_mod_cast hm y z
    have hz' : canNorm ((pt δ z : 𝓞 K) : K) ≤ cg * C2 * D * R / tm := by
      refine ciSup_le fun σ => ?_
      have hσ := congrArg (fun r => ‖σ r‖) hK
      simp only [map_mul, norm_mul] at hσ
      have h3 : ‖σ ((pt δ z : 𝓞 K) : K)‖ * (D⁻¹ * tm) ≤ cg * (C2 * R) := by
        calc ‖σ ((pt δ z : 𝓞 K) : K)‖ * (D⁻¹ * tm)
            ≤ ‖σ ((pt δ z : 𝓞 K) : K)‖ * ‖σ ((pt γ y : 𝓞 K) : K)‖ :=
              mul_le_mul_of_nonneg_left (hlow σ) (norm_nonneg _)
          _ = ‖σ ((g : 𝓞 K) : K)‖ * ‖σ ((pt β (m y z) : 𝓞 K) : K)‖ := by rw [hσ, mul_comm]
          _ ≤ cg * (C2 * R) :=
              mul_le_mul (norm_le_canNorm σ _) ((norm_le_canNorm σ _).trans hx) (norm_nonneg _)
                hcgnn
      have h4 : 0 < D⁻¹ * tm := by positivity
      calc ‖σ ((pt δ z : 𝓞 K) : K)‖ ≤ cg * (C2 * R) / (D⁻¹ * tm) := (le_div_iff₀ h4).mpr h3
        _ = cg * C2 * D * R / tm := by field_simp
    calc |(z j : ℝ)| ≤ basisSupNorm δ ⟨pt δ z, pt_mem δ z⟩ := abs_coord_le δ z j
      _ ≤ C1' * canNorm ((pt δ z : 𝓞 K) : K) := h1' ⟨pt δ z, pt_mem δ z⟩
      _ ≤ C1' * (cg * C2 * D * R / tm) := mul_le_mul_of_nonneg_left hz' hC1'
      _ = Cb * R / tm := by rw [hCb]; ring
      _ ≤ (1 + Ca + Cb) * R / tm := by
          apply div_le_div_of_nonneg_right _ htm0.le
          apply mul_le_mul_of_nonneg_right _ hRr
          linarith

/-- **Generators of a fixed ideal in a coordinate box** (`card_fibre_span_le` in coordinates). -/
theorem exists_typeII_fibre {c : Ideal (𝓞 K)} (δ : Basis μ ℤ c) :
    ∃ C C' : ℝ, 0 ≤ C ∧ 1 ≤ C' ∧ ∀ R₂ : ℤ, 1 ≤ R₂ → ∀ J : Ideal (𝓞 K), J ≠ ⊥ →
      (((boxZ R₂ : Finset (μ → ℤ)).filter fun z => Ideal.span {pt δ z} = J).card : ℝ) ≤
        Nat.card (NumberField.Units.torsion K) *
          (2 * C * Real.log (C' * R₂) + 1) ^ NumberField.Units.rank K := by
  obtain ⟨C, hC, h⟩ := card_fibre_span_le (K := K)
  set C2 : ℝ := ∑ i, ‖cvec δ i‖ with hC2
  have hC2nn : 0 ≤ C2 := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨C, max C2 1, hC, le_max_right _ _, fun R₂ hR₂ J hJ => ?_⟩
  have hRr : (1 : ℝ) ≤ R₂ := by exact_mod_cast hR₂
  have hR1 : (1 : ℝ) ≤ max C2 1 * R₂ := by
    have := le_max_right C2 1
    nlinarith
  have hs : ∀ x ∈ (boxZ R₂ : Finset (μ → ℤ)).image (pt δ), canNorm (x : K) ≤ max C2 1 * R₂ := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
    refine (canNorm_pt_le δ z (by linarith) (abs_cast_le_of_mem_boxZ hz)).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
  have hcard := h (max C2 1 * R₂) hR1 ((boxZ R₂ : Finset (μ → ℤ)).image (pt δ)) J hJ hs
  refine le_trans (le_of_eq ?_) hcard
  rw [Finset.filter_image, Finset.card_image_of_injective _ (pt_injective δ)]

end ManinKP.Kai.TypeII
