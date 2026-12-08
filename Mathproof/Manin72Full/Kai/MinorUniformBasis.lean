module

public import Mathproof.Manin72Full.Kai.MinorReduced
public import Mathproof.Manin72Full.Kai.MinorNormLength
public import Mathproof.Manin72Full.Kai.MinorIdeals

@[expose] public section

/-! # K3: uniform norm-length compatible bases (Kai Prop. 3.1, integral ideals)

Unconditional.

* `transferEquiv`: if `(x) a = (y) b` (`x, y ≠ 0`), then `z ↦ yz/x` is a `ℤ`-linear bijection `b ≃ a`.
* `nlc_transfer`: transporting a norm-length compatible basis of `b` along it gives one of `a`,
  with coefficient `e^D · C_b`, when every `|σ(y)/σ(x)|` is within `e^{±D}` of `(N a / N b)^{1/n}`.
* **`exists_uniform_normLengthCompatible`**: there is one `CK > 1` (depending on `K` only) such
  that every nonzero integral ideal `a` has a `ℤ`-basis, indexed by the fixed type
  `Free.ChooseBasisIndex ℤ (𝓞 K)`, that is norm-length compatible with coefficient `CK`.
  Proof: finitely many class representatives (class group finite) with
  `exists_normLengthCompatible`, and balanced generators (`exists_unit_balanced`).

This is what makes the box radius of `a𝔡 ∩ [−N, N]^n` (in a compatible basis) `≪ N / N𝔡^{1/n}`
uniformly in `𝔡`, the input of the Type I sums over `𝔡`.
-/

namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField Module NumberField.InfinitePlace Finset
open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma nlc_mono {C C' : ℝ} (hC : 0 < C) (hCC : C ≤ C') {a : Ideal (𝓞 K)} {β : Basis ι ℤ a}
    (h : NormLengthCompatible C β) : NormLengthCompatible C' β := by
  intro x
  obtain ⟨h1, h2⟩ := h x
  have hs : 0 ≤ (Ideal.absNorm a : ℝ) ^ ((1 : ℝ) / finrank ℚ K) := by positivity
  have hb := basisSupNorm_nonneg β x
  have hsb := mul_nonneg hs hb
  constructor
  · refine le_trans ?_ h1
    have := mul_le_mul_of_nonneg_right (inv_anti₀ hC hCC) hsb
    linarith
  · refine h2.trans ?_
    have := mul_le_mul_of_nonneg_right hCC hsb
    linarith

lemma canNorm_le_mul {x z : K} {M : ℝ} (hM : 0 ≤ M) (h : ∀ σ : K →+* ℂ, ‖σ x‖ ≤ M * ‖σ z‖) :
    canNorm x ≤ M * canNorm z :=
  ciSup_le fun σ => (h σ).trans (mul_le_mul_of_nonneg_left
    (le_ciSup (f := fun σ : K →+* ℂ => ‖σ z‖) (Set.finite_range _).bddAbove σ) hM)

lemma mul_canNorm_le {x z : K} {m : ℝ} (hm : 0 < m) (h : ∀ σ : K →+* ℂ, m * ‖σ z‖ ≤ ‖σ x‖) :
    m * canNorm z ≤ canNorm x := by
  have : canNorm z ≤ canNorm x / m := ciSup_le fun σ => by
    rw [le_div_iff₀ hm]
    have := le_ciSup (f := fun σ : K →+* ℂ => ‖σ x‖) (Set.finite_range _).bddAbove σ
    change ‖σ x‖ ≤ canNorm x at this
    linarith [h σ]
  calc m * canNorm z ≤ m * (canNorm x / m) := mul_le_mul_of_nonneg_left this hm.le
    _ = canNorm x := by field_simp

section Transfer

variable {a b : Ideal (𝓞 K)} {x y : 𝓞 K} (hxy : Ideal.span {x} * a = Ideal.span {y} * b)
include hxy

lemma transfer_exists (z : b) : ∃ t : a, x * (t : 𝓞 K) = y * z := by
  have h : y * (z : 𝓞 K) ∈ Ideal.span {y} * b :=
    Ideal.mul_mem_mul (Ideal.mem_span_singleton_self y) z.2
  rw [← hxy, Ideal.mem_span_singleton_mul] at h
  obtain ⟨t, ht, hteq⟩ := h
  exact ⟨⟨t, ht⟩, hteq⟩

/-- `z ↦ yz/x`. -/
noncomputable def transferFun (z : b) : a := (transfer_exists hxy z).choose

lemma transferFun_spec (z : b) : x * (transferFun hxy z : 𝓞 K) = y * z :=
  (transfer_exists hxy z).choose_spec


/-- The `ℤ`-linear map `b → a`, `z ↦ yz/x`. -/
noncomputable def transferLin (hx : x ≠ 0) : b →ₗ[ℤ] a where
  toFun := transferFun hxy
  map_add' z1 z2 := by
    apply Subtype.ext; apply mul_left_cancel₀ hx
    rw [transferFun_spec hxy, Submodule.coe_add, Submodule.coe_add, mul_add, mul_add,
      transferFun_spec hxy, transferFun_spec hxy]
  map_smul' c z := by
    simp only [RingHom.id_apply]
    apply Subtype.ext; apply mul_left_cancel₀ hx
    have h1 : ((c • z : b) : 𝓞 K) = (c : 𝓞 K) * (z : 𝓞 K) := by
      rw [← zsmul_eq_mul]; rfl
    have h2 : ((c • transferFun hxy z : a) : 𝓞 K) = (c : 𝓞 K) * (transferFun hxy z : 𝓞 K) := by
      rw [← zsmul_eq_mul]; rfl
    rw [transferFun_spec hxy, h1, h2, mul_left_comm x, transferFun_spec hxy]
    ring

lemma transferLin_bijective (hx : x ≠ 0) (hy : y ≠ 0) :
    Function.Bijective (transferLin hxy hx) := by
  constructor
  · intro z1 z2 h
    have h' := congrArg (fun t : a => x * (t : 𝓞 K)) h
    simp only [transferLin, LinearMap.coe_mk, AddHom.coe_mk, transferFun_spec hxy] at h'
    exact Subtype.ext (mul_left_cancel₀ hy h')
  · intro t
    have h : x * (t : 𝓞 K) ∈ Ideal.span {x} * a :=
      Ideal.mul_mem_mul (Ideal.mem_span_singleton_self x) t.2
    rw [hxy, Ideal.mem_span_singleton_mul] at h
    obtain ⟨z, hz, hzeq⟩ := h
    refine ⟨⟨z, hz⟩, Subtype.ext (mul_left_cancel₀ hx ?_)⟩
    simp only [transferLin, LinearMap.coe_mk, AddHom.coe_mk]
    rw [transferFun_spec hxy, hzeq]

/-- The `ℤ`-linear bijection `b ≃ a`, `z ↦ yz/x`. -/
noncomputable def transferEquiv (hx : x ≠ 0) (hy : y ≠ 0) : b ≃ₗ[ℤ] a :=
  LinearEquiv.ofBijective (transferLin hxy hx) (transferLin_bijective hxy hx hy)

lemma transferEquiv_spec (hx : x ≠ 0) (hy : y ≠ 0) (z : b) :
    x * (transferEquiv hxy hx hy z : 𝓞 K) = y * z :=
  transferFun_spec hxy z

lemma norm_sigma_transfer (hx : x ≠ 0) (hy : y ≠ 0) (t : a) (σ : K →+* ℂ) :
    ‖σ (((t : 𝓞 K) : K))‖ = ‖σ ((y : 𝓞 K) : K)‖ / ‖σ ((x : 𝓞 K) : K)‖ *
      ‖σ ((((transferEquiv hxy hx hy).symm t : b) : 𝓞 K) : K)‖ := by
  set z := (transferEquiv hxy hx hy).symm t
  have h := transferEquiv_spec hxy hx hy z
  rw [LinearEquiv.apply_symm_apply] at h
  have hK : ((x : 𝓞 K) : K) * ((t : 𝓞 K) : K) = ((y : 𝓞 K) : K) * ((z : 𝓞 K) : K) := by
    exact_mod_cast h
  have hσ := congrArg (fun r => ‖σ r‖) hK
  simp only [map_mul, norm_mul] at hσ
  have hx' : ‖σ ((x : 𝓞 K) : K)‖ ≠ 0 := by
    rw [norm_ne_zero_iff, map_ne_zero]; exact_mod_cast hx
  field_simp
  linarith

/-- **Transport of norm-length compatibility.** -/
theorem nlc_transfer (hx : x ≠ 0) (hy : y ≠ 0) (ha : a ≠ ⊥) (hb : b ≠ ⊥) (β : Basis ι ℤ b)
    (Cb : ℝ) (hCb : 0 < Cb) (hβ : NormLengthCompatible Cb β) (D : ℝ)
    (hbal : ∀ σ : K →+* ℂ, |Real.log (‖σ ((y : 𝓞 K) : K)‖ / ‖σ ((x : 𝓞 K) : K)‖) -
      (Real.log (Ideal.absNorm a) - Real.log (Ideal.absNorm b)) / finrank ℚ K| ≤ D) :
    NormLengthCompatible (Real.exp D * Cb) (β.map (transferEquiv hxy hx hy)) := by
  intro t
  set e := transferEquiv hxy hx hy
  set z := e.symm t
  set n : ℝ := (finrank ℚ K : ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr Module.finrank_pos
  have hNa : (0 : ℝ) < Ideal.absNorm a := by exact_mod_cast absNorm_pos ha
  have hNb : (0 : ℝ) < Ideal.absNorm b := by exact_mod_cast absNorm_pos hb
  set ℓ : ℝ := (Real.log (Ideal.absNorm a) - Real.log (Ideal.absNorm b)) / n
  have hsupp : basisSupNorm (β.map e) t = basisSupNorm β z := by
    unfold basisSupNorm; simp [Basis.map_repr, z]
  have hra : (Ideal.absNorm a : ℝ) ^ ((1 : ℝ) / n) =
      Real.exp ℓ * (Ideal.absNorm b : ℝ) ^ ((1 : ℝ) / n) := by
    rw [Real.rpow_def_of_pos hNa, Real.rpow_def_of_pos hNb, ← Real.exp_add]
    congr 1; simp only [ℓ]; field_simp; ring
  obtain ⟨hb1, hb2⟩ := hβ z
  have hratio : ∀ σ : K →+* ℂ, Real.exp (ℓ - D) ≤ ‖σ ((y : 𝓞 K) : K)‖ / ‖σ ((x : 𝓞 K) : K)‖ ∧
      ‖σ ((y : 𝓞 K) : K)‖ / ‖σ ((x : 𝓞 K) : K)‖ ≤ Real.exp (ℓ + D) := by
    intro σ
    have hx' : 0 < ‖σ ((x : 𝓞 K) : K)‖ := by
      rw [norm_pos_iff, map_ne_zero]; exact_mod_cast hx
    have hy' : 0 < ‖σ ((y : 𝓞 K) : K)‖ := by
      rw [norm_pos_iff, map_ne_zero]; exact_mod_cast hy
    have hq : 0 < ‖σ ((y : 𝓞 K) : K)‖ / ‖σ ((x : 𝓞 K) : K)‖ := div_pos hy' hx'
    have h := abs_le.mp (hbal σ)
    constructor
    · rw [← Real.exp_log hq]; exact Real.exp_le_exp.mpr (by simp only [ℓ, n] at h ⊢; linarith)
    · rw [← Real.exp_log hq]; exact Real.exp_le_exp.mpr (by simp only [ℓ, n] at h ⊢; linarith)
  have hsb := basisSupNorm_nonneg β z
  have hsbn : 0 ≤ (Ideal.absNorm b : ℝ) ^ ((1 : ℝ) / n) := by positivity
  have hcanup : canNorm (((t : a) : 𝓞 K) : K) ≤ Real.exp (ℓ + D) * canNorm (((z : b) : 𝓞 K) : K) :=
    canNorm_le_mul (Real.exp_pos _).le fun σ => by
      rw [norm_sigma_transfer hxy hx hy t σ]
      exact mul_le_mul_of_nonneg_right (hratio σ).2 (norm_nonneg _)
  have hcanlo : Real.exp (ℓ - D) * canNorm (((z : b) : 𝓞 K) : K) ≤ canNorm (((t : a) : 𝓞 K) : K) :=
    mul_canNorm_le (Real.exp_pos _) fun σ => by
      rw [norm_sigma_transfer hxy hx hy t σ]
      exact mul_le_mul_of_nonneg_right (hratio σ).1 (norm_nonneg _)
  rw [hsupp]
  have hn' : (1 : ℝ) / finrank ℚ K = 1 / n := rfl
  rw [hn'] at hb1 hb2 ⊢
  rw [hra]
  have hexpD : Real.exp (ℓ + D) = Real.exp D * Real.exp ℓ := by rw [← Real.exp_add]; ring_nf
  have hexpD' : Real.exp (ℓ - D) = (Real.exp D)⁻¹ * Real.exp ℓ := by
    rw [← Real.exp_neg, ← Real.exp_add]; ring_nf
  have hEl := (Real.exp_pos ℓ).le
  constructor
  · refine le_trans ?_ hcanlo
    rw [hexpD', mul_inv]
    have := mul_le_mul_of_nonneg_left hb1 (mul_nonneg (inv_nonneg.mpr (Real.exp_pos D).le) hEl)
    calc (Real.exp D)⁻¹ * Cb⁻¹ * (Real.exp ℓ * (Ideal.absNorm b : ℝ) ^ ((1 : ℝ) / n)) *
          basisSupNorm β z
        = (Real.exp D)⁻¹ * Real.exp ℓ * (Cb⁻¹ * (Ideal.absNorm b : ℝ) ^ ((1 : ℝ) / n) *
          basisSupNorm β z) := by ring
      _ ≤ _ := this
  · refine hcanup.trans ?_
    rw [hexpD]
    have := mul_le_mul_of_nonneg_left hb2 (mul_nonneg (Real.exp_pos D).le hEl)
    calc Real.exp D * Real.exp ℓ * canNorm (((z : b) : 𝓞 K) : K)
        ≤ Real.exp D * Real.exp ℓ * (Cb * (Ideal.absNorm b : ℝ) ^ ((1 : ℝ) / n) *
          basisSupNorm β z) := this
      _ = _ := by ring

end Transfer

lemma absNorm_span_eq_abs_norm (x : 𝓞 K) :
    (Ideal.absNorm (Ideal.span {x}) : ℝ) = |(Algebra.norm ℚ (x : K) : ℝ)| := by
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, ← Algebra.coe_norm_int]
  simp only [Rat.cast_abs, Int.cast_abs, Rat.cast_intCast]

/-- **Kai Prop. 3.1 (integral ideals): uniform norm-length compatible bases.** -/
theorem exists_uniform_normLengthCompatible : ∃ CK : ℝ, 1 < CK ∧
    ∀ a : Ideal (𝓞 K), a ≠ ⊥ →
      ∃ β : Basis (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) ℤ a, NormLengthCompatible CK β := by
  classical
  set ι0 := Module.Free.ChooseBasisIndex ℤ (𝓞 K)
  let rep : ClassGroup (𝓞 K) → (Ideal (𝓞 K))⁰ := fun c => (ClassGroup.mk0_surjective c).choose
  have hrep : ∀ c, ClassGroup.mk0 (rep c) = c := fun c => (ClassGroup.mk0_surjective c).choose_spec
  have hrep0 : ∀ c, ((rep c : Ideal (𝓞 K))) ≠ ⊥ := fun c =>
    nonZeroDivisors.coe_ne_zero (rep c)
  let βc : ∀ c, Basis ι0 ℤ (rep c : Ideal (𝓞 K)) := fun c =>
    Ideal.selfBasis (RingOfIntegers.basis K) _ (hrep0 c)
  have hC : ∀ c, ∃ C : ℝ, 1 < C ∧ NormLengthCompatible C (βc c) := fun c =>
    exists_normLengthCompatible (hrep0 c) (βc c)
  let Cc : ClassGroup (𝓞 K) → ℝ := fun c => (hC c).choose
  have hCc : ∀ c, 1 < Cc c ∧ NormLengthCompatible (Cc c) (βc c) := fun c => (hC c).choose_spec
  set Cmax : ℝ := ∑ c, Cc c
  have hCmax : ∀ c, Cc c ≤ Cmax := fun c =>
    Finset.single_le_sum (f := Cc) (fun c' _ => (zero_lt_one.trans (hCc c').1).le) (mem_univ c)
  obtain ⟨Cb, hCb0, hbal⟩ := exists_unit_balanced (K := K)
  set D : ℝ := 2 * Cb
  refine ⟨Real.exp D * (Cmax + 1), ?_, fun a ha => ?_⟩
  · have h1 : 1 ≤ Real.exp D := Real.one_le_exp (by positivity)
    have h2 : 1 < Cmax + 1 := by
      have := hCmax (1 : ClassGroup (𝓞 K)); have := (hCc 1).1; linarith
    nlinarith
  set a0 : (Ideal (𝓞 K))⁰ := ⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩
  set c := ClassGroup.mk0 a0
  have hcl : ClassGroup.mk0 a0 = ClassGroup.mk0 (rep c) := (hrep c).symm
  obtain ⟨x, y, hx, hy, hxy⟩ := ClassGroup.mk0_eq_mk0_iff.mp hcl
  obtain ⟨u, hu⟩ := hbal x hx
  obtain ⟨u', hu'⟩ := hbal y hy
  set x' : 𝓞 K := x * (u : 𝓞 K)
  set y' : 𝓞 K := y * (u' : 𝓞 K)
  have hx' : x' ≠ 0 := mul_ne_zero hx u.ne_zero
  have hy' : y' ≠ 0 := mul_ne_zero hy u'.ne_zero
  have hxy' : Ideal.span {x'} * a = Ideal.span {y'} * (rep c : Ideal (𝓞 K)) := by
    rw [Ideal.span_singleton_mul_right_unit u.isUnit, Ideal.span_singleton_mul_right_unit u'.isUnit]
    exact hxy
  -- the norm identity `|N x| N a = |N y| N b`
  have hnorm := congrArg (fun I : Ideal (𝓞 K) => (Ideal.absNorm I : ℝ)) hxy
  simp only [map_mul, Nat.cast_mul, absNorm_span_eq_abs_norm] at hnorm
  have hNx : 0 < |(Algebra.norm ℚ (x : K) : ℝ)| := by
    rw [← absNorm_span_eq_abs_norm]
    exact_mod_cast absNorm_pos (by rwa [Ne, Ideal.span_singleton_eq_bot])
  have hNy : 0 < |(Algebra.norm ℚ (y : K) : ℝ)| := by
    rw [← absNorm_span_eq_abs_norm]
    exact_mod_cast absNorm_pos (by rwa [Ne, Ideal.span_singleton_eq_bot])
  have hNa : (0 : ℝ) < Ideal.absNorm a := by exact_mod_cast absNorm_pos ha
  have hNb : (0 : ℝ) < Ideal.absNorm (rep c : Ideal (𝓞 K)) := by
    exact_mod_cast absNorm_pos (hrep0 c)
  have hlog : Real.log (Ideal.absNorm a) - Real.log (Ideal.absNorm (rep c : Ideal (𝓞 K))) =
      Real.log |(Algebra.norm ℚ (y : K) : ℝ)| - Real.log |(Algebra.norm ℚ (x : K) : ℝ)| := by
    have := congrArg Real.log hnorm
    rw [Real.log_mul hNx.ne' hNa.ne', Real.log_mul hNy.ne' hNb.ne'] at this
    linarith
  have hbal' : ∀ σ : K →+* ℂ, |Real.log (‖σ ((y' : 𝓞 K) : K)‖ / ‖σ ((x' : 𝓞 K) : K)‖) -
      (Real.log (Ideal.absNorm a) - Real.log (Ideal.absNorm (rep c : Ideal (𝓞 K)))) /
        finrank ℚ K| ≤ D := by
    intro σ
    have h1 := hu (InfinitePlace.mk σ)
    have h2 := hu' (InfinitePlace.mk σ)
    rw [InfinitePlace.apply] at h1 h2
    have ex : ((x' : 𝓞 K) : K) = (x : K) * ((u : 𝓞 K) : K) := by simp [x']
    have ey : ((y' : 𝓞 K) : K) = (y : K) * ((u' : 𝓞 K) : K) := by simp [y']
    have hxpos : 0 < ‖σ ((x' : 𝓞 K) : K)‖ := by
      rw [norm_pos_iff, map_ne_zero]; exact_mod_cast hx'
    have hypos : 0 < ‖σ ((y' : 𝓞 K) : K)‖ := by
      rw [norm_pos_iff, map_ne_zero]; exact_mod_cast hy'
    rw [Real.log_div hypos.ne' hxpos.ne', hlog, ex, ey]
    rw [ex] at hxpos; rw [ey] at hypos
    have hn : (0 : ℝ) < finrank ℚ K := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K))
    have e1 : (Real.log |(Algebra.norm ℚ (y : K) : ℝ)| - Real.log |(Algebra.norm ℚ (x : K) : ℝ)|)
        / finrank ℚ K = Real.log |(Algebra.norm ℚ (y : K) : ℝ)| / finrank ℚ K -
          Real.log |(Algebra.norm ℚ (x : K) : ℝ)| / finrank ℚ K := sub_div _ _ _
    rw [e1]
    have a1 := abs_le.mp h1
    have a2 := abs_le.mp h2
    rw [abs_le]; constructor <;> linarith
  refine ⟨(βc c).map (transferEquiv hxy' hx' hy'), ?_⟩
  have hT := nlc_transfer hxy' hx' hy' ha (hrep0 c) (βc c) (Cc c)
    (zero_lt_one.trans (hCc c).1) (hCc c).2 D hbal'
  refine nlc_mono (mul_pos (Real.exp_pos D) (zero_lt_one.trans (hCc c).1)) ?_ hT
  exact mul_le_mul_of_nonneg_left (by linarith [hCmax c]) (Real.exp_pos D).le

end ManinKP.Kai
