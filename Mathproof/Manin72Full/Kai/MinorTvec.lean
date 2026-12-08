module

public import Mathproof.Manin72Full.Kai.MinorSpacing
public import Mathproof.Manin72Full.Kai.MinorNormLength
public import Mathproof.Manin72Full.Kai.Interface

@[expose] public section

/-! # K3: trace coordinates and spacing in `β`-coordinates

Unconditional. For a `ℤ`-basis `β` of `a ≠ 0`:

* `tvec β ξ = (Tr(ξ β_i))_i ∈ ℚ^ι`. It is a `ℚ`-linear bijection `K ≃ ℚ^ι` (`tvecEquiv`), and
  `Tr(ξ · pt β v) = ⟨tvec ξ, v⟩` (`trace_mul_pt`).
* `vec_spacing`: if `x₁, x₂ ∈ ℚ^ι` pair integrally with every `v` with `pt β v ∈ 𝔡₁a`,
  resp. `𝔡₂a`, and `x₁ ≠ x₂`, then
  `(N𝔇 · N𝔡₁ N𝔡₂ Na)⁻¹ ≤ (Σ_i |x₁ᵢ − x₂ᵢ| · c_i)^n`, with `c_i = ‖tvec⁻¹ e_i‖_can` depending on `β`
  only.
-/

namespace ManinKP.Kai

open NumberField Module ManinKP.PrimeAP3 Finset
open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "FI" => FractionalIdeal (𝓞 K)⁰ K

section Tvec

variable {a : Ideal (𝓞 K)} (β : Basis ι ℤ a)

/-- Trace coordinates. -/
noncomputable def tvec : K →ₗ[ℚ] (ι → ℚ) :=
  LinearMap.pi fun i => (Algebra.trace ℚ K).comp (LinearMap.mulRight ℚ (((β i : a) : 𝓞 K) : K))

lemma tvec_apply (ξ : K) (i : ι) :
    tvec β ξ i = Algebra.trace ℚ K (ξ * (((β i : a) : 𝓞 K) : K)) := rfl

lemma pt_eq_sum (v : ι → ℤ) :
    ((pt β v : 𝓞 K) : K) = ∑ i, (v i : K) * (((β i : a) : 𝓞 K) : K) := by
  have h : ((β.equivFun.symm v : a) : 𝓞 K) = ∑ i, v i • ((β i : a) : 𝓞 K) := by
    rw [Basis.equivFun_symm_apply]; simp
  unfold pt
  rw [h]
  push_cast
  simp [zsmul_eq_mul]

lemma trace_mul_pt (ξ : K) (v : ι → ℤ) :
    Algebra.trace ℚ K (ξ * (pt β v : K)) = ∑ i, (v i : ℚ) * tvec β ξ i := by
  rw [pt_eq_sum, Finset.mul_sum, map_sum]
  refine sum_congr rfl fun i _ => ?_
  have : ξ * ((v i : K) * (((β i : a) : 𝓞 K) : K)) =
      (v i : ℚ) • (ξ * (((β i : a) : 𝓞 K) : K)) := by
    rw [Algebra.smul_def, map_intCast]; ring
  rw [this, map_smul, smul_eq_mul, tvec_apply]

include β in
lemma card_eq_finrank_Q (ha : a ≠ ⊥) : Fintype.card ι = finrank ℚ K := by
  rw [card_eq_finrank_of_basis ha β, Module.finrank_fintype_fun_eq_card, Embeddings.card K ℂ]

theorem tvec_injective (ha : a ≠ ⊥) : Function.Injective (tvec β) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro ξ hξ
  have hall : ∀ x ∈ a, Algebra.trace ℚ K (ξ * (x : K)) = 0 := by
    intro x hx
    have h := trace_mul_pt β ξ (β.equivFun ⟨x, hx⟩)
    rw [hξ] at h
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at h
    unfold pt at h
    rwa [LinearEquiv.symm_apply_apply] at h
  apply (traceForm_nondegenerate ℚ K).1 ξ
  intro y
  rw [Algebra.traceForm_apply]
  obtain ⟨m, hm0, hint⟩ := exists_integral_multiples ℤ ℚ (L := K) {y}
  have hy := hint y (Finset.mem_singleton_self y)
  let z : 𝓞 K := ⟨m • y, hy⟩
  let c : 𝓞 K := (Ideal.absNorm a : 𝓞 K)
  have hc : c ∈ a := Ideal.absNorm_mem a
  have hcz : c * z ∈ a := Ideal.mul_mem_right z a hc
  have h := hall _ hcz
  have hcz' : ((c * z : 𝓞 K) : K) = ((Ideal.absNorm a : ℚ) * m) • y := by
    change algebraMap (𝓞 K) K (c * z) = _
    rw [map_mul, map_natCast]
    change (Ideal.absNorm a : K) * (m • y) = _
    rw [zsmul_eq_mul, Algebra.smul_def, map_mul, map_natCast, map_intCast]; ring
  rw [hcz', mul_smul_comm, map_smul, smul_eq_mul] at h
  have hN : (Ideal.absNorm a : ℚ) ≠ 0 := by
    have : Ideal.absNorm a ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
    exact_mod_cast this
  have hm : (m : ℚ) ≠ 0 := by exact_mod_cast hm0
  exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hN hm)

theorem tvec_bijective (ha : a ≠ ⊥) : Function.Bijective (tvec β) := by
  refine ⟨tvec_injective β ha, ?_⟩
  rw [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
  · exact tvec_injective β ha
  · rw [Module.finrank_fintype_fun_eq_card, card_eq_finrank_Q β ha]

/-- `tvec` as a linear equivalence. -/
noncomputable def tvecEquiv (ha : a ≠ ⊥) : K ≃ₗ[ℚ] (ι → ℚ) :=
  LinearEquiv.ofBijective (tvec β) (tvec_bijective β ha)

lemma tvec_tvecEquiv_symm (ha : a ≠ ⊥) (y : ι → ℚ) :
    tvec β ((tvecEquiv β ha).symm y) = y :=
  (tvecEquiv β ha).apply_symm_apply y

lemma norm_embedding_le_canNorm (σ : K →+* ℂ) (x : K) : ‖σ x‖ ≤ canNorm x :=
  le_ciSup (f := fun σ : K →+* ℂ => ‖σ x‖) (Set.finite_range _).bddAbove σ

theorem canNorm_sum_smul_le {s : Finset ι} (q : ι → ℚ) (z : ι → K) :
    canNorm (∑ i ∈ s, q i • z i) ≤ ∑ i ∈ s, |(q i : ℝ)| * canNorm (z i) := by
  unfold canNorm
  refine Real.iSup_le (fun σ => ?_) (sum_nonneg fun i _ =>
    mul_nonneg (abs_nonneg _) (Real.iSup_nonneg fun _ => norm_nonneg _))
  rw [map_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [Algebra.smul_def, map_mul, norm_mul]
  have h1 : ‖σ (algebraMap ℚ K (q i))‖ = |(q i : ℝ)| := by
    rw [eq_ratCast (algebraMap ℚ K), map_ratCast, ← Complex.ofReal_ratCast, Complex.norm_real,
      Real.norm_eq_abs]
  rw [h1]
  exact mul_le_mul_of_nonneg_left (norm_embedding_le_canNorm σ (z i)) (abs_nonneg _)

/-- The constant of `canNorm_tvecEquiv_symm_le`. -/
noncomputable def tvecConst (ha : a ≠ ⊥) (i : ι) : ℝ :=
  canNorm ((tvecEquiv β ha).symm (Pi.single i 1))

theorem canNorm_tvecEquiv_symm_le (ha : a ≠ ⊥) (y : ι → ℚ) :
    canNorm ((tvecEquiv β ha).symm y) ≤ ∑ i, |(y i : ℝ)| * tvecConst β ha i := by
  have hy : y = ∑ i, y i • Pi.single i (1 : ℚ) := by
    funext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hy, map_sum]
  simp_rw [map_smul]
  exact canNorm_sum_smul_le _ _

/-- Points of `ℚ^ι` that pair integrally with `𝔡a` give elements of `dual(𝔡a)`. -/
theorem mem_dual_of_dot_int (ha : a ≠ ⊥) {d : Ideal (𝓞 K)} (hd : d ≠ ⊥) (x : ι → ℚ)
    (hx : ∀ v : ι → ℤ, pt β v ∈ d * a → ∃ z : ℤ, ∑ i, x i * (v i : ℚ) = z) :
    (tvecEquiv β ha).symm x ∈ FractionalIdeal.dual ℤ ℚ ((d * a : Ideal (𝓞 K)) : FI) := by
  have h0 : ((d * a : Ideal (𝓞 K)) : FI) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr (mul_ne_zero hd ha)
  rw [mem_dual_iff h0]
  intro y hy
  obtain ⟨y', hy', rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hy
  have hya : y' ∈ a := Ideal.mul_le_right hy'
  obtain ⟨z, hz⟩ := hx (β.equivFun ⟨y', hya⟩) (by unfold pt; rw [LinearEquiv.symm_apply_apply]; exact hy')
  refine ⟨z, ?_⟩
  have ht := trace_mul_pt β ((tvecEquiv β ha).symm x) (β.equivFun ⟨y', hya⟩)
  unfold pt at ht
  rw [LinearEquiv.symm_apply_apply, tvec_tvecEquiv_symm] at ht
  rw [eq_intCast, ← hz]
  simp only [IsFractionRing.coe_inj] at ht ⊢
  rw [show (algebraMap (𝓞 K) K y') = ((y' : 𝓞 K) : K) from rfl, ht]
  exact sum_congr rfl fun i _ => mul_comm _ _

/-- **Spacing in `β`-coordinates.** -/
theorem vec_spacing (ha : a ≠ ⊥) {d₁ d₂ : Ideal (𝓞 K)} (hd₁ : d₁ ≠ ⊥) (hd₂ : d₂ ≠ ⊥)
    (x₁ x₂ : ι → ℚ)
    (h₁ : ∀ v : ι → ℤ, pt β v ∈ d₁ * a → ∃ z : ℤ, ∑ i, x₁ i * (v i : ℚ) = z)
    (h₂ : ∀ v : ι → ℤ, pt β v ∈ d₂ * a → ∃ z : ℤ, ∑ i, x₂ i * (v i : ℚ) = z)
    (hne : x₁ ≠ x₂) :
    (((Ideal.absNorm (differentIdeal ℤ (𝓞 K)) * (Ideal.absNorm d₁ * Ideal.absNorm d₂ *
        Ideal.absNorm a) : ℕ) : ℝ))⁻¹ ≤
      (∑ i, |((x₁ i - x₂ i : ℚ) : ℝ)| * tvecConst β ha i) ^ finrank ℚ K := by
  have m₁ := mem_dual_of_dot_int β ha hd₁ x₁ h₁
  have m₂ := mem_dual_of_dot_int β ha hd₂ x₂ h₂
  have hne' : (tvecEquiv β ha).symm x₁ ≠ (tvecEquiv β ha).symm x₂ :=
    fun h => hne ((tvecEquiv β ha).symm.injective h)
  refine (dual_spacing hd₁ hd₂ ha m₁ m₂ hne').trans ?_
  rw [← map_sub]
  have hb := canNorm_tvecEquiv_symm_le β ha (x₁ - x₂)
  simp only [Pi.sub_apply] at hb
  exact pow_le_pow_left₀ (canNorm_nonneg _) hb _

end Tvec

end ManinKP.Kai
