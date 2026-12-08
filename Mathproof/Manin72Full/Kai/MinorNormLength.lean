module

public import Mathproof.Manin72Full.DischargePrimeAP3Kai
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-! # K3: port of P4f DischargePrimeAP3NormLength.lean (v4.33) to Lean v4.36, namespace ManinKP.Kai.
Every Z-basis of a nonzero integral ideal is norm-length compatible for SOME coefficient
(`exists_normLengthCompatible`). The coefficient depends on the ideal and the basis. -/

namespace ManinKP.Kai

open ManinKP.PrimeAP3

open NumberField Module

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma canNorm_eq_norm (x : K) : canNorm x = ‖canonicalEmbedding K x‖ := by
  apply le_antisymm
  · exact ciSup_le fun σ => by
      have := norm_le_pi_norm (canonicalEmbedding K x) σ
      simpa [canonicalEmbedding.apply_at] using this
  · rw [canonicalEmbedding.norm_le_iff]
    intro σ
    exact le_ciSup (f := fun σ : K →+* ℂ => ‖σ x‖) (Set.finite_range _).bddAbove σ

lemma abs_repr_le_basisSupNorm {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (x : a) (i : ι) :
    |(β.repr x i : ℝ)| ≤ basisSupNorm β x :=
  le_ciSup (f := fun i => |(β.repr x i : ℝ)|) (Set.finite_range _).bddAbove i

lemma basisSupNorm_nonneg {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (x : a) :
    0 ≤ basisSupNorm β x := Real.iSup_nonneg fun _ => abs_nonneg _

/-- The canonical-embedding images of the basis vectors. -/
noncomputable def cvec {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (i : ι) : (K →+* ℂ) → ℂ :=
  canonicalEmbedding K (((β i : a) : 𝓞 K) : K)

lemma canonicalEmbedding_eq_sum {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (x : a) :
    canonicalEmbedding K (((x : a) : 𝓞 K) : K) = ∑ i, ((β.repr x i : ℤ) : ℂ) • cvec β i := by
  let f : a →+ ((K →+* ℂ) → ℂ) :=
    ((canonicalEmbedding K).toAddMonoidHom.comp (algebraMap (𝓞 K) K).toAddMonoidHom).comp
      (a.subtype.toAddMonoidHom)
  have hf : ∀ y : a, f y = canonicalEmbedding K (((y : a) : 𝓞 K) : K) := fun _ => rfl
  rw [← hf]
  conv_lhs => rw [← β.sum_repr x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, hf, Int.cast_smul_eq_zsmul]
  rfl

lemma span_cvec_eq_top {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) :
    ⊤ ≤ Submodule.span ℂ (Set.range (cvec β)) := by
  rw [← (canonicalEmbedding.latticeBasis K).span_eq, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  set m : ℕ := Ideal.absNorm a
  have hm : m ≠ 0 := by simpa [m, Ideal.absNorm_eq_zero_iff] using ha
  have hy : ((m : 𝓞 K) * RingOfIntegers.basis K j) ∈ a :=
    Ideal.mul_mem_right _ _ (Ideal.absNorm_mem a)
  have h1 := canonicalEmbedding_eq_sum β ⟨_, hy⟩
  have hmem : canonicalEmbedding K ((((⟨_, hy⟩ : a) : 𝓞 K)) : K) ∈
      Submodule.span ℂ (Set.range (cvec β)) := by
    rw [h1]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have h2 : canonicalEmbedding K ((((⟨_, hy⟩ : a) : 𝓞 K)) : K) =
      (m : ℂ) • canonicalEmbedding.latticeBasis K j := by
    rw [canonicalEmbedding.latticeBasis_apply, integralBasis_apply]
    ext σ
    simp [canonicalEmbedding.apply_at]
  rw [h2] at hmem
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have := Submodule.smul_mem _ (m : ℂ)⁻¹ hmem
  rwa [smul_smul, inv_mul_cancel₀ hmC, one_smul] at this

lemma card_eq_finrank_of_basis {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) :
    Fintype.card ι = finrank ℂ ((K →+* ℂ) → ℂ) := by
  rw [Module.finrank_fintype_fun_eq_card, Embeddings.card K ℂ, ← RingOfIntegers.rank,
    Module.finrank_eq_card_chooseBasisIndex]
  exact Ideal.rank_eq (RingOfIntegers.basis K) ha β

/-- The `ℂ`-basis of `ℂ^{K →+* ℂ}` formed by the canonical-embedding images of `β`. -/
noncomputable def cBasis {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) :
    Basis ι ℂ ((K →+* ℂ) → ℂ) :=
  basisOfTopLeSpanOfCardEqFinrank (cvec β) (span_cvec_eq_top ha β) (card_eq_finrank_of_basis ha β)

lemma cBasis_repr {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) (x : a) (i : ι) :
    (cBasis ha β).repr (canonicalEmbedding K (((x : a) : 𝓞 K) : K)) i = ((β.repr x i : ℤ) : ℂ) := by
  have h : canonicalEmbedding K (((x : a) : 𝓞 K) : K) =
      ∑ i, ((β.repr x i : ℤ) : ℂ) • cBasis ha β i := by
    rw [canonicalEmbedding_eq_sum β x]; simp [cBasis]
  rw [h, Basis.repr_sum_self]

/-- Coordinates are bounded by the canonical norm. -/
theorem basisSupNorm_le_canNorm {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) :
    ∃ C1 : ℝ, 0 ≤ C1 ∧ ∀ x : a, basisSupNorm β x ≤ C1 * canNorm (((x : a) : 𝓞 K) : K) := by
  let L : ι → (((K →+* ℂ) → ℂ) →L[ℂ] ℂ) :=
    fun i => LinearMap.toContinuousLinearMap ((cBasis ha β).coord i)
  refine ⟨∑ i, ‖L i‖, by positivity, fun x => ?_⟩
  rw [canNorm_eq_norm]
  apply Real.iSup_le _ (by positivity)
  intro i
  have h1 : |(β.repr x i : ℝ)| = ‖L i (canonicalEmbedding K (((x : a) : 𝓞 K) : K))‖ := by
    simp only [L, LinearMap.coe_toContinuousLinearMap', Basis.coord_apply, cBasis_repr]
    rw [Complex.norm_intCast]
  rw [h1]
  calc _ ≤ ‖L i‖ * ‖canonicalEmbedding K (((x : a) : 𝓞 K) : K)‖ := (L i).le_opNorm _
    _ ≤ (∑ j, ‖L j‖) * ‖canonicalEmbedding K (((x : a) : 𝓞 K) : K)‖ :=
        mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun j => ‖L j‖) (fun j _ => (L j).opNorm_nonneg)
            (Finset.mem_univ i)) (norm_nonneg _)

/-- The canonical norm is bounded by the coordinates. -/
theorem canNorm_le_basisSupNorm {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (x : a) :
    canNorm (((x : a) : 𝓞 K) : K) ≤ (∑ i, ‖cvec β i‖) * basisSupNorm β x := by
  rw [canNorm_eq_norm, canonicalEmbedding_eq_sum β x, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, mul_comm]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [Complex.norm_intCast]
  exact abs_repr_le_basisSupNorm β x i

/-- **(D3) Every `ℤ`-basis of a nonzero integral ideal is norm-length compatible** (Kai Def. 3.2)
for some coefficient `CK > 1`. -/
theorem exists_normLengthCompatible {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) :
    ∃ CK : ℝ, 1 < CK ∧ NormLengthCompatible CK β := by
  obtain ⟨C1, hC1, h1⟩ := basisSupNorm_le_canNorm ha β
  set C2 := ∑ i, ‖cvec β i‖ with hC2def
  have hC2 : 0 ≤ C2 := by positivity
  set s : ℝ := (Ideal.absNorm a : ℝ) ^ ((1 : ℝ) / finrank ℚ K) with hsdef
  have hN : (0 : ℝ) < Ideal.absNorm a := by
    have : Ideal.absNorm a ≠ 0 := by simpa [Ideal.absNorm_eq_zero_iff] using ha
    exact_mod_cast Nat.pos_of_ne_zero this
  have hs : 0 < s := Real.rpow_pos_of_pos hN _
  have hCK : 0 < 2 + C1 * s + C2 / s := by positivity
  have hgt : 1 < 2 + C1 * s + C2 / s := by
    have : 0 ≤ C1 * s + C2 / s := by positivity
    linarith
  refine ⟨2 + C1 * s + C2 / s, hgt, fun x => ⟨?_, ?_⟩⟩
  · have hcn : 0 ≤ canNorm (((x : a) : 𝓞 K) : K) := by
      rw [canNorm_eq_norm]; exact norm_nonneg _
    rw [mul_assoc, inv_mul_le_iff₀ hCK]
    calc s * basisSupNorm β x ≤ s * (C1 * canNorm (((x : a) : 𝓞 K) : K)) :=
          mul_le_mul_of_nonneg_left (h1 x) hs.le
      _ = (C1 * s) * canNorm (((x : a) : 𝓞 K) : K) := by ring
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ hcn
          have : 0 ≤ C2 / s := by positivity
          linarith
  · calc canNorm (((x : a) : 𝓞 K) : K) ≤ C2 * basisSupNorm β x := canNorm_le_basisSupNorm β x
      _ ≤ (2 + C1 * s + C2 / s) * s * basisSupNorm β x := by
        apply mul_le_mul_of_nonneg_right _ (basisSupNorm_nonneg β x)
        have : (2 + C1 * s + C2 / s) * s = 2 * s + C1 * s * s + C2 := by
          field_simp
        rw [this]
        have : 0 ≤ C1 * s * s := by positivity
        linarith

end ManinKP.Kai
