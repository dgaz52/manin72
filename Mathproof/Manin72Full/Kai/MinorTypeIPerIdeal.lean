module

public import Mathproof.Manin72Full.Kai.MinorUniformBasis
public import Mathproof.Manin72Full.Kai.MinorTypeICount
public import Mathproof.Manin72Full.Kai.MinorArcBridge

@[expose] public section

/-! # K3: the Type I sum over one sublattice `b ⊆ a` (e.g. `b = 𝔡a`)

Unconditional.

Fix a `ℤ`-basis `β` of `a` (K4's coordinates) and a `ℤ`-basis `γ` of a sub-ideal `b ≤ a`.
`Tmat j = β`-coordinates of `γ_j`, and `θ' j = ⟨θ, Tmat j⟩` is the **dual phase**.

* `norm_sum_sublattice_le`: if every `v ∈ S ∩ [±N]^n` with `pt β v ∈ b` has `γ`-coordinates
  bounded by `R`, then for every `j`,
  `|Σ_{v ∈ S ∩ [±N]^n, pt β v ∈ b} e(⟨θ, v⟩)| ≤ (2R+1)^{n'−1} · min(2R+1, 1/(2‖θ'_j‖))`.
  (Change of variables `v = Tmat · u`; the `u` range over a convex set.)
* `abs_coord_le_of_nlc`: if `β` and `γ` are norm-length compatible with `CK`, `CK'`, those
  coordinates are `≤ CK·CK'·⌊N⌋·(N a / N b)^{1/n}`.
* `norm_sum_sublattice_le_nlc`: the two combined, with
  `R = ⌊CK·CK'·⌊N⌋·(N a / N b)^{1/n}⌋`. For `b = 𝔡a` this is `≍ N / N𝔡^{1/n}`, uniformly in `𝔡`
  when `γ` comes from `exists_uniform_normLengthCompatible`.
-/

namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField Module Finset

variable {K : Type*} [Field K] [NumberField K] {ι ι' : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype ι'] [DecidableEq ι']

section PerIdeal

variable {a b : Ideal (𝓞 K)} (hba : b ≤ a) (β : Basis ι ℤ a) (γ : Basis ι' ℤ b)

/-- The inclusion `b → a` as a `ℤ`-linear map. -/
noncomputable def inclZ : b →ₗ[ℤ] a := (Submodule.inclusion hba).restrictScalars ℤ

lemma coe_inclZ (y : b) : ((inclZ hba y : a) : 𝓞 K) = (y : 𝓞 K) := rfl

/-- `β`-coordinates of the basis vector `γ_j`. -/
noncomputable def Tmat (j : ι') : ι → ℤ := β.equivFun (inclZ hba (γ j))

/-- The dual phase `θ'_j = ⟨θ, Tmat j⟩`. -/
noncomputable def dualPhase (θ : ι → ℝ) (j : ι') : ℝ := dot θ (Tmat hba β γ j)

/-- `γ`-coordinates `u` ↦ `β`-coordinates. -/
noncomputable def toBeta (u : ι' → ℤ) : ι → ℤ := β.equivFun (inclZ hba (γ.equivFun.symm u))

lemma toBeta_eq (u : ι' → ℤ) : toBeta hba β γ u = ∑ j, u j • Tmat hba β γ j := by
  unfold toBeta Tmat
  rw [Basis.equivFun_symm_apply, map_sum, map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_zsmul, map_zsmul]

lemma toBeta_apply (u : ι' → ℤ) (i : ι) :
    ((toBeta hba β γ u i : ℤ) : ℝ) = ∑ j, (u j : ℝ) * (Tmat hba β γ j i : ℝ) := by
  rw [toBeta_eq, Finset.sum_apply]
  push_cast
  simp [smul_eq_mul]

lemma pt_toBeta (u : ι' → ℤ) :
    pt β (toBeta hba β γ u) = ((γ.equivFun.symm u : b) : 𝓞 K) := by
  unfold pt toBeta
  rw [LinearEquiv.symm_apply_apply, coe_inclZ]

lemma dot_toBeta (θ : ι → ℝ) (u : ι' → ℤ) :
    dot θ (toBeta hba β γ u) = ph (dualPhase hba β γ θ) u := by
  unfold dot ph dualPhase dot
  simp_rw [toBeta_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  ring

/-- The real linear map `w ↦ Σ_j w_j Tmat_j`. -/
noncomputable def Tlin : (ι' → ℝ) →ₗ[ℝ] (ι → ℝ) :=
  (Matrix.of fun i j => (Tmat hba β γ j i : ℝ)).mulVecLin

lemma Tlin_apply (w : ι' → ℝ) (i : ι) :
    Tlin hba β γ w i = ∑ j, w j * (Tmat hba β γ j i : ℝ) := by
  simp [Tlin, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, mul_comm]

lemma convex_box (M : ℝ) : Convex ℝ {v : ι → ℝ | ∀ i, |v i| ≤ M} := by
  intro v hv w hw s t hs ht hst i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc |s * v i + t * w i| ≤ |s * v i| + |t * w i| := abs_add_le _ _
    _ = s * |v i| + t * |w i| := by rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
    _ ≤ s * M + t * M := by gcongr; exacts [hv i, hw i]
    _ = M := by rw [← add_mul, hst, one_mul]

/-- The convex set of admissible `γ`-coordinates. -/
noncomputable def Sprime (S : Set (ι → ℝ)) (N : ℝ) : Set (ι' → ℝ) :=
  Tlin hba β γ ⁻¹' (S ∩ {v : ι → ℝ | ∀ i, |v i| ≤ (⌊N⌋ : ℝ)})

lemma convex_Sprime {S : Set (ι → ℝ)} (hS : Convex ℝ S) (N : ℝ) :
    Convex ℝ (Sprime hba β γ S N) :=
  (hS.inter (convex_box _)).linear_preimage _

open Classical in
/-- **Type I sum over a sublattice, in its own coordinates.** -/
theorem norm_sum_sublattice_le {S : Set (ι → ℝ)} (hS : Convex ℝ S) (N : ℝ) (R : ℤ) (hR : 0 ≤ R)
    (hRbound : ∀ v ∈ boxPts N S 1 0, ∀ h : pt β v ∈ b, ∀ j, |γ.equivFun ⟨pt β v, h⟩ j| ≤ R)
    (θ : ι → ℝ) (j0 : ι') :
    ‖∑ v ∈ (boxPts N S 1 0).filter (fun v => pt β v ∈ b), eC (dot θ v)‖ ≤
      (2 * R + 1) ^ (Fintype.card ι' - 1) * cap (2 * R + 1) (dualPhase hba β γ θ j0) := by
  have hsum : ∑ v ∈ (boxPts N S 1 0).filter (fun v => pt β v ∈ b), eC (dot θ v) =
      ∑ u ∈ latticeIn (Sprime hba β γ S N) R, eK (ph (dualPhase hba β γ θ) u) := by
    refine Finset.sum_nbij'
      (fun v => if h : pt β v ∈ b then γ.equivFun ⟨pt β v, h⟩ else 0)
      (toBeta hba β γ) ?_ ?_ ?_ ?_ ?_
    · intro v hv
      rw [mem_filter] at hv
      obtain ⟨hvbox, hvb⟩ := hv
      simp only [dif_pos hvb]
      rw [mem_latticeIn]
      refine ⟨hRbound v hvbox hvb, ?_⟩
      have hinv : toBeta hba β γ (γ.equivFun ⟨pt β v, hvb⟩) = v := by
        unfold toBeta
        rw [LinearEquiv.symm_apply_apply]
        have : inclZ hba ⟨pt β v, hvb⟩ = β.equivFun.symm v := Subtype.ext rfl
        rw [this, LinearEquiv.apply_symm_apply]
      unfold boxPts at hvbox
      rw [mem_filter, Fintype.mem_piFinset] at hvbox
      unfold Sprime; rw [Set.mem_preimage]
      have hT : Tlin hba β γ (fun j => ((γ.equivFun ⟨pt β v, hvb⟩ j : ℤ) : ℝ)) =
          fun i => (v i : ℝ) := by
        funext i
        rw [Tlin_apply, ← toBeta_apply, hinv]
      rw [hT]
      refine ⟨hvbox.2.1, fun i => ?_⟩
      have := hvbox.1 i
      rw [Finset.mem_Icc] at this
      have h1 : ((-⌊N⌋ : ℤ) : ℝ) ≤ (v i : ℝ) := by exact_mod_cast this.1
      have h2 : (v i : ℝ) ≤ (⌊N⌋ : ℝ) := by exact_mod_cast this.2
      show |(v i : ℝ)| ≤ (⌊N⌋ : ℝ)
      rw [abs_le]; push_cast at h1; exact ⟨h1, h2⟩
    · intro u hu
      rw [mem_latticeIn] at hu
      obtain ⟨_, hS'⟩ := hu
      have hT : Tlin hba β γ (fun j => (u j : ℝ)) = fun i => ((toBeta hba β γ u i : ℤ) : ℝ) := by
        funext i; rw [Tlin_apply, toBeta_apply]
      unfold Sprime at hS'
      rw [Set.mem_preimage, hT] at hS'
      rw [mem_filter]
      refine ⟨?_, ?_⟩
      · unfold boxPts
        rw [mem_filter, Fintype.mem_piFinset]
        refine ⟨fun i => ?_, hS'.1, fun i => by simp⟩
        have h := abs_le.mp (show |((toBeta hba β γ u i : ℤ) : ℝ)| ≤ (⌊N⌋ : ℝ) from hS'.2 i)
        rw [Finset.mem_Icc]
        constructor
        · have : ((-⌊N⌋ : ℤ) : ℝ) ≤ ((toBeta hba β γ u i : ℤ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
        · exact_mod_cast h.2
      · rw [pt_toBeta]; exact (γ.equivFun.symm u).2
    · intro v hv
      rw [mem_filter] at hv
      simp only [dif_pos hv.2]
      unfold toBeta
      rw [LinearEquiv.symm_apply_apply]
      have : inclZ hba ⟨pt β v, hv.2⟩ = β.equivFun.symm v := Subtype.ext rfl
      rw [this, LinearEquiv.apply_symm_apply]
    · intro u _
      have hmem : pt β (toBeta hba β γ u) ∈ b := by rw [pt_toBeta]; exact (γ.equivFun.symm u).2
      simp only [dif_pos hmem]
      have : (⟨pt β (toBeta hba β γ u), hmem⟩ : b) = γ.equivFun.symm u :=
        Subtype.ext (pt_toBeta hba β γ u)
      rw [this, LinearEquiv.apply_symm_apply]
    · intro v hv
      rw [mem_filter] at hv
      simp only [dif_pos hv.2]
      have hinv : toBeta hba β γ (γ.equivFun ⟨pt β v, hv.2⟩) = v := by
        unfold toBeta
        rw [LinearEquiv.symm_apply_apply]
        have : inclZ hba ⟨pt β v, hv.2⟩ = β.equivFun.symm v := Subtype.ext rfl
        rw [this, LinearEquiv.apply_symm_apply]
      conv_lhs => rw [← hinv]
      rw [dot_toBeta, eK_eq_eC]
  rw [hsum]
  exact norm_sum_convex_eK_le (convex_Sprime hba β γ hS N) R hR _ j0

/-- **Coordinate bound from norm-length compatibility.** -/
theorem abs_coord_le_of_nlc {CK CK' : ℝ} (hCK : 0 ≤ CK) (hCK' : 0 < CK')
    (hβ : NormLengthCompatible CK β)
    (hγ : NormLengthCompatible CK' γ) (hb : b ≠ ⊥) (N : ℝ) (hN : 0 ≤ N) (v : ι → ℤ)
    (hv : ∀ i, |v i| ≤ ⌊N⌋) (h : pt β v ∈ b) (j : ι') :
    |((γ.equivFun ⟨pt β v, h⟩ j : ℤ) : ℝ)| ≤
      CK * CK' * ⌊N⌋ * ((Ideal.absNorm a : ℝ) ^ ((1 : ℝ) / finrank ℚ K) /
        (Ideal.absNorm b : ℝ) ^ ((1 : ℝ) / finrank ℚ K)) := by
  set x : a := β.equivFun.symm v
  set y : b := ⟨pt β v, h⟩
  have hxy : ((x : a) : 𝓞 K) = (y : 𝓞 K) := rfl
  have hNb : (0 : ℝ) < Ideal.absNorm b := by exact_mod_cast absNorm_pos hb
  have hup := (hβ x).2
  have hlo := (hγ y).1
  rw [← hxy] at hlo
  set sb := (Ideal.absNorm b : ℝ) ^ ((1 : ℝ) / finrank ℚ K)
  set sa := (Ideal.absNorm a : ℝ) ^ ((1 : ℝ) / finrank ℚ K)
  have hsb : 0 < sb := Real.rpow_pos_of_pos hNb _
  have hsa : 0 ≤ sa := by positivity
  have hfl : (0 : ℝ) ≤ (⌊N⌋ : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr hN
  have hbx : basisSupNorm β x ≤ ⌊N⌋ := by
    unfold basisSupNorm
    refine Real.iSup_le (fun i => ?_) hfl
    have : β.repr x i = v i := by
      rw [← Basis.equivFun_apply]; exact congrFun (β.equivFun.apply_symm_apply v) i
    rw [this]; exact_mod_cast hv i
  have hcy : |((γ.equivFun y j : ℤ) : ℝ)| ≤ basisSupNorm γ y := by
    rw [Basis.equivFun_apply]; exact abs_repr_le_basisSupNorm γ y j
  -- `basisSupNorm γ y ≤ CK' · canNorm / sb`
  have h1 : basisSupNorm γ y ≤ CK' * canNorm (((x : a) : 𝓞 K) : K) / sb := by
    rw [le_div_iff₀ hsb]
    have := mul_le_mul_of_nonneg_left hlo hCK'.le
    have e : CK' * (CK'⁻¹ * sb * basisSupNorm γ y) = basisSupNorm γ y * sb := by
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hCK'.ne', one_mul, mul_comm]
    linarith
  calc |((γ.equivFun y j : ℤ) : ℝ)| ≤ basisSupNorm γ y := hcy
    _ ≤ CK' * canNorm (((x : a) : 𝓞 K) : K) / sb := h1
    _ ≤ CK' * (CK * sa * ⌊N⌋) / sb := by
        gcongr
        exact hup.trans (mul_le_mul_of_nonneg_left hbx (by positivity))
    _ = CK * CK' * ⌊N⌋ * (sa / sb) := by ring

end PerIdeal

end ManinKP.Kai
