module

public import Mathlib
public import Mathproof.Manin72Full.Kai.Interface

@[expose] public section

/-! # KaiCor92U2 campaign, lane F6 (box PNT step 5): geometry of the main-term match

The main term of `BoxPNTError` is `vol(S) · classDensity`, with `vol` the Lebesgue measure in
`β`-coordinates. The Hecke side produces a volume in the mixed space `K_ℝ = ℝ^{r₁} × ℂ^{r₂}`
(Mathlib's `mixedSpace K`, Lebesgue measure on each factor). This file gives the exact
conversion between the two, and the constant identity behind `res⁻¹`.

* `measure_image_zlatticeCoord`: for a `ℤ`-basis `b` of a `ℤ`-lattice `L ⊆ E` and a Haar measure
  `μ` on `E`, the coordinate map `y ↦ Σ y_i b_i` multiplies Lebesgue measure by `covol(L)`.
* `coordMap β y = Σ_i y_i · mixedEmbedding(β_i)`, `coordMap_intCast`:
  `coordMap β v = mixedEmbedding (pt β v)` on integer points.
* `volume_coordMap_image`: `vol_{K_ℝ}(coordMap β '' S) = N(a) 2^{-r₂} √|d_K| · vol(S)`.
* `volume_real_normLeOne`: `vol(normLeOne K) = 2^{r₁} π^{r₂} R_K` (Mathlib, real form).
* `covolume_div_cone_eq_residue_inv`: the constant identity
  `N(a) 2^{-r₂} √|d_K| / (N(a) · h_K · 2^{r₁} π^{r₂} R_K / w_K) = res⁻¹`,
  `res = 2^{r₁}(2π)^{r₂} h_K R_K / (w_K √|d_K|)` (Mathlib `dedekindZeta_residue`).

Reading: elements `x ∈ a` up to units with `|N x| ≤ Y` correspond to lattice points of
`mixedEmbedding(a)` in `Y^{1/n} · normLeOne`, `w_K` to one; so principal ideals `(x) = aJ`,
`N J ≤ X`, number `≈ vol(normLeOne) N(a) X / (w_K covol(a))`, and primes among the `J` in the
class `[a]⁻¹` have total `Λ`-mass `≈ X / h_K`. The mean of `Λ^a` per lattice point of `a` is
therefore `(X/h_K) / (vol(normLeOne) N(a) X / (w_K covol(a))) = res⁻¹`, and per unit volume of
`β`-coordinates it is the same number because the lattice has covolume `1` there.
-/

namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField Module Finset MeasureTheory
open NumberField.InfinitePlace NumberField.mixedEmbedding NumberField.Units

/-- **Coordinates of a lattice multiply volume by the covolume.** -/
theorem measure_image_zlatticeCoord {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] (b : Basis ι ℤ L)
    (S : Set (ι → ℝ)) :
    μ ((b.ofZLatticeBasis ℝ L).equivFun.symm '' S) =
      ENNReal.ofReal (ZLattice.covolume L μ) * volume S := by
  set B : Basis ι ℝ E := b.ofZLatticeBasis ℝ L with hB
  let f : (ι → ℝ) ≃L[ℝ] E := B.equivFun.symm.toContinuousLinearEquiv
  have hvol : (volume : Measure (ι → ℝ)) = (Pi.basisFun ℝ ι).addHaar := by
    rw [Basis.addHaar_def, Basis.parallelepiped_basisFun]
    exact (addHaarMeasure_eq_volume_pi ι).symm
  have hmap : Measure.map f volume = B.addHaar := by
    rw [hvol, Basis.map_addHaar]
    congr 1
    refine Basis.eq_of_apply_eq fun i => ?_
    simp [f, Basis.equivFun_symm_apply, Pi.single_apply]
  have hμ : μ = μ B.parallelepiped • B.addHaar := by
    rw [Basis.addHaar_def]
    exact Measure.addHaarMeasure_unique μ B.parallelepiped
  have hc : μ B.parallelepiped = ENNReal.ofReal (ZLattice.covolume L μ) := by
    rw [ZLattice.covolume_eq_measure_fundamentalDomain L μ (ZLattice.isAddFundamentalDomain b μ),
      measureReal_def, ENNReal.ofReal_toReal
        ((ZSpan.fundamentalDomain_isBounded B).measure_lt_top.ne)]
    exact (measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped B μ)).symm
  have h1 := congrArg (fun ν : Measure E => ν (f '' S)) hμ
  simp only [Measure.coe_smul, Pi.smul_apply, smul_eq_mul] at h1
  have h2 : Measure.map (⇑f) volume (f '' S) = volume (f ⁻¹' (f '' S)) :=
    f.toHomeomorph.toMeasurableEquiv.map_apply (f '' S)
  rw [hmap, f.injective.preimage_image] at h2
  show μ (f '' S) = _
  rw [h1, h2, hc]

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The coordinate map `ℝ^ι → K_ℝ`, `y ↦ Σ_i y_i · mixedEmbedding(β_i)`. -/
noncomputable def coordMap {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (y : ι → ℝ) : mixedSpace K :=
  ∑ i, y i • mixedEmbedding K (((β i : a) : 𝓞 K) : K)

/-- On integer points, `coordMap β v` is the mixed embedding of `pt β v`. -/
theorem coordMap_intCast {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (v : ι → ℤ) :
    coordMap β (fun i => (v i : ℝ)) = mixedEmbedding K ((pt β v : 𝓞 K) : K) := by
  unfold coordMap pt
  rw [Basis.equivFun_symm_apply]
  show ∑ i, (v i : ℝ) • mixedEmbedding K (algebraMap (𝓞 K) K ((β i : a) : 𝓞 K)) =
    mixedEmbedding K (algebraMap (𝓞 K) K ((∑ i, v i • β i : a) : 𝓞 K))
  rw [Submodule.coe_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (((v i • β i : a) : 𝓞 K)) = v i • ((β i : a) : 𝓞 K) := by
    first | exact Submodule.coe_smul_of_tower _ _ | simp
  rw [h, Int.cast_smul_eq_zsmul, map_zsmul, map_zsmul]

/-- The `ℤ`-linear identification of `a` with its image lattice in the mixed space. -/
noncomputable def idealLatticeEquiv (a : Ideal (𝓞 K)) (ha : a ≠ ⊥) :
    a ≃ₗ[ℤ] mixedEmbedding.idealLattice K
      (FractionalIdeal.mk0 K ⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩) := by
  let g0 : a →+ mixedSpace K :=
    (((mixedEmbedding K : K →+* mixedSpace K).toAddMonoidHom.comp
      (algebraMap (𝓞 K) K).toAddMonoidHom).comp a.subtype.toAddMonoidHom)
  have hmem : ∀ x : a, g0.toIntLinearMap x ∈ mixedEmbedding.idealLattice K
      (FractionalIdeal.mk0 K ⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩) := by
    intro x
    rw [mem_idealLattice]
    refine ⟨algebraMap (𝓞 K) K (x : 𝓞 K), ?_, rfl⟩
    rw [SetLike.mem_coe, FractionalIdeal.coe_mk0, FractionalIdeal.mem_coeIdeal]
    exact ⟨x, x.2, rfl⟩
  refine LinearEquiv.ofBijective (g0.toIntLinearMap.codRestrict _ hmem) ⟨?_, ?_⟩
  · intro x y hxy
    have h1 : g0 x = g0 y := congrArg Subtype.val hxy
    have h2 : algebraMap (𝓞 K) K (x : 𝓞 K) = algebraMap (𝓞 K) K (y : 𝓞 K) :=
      mixedEmbedding_injective K h1
    exact Subtype.ext (RingOfIntegers.coe_injective h2)
  · rintro ⟨y, hy⟩
    obtain ⟨z, hz, rfl⟩ := (mem_idealLattice K _).1 hy
    rw [SetLike.mem_coe, FractionalIdeal.coe_mk0, FractionalIdeal.mem_coeIdeal] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    exact ⟨⟨x, hx⟩, Subtype.ext rfl⟩

lemma idealLatticeEquiv_apply (a : Ideal (𝓞 K)) (ha : a ≠ ⊥) (x : a) :
    ((idealLatticeEquiv a ha x : mixedEmbedding.idealLattice K
      (FractionalIdeal.mk0 K ⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩)) : mixedSpace K) =
      mixedEmbedding K ((x : 𝓞 K) : K) := rfl

open scoped Classical in
/-- **Volume conversion between `β`-coordinates and the mixed space**:
`vol_{K_ℝ}(coordMap β '' S) = N(a) · 2^{-r₂} · √|d_K| · vol(S)`. -/
theorem volume_coordMap_image {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a)
    (S : Set (ι → ℝ)) :
    volume (coordMap β '' S) =
      ENNReal.ofReal ((Ideal.absNorm a : ℝ) * (2⁻¹) ^ nrComplexPlaces K *
        √|(discr K : ℝ)|) * volume S := by
  classical
  set I : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ :=
    FractionalIdeal.mk0 K ⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩ with hI
  let b : Basis ι ℤ (mixedEmbedding.idealLattice K I) := β.map (idealLatticeEquiv a ha)
  have key := measure_image_zlatticeCoord (volume : Measure (mixedSpace K))
    (mixedEmbedding.idealLattice K I) b S
  have himg : coordMap β '' S =
      (b.ofZLatticeBasis ℝ (mixedEmbedding.idealLattice K I)).equivFun.symm '' S := by
    refine Set.image_congr fun y _ => ?_
    rw [Basis.equivFun_symm_apply]
    unfold coordMap
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Basis.ofZLatticeBasis_apply]
    rfl
  rw [himg, key, covolume_idealLattice K I, hI, FractionalIdeal.coe_mk0,
    FractionalIdeal.coeIdeal_absNorm]
  simp

open scoped Classical in
/-- `vol(normLeOne K) = 2^{r₁} π^{r₂} R_K` as a real number. -/
theorem volume_real_normLeOne (K : Type*) [Field K] [NumberField K] :
    (volume (fundamentalCone.normLeOne K)).toReal =
      2 ^ nrRealPlaces K * Real.pi ^ nrComplexPlaces K * regulator K := by
  classical
  rw [fundamentalCone.volume_normLeOne, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_ofReal (regulator_pos K).le]
  simp

/-- **The constant of the main-term match.**
`covol(a) / (N(a) · h_K · vol(normLeOne)/w_K) = res_{s=1} ζ_K ⁻¹`, with
`covol(a) = N(a) 2^{-r₂} √|d_K|` and `vol(normLeOne) = 2^{r₁} π^{r₂} R_K`. -/
theorem covolume_div_cone_eq_residue_inv (K : Type*) [Field K] [NumberField K]
    {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) :
    ((Ideal.absNorm a : ℝ) * (2⁻¹) ^ nrComplexPlaces K * √|(discr K : ℝ)|) /
      ((Ideal.absNorm a : ℝ) * (classNumber K : ℝ) *
        ((2 ^ nrRealPlaces K * Real.pi ^ nrComplexPlaces K * regulator K) /
          (torsionOrder K : ℝ))) = (dedekindZeta_residue K)⁻¹ := by
  have hN : (Ideal.absNorm a : ℝ) ≠ 0 := by
    exact_mod_cast (Ideal.absNorm_eq_zero_iff.not.2 ha)
  have hh : (classNumber K : ℝ) ≠ 0 := by exact_mod_cast (classNumber_pos K).ne'
  have hw : (torsionOrder K : ℝ) ≠ 0 := by exact_mod_cast (torsionOrder_pos K).ne'
  have hR : regulator K ≠ 0 := (regulator_pos K).ne'
  have hd : √|(discr K : ℝ)| ≠ 0 :=
    (Real.sqrt_pos_of_pos (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K)))).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [dedekindZeta_residue_def, mul_pow, inv_pow]
  field_simp

end ManinKP.Kai
