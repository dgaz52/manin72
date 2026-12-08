module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.GrossencharacterUnfolding
import all PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.GrossencharacterUnfolding
public import Mathproof.Manin72Full.Kai.GrossenLKernel
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.TraceDual
import all TauCeti.NumberTheory.NumberField.CanonicalEmbedding.TraceDual
public import TauCeti.NumberTheory.LFunctions.Theta.Mellin.Kernel
import all TauCeti.NumberTheory.LFunctions.Theta.Mellin.Kernel

import all PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.GrossencharacterTheta
@[expose] public section

/-!
# Grössencharacter functional equation, step 1: transport of weighted kernels  (lane F9)

Let `A` be an injective additive self-map of the mixed space which scales every place by a constant
(`normAtPlace w (A x) ^ 2 = a w * normAtPlace w x ^ 2`) and carries the harmonic polynomial of type
`(p, m)` to a multiple of the one of type `(p, m')` of the same place degrees.  Then the weighted
theta series, the weighted Mellin kernel, its constant term and its Mellin transform on the lattice
`N.map A` are those of `N` for the type `(p, m', v)`, with the parameter multiplied by `a`:

* `weightedLatticeTheta_map`, `weightedMellinKernel_map`, `weightedMellinConst_map`;
* `mellin_weightedMellinKernel_map_sub_const`: on an integral ideal lattice the Mellin transform is
  PaperLib's unfolded Dirichlet series (`mellin_weightedMellinKernel_sub_const`) for `(p, m', v)`.

The instances needed for the functional equation are `A = traceToEuclidean K` (the Euclidean dual of
an ideal lattice is `traceToEuclidean` of the trace dual; `(p, m) ↦ (p, -m)`, `a = mult ^ 2`) and
its composition with a rational scaling; see `harmonicPoly_traceToEuclidean`.
The model is TauCeti's `mellinKernel_mixedDual_idealLattice` (the case `p = m = v = 0`).
-/

open Complex Filter MeasureTheory NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
  NumberField.mixedEmbedding.fundamentalCone NumberField.Units TauCeti.NumberField.Units
  Set Submodule TauCeti TauCeti.NumberField.mixedEmbedding TauCeti.LFunctions Topology
open scoped BigOperators ComplexOrder NumberField Pointwise nonZeroDivisors

namespace ManinKP.Kai

noncomputable section

attribute [local instance] Classical.propDecidable

variable {K : Type*} [Field K] [NumberField K]

/-! ### Pointwise identities -/

omit [NumberField K] in
theorem harmonicPlaceDeg_neg
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ) (w : InfinitePlace K) :
    harmonicPlaceDeg p (-m) w = harmonicPlaceDeg p m w := by
  unfold harmonicPlaceDeg
  split_ifs <;> simp

theorem archWeight_ne_zero'
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) {a : realSpace K} (ha : ∀ w, 0 < a w) :
    archWeight p m v a ≠ 0 := by
  rw [archWeight_def]
  refine Finset.prod_ne_zero_iff.mpr fun w _ ↦ ?_
  have : (a w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ha w).ne'
  simp [Complex.cpow_eq_zero_iff, this]

/-- `traceToEuclidean` conjugates the complex coordinates and doubles them: the harmonic polynomial
of type `(p, m)` becomes `2 ^ Σ|m_w|` times the one of type `(p, -m)`. -/
theorem harmonicPoly_traceToEuclidean
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ) (x : mixedSpace K) :
    harmonicPoly p m (traceToEuclidean K x) =
      (2 : ℂ) ^ (∑ w : {w : InfinitePlace K // w.IsComplex}, (m w).natAbs) *
        harmonicPoly p (-m) x := by
  rw [harmonicPoly_def, harmonicPoly_def, mul_left_comm, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_mul_distrib]
  simp only [traceToEuclidean_apply_isReal, traceToEuclidean_apply_isComplex]
  congr 1
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  have c2 : (starRingEnd ℂ) (2 : ℂ) = 2 := by rw [← Complex.ofReal_ofNat, Complex.conj_ofReal]
  rcases lt_trichotomy (m w) 0 with h | h | h
  · have h1 : ¬ 0 ≤ m w := not_le.mpr h
    have h2 : 0 ≤ -m w := by omega
    simp [h1, h.le, mul_pow, c2]
  · simp [h]
  · have h1 : 0 ≤ m w := h.le
    have h2 : ¬ 0 ≤ -m w := by omega
    simp [h1, not_le.mpr h, mul_pow]

/-! ### Transport along a place-scaling map -/

section Map

variable (p : {w : InfinitePlace K // w.IsReal} → Bool)
  (m m' : {w : InfinitePlace K // w.IsComplex} → ℤ) (v : InfinitePlace K → ℝ)
  (A : mixedSpace K →ₗ[ℤ] mixedSpace K) (hA : Function.Injective A)
  {a : realSpace K} (ha : ∀ w, 0 < a w) {κ : ℂ}
  (hdeg : ∀ w, harmonicPlaceDeg p m' w = harmonicPlaceDeg p m w)
  (hpoly : ∀ x, harmonicPoly p m (A x) = κ * harmonicPoly p m' x)
  (hnorm : ∀ w x, normAtPlace w (A x) ^ 2 = a w * normAtPlace w x ^ 2)

/-- The pulled-back weight on `N`. -/
def mapWeight (N : Submodule ℤ (mixedSpace K)) (c : N.map A → ℂ) : N → ℂ :=
  fun x ↦ c ⟨A x, Submodule.mem_map_of_mem x.2⟩

omit [NumberField K] in
theorem mapWeight_apply (N : Submodule ℤ (mixedSpace K)) (c : N.map A → ℂ) (x : N) :
    mapWeight A N c x = c ⟨A x, Submodule.mem_map_of_mem x.2⟩ := rfl

include hA ha hdeg hpoly hnorm

theorem weightedLatticeTheta_map (N : Submodule ℤ (mixedSpace K)) (c : N.map A → ℂ)
    {y : realSpace K} (hy : ∀ w, 0 < y w) :
    weightedLatticeTheta p m v (N.map A) c y =
      κ / archWeight p m v a * weightedLatticeTheta p m' v N (mapWeight A N c) (a * y) := by
  have hW : archWeight p m' v (a * y) = archWeight p m v a * archWeight p m v y := by
    rw [← archWeight_mul p m v ha hy]
    simp only [archWeight_def, hdeg]
  have hW0 : archWeight p m v a ≠ 0 := archWeight_ne_zero' p m v ha
  let e := Submodule.equivMapOfInjective A hA N
  have he (x : N) : (e x : mixedSpace K) = A x := Submodule.coe_equivMapOfInjective_apply _ _ _ x
  have hterm (x : N) :
      c (e x) * archGaussianHarmonic p m y ((e x : N.map A) : mixedSpace K) =
        κ * (mapWeight A N c x * archGaussianHarmonic p m' (a * y) (x : mixedSpace K)) := by
    have hex : e x = ⟨A x, Submodule.mem_map_of_mem x.2⟩ := Subtype.ext (he x)
    have hG : archGaussian y (A x) = archGaussian (a * y) (x : mixedSpace K) := by
      simp only [archGaussian_apply, Pi.mul_apply]
      congr 3
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [hnorm]; ring
    rw [hex, mapWeight_apply, archGaussianHarmonic_apply, archGaussianHarmonic_apply]
    simp only
    rw [hpoly, hG]; ring
  rw [weightedLatticeTheta_def, weightedLatticeTheta_def, hW, ← e.toEquiv.tsum_eq]
  simp only [LinearEquiv.coe_toEquiv]
  rw [tsum_congr hterm, tsum_mul_left]
  field_simp

theorem weightedMellinKernel_map (D : Set (realSpace K)) (N : Submodule ℤ (mixedSpace K))
    (c : N.map A → ℂ) {u : ℝ} (hu : 0 < u) :
    weightedMellinKernel p m v D (N.map A) c u =
      κ / archWeight p m v a *
        weightedMellinKernel p m' v ((surfacePart a * ·) '' D) N (mapWeight A N c)
          (archNorm a * u) := by
  set cs : normOneSurface K := ⟨surfacePart a, surfacePart_mem_normOneSurface ha⟩ with hcs
  have hN : 0 < archNorm a := archNorm_pos ha
  have hpt (x : normOneSurface K) :
      weightedLatticeTheta p m v (N.map A) c (surfaceScale (x : realSpace K) u) =
        κ / archWeight p m v a * weightedLatticeTheta p m' v N (mapWeight A N c)
          (surfaceScale (surfaceMul cs x : realSpace K) (archNorm a * u)) := by
    have hy : ∀ w, 0 < surfaceScale (x : realSpace K) u w := fun w ↦ by
      rw [surfaceScale_apply]
      exact mul_pos ((mem_normOneSurface.mp x.2).1 w) (Real.rpow_pos_of_pos hu _)
    rw [weightedLatticeTheta_map p m m' v A hA ha hdeg hpoly hnorm N c hy]
    congr 2
    ext w
    simp only [Pi.mul_apply, surfaceScale_apply, surfaceMul_apply, hcs, surfacePart_apply _ hN.le,
      Real.mul_rpow hN.le hu.le]
    have : (archNorm a) ^ (1 / (Module.finrank ℚ K : ℝ)) ≠ 0 :=
      (Real.rpow_pos_of_pos hN _).ne'
    field_simp
  have hpre : surfaceMul cs ⁻¹' (Subtype.val ⁻¹' ((surfacePart a * ·) '' D)) =
      Subtype.val ⁻¹' D := by
    ext x
    simp only [Set.mem_preimage, surfaceMul_apply]
    refine (Function.Injective.mem_set_image fun a₁ b hab ↦ funext fun w ↦ ?_)
    exact mul_left_cancel₀ ((mem_normOneSurface.mp cs.2).1 w).ne' (congrFun hab w)
  rw [weightedMellinKernel_def, weightedMellinKernel_def,
    integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul, ← hpre,
    (measurePreserving_surfaceMul cs).setIntegral_preimage_emb
      (surfaceMul cs).measurableEmbedding fun y : normOneSurface K ↦
        weightedLatticeTheta p m' v N (mapWeight A N c)
          (surfaceScale (y : realSpace K) (archNorm a * u))]

/-- The constant terms correspond: both are the limits at `∞` of the kernels. -/
theorem weightedMellinConst_map
    (hv : ∑ w : InfinitePlace K, (mult w : ℝ) * v w = 0)
    {D : Set (realSpace K)} (hDm : MeasurableSet D) (hDb : Bornology.IsBounded D)
    (hDS : D ⊆ normOneSurface K) (hD'm : MeasurableSet ((surfacePart a * ·) '' D))
    (hD'b : Bornology.IsBounded ((surfacePart a * ·) '' D))
    (hD'S : (surfacePart a * ·) '' D ⊆ normOneSurface K)
    (N : Submodule ℤ (mixedSpace K)) [DiscreteTopology N] [DiscreteTopology (N.map A)]
    {c : N.map A → ℂ} {B : ℝ} (hB0 : 0 ≤ B) (hc : ∀ x, ‖c x‖ ≤ B) :
    weightedMellinConst p m v D (N.map A) c =
      κ / archWeight p m v a *
        weightedMellinConst p m' v ((surfacePart a * ·) '' D) N (mapWeight A N c) := by
  have hN : 0 < archNorm a := archNorm_pos ha
  have h1 := (isBigO_weightedMellinKernel_sub_const p m v hv hDm hDb hDS (N.map A) hB0 hc
    (-1)).trans_tendsto (tendsto_rpow_neg_atTop one_pos)
  have h2 := ((isBigO_weightedMellinKernel_sub_const p m' v hv hD'm hD'b hD'S N (c := mapWeight A N c) hB0
    (fun x ↦ hc _) (-1)).trans_tendsto (tendsto_rpow_neg_atTop one_pos)).comp
    (Filter.Tendsto.const_mul_atTop hN tendsto_id)
  have h1' : Tendsto (weightedMellinKernel p m v D (N.map A) c) atTop
      (𝓝 (weightedMellinConst p m v D (N.map A) c)) := by
    have := h1.add_const (weightedMellinConst p m v D (N.map A) c)
    simpa using this
  have h2' : Tendsto (fun u ↦ κ / archWeight p m v a *
        weightedMellinKernel p m' v ((surfacePart a * ·) '' D) N (mapWeight A N c)
          (archNorm a * u)) atTop
      (𝓝 (κ / archWeight p m v a *
        weightedMellinConst p m' v ((surfacePart a * ·) '' D) N (mapWeight A N c))) := by
    have := (h2.add_const
      (weightedMellinConst p m' v ((surfacePart a * ·) '' D) N (mapWeight A N c))).const_mul
      (κ / archWeight p m v a)
    simpa [Function.comp_def] using this
  refine tendsto_nhds_unique (h1'.congr' ?_) h2'
  filter_upwards [eventually_gt_atTop 0] with u hu
  exact weightedMellinKernel_map p m m' v A hA ha hdeg hpoly hnorm D N c hu

/-- **Mellin transform of a transported kernel.** -/
theorem mellin_weightedMellinKernel_map_sub_const
    (hv : ∑ w : InfinitePlace K, (mult w : ℝ) * v w = 0)
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)
    (J : (Ideal (𝓞 K))⁰)
    [DiscreteTopology ((idealLattice K (FractionalIdeal.mk0 K J)).map A)]
    {c : (idealLattice K (FractionalIdeal.mk0 K J)).map A → ℂ} {B : ℝ} (hB0 : 0 ≤ B)
    (hc_bdd : ∀ x, ‖c x‖ ≤ B)
    (hc_unit : ∀ (u : (𝓞 K)ˣ) (x : idealLattice K (FractionalIdeal.mk0 K J)),
      mapWeight A _ c (u.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J) x) *
        archChar p m' v (u • (x : mixedSpace K)) =
      mapWeight A _ c x * archChar p m' v (x : mixedSpace K))
    {s : ℂ} (hs : 1 < s.re) :
    mellin (fun u ↦
        weightedMellinKernel p m v D ((idealLattice K (FractionalIdeal.mk0 K J)).map A) c u -
          weightedMellinConst p m v D ((idealLattice K (FractionalIdeal.mk0 K J)).map A) c)
        (s / 2) =
      κ / archWeight p m v a * (archNorm a : ℂ) ^ (-(s / 2)) *
        (heckeGammaFactor p m' v s *
          ∑' b : idealSet K J,
            mapWeight A _ c ⟨b.1, b.2.2⟩ * archChar p m' v b.1 *
              (mixedEmbedding.norm b.1 : ℂ) ^ (-s)) := by
  have hN : 0 < archNorm a := archNorm_pos ha
  have hD' : IsUnitFundamentalDomain K ((surfacePart a * ·) '' D) :=
    hD.mul (surfacePart_mem_normOneSurface ha)
  have hconst := weightedMellinConst_map p m m' v A hA ha hdeg hpoly hnorm hv hD.measurableSet
    hD.isBounded hD.subset hD'.measurableSet hD'.isBounded hD'.subset (idealLattice K (FractionalIdeal.mk0 K J)) hB0 hc_bdd
  have hfun : mellin (fun u ↦ weightedMellinKernel p m v D ((idealLattice K (FractionalIdeal.mk0 K J)).map A) c u -
        weightedMellinConst p m v D ((idealLattice K (FractionalIdeal.mk0 K J)).map A) c) (s / 2) =
      mellin (fun u ↦ (κ / archWeight p m v a) •
        (fun t ↦ weightedMellinKernel p m' v ((surfacePart a * ·) '' D) (idealLattice K (FractionalIdeal.mk0 K J)) (mapWeight A (idealLattice K (FractionalIdeal.mk0 K J)) c) t -
          weightedMellinConst p m' v ((surfacePart a * ·) '' D) (idealLattice K (FractionalIdeal.mk0 K J)) (mapWeight A (idealLattice K (FractionalIdeal.mk0 K J)) c))
          (archNorm a * u)) (s / 2) := by
    rw [mellin, mellin]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    simp only [smul_eq_mul]
    rw [weightedMellinKernel_map p m m' v A hA ha hdeg hpoly hnorm D (idealLattice K (FractionalIdeal.mk0 K J)) c hu, hconst]
    ring
  rw [hfun, mellin_const_smul, mellin_comp_mul_left (fun t ↦ weightedMellinKernel p m' v
      ((surfacePart a * ·) '' D) (idealLattice K (FractionalIdeal.mk0 K J)) (mapWeight A _ c) t -
      weightedMellinConst p m' v ((surfacePart a * ·) '' D)
        (idealLattice K (FractionalIdeal.mk0 K J)) (mapWeight A _ c)) (s / 2) hN,
    mellin_weightedMellinKernel_sub_const p m' v hv hD' J (c := mapWeight A _ c) hB0
      (fun x ↦ hc_bdd _) hc_unit hs]
  simp only [smul_eq_mul]
  ring

end Map

end

end ManinKP.Kai
