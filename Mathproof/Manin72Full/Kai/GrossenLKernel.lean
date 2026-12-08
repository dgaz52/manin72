module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.GrossencharacterMellin
import all PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.GrossencharacterMellin
public import Mathproof.Manin72Full.Kai.GrossenLOrder

import all TauCeti.Analysis.Complex.GrowthOrder

@[expose] public section

/-!
# Stretched-exponential decay of Hecke's weighted theta/Mellin kernels; order `≤ 1`  (lane F7)

For an arbitrary archimedean infinity type `(p, m, v)` (`∑ w, mult w * v w = 0`), PaperLib
(google-deepmind/formal-papers @73c76b4, `GrossencharacterMellin`) builds the Mellin `WeakFEPair`
`weightedMellinFEPair` of Hecke's weighted theta kernel, and states its decay only as
`O(u ^ r)` for every `r`.  Its proof actually gives `exp (-α u ^ (1/n))`; we restate that
(`eventually_norm_weightedMellinKernel_sub_const_le`, proof adapted from PaperLib's
`isBigO_weightedMellinKernel_sub_const`), make it uniform on `u > 1`, and deduce with
`orderLE_Λ₀_of_exp_decay` that the entire function `Λ₀` of the pair has order `≤ 1`.
This is the growth input for Hadamard factorisation of Hecke L-functions with Grössencharacters
(Hecke 1920; Iwaniec–Kowalski §5.1), with no Stirling / Phragmén–Lindelöf step.
-/

open Complex Filter MeasureTheory Set NumberField NumberField.InfinitePlace
  NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone NumberField.Units
  TauCeti.NumberField.mixedEmbedding TauCeti.NumberField.Units TauCeti.LFunctions
open scoped BigOperators ComplexConjugate ENNReal Pointwise Real Topology nonZeroDivisors

namespace ManinKP.Kai

noncomputable section

attribute [local instance] Classical.propDecidable

variable {K : Type*} [Field K] [NumberField K]

/-- Eventual stretched-exponential decay of `weightedMellinKernel - weightedMellinConst`.
(Adapted from the proof of PaperLib's `isBigO_weightedMellinKernel_sub_const`.) -/
theorem eventually_norm_weightedMellinKernel_sub_const_le
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (hv : ∑ w : InfinitePlace K, (mult w : ℝ) * v w = 0)
    {D : Set (realSpace K)} (hDm : MeasurableSet D) (hD : Bornology.IsBounded D)
    (hDS : D ⊆ normOneSurface K)
    (M : Submodule ℤ (mixedSpace K)) [DiscreteTopology M]
    {c : M → ℂ} {B : ℝ} (hB0 : 0 ≤ B) (hc : ∀ x, ‖c x‖ ≤ B) :
    ∃ α > 0, ∃ C ≥ 0, ∀ᶠ u : ℝ in atTop,
      ‖weightedMellinKernel p m v D M c u - weightedMellinConst p m v D M c‖ ≤
        C * Real.exp (-α * u ^ (Module.finrank ℚ K : ℝ)⁻¹) := by
  have hhalf_scale (x : realSpace K) {u : ℝ} (hu : 0 < u) :
      (1 / 2 : ℝ) • surfaceScale x u = surfaceScale x (u / (2 : ℝ) ^ Module.finrank ℚ K) := by
    ext w
    have hn : (Module.finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
    have h2 : ((2 : ℝ) ^ Module.finrank ℚ K) ^ (1 / (Module.finrank ℚ K : ℝ)) = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        mul_one_div_cancel hn, Real.rpow_one]
    simp only [Pi.smul_apply, smul_eq_mul, surfaceScale_apply]
    rw [Real.div_rpow hu.le (by positivity), h2]
    ring
  obtain ⟨α, hα, C₀, hC₀, hdec⟩ := exists_norm_latticeTheta_surfaceScale_sub_one_le M hD hDS
  have hfin : surfaceHaar K (Subtype.val ⁻¹' D) < ∞ := surfaceHaar_preimage_lt_top hD
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ Module.finrank ℚ K := by positivity
  have hshift : Tendsto (fun u : ℝ ↦ u / (2 : ℝ) ^ Module.finrank ℚ K) atTop atTop :=
    tendsto_id.atTop_div_const h2n_pos
  have hα' : 0 < α / 2 := half_pos hα
  refine ⟨α / 2, hα',
    B * harmonicDomConst p m * C₀ * (surfaceHaar K (Subtype.val ⁻¹' D)).toReal,
    mul_nonneg (mul_nonneg (mul_nonneg hB0 (harmonicDomConst_pos p m).le) hC₀)
      ENNReal.toReal_nonneg, ?_⟩
  filter_upwards [hshift.eventually hdec, eventually_gt_atTop (0 : ℝ)] with u hu_dec hu
  have hconst_int : weightedMellinConst p m v D M c =
      ∫ x in Subtype.val ⁻¹' D,
        weightedLatticeThetaConst p m v M c (surfaceScale (x : realSpace K) u)
        ∂surfaceHaar K := by
    rw [weightedMellinConst_def]
    by_cases hdeg : harmonicDeg p m = 0
    · rw [ite_eq_left hdeg, ← integral_const_mul]
      refine setIntegral_congr_fun (measurable_subtype_coe hDm) fun x _ ↦ ?_
      rw [weightedLatticeThetaConst_def, ite_eq_left hdeg,
        archWeight_surfaceScale_of_deg_zero hdeg hv (mem_normOneSurface.mp x.2).1 hu]
    · simp [hdeg, weightedLatticeThetaConst_def]
  have hfin_m : IsFiniteMeasure ((surfaceHaar K).restrict (Subtype.val ⁻¹' D)) :=
    isFiniteMeasure_restrict.mpr hfin.ne
  have hconst_intbl : Integrable (fun x : normOneSurface K ↦
      weightedLatticeThetaConst p m v M c (surfaceScale (x : realSpace K) u))
      ((surfaceHaar K).restrict (Subtype.val ⁻¹' D)) := by
    rw [show (fun x : normOneSurface K ↦
        weightedLatticeThetaConst p m v M c (surfaceScale (x : realSpace K) u)) =
        fun x : normOneSurface K ↦
          if harmonicDeg p m = 0 then
            c 0 * archWeight p m v (x : realSpace K)
          else 0 by
      funext x
      rw [weightedLatticeThetaConst_def]
      split_ifs with hdeg
      · rw [archWeight_surfaceScale_of_deg_zero hdeg hv (mem_normOneSurface.mp x.2).1 hu]
      · rfl]
    split_ifs with hdeg
    · have hcont : Continuous fun x : normOneSurface K ↦
          c 0 * archWeight p m v (x : realSpace K) :=
        continuous_const.mul (continuous_iff_continuousAt.mpr fun x ↦
          (continuousAt_archWeight p m v (mem_normOneSurface.mp x.2).1).comp
            continuous_subtype_val.continuousAt)
      refine Integrable.of_bound hcont.aestronglyMeasurable ‖c 0‖ ?_
      filter_upwards with x
      have hd (w : InfinitePlace K) : harmonicPlaceDeg p m w = 0 :=
        harmonicPlaceDeg_eq_zero_of_harmonicDeg_eq_zero hdeg w
      rw [norm_mul, norm_archWeight p m v (mem_normOneSurface.mp x.2).1]
      simp [hd]
    · exact integrable_zero _ _ _
  have hdiff_meas : AEStronglyMeasurable (fun x : normOneSurface K ↦
      weightedLatticeTheta p m v M c (surfaceScale (x : realSpace K) u) -
        weightedLatticeThetaConst p m v M c (surfaceScale (x : realSpace K) u))
      ((surfaceHaar K).restrict (Subtype.val ⁻¹' D)) := by
    have hscale : Continuous fun x : normOneSurface K ↦ surfaceScale (x : realSpace K) u :=
      continuous_surfaceScale.comp (continuous_subtype_val.prodMk continuous_const)
    have hcont_th : Continuous fun x : normOneSurface K ↦
        weightedLatticeTheta p m v M c (surfaceScale (x : realSpace K) u) :=
      continuous_iff_continuousAt.mpr fun x ↦
        ContinuousAt.comp (g := weightedLatticeTheta p m v M c)
          (continuousAt_weightedLatticeTheta p m v M hB0 hc
            (surfaceScale_pos (mem_normOneSurface.mp x.2).1 hu)) hscale.continuousAt
    exact hcont_th.aestronglyMeasurable.sub hconst_intbl.aestronglyMeasurable
  have hpt_bound : ∀ᵐ x : normOneSurface K ∂(surfaceHaar K).restrict (Subtype.val ⁻¹' D),
      ‖weightedLatticeTheta p m v M c (surfaceScale (x : realSpace K) u) -
        weightedLatticeThetaConst p m v M c (surfaceScale (x : realSpace K) u)‖ ≤
        B * harmonicDomConst p m * C₀ *
          Real.exp (-(α / 2) * u ^ (Module.finrank ℚ K : ℝ)⁻¹) := by
    filter_upwards [ae_restrict_mem (measurable_subtype_coe hDm)] with x hx
    have hpos := surfaceScale_pos (mem_normOneSurface.mp x.2).1 hu
    have h1 := norm_weightedLatticeTheta_sub_const_le p m v M hB0 hc hpos
    rw [hhalf_scale x.1 hu] at h1
    have h2 := hu_dec x.1 hx
    have hpow_eq : (u / (2 : ℝ) ^ Module.finrank ℚ K) ^ (Module.finrank ℚ K : ℝ)⁻¹ =
        u ^ (Module.finrank ℚ K : ℝ)⁻¹ / 2 := by
      have hn : (Module.finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
      rw [Real.div_rpow hu.le (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_inv_cancel₀ hn, Real.rpow_one]
    rw [hpow_eq] at h2
    have hexp_eq : -α * (u ^ (Module.finrank ℚ K : ℝ)⁻¹ / 2) =
        -(α / 2) * u ^ (Module.finrank ℚ K : ℝ)⁻¹ := by ring
    rw [hexp_eq] at h2
    calc ‖weightedLatticeTheta p m v M c (surfaceScale (x : realSpace K) u) -
            weightedLatticeThetaConst p m v M c (surfaceScale (x : realSpace K) u)‖
        ≤ B * harmonicDomConst p m * ‖latticeTheta M
            (surfaceScale x.1 (u / (2 : ℝ) ^ Module.finrank ℚ K)) - 1‖ := h1
      _ ≤ B * harmonicDomConst p m *
            (C₀ * Real.exp (-(α / 2) * u ^ (Module.finrank ℚ K : ℝ)⁻¹)) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg hB0 (harmonicDomConst_pos p m).le)
      _ = B * harmonicDomConst p m * C₀ *
            Real.exp (-(α / 2) * u ^ (Module.finrank ℚ K : ℝ)⁻¹) := by ring
  have hdiff_intbl : Integrable (fun x : normOneSurface K ↦
      weightedLatticeTheta p m v M c (surfaceScale (x : realSpace K) u) -
        weightedLatticeThetaConst p m v M c (surfaceScale (x : realSpace K) u))
      ((surfaceHaar K).restrict (Subtype.val ⁻¹' D)) :=
    Integrable.of_bound hdiff_meas _ hpt_bound
  have hth_intbl : Integrable (fun x : normOneSurface K ↦
      weightedLatticeTheta p m v M c (surfaceScale (x : realSpace K) u))
      ((surfaceHaar K).restrict (Subtype.val ⁻¹' D)) := by
    have h := hdiff_intbl.add hconst_intbl
    exact h.congr (Filter.Eventually.of_forall fun x ↦ by simp)
  rw [weightedMellinKernel_def, hconst_int, ← integral_sub hth_intbl hconst_intbl]
  calc ‖∫ x in Subtype.val ⁻¹' D,
          (weightedLatticeTheta p m v M c (surfaceScale (x : realSpace K) u) -
            weightedLatticeThetaConst p m v M c (surfaceScale (x : realSpace K) u))
          ∂surfaceHaar K‖
      ≤ (B * harmonicDomConst p m * C₀ *
          Real.exp (-(α / 2) * u ^ (Module.finrank ℚ K : ℝ)⁻¹)) *
          ((surfaceHaar K).restrict (Subtype.val ⁻¹' D) univ).toReal :=
        norm_integral_le_of_norm_le_const hpt_bound
    _ = (B * harmonicDomConst p m * C₀ * (surfaceHaar K (Subtype.val ⁻¹' D)).toReal) *
          Real.exp (-(α / 2) * u ^ (Module.finrank ℚ K : ℝ)⁻¹) := by
        rw [Measure.restrict_apply_univ]; ring

/-- An eventual bound `C exp (-α u ^ δ)` for a function continuous on `(0, ∞)` holds, with a
larger constant, on all of `u > 1`. -/
lemma exists_exp_decay_of_eventually {F : ℝ → ℂ} (hcont : ContinuousOn F (Ioi 0))
    {C α δ : ℝ} (hC : 0 ≤ C) (hα : 0 < α) (hδ : 0 ≤ δ)
    (h : ∀ᶠ u : ℝ in atTop, ‖F u‖ ≤ C * Real.exp (-α * u ^ δ)) :
    ∃ C' ≥ 0, ∀ u : ℝ, 1 < u → ‖F u‖ ≤ C' * Real.exp (-α * u ^ δ) := by
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp h
  set T : ℝ := max T₀ 1 with hT
  have hsub : Icc (1 : ℝ) T ⊆ Ioi 0 := fun x hx ↦ lt_of_lt_of_le zero_lt_one hx.1
  obtain ⟨S, hS⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont.mono hsub)
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 1 ⟨le_rfl, le_max_right _ _⟩)
  refine ⟨C + S * Real.exp (α * T ^ δ), by positivity, fun u hu ↦ ?_⟩
  have hu0 : 0 < u := zero_lt_one.trans hu
  have hexp : 0 < Real.exp (-α * u ^ δ) := Real.exp_pos _
  rcases le_or_gt T u with hTu | hTu
  · have h1 := hT₀ u ((le_max_left _ _).trans hTu)
    have h2 : 0 ≤ S * Real.exp (α * T ^ δ) * Real.exp (-α * u ^ δ) := by positivity
    calc ‖F u‖ ≤ C * Real.exp (-α * u ^ δ) := h1
      _ ≤ C * Real.exp (-α * u ^ δ) + S * Real.exp (α * T ^ δ) * Real.exp (-α * u ^ δ) :=
          le_add_of_nonneg_right h2
      _ = (C + S * Real.exp (α * T ^ δ)) * Real.exp (-α * u ^ δ) := by ring
  · have h1 := hS u ⟨hu.le, hTu.le⟩
    have hpow : u ^ δ ≤ T ^ δ := Real.rpow_le_rpow hu0.le hTu.le hδ
    have h3 : 1 ≤ Real.exp (α * T ^ δ) * Real.exp (-α * u ^ δ) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      nlinarith
    have h4 : 0 ≤ C * Real.exp (-α * u ^ δ) := by positivity
    calc ‖F u‖ ≤ S := h1
      _ ≤ S * (Real.exp (α * T ^ δ) * Real.exp (-α * u ^ δ)) := le_mul_of_one_le_right hS0 h3
      _ ≤ C * Real.exp (-α * u ^ δ) + S * (Real.exp (α * T ^ δ) * Real.exp (-α * u ^ δ)) :=
          le_add_of_nonneg_left h4
      _ = (C + S * Real.exp (α * T ^ δ)) * Real.exp (-α * u ^ δ) := by ring

/-- **Uniform stretched-exponential decay** of Hecke's weighted Mellin kernel minus its constant
term, for an arbitrary infinity type `(p, m, v)` and any bounded lattice weight `c`. -/
theorem exists_norm_weightedMellinKernel_sub_const_le
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (hv : ∑ w : InfinitePlace K, (mult w : ℝ) * v w = 0)
    {D : Set (realSpace K)} (hDm : MeasurableSet D) (hD : Bornology.IsBounded D)
    (hDS : D ⊆ normOneSurface K)
    (M : Submodule ℤ (mixedSpace K)) [DiscreteTopology M]
    {c : M → ℂ} {B : ℝ} (hB0 : 0 ≤ B) (hc : ∀ x, ‖c x‖ ≤ B) :
    ∃ α > 0, ∃ C ≥ 0, ∀ u : ℝ, 1 < u →
      ‖weightedMellinKernel p m v D M c u - weightedMellinConst p m v D M c‖ ≤
        C * Real.exp (-α * u ^ (Module.finrank ℚ K : ℝ)⁻¹) := by
  obtain ⟨α, hα, C, hC, hev⟩ :=
    eventually_norm_weightedMellinKernel_sub_const_le p m v hv hDm hD hDS M hB0 hc
  have hcont : ContinuousOn
      (fun u ↦ weightedMellinKernel p m v D M c u - weightedMellinConst p m v D M c) (Ioi 0) :=
    (continuousOn_weightedMellinKernel p m v hDm hD M hB0 hc).sub continuousOn_const
  obtain ⟨C', hC', hall⟩ := exists_exp_decay_of_eventually hcont hC hα
    (inv_nonneg.mpr (Nat.cast_nonneg _)) hev
  exact ⟨α, hα, C', hC', hall⟩

/-! ### The dual kernel -/

theorem norm_cosetDualWeight_le' (L M : Submodule ℤ (mixedSpace K))
    [Fintype (M ⧸ L.comap M.subtype)] (c : M → ℂ) (ξ : mixedSpace K) :
    ‖cosetDualWeight L M c ξ‖ ≤ ∑ q : M ⧸ L.comap M.subtype, ‖c q.out‖ := by
  unfold cosetDualWeight
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
  rw [norm_mul, Complex.norm_exp]
  have hre : (2 * (Real.pi : ℂ) * Complex.I *
      (mixedInner K (q.out : mixedSpace K) ξ : ℂ)).re = 0 := by
    simp [Complex.mul_re]
  rw [hre, Real.exp_zero, mul_one]

/-- The dual kernel is a constant multiple of a weighted kernel on the dual lattice, for the
infinity type `(p, m, -v)` and the Gauss-sum weight `cosetDualWeight`. -/
theorem weightedDualMellinKernel_eq'
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (D : Set (realSpace K))
    (L M : Submodule ℤ (mixedSpace K))
    [Fintype (M ⧸ L.comap M.subtype)] (c : M → ℂ) (u : ℝ) :
    weightedDualMellinKernel p m v D L M c u =
      (ZLattice.covolume L : ℂ)⁻¹ * (-Complex.I) ^ harmonicDeg p m *
        weightedMellinKernel p m (-v) D⁻¹ (mixedDual K L)
          (fun ξ ↦ cosetDualWeight L M c (ξ : mixedSpace K)) u := by
  rw [weightedDualMellinKernel, weightedMellinKernel, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ ?_)
  unfold weightedDualTheta weightedLatticeTheta; ring

theorem mixedInner_zero_right (x : mixedSpace K) : mixedInner K x 0 = 0 := by
  simp [mixedInner_def]

theorem weightedDualMellinConst_eq'
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (D : Set (realSpace K))
    (L M : Submodule ℤ (mixedSpace K))
    [Fintype (M ⧸ L.comap M.subtype)] (c : M → ℂ) :
    weightedDualMellinConst p m v D L M c =
      (ZLattice.covolume L : ℂ)⁻¹ * (-Complex.I) ^ harmonicDeg p m *
        weightedMellinConst p m (-v) D⁻¹ (mixedDual K L)
          (fun ξ ↦ cosetDualWeight L M c (ξ : mixedSpace K)) := by
  rw [weightedDualMellinConst, weightedMellinConst]
  by_cases hdeg : harmonicDeg p m = 0
  · simp only [hdeg, ↓reduceIte, pow_zero, mul_one, cosetDualWeight, ZeroMemClass.coe_zero,
      mixedInner_zero_right, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    ring
  · simp [hdeg]

/-- **Both kernels of `weightedMellinFEPair` decay like `A exp (-α u ^ (1/n))` on `u > 1`.** -/
theorem exists_weightedMellinFEPair_exp_decay
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (hv : ∑ w : InfinitePlace K, (mult w : ℝ) * v w = 0)
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)
    {L M : Submodule ℤ (mixedSpace K)}
    [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology M]
    (hLM : L ≤ M) [Fintype (M ⧸ L.comap M.subtype)]
    {c : M → ℂ} (hc_per : ∀ (x : M) (ℓ : L), c (x + ⟨ℓ.1, hLM ℓ.2⟩) = c x) :
    ∃ α > 0, ∃ A : ℝ,
      (∀ u : ℝ, 1 < u →
        ‖(weightedMellinFEPair p m v hv hD hLM hc_per).f u -
            (weightedMellinFEPair p m v hv hD hLM hc_per).f₀‖ ≤
          A * Real.exp (-α * u ^ (Module.finrank ℚ K : ℝ)⁻¹)) ∧
      (∀ u : ℝ, 1 < u →
        ‖(weightedMellinFEPair p m v hv hD hLM hc_per).g u -
            (weightedMellinFEPair p m v hv hD hLM hc_per).g₀‖ ≤
          A * Real.exp (-α * u ^ (Module.finrank ℚ K : ℝ)⁻¹)) := by
  -- boundedness of the periodic weight
  have hc_bdd : ∃ B ≥ 0, ∀ x : M, ‖c x‖ ≤ B := by
    refine ⟨∑ q : M ⧸ L.comap M.subtype, ‖c q.out‖,
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, fun x ↦ ?_⟩
    set q : M ⧸ L.comap M.subtype := Submodule.Quotient.mk x
    have hdiff : x - q.out ∈ L.comap M.subtype := by
      rw [← Submodule.Quotient.eq]; exact (Submodule.Quotient.mk_out q).symm
    have heq : c x = c q.out := by
      have hx : x = q.out + ⟨(x - q.out : M).1, hLM hdiff⟩ := Subtype.ext (by simp)
      conv_lhs => rw [hx]
      exact hc_per q.out ⟨(x - q.out : M).1, hdiff⟩
    rw [heq]
    exact Finset.single_le_sum (fun i _ ↦ norm_nonneg (c i.out)) (Finset.mem_univ q)
  obtain ⟨B, hB0, hB⟩ := hc_bdd
  have hnegv : ∑ w : InfinitePlace K, (mult w : ℝ) * (-v) w = 0 := by
    simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, hv, neg_zero]
  have hDinv := hD.inv
  obtain ⟨α₁, hα₁, C₁, hC₁, h₁⟩ := exists_norm_weightedMellinKernel_sub_const_le p m v hv
    hD.measurableSet hD.isBounded hD.subset M hB0 hB
  obtain ⟨α₂, hα₂, C₂, hC₂, h₂⟩ := exists_norm_weightedMellinKernel_sub_const_le p m (-v) hnegv
    hDinv.measurableSet hDinv.isBounded hDinv.subset (mixedDual K L)
    (c := fun ξ ↦ cosetDualWeight L M c (ξ : mixedSpace K))
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (fun ξ ↦ norm_cosetDualWeight_le' L M c ξ.1)
  set κ : ℝ := ‖(ZLattice.covolume L : ℂ)⁻¹ * (-Complex.I) ^ harmonicDeg p m‖ with hκ
  have hκ0 : 0 ≤ κ := norm_nonneg _
  have hmono : ∀ {α' : ℝ}, min α₁ α₂ ≤ α' → ∀ u : ℝ, 1 < u →
      Real.exp (-α' * u ^ (Module.finrank ℚ K : ℝ)⁻¹) ≤
        Real.exp (-(min α₁ α₂) * u ^ (Module.finrank ℚ K : ℝ)⁻¹) := by
    intro α' hα' u hu
    have hup : 0 ≤ u ^ (Module.finrank ℚ K : ℝ)⁻¹ :=
      Real.rpow_nonneg (zero_le_one.trans hu.le) _
    refine Real.exp_le_exp.mpr ?_
    nlinarith
  refine ⟨min α₁ α₂, lt_min hα₁ hα₂, C₁ + κ * C₂, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · have hexp := (Real.exp_pos (-(min α₁ α₂) * u ^ (Module.finrank ℚ K : ℝ)⁻¹)).le
    calc ‖weightedMellinKernel p m v D M c u - weightedMellinConst p m v D M c‖
        ≤ C₁ * Real.exp (-α₁ * u ^ (Module.finrank ℚ K : ℝ)⁻¹) := h₁ u hu
      _ ≤ C₁ * Real.exp (-(min α₁ α₂) * u ^ (Module.finrank ℚ K : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left (hmono (min_le_left _ _) u hu) hC₁
      _ ≤ (C₁ + κ * C₂) * Real.exp (-(min α₁ α₂) * u ^ (Module.finrank ℚ K : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hκ0 hC₂)) hexp
  · have hexp := (Real.exp_pos (-(min α₁ α₂) * u ^ (Module.finrank ℚ K : ℝ)⁻¹)).le
    have hg_eq : weightedDualMellinKernel p m v D L M c u -
        weightedDualMellinConst p m v D L M c =
        ((ZLattice.covolume L : ℂ)⁻¹ * (-Complex.I) ^ harmonicDeg p m) *
          (weightedMellinKernel p m (-v) D⁻¹ (mixedDual K L)
            (fun ξ ↦ cosetDualWeight L M c (ξ : mixedSpace K)) u -
          weightedMellinConst p m (-v) D⁻¹ (mixedDual K L)
            (fun ξ ↦ cosetDualWeight L M c (ξ : mixedSpace K))) := by
      rw [weightedDualMellinKernel_eq', weightedDualMellinConst_eq', ← mul_sub]
    change ‖weightedDualMellinKernel p m v D L M c u -
        weightedDualMellinConst p m v D L M c‖ ≤ _
    rw [hg_eq, norm_mul]
    calc κ * ‖weightedMellinKernel p m (-v) D⁻¹ (mixedDual K L)
              (fun ξ ↦ cosetDualWeight L M c (ξ : mixedSpace K)) u -
            weightedMellinConst p m (-v) D⁻¹ (mixedDual K L)
              (fun ξ ↦ cosetDualWeight L M c (ξ : mixedSpace K))‖
        ≤ κ * (C₂ * Real.exp (-α₂ * u ^ (Module.finrank ℚ K : ℝ)⁻¹)) :=
          mul_le_mul_of_nonneg_left (h₂ u hu) hκ0
      _ ≤ κ * (C₂ * Real.exp (-(min α₁ α₂) * u ^ (Module.finrank ℚ K : ℝ)⁻¹)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hmono (min_le_right _ _) u hu) hC₂) hκ0
      _ = κ * C₂ * Real.exp (-(min α₁ α₂) * u ^ (Module.finrank ℚ K : ℝ)⁻¹) := by ring
      _ ≤ (C₁ + κ * C₂) * Real.exp (-(min α₁ α₂) * u ^ (Module.finrank ℚ K : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₁) hexp

/-- **Order `≤ 1`** of the entire function `Λ₀` of Hecke's weighted theta/Mellin pair, for an
arbitrary infinity type `(p, m, v)`, lattices `L ≤ M` of finite index and `L`-periodic weight. -/
theorem orderLE_weightedMellinFEPair_Λ₀
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (hv : ∑ w : InfinitePlace K, (mult w : ℝ) * v w = 0)
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)
    {L M : Submodule ℤ (mixedSpace K)}
    [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology M]
    (hLM : L ≤ M) [Fintype (M ⧸ L.comap M.subtype)]
    {c : M → ℂ} (hc_per : ∀ (x : M) (ℓ : L), c (x + ⟨ℓ.1, hLM ℓ.2⟩) = c x) :
    TauCeti.OrderLE (weightedMellinFEPair p m v hv hD hLM hc_per).Λ₀ 1 := by
  obtain ⟨α, hα, A, hf, hg⟩ := exists_weightedMellinFEPair_exp_decay p m v hv hD hLM hc_per
  exact orderLE_Λ₀_of_exp_decay _ hα
    (inv_pos.mpr (Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ) (M := K)))) hf hg

/-- The same, in the variable `s / 2` used by Hecke L-functions (`Λ(s) = Λ₀(s / 2)`). -/
theorem orderLE_weightedMellinFEPair_Λ₀_half
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (hv : ∑ w : InfinitePlace K, (mult w : ℝ) * v w = 0)
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)
    {L M : Submodule ℤ (mixedSpace K)}
    [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology M]
    (hLM : L ≤ M) [Fintype (M ⧸ L.comap M.subtype)]
    {c : M → ℂ} (hc_per : ∀ (x : M) (ℓ : L), c (x + ⟨ℓ.1, hLM ℓ.2⟩) = c x) :
    TauCeti.OrderLE (fun s : ℂ ↦ (weightedMellinFEPair p m v hv hD hLM hc_per).Λ₀ (s / 2)) 1 := by
  have h := (orderLE_weightedMellinFEPair_Λ₀ p m v hv hD hLM hc_per).comp_mul_add (1 / 2) 0
  refine (TauCeti.orderLE_def.mpr fun A' hA' ↦ ?_)
  have h' := h A' hA'
  refine h'.congr_left fun s ↦ ?_
  congr 1
  ring

end

end ManinKP.Kai
