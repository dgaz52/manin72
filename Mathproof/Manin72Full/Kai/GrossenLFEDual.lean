module

public import Mathproof.Manin72Full.Kai.GrossenLFEMap

@[expose] public section

/-!
# Grössencharacter functional equation, step 2: the dual kernel as a Dirichlet series  (lane F9)

For lattices `L ≤ M` and an `L`-periodic weight `c` on `M`, the dual side `g` of PaperLib's
`weightedMellinFEPair` is a weighted kernel on `mixedDual K L` for the weight `cosetDualWeight`
(the Gauss sums).  When `mixedDual K L` is the image of an integral ideal lattice `σ(J')` under
`x ↦ r • traceToEuclidean x` (`scaleTrace K r`), which is the case for `L = σ(I)`, `r = 1 / n` and
`J' = n · I^∨` (`mixedDual_idealLattice_eq_map_scaleTrace`), the Mellin transform of `g - g₀` is

`V_L⁻¹ (-i)^deg · dualTwist · N(a)^(-s/2) · Γ(p, -m, -v; s) · Σ_{b ∈ J' / units} τ(b) λ_{(p,-m,-v)}(b) N(b)^(-s)`

with `τ(b) = cosetDualWeight L M c (r • traceToEuclidean b)`
(`mellin_weightedDualMellinKernel_sub_const`).  The type `(p, -m, -v)` is the infinity type of the
conjugate character.
-/

open Complex Filter MeasureTheory NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
  NumberField.mixedEmbedding.fundamentalCone NumberField.Units TauCeti.NumberField.Units
  Set Submodule TauCeti TauCeti.NumberField.mixedEmbedding TauCeti.LFunctions Topology
open scoped BigOperators ComplexOrder NumberField Pointwise nonZeroDivisors

namespace ManinKP.Kai

noncomputable section

attribute [local instance] Classical.propDecidable

variable {K : Type*} [Field K] [NumberField K]

/-- A real scaling multiplies the harmonic polynomial by `r ^ deg`. -/
theorem harmonicPoly_smul
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ) (r : ℝ) (x : mixedSpace K) :
    harmonicPoly p m (r • x) = (r : ℂ) ^ harmonicDeg p m * harmonicPoly p m x := by
  rw [harmonicPoly_def, harmonicPoly_def, harmonicDeg_eq_sum_add_sum, pow_add,
    ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, mul_mul_mul_comm,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  congr 1
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    by_cases h : p w <;> simp [h]
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    by_cases h : 0 ≤ m w <;> simp [h, mul_pow]

variable (K) in
/-- The additive map `x ↦ r • traceToEuclidean K x` of the mixed space. -/
def scaleTrace (r : ℝ) : mixedSpace K →ₗ[ℤ] mixedSpace K :=
  (r • (traceToEuclidean K).toLinearMap).restrictScalars ℤ

omit [NumberField K] in
theorem scaleTrace_apply (r : ℝ) (x : mixedSpace K) :
    scaleTrace K r x = r • traceToEuclidean K x := rfl

theorem scaleTrace_injective {r : ℝ} (hr : r ≠ 0) : Function.Injective (scaleTrace K r) :=
  fun _ _ h ↦ (traceToEuclidean K).injective (smul_right_injective _ hr h)

/-- The squared place-scaling of `scaleTrace K r`. -/
def scaleTraceSq (K : Type*) [Field K] [NumberField K] (r : ℝ) : realSpace K :=
  fun w ↦ (r * mult w) ^ 2

theorem scaleTraceSq_pos {r : ℝ} (hr : 0 < r) (w : InfinitePlace K) : 0 < scaleTraceSq K r w :=
  pow_pos (mul_pos hr (zero_lt_one.trans_le one_le_mult)) 2

theorem harmonicPoly_scaleTrace
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ) (r : ℝ) (x : mixedSpace K) :
    harmonicPoly p m (scaleTrace K r x) =
      ((r : ℂ) ^ harmonicDeg p m *
        (2 : ℂ) ^ (∑ w : {w : InfinitePlace K // w.IsComplex}, (m w).natAbs)) *
        harmonicPoly p (-m) x := by
  rw [scaleTrace_apply, harmonicPoly_smul, harmonicPoly_traceToEuclidean, mul_assoc]

theorem normAtPlace_scaleTrace_sq (r : ℝ) (w : InfinitePlace K) (x : mixedSpace K) :
    normAtPlace w (scaleTrace K r x) ^ 2 = scaleTraceSq K r w * normAtPlace w x ^ 2 := by
  rw [scaleTrace_apply, normAtPlace_smul, normAtPlace_traceToEuclidean, scaleTraceSq, mul_pow,
    mul_pow, mul_pow, sq_abs]
  ring

/-- The constant relating the weighted kernels of types `(p, m, v)` on `scaleTrace K r '' N` and
`(p, -m, v)` on `N`. -/
def dualTwist
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ) (v : InfinitePlace K → ℝ) (r : ℝ) : ℂ :=
  ((r : ℂ) ^ harmonicDeg p m *
      (2 : ℂ) ^ (∑ w : {w : InfinitePlace K // w.IsComplex}, (m w).natAbs)) /
    archWeight p m v (scaleTraceSq K r)

theorem weightedMellinKernel_congr_submodule {S S' : Submodule ℤ (mixedSpace K)} (h : S = S')
    (f : mixedSpace K → ℂ)
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ) (v : InfinitePlace K → ℝ)
    (D : Set (realSpace K)) (u : ℝ) :
    weightedMellinKernel p m v D S (fun ξ ↦ f (ξ : mixedSpace K)) u =
      weightedMellinKernel p m v D S' (fun ξ ↦ f (ξ : mixedSpace K)) u := by
  subst h; rfl

theorem weightedMellinConst_congr_submodule {S S' : Submodule ℤ (mixedSpace K)} (h : S = S')
    (f : mixedSpace K → ℂ)
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ) (v : InfinitePlace K → ℝ)
    (D : Set (realSpace K)) :
    weightedMellinConst p m v D S (fun ξ ↦ f (ξ : mixedSpace K)) =
      weightedMellinConst p m v D S' (fun ξ ↦ f (ξ : mixedSpace K)) := by
  subst h; rfl

/-- **Mellin transform of the dual kernel** of `weightedMellinFEPair`, unfolded. -/
theorem mellin_weightedDualMellinKernel_sub_const
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (hv : ∑ w : InfinitePlace K, (mult w : ℝ) * v w = 0)
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)
    (L M : Submodule ℤ (mixedSpace K)) [DiscreteTopology L] [IsZLattice ℝ L]
    [Fintype (M ⧸ L.comap M.subtype)] (c : M → ℂ)
    (J' : (Ideal (𝓞 K))⁰) {r : ℝ} (hr : 0 < r)
    (hdual : mixedDual K L = (idealLattice K (FractionalIdeal.mk0 K J')).map (scaleTrace K r))
    (hc_unit : ∀ (u : (𝓞 K)ˣ) (x : idealLattice K (FractionalIdeal.mk0 K J')),
      cosetDualWeight L M c (scaleTrace K r
          ((u.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J') x :
            idealLattice K (FractionalIdeal.mk0 K J')) : mixedSpace K)) *
        archChar p (-m) (-v) (u • (x : mixedSpace K)) =
      cosetDualWeight L M c (scaleTrace K r (x : mixedSpace K)) *
        archChar p (-m) (-v) (x : mixedSpace K))
    {s : ℂ} (hs : 1 < s.re) :
    mellin (fun u ↦ weightedDualMellinKernel p m v D L M c u -
        weightedDualMellinConst p m v D L M c) (s / 2) =
      (ZLattice.covolume L : ℂ)⁻¹ * (-Complex.I) ^ harmonicDeg p m *
        (dualTwist p m (-v) r * (archNorm (scaleTraceSq K r) : ℂ) ^ (-(s / 2))) *
        (heckeGammaFactor p (-m) (-v) s *
          ∑' b : idealSet K J',
            cosetDualWeight L M c (scaleTrace K r b.1) * archChar p (-m) (-v) b.1 *
              (mixedEmbedding.norm b.1 : ℂ) ^ (-s)) := by
  have hnegv : ∑ w : InfinitePlace K, (mult w : ℝ) * (-v) w = 0 := by
    simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, hv, neg_zero]
  have : DiscreteTopology
      ((idealLattice K (FractionalIdeal.mk0 K J')).map (scaleTrace K r)) := by
    rw [← hdual]; infer_instance
  have hfun : (fun u ↦ weightedDualMellinKernel p m v D L M c u -
        weightedDualMellinConst p m v D L M c) =
      fun u ↦ ((ZLattice.covolume L : ℂ)⁻¹ * (-Complex.I) ^ harmonicDeg p m) •
        (weightedMellinKernel p m (-v) D⁻¹
            ((idealLattice K (FractionalIdeal.mk0 K J')).map (scaleTrace K r))
            (fun ξ ↦ cosetDualWeight L M c (ξ : mixedSpace K)) u -
          weightedMellinConst p m (-v) D⁻¹
            ((idealLattice K (FractionalIdeal.mk0 K J')).map (scaleTrace K r))
            (fun ξ ↦ cosetDualWeight L M c (ξ : mixedSpace K))) := by
    funext u
    rw [weightedDualMellinKernel_eq', weightedDualMellinConst_eq',
      weightedMellinKernel_congr_submodule hdual (cosetDualWeight L M c),
      weightedMellinConst_congr_submodule hdual (cosetDualWeight L M c), smul_eq_mul, mul_sub]
  rw [hfun, mellin_const_smul,
    mellin_weightedMellinKernel_map_sub_const p m (-m) (-v) (scaleTrace K r)
      (scaleTrace_injective hr.ne') (scaleTraceSq_pos hr) (harmonicPlaceDeg_neg p m)
      (harmonicPoly_scaleTrace p m r) (normAtPlace_scaleTrace_sq r) hnegv hD.inv J'
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      (fun ξ ↦ norm_cosetDualWeight_le' L M c ξ.1) (fun u x ↦ hc_unit u x) hs]
  simp only [smul_eq_mul, mapWeight_apply, dualTwist]
  ring

/-- The Euclidean dual of the lattice of a fractional ideal `I` is `scaleTrace K (1 / n)` of the
lattice of the integral ideal `J' = n · I^∨`. -/
theorem mixedDual_idealLattice_eq_map_scaleTrace {I Id : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    (hId : (Id : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 K)⁰ K))
    (J' : (Ideal (𝓞 K))⁰) {n : ℕ} (hn : n ≠ 0)
    (hJ' : ∀ y : K, y ∈ (Id : FractionalIdeal (𝓞 K)⁰ K) ↔
      ∃ b ∈ (J' : Ideal (𝓞 K)), (b : K) = (n : K) * y) :
    mixedDual K (idealLattice K I) =
      (idealLattice K (FractionalIdeal.mk0 K J')).map (scaleTrace K (n : ℝ)⁻¹) := by
  have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hsmul (y : K) : ((n : ℝ)⁻¹) • mixedEmbedding K ((n : K) * y) = mixedEmbedding K y := by
    have h1 : mixedEmbedding K ((n : K) * y) = (n : ℝ) • mixedEmbedding K y := by
      rw [← nsmul_eq_mul, map_nsmul, Nat.cast_smul_eq_nsmul]
    rw [h1, smul_smul, inv_mul_cancel₀ hnR, one_smul]
  rw [mixedDual_idealLattice hId]
  ext x
  simp only [Submodule.mem_map, mem_idealLattice, SetLike.mem_coe, LinearMap.coe_restrictScalars,
    LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv, scaleTrace_apply,
    FractionalIdeal.coe_mk0, FractionalIdeal.mem_coeIdeal]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨b, hb, hby⟩ := (hJ' y).mp hy
    refine ⟨mixedEmbedding K (b : K), ⟨b, ⟨b, hb, rfl⟩, rfl⟩, ?_⟩
    rw [← map_smul, hby, hsmul]
  · rintro ⟨_, ⟨_, ⟨b, hb, rfl⟩, rfl⟩, rfl⟩
    have hmem : (b : K) / (n : K) ∈ (Id : FractionalIdeal (𝓞 K)⁰ K) :=
      (hJ' _).mpr ⟨b, hb, by field_simp⟩
    refine ⟨mixedEmbedding K ((b : K) / (n : K)), ⟨_, hmem, rfl⟩, ?_⟩
    have e : (n : K) * ((b : K) / (n : K)) = (b : K) := by field_simp
    have h2 := hsmul ((b : K) / (n : K))
    rw [e] at h2
    rw [← map_smul]
    exact congrArg _ h2.symm

end

end ManinKP.Kai
