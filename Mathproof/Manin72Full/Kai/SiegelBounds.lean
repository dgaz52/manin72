module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.ConvexityBound
import all PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.ConvexityBound
public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.RayClassAnalytic
import all PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.RayClassAnalytic
public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.Analysis.Complex.Liouville

@[expose] public section

/-!
# K2: upper bounds for imprimitive Hecke `L`-functions near `s = 1`

For a nontrivial ray class character `χ` of modulus `𝔪` of a number field `K` we prove, with
constants depending only on `K` (and on the auxiliary parameter `δ`):

* `heckeLFunctionC_eq_prim_mul`: `L(χ, s) = L(χ*, s) · E(s)` globally (`χ*` primitive);
* `heckeLFunctionC_induced`: `L(χ↑𝔫, s) = L(χ, s) · E_𝔫(χ, s)` globally;
* `exists_imprim_convexity`: `‖L(χ, s)‖ ≪ N(𝔪)^{3/2} (|t| + 5)^n` on `Re s = 1/2` or `|t| ≥ 1`;
* `exists_interp_bound`: Hadamard three-lines on `1/2 ≤ Re s ≤ 1 + δ`;
* `exists_ball_bound`: `‖L(χ, s)‖ ≪ N(𝔪)^{3/2}` on `closedBall 2 (3/2)`;
* `exists_near_one_bounds`: `‖L(χ, 1)‖ ≪_δ N(𝔪)^{3δ}` and
  `‖L(χ, 1) - L(χ, β)‖ ≪_δ N(𝔪)^{9δ} (1 - β)` for `1 - δ ≤ β ≤ 1`.

Inputs: the PaperLib convexity bound `hecke_strip_convexity_of_tate` (Hecke–Tate), and Mathlib's
Hadamard three-lines theorem and Cauchy estimate.
-/

namespace ManinKP.Kai

open Complex Set Metric Filter Topology TauCeti TauCeti.GlobalNumberFields TauCeti.LFunctions
open PaperLib.LSeries
open scoped NumberField

variable {K : Type} [Field K] [NumberField K]

/-- `N(𝔪_f)` as a real number. -/
noncomputable abbrev mN (𝔪 : Modulus K) : ℝ := (Ideal.absNorm 𝔪.finitePart : ℝ)

theorem one_le_mN (𝔪 : Modulus K) : 1 ≤ mN 𝔪 :=
  Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp 𝔪.finitePart_ne_bot))

theorem mN_pos (𝔪 : Modulus K) : 0 < mN 𝔪 := zero_lt_one.trans_le (one_le_mN 𝔪)

/-- Two entire functions agreeing on `Re s > 1` are equal. -/
theorem eq_of_eq_on_re_gt_one {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (h : ∀ s : ℂ, 1 < s.re → f s = g s) : f = g := by
  have hU : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  funext s
  exact (hf.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_eventuallyEq
    (hg.differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ (mem_univ (2 : ℂ))
    (Filter.eventually_of_mem hU fun z hz ↦ h z hz) (mem_univ s)

/-- Globally, an imprimitive `L`-function is the primitive one times the Euler correction. -/
theorem heckeLFunctionC_eq_prim_mul {𝔪 : Modulus K} (χ : RayClassCharacter 𝔪) (hχ : χ ≠ 1)
    (s : ℂ) :
    heckeLFunctionC χ s = heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character s *
      (PrimitiveRayClassCharacter.of χ).character.eulerCorrection 𝔪 s := by
  have hprim_ne : (PrimitiveRayClassCharacter.of χ).character ≠ 1 := fun h1 ↦
    hχ (by rw [← PrimitiveRayClassCharacter.induced_character_of χ, h1, map_one])
  have hprim_diff :
      Differentiable ℂ (heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character) := by
    rw [← rayClassLFunctionData_lFunction_eq_heckeLFunctionC]
    exact differentiable_rayClassLFunctionData_lFunction hprim_ne
  have hg_diff : Differentiable ℂ fun z ↦
      heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character z *
        (PrimitiveRayClassCharacter.of χ).character.eulerCorrection 𝔪 z :=
    hprim_diff.mul ((PrimitiveRayClassCharacter.of χ).character.differentiable_eulerCorrection 𝔪)
  exact (((meromorphicNFOn_heckeLFunctionC χ
        (Set.mem_univ s)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
      (hg_diff.analyticAt s).meromorphicNFAt).mp
      (heckeLFunctionC_eventuallyEq_primitive χ s)).eq_of_nhds

theorem induced_ne_one {𝔪 𝔫 : Modulus K} (h : 𝔪 ∣ 𝔫) {χ : RayClassCharacter 𝔪} (hχ : χ ≠ 1) :
    χ.induced h ≠ 1 := fun h1 ↦
  hχ (RayClassCharacter.induced_injective h (by rw [h1, map_one]))

/-- Globally, `L(χ↑𝔫, s) = L(χ, s) · E_𝔫(χ, s)`. -/
theorem heckeLFunctionC_induced {𝔪 𝔫 : Modulus K} (h : 𝔪 ∣ 𝔫) (χ : RayClassCharacter 𝔪)
    (hχ : χ ≠ 1) (s : ℂ) :
    heckeLFunctionC (χ.induced h) s = heckeLFunctionC χ s * χ.eulerCorrection 𝔫 s := by
  have key := eq_of_eq_on_re_gt_one (differentiable_heckeLFunctionC (induced_ne_one h hχ))
    ((differentiable_heckeLFunctionC hχ).mul (χ.differentiable_eulerCorrection 𝔫))
    (fun z hz ↦ by
      show heckeLFunctionC (χ.induced h) z = heckeLFunctionC χ z * χ.eulerCorrection 𝔫 z
      rw [heckeLFunctionC_eq_LSeries _ hz, heckeLFunctionC_eq_LSeries _ hz,
        RayClassCharacter.LSeries_induced h χ hz])
  exact congrFun key s

/-- Euler corrections are bounded by `N(𝔪)` on `Re s ≥ 0`. -/
theorem norm_eulerCorrection_le {𝔪' : Modulus K} (ψ : RayClassCharacter 𝔪') (𝔪 : Modulus K)
    {s : ℂ} (hs : 0 ≤ s.re) : ‖ψ.eulerCorrection 𝔪 s‖ ≤ mN 𝔪 := by
  rw [ψ.eulerCorrection_eq_prod_support, norm_prod]
  have hsupp : ∏ v ∈ 𝔪.support, Ideal.absNorm v.asIdeal ≤ Ideal.absNorm 𝔪.finitePart := by
    have hfin : 𝔪.finitePart = ∏ᶠ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
        v.asIdeal ^ multiplicity v.asIdeal 𝔪.finitePart :=
      (Ideal.finprod_heightOneSpectrum_pow_multiplicity 𝔪.finitePart_ne_bot).symm
    have hs' : Function.mulSupport (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) ↦
        v.asIdeal ^ multiplicity v.asIdeal 𝔪.finitePart) ⊆ (𝔪.support : Set _) := by
      intro v hv
      rw [Function.mem_mulSupport] at hv
      rw [Finset.mem_coe, Modulus.mem_support_iff_exponent_ne_zero,
        Modulus.exponent_eq_multiplicity]
      exact fun h0 ↦ hv (by rw [h0, pow_zero])
    rw [finprod_eq_prod_of_mulSupport_subset _ hs'] at hfin
    have hnorm : Ideal.absNorm 𝔪.finitePart =
        ∏ v ∈ 𝔪.support, Ideal.absNorm v.asIdeal ^ 𝔪.exponent v := by
      rw [hfin, map_prod]
      exact Finset.prod_congr rfl fun v _ ↦ by
        rw [map_pow, Modulus.exponent_eq_multiplicity]
    rw [hnorm]
    gcongr with v hv
    exact le_self_pow₀ (Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot))
      (Nat.pos_iff_ne_zero.mp (Modulus.exponent_pos_of_mem_support hv))
  have hterm (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
      ‖1 - ψ.toMultiplicativeIdealWeight v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ ≤
        (Ideal.absNorm v.asIdeal : ℝ) := by
    have h2 : (2 : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ) := TauCeti.two_le_absNorm_asIdeal_real v
    have hpow : ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ ≤ 1 := by
      rw [Complex.cpow_neg, norm_inv, Complex.norm_natCast_cpow_of_pos
        (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot))]
      exact (inv_le_one₀ (Real.rpow_pos_of_pos (by linarith) _)).mpr
        (Real.one_le_rpow (by linarith) hs)
    have hw1 : ‖ψ.toMultiplicativeIdealWeight v.asIdeal‖ ≤ 1 := by
      simpa using ψ.toUnitaryIdealWeight.norm_le_one v.asIdeal
    calc ‖1 - ψ.toMultiplicativeIdealWeight v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖
        ≤ 1 + ‖ψ.toMultiplicativeIdealWeight v.asIdeal‖ *
            ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ :=
          (norm_sub_le (1 : ℂ) _).trans (by rw [norm_one, norm_mul])
      _ ≤ 1 + 1 * 1 := by gcongr
      _ ≤ (Ideal.absNorm v.asIdeal : ℝ) := by linarith
  refine (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun v _ ↦ hterm v)).trans ?_
  rw [← Nat.cast_prod]; exact_mod_cast hsupp

/-- At `s = 1` the Euler correction of the trivial character has norm at most `1`. -/
theorem norm_eulerCorrection_one_one_le (𝔪 : Modulus K) :
    ‖(1 : RayClassCharacter (Modulus.one K)).eulerCorrection 𝔪 1‖ ≤ 1 := by
  rw [RayClassCharacter.eulerCorrection_one, norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun v _ ↦ ?_
  have h2 : (2 : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ) := TauCeti.two_le_absNorm_asIdeal_real v
  have heq : (1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ) ^ (-(1 : ℂ)) =
      ((1 - (Ideal.absNorm v.asIdeal : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [Complex.cpow_neg_one]; push_cast; ring
  have hinv : (Ideal.absNorm v.asIdeal : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hinv0 : 0 ≤ (Ideal.absNorm v.asIdeal : ℝ)⁻¹ := by positivity
  rw [heq, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  linarith

theorem absNorm_conductor_le {𝔪 : Modulus K} (χ : RayClassCharacter 𝔪) :
    (Ideal.absNorm (PrimitiveRayClassCharacter.of χ).conductor.finitePart : ℝ) ≤ mN 𝔪 := by
  have hdvd : (PrimitiveRayClassCharacter.of χ).conductor.finitePart ∣ 𝔪.finitePart :=
    (Modulus.dvd_iff.mp (PrimitiveRayClassCharacter.conductor_of_dvd χ)).1
  have hpos : 0 < Ideal.absNorm 𝔪.finitePart :=
    Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp 𝔪.finitePart_ne_bot)
  exact_mod_cast Nat.le_of_dvd hpos (map_dvd Ideal.absNorm hdvd)

/-- PaperLib's convexity bound for primitive characters, with the Hecke–Tate specification of
`rayClassLFunctionData` discharged. -/
theorem exists_prim_convexity (K : Type) [Field K] [NumberField K] :
    ∃ A > (0 : ℝ), ∀ (ψ : PrimitiveRayClassCharacter K) (s : ℂ), 1 / 2 ≤ s.re →
      (s.re = 1 / 2 ∨ 1 ≤ |s.im|) →
      ‖heckeLFunctionC ψ.character s‖ ≤
        A * (Ideal.absNorm ψ.conductor.finitePart : ℝ) ^ (1 / 2 : ℝ) *
          (|s.im| + 5) ^ Module.finrank ℚ K := by
  obtain ⟨C₁, hC₁, hdir⟩ := norm_LSeries_unitary_le_exp_finrank
  have hD : (0 : ℝ) < ((NumberField.discr K).natAbs : ℝ) := by
    exact_mod_cast Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)
  have hD2 := Real.rpow_pos_of_pos hD (1 / 2 : ℝ)
  refine ⟨7 * ((NumberField.discr K).natAbs : ℝ) ^ (1 / 2 : ℝ) *
    (3 * Real.exp C₁) ^ Module.finrank ℚ K, by positivity, fun ψ s hs hav ↦ ?_⟩
  have hc := hecke_strip_convexity_of_tate (ψ := ψ) (d := rayClassLFunctionData ψ)
    ⟨rayClassLFunctionData_degree ψ, rayClassLFunctionData_conductor ψ,
      rayClassLFunctionData_coeff ψ,
      (by
        intro μ hμ
        rw [rayClassLFunctionData_gammaR] at hμ
        rcases Multiset.mem_add.mp hμ with h | h
        · exact Or.inl (Multiset.eq_of_mem_replicate h)
        · exact Or.inr (Multiset.eq_of_mem_replicate h)),
      (by
        intro ν hν
        rw [rayClassLFunctionData_gammaC] at hν
        exact Multiset.eq_of_mem_replicate hν),
      fun hne ↦ by simp [(primitive_character_eq_one_iff ψ).not.mp hne],
      fun heq ↦ by simp [(primitive_character_eq_one_iff ψ).mp heq],
      rayClassLFunctionData_hasDirichletAgreement ψ,
      rayClassLFunctionData_hasMeromorphicContinuation ψ,
      rayClassLFunctionData_hasFunctionalEquation ψ,
      rayClassLFunctionData_isFiniteOrder ψ,
      fun hne ↦ differentiable_rayClassLFunctionData_lFunction hne,
      fun heq z hz ↦ by
        have h1 : ψ = 1 := (primitive_character_eq_one_iff ψ).mp heq
        subst h1
        exact analyticAt_rayClassLFunctionData_lFunction_one hz⟩
    hC₁ (fun w _ hs ↦ hdir K w hs)
  have hb := hc.2.2 s hs hav
  rw [hc.1, rayClassLFunctionData_conductor, Nat.cast_mul,
    Real.mul_rpow (by positivity) (by positivity)] at hb
  calc ‖heckeLFunctionC ψ.character s‖ ≤ _ := hb
    _ = _ := by ring

/-- Convexity bound for imprimitive characters, in terms of the modulus. -/
theorem exists_imprim_convexity (K : Type) [Field K] [NumberField K] :
    ∃ A > (0 : ℝ), ∀ (𝔪 : Modulus K) (χ : RayClassCharacter 𝔪), χ ≠ 1 → ∀ s : ℂ,
      1 / 2 ≤ s.re → (s.re = 1 / 2 ∨ 1 ≤ |s.im|) →
      ‖heckeLFunctionC χ s‖ ≤ A * mN 𝔪 ^ (3 / 2 : ℝ) * (|s.im| + 5) ^ Module.finrank ℚ K := by
  obtain ⟨A, hA, hconv⟩ := exists_prim_convexity K
  refine ⟨A, hA, fun 𝔪 χ hχ s hs hav ↦ ?_⟩
  rw [heckeLFunctionC_eq_prim_mul χ hχ, norm_mul]
  have h1 := hconv (PrimitiveRayClassCharacter.of χ) s hs hav
  have h2 := norm_eulerCorrection_le (PrimitiveRayClassCharacter.of χ).character 𝔪
    (s := s) (by linarith)
  have hc : (Ideal.absNorm (PrimitiveRayClassCharacter.of χ).conductor.finitePart : ℝ) ^
      (1 / 2 : ℝ) ≤ mN 𝔪 ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (absNorm_conductor_le χ) (by norm_num)
  have h32 : mN 𝔪 ^ (3 / 2 : ℝ) = mN 𝔪 ^ (1 / 2 : ℝ) * mN 𝔪 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add (mN_pos 𝔪), Real.rpow_one]
  rw [h32]
  calc _ ≤ (A * (Ideal.absNorm (PrimitiveRayClassCharacter.of χ).conductor.finitePart : ℝ) ^
          (1 / 2 : ℝ) * (|s.im| + 5) ^ Module.finrank ℚ K) * mN 𝔪 :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ ≤ (A * mN 𝔪 ^ (1 / 2 : ℝ) * (|s.im| + 5) ^ Module.finrank ℚ K) * mN 𝔪 := by gcongr
    _ = _ := by ring

/-- `ζ_K` majorant: `∑ ‖a_m‖ m^{-σ}` for the coefficients of `ζ_K`. -/
noncomputable def Zb (K : Type) [Field K] [NumberField K] (σ : ℝ) : ℝ :=
  ∑' m : ℕ, ‖LSeries.term (normCoeff K (1 : IdealArithmeticFunction K)) (σ : ℂ) m‖

theorem Zb_nonneg (σ : ℝ) : 0 ≤ Zb K σ := tsum_nonneg fun _ ↦ norm_nonneg _

theorem norm_heckeLFunctionC_le_Zb {𝔪 : Modulus K} (χ : RayClassCharacter 𝔪) {s : ℂ}
    (hs : 1 < s.re) : ‖heckeLFunctionC χ s‖ ≤ Zb K s.re := by
  rw [heckeLFunctionC_eq_LSeries χ hs]
  have hsum : LSeriesSummable (normCoeff K (1 : IdealArithmeticFunction K)) (s.re : ℂ) :=
    (LSeriesSummable_normCoeff_one_iff K).mpr (by simpa using hs)
  have hterm (m : ℕ) :
      ‖LSeries.term (normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction) s m‖ ≤
        ‖LSeries.term (normCoeff K (1 : IdealArithmeticFunction K)) (s.re : ℂ) m‖ := by
    rcases eq_or_ne m 0 with rfl | hm
    · simp [LSeries.term]
    · rw [LSeries.term_of_ne_zero hm, LSeries.term_of_ne_zero hm, norm_div, norm_div,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hm),
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hm), Complex.ofReal_re]
      exact div_le_div_of_nonneg_right
        (UnitaryIdealWeight.norm_normCoeff_le_norm_normCoeff_one K _ m) (by positivity)
  have hχsum : Summable fun m ↦
      ‖LSeries.term (normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction) s m‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hsum.norm
  calc ‖LSeries (normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction) s‖
      ≤ ∑' m, ‖LSeries.term (normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction) s m‖ :=
        norm_tsum_le_tsum_norm hχsum
    _ ≤ Zb K s.re := hχsum.tsum_le_tsum hterm hsum.norm

theorem rpow_le_max_one {x t : ℝ} (hx : 0 ≤ x) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    x ^ t ≤ max x 1 := by
  rcases le_or_gt x 1 with h | h
  · exact (Real.rpow_le_one hx h ht0).trans (le_max_right _ _)
  · calc x ^ t ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h.le ht1
      _ = x := Real.rpow_one x
      _ ≤ max x 1 := le_max_left _ _

/-- **Three-lines bound** on `1/2 ≤ Re z ≤ 1 + δ`. -/
theorem exists_interp_bound (K : Type) [Field K] [NumberField K] {δ : ℝ} (hδ : 0 < δ) :
    ∃ M ≥ (1 : ℝ), ∀ (𝔪 : Modulus K) (χ : RayClassCharacter 𝔪), χ ≠ 1 →
      ∀ z : ℂ, 1 / 2 ≤ z.re → z.re ≤ 1 + δ →
      ‖heckeLFunctionC χ z‖ ≤ M * ‖z + 6‖ ^ Module.finrank ℚ K *
        mN 𝔪 ^ ((3 / 2 : ℝ) * (1 - (z.re - 1 / 2) / (1 + δ - 1 / 2))) := by
  obtain ⟨A, hA, hconv⟩ := exists_imprim_convexity K
  set n := Module.finrank ℚ K
  set a0 : ℝ := A * 2 ^ n
  set b : ℝ := Zb K (1 + δ)
  have hb0 : 0 ≤ b := Zb_nonneg _
  refine ⟨max a0 1 * max b 1, one_le_mul_of_one_le_of_one_le (le_max_right _ _)
    (le_max_right _ _), fun 𝔪 χ hχ z hz1 hz2 ↦ ?_⟩
  set N := mN 𝔪
  have hN1 : 1 ≤ N := one_le_mN 𝔪
  set g : ℂ → ℂ := fun w ↦ heckeLFunctionC χ w / (w + 6) ^ n
  have hL := differentiable_heckeLFunctionC hχ
  have hre6 : ∀ w : ℂ, (w + 6).re = w.re + 6 := fun w ↦ by simp
  have him6 : ∀ w : ℂ, (w + 6).im = w.im := fun w ↦ by simp
  have hne : ∀ w : ℂ, -6 < w.re → (w + 6) ^ n ≠ 0 := fun w hw ↦
    pow_ne_zero _ (fun h ↦ by have := congrArg Complex.re h; rw [hre6] at this; simp at this; linarith)
  have hgdiff : DifferentiableOn ℂ g {w | -6 < w.re} := fun w hw ↦
    ((hL w).div ((differentiableAt_id.add (differentiableAt_const _)).pow n)
      (hne w hw)).differentiableWithinAt
  have hnorm6 : ∀ w : ℂ, 1 / 2 ≤ w.re → w.re + 6 ≤ ‖w + 6‖ := fun w hw ↦ by
    have := Complex.re_le_norm (w + 6); rwa [hre6] at this
  have hpoly : ∀ w : ℂ, 1 / 2 ≤ w.re → (|w.im| + 5) ^ n ≤ 2 ^ n * ‖w + 6‖ ^ n := by
    intro w hw
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    have h1 : |w.im| ≤ ‖w + 6‖ := by
      have := Complex.abs_im_le_norm (w + 6); rwa [him6] at this
    have h2 := hnorm6 w hw
    linarith
  have hga : ∀ w : ℂ, 1 / 2 ≤ w.re → (w.re = 1 / 2 ∨ 1 ≤ |w.im|) →
      ‖g w‖ ≤ a0 * N ^ (3 / 2 : ℝ) := by
    intro w hw hav
    have hpos : 0 < ‖w + 6‖ ^ n := pow_pos ((by linarith : (0 : ℝ) < w.re + 6).trans_le
      (hnorm6 w hw)) n
    simp only [g]
    rw [norm_div, norm_pow, div_le_iff₀ hpos]
    calc ‖heckeLFunctionC χ w‖ ≤ A * N ^ (3 / 2 : ℝ) * (|w.im| + 5) ^ n := hconv 𝔪 χ hχ w hw hav
      _ ≤ A * N ^ (3 / 2 : ℝ) * (2 ^ n * ‖w + 6‖ ^ n) := by gcongr; exact hpoly w hw
      _ = a0 * N ^ (3 / 2 : ℝ) * ‖w + 6‖ ^ n := by simp only [a0]; ring
  have hgb : ∀ w ∈ re ⁻¹' {1 + δ}, ‖g w‖ ≤ b := by
    intro w hw
    have hw' : w.re = 1 + δ := hw
    have h1 : 1 ≤ ‖w + 6‖ := by have := hnorm6 w (by linarith); linarith
    have hpos : 0 < ‖w + 6‖ ^ n := pow_pos (by linarith) n
    simp only [g]
    rw [norm_div, norm_pow, div_le_iff₀ hpos]
    calc ‖heckeLFunctionC χ w‖ ≤ Zb K w.re := norm_heckeLFunctionC_le_Zb χ (by linarith)
      _ = b * 1 := by rw [hw', mul_one]
      _ ≤ b * ‖w + 6‖ ^ n := by gcongr; exact one_le_pow₀ h1
  -- boundedness on the closed strip
  have hR : IsCompact (Icc (1 / 2 : ℝ) (1 + δ) ×ℂ Icc (-1 : ℝ) 1) :=
    isCompact_Icc.reProdIm isCompact_Icc
  have hRsub : Icc (1 / 2 : ℝ) (1 + δ) ×ℂ Icc (-1 : ℝ) 1 ⊆ {w : ℂ | -6 < w.re} := by
    intro w hw
    have := (Complex.mem_reProdIm.mp hw).1.1
    show -6 < w.re
    linarith
  obtain ⟨C, hC⟩ := hR.exists_bound_of_continuousOn (hgdiff.mono hRsub).continuousOn
  have hbdd : BddAbove ((norm ∘ g) '' HadamardThreeLines.verticalClosedStrip (1 / 2) (1 + δ)) := by
    refine ⟨max C (a0 * N ^ (3 / 2 : ℝ)), ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    have hw' : w.re ∈ Icc (1 / 2 : ℝ) (1 + δ) := hw
    by_cases him : 1 ≤ |w.im|
    · exact (hga w hw'.1 (Or.inr him)).trans (le_max_right _ _)
    · push Not at him
      have hmem : w ∈ Icc (1 / 2 : ℝ) (1 + δ) ×ℂ Icc (-1 : ℝ) 1 :=
        Complex.mem_reProdIm.mpr ⟨hw', (abs_le.mp him.le)⟩
      exact (hC w hmem).trans (le_max_left _ _)
  have hsub : closure (HadamardThreeLines.verticalStrip (1 / 2) (1 + δ)) ⊆ {w : ℂ | -6 < w.re} := by
    refine (closure_minimal (s := HadamardThreeLines.verticalStrip (1 / 2) (1 + δ))
      (t := HadamardThreeLines.verticalClosedStrip (1 / 2) (1 + δ))
      (fun w hw ↦ ?_) (isClosed_Icc.preimage Complex.continuous_re)).trans ?_
    · have hw' : w.re ∈ Ioo (1 / 2 : ℝ) (1 + δ) := hw
      exact ⟨hw'.1.le, hw'.2.le⟩
    · intro w hw
      have hw' : w.re ∈ Icc (1 / 2 : ℝ) (1 + δ) := hw
      show -6 < w.re
      linarith [hw'.1]
  have hdc : DiffContOnCl ℂ g (HadamardThreeLines.verticalStrip (1 / 2) (1 + δ)) :=
    (hgdiff.mono hsub).diffContOnCl
  have h3 := HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip' (f := g) (z := z)
    (a := a0 * N ^ (3 / 2 : ℝ)) (b := b) (by linarith : (1 / 2 : ℝ) < 1 + δ)
    (show z.re ∈ Icc (1 / 2 : ℝ) (1 + δ) from ⟨hz1, hz2⟩) hdc hbdd
    (fun w hw ↦ hga w (le_of_eq (hw : w.re = 1 / 2).symm) (Or.inl hw)) hgb
  set θ : ℝ := (z.re - 1 / 2) / (1 + δ - 1 / 2)
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
  have hθ1 : θ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have ha0 : 0 ≤ a0 := by positivity
  have hsplit : (a0 * N ^ (3 / 2 : ℝ)) ^ (1 - θ) =
      a0 ^ (1 - θ) * N ^ ((3 / 2 : ℝ) * (1 - θ)) := by
    rw [Real.mul_rpow ha0 (by positivity), ← Real.rpow_mul (by linarith)]
  rw [hsplit] at h3
  have hgz : ‖g z‖ ≤ max a0 1 * max b 1 * N ^ ((3 / 2 : ℝ) * (1 - θ)) := by
    refine h3.trans ?_
    have e1 := rpow_le_max_one ha0 (by linarith) (by linarith : 1 - θ ≤ 1)
    have e2 := rpow_le_max_one hb0 hθ0 hθ1
    calc a0 ^ (1 - θ) * N ^ ((3 / 2 : ℝ) * (1 - θ)) * b ^ θ
        ≤ max a0 1 * N ^ ((3 / 2 : ℝ) * (1 - θ)) * max b 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right e1 (by positivity)) e2 (by positivity)
            (by positivity)
      _ = _ := by ring
  have hz6 : (z + 6) ^ n ≠ 0 := hne z (by linarith)
  have hLz : heckeLFunctionC χ z = g z * (z + 6) ^ n := by
    simp only [g]; rw [div_mul_cancel₀ _ hz6]
  rw [hLz, norm_mul, norm_pow]
  calc ‖g z‖ * ‖z + 6‖ ^ n
      ≤ (max a0 1 * max b 1 * N ^ ((3 / 2 : ℝ) * (1 - θ))) * ‖z + 6‖ ^ n :=
        mul_le_mul_of_nonneg_right hgz (by positivity)
    _ = _ := by ring

/-- Exponent bookkeeping: `(3/2)(1 - (r - 1/2)/(1/2 + δ)) ≤ 3 (1 + δ - r)` for `r ≤ 1 + δ`. -/
theorem expo_le {δ r : ℝ} (hδ : 0 < δ) (hr : r ≤ 1 + δ) :
    (3 / 2 : ℝ) * (1 - (r - 1 / 2) / (1 + δ - 1 / 2)) ≤ 3 * (1 + δ - r) := by
  have hden : 0 < 1 + δ - 1 / 2 := by linarith
  have heq : 1 - (r - 1 / 2) / (1 + δ - 1 / 2) = (1 + δ - r) / (1 + δ - 1 / 2) := by
    rw [eq_div_iff hden.ne', sub_mul, div_mul_cancel₀ _ hden.ne']; ring
  rw [heq, mul_div_assoc']
  rw [div_le_iff₀ hden]
  nlinarith

/-- `‖L(χ, s)‖ ≪ N(𝔪)^{3/2}` on `closedBall 2 (3/2)`. -/
theorem exists_ball_bound (K : Type) [Field K] [NumberField K] :
    ∃ M ≥ (1 : ℝ), ∀ (𝔪 : Modulus K) (χ : RayClassCharacter 𝔪), χ ≠ 1 →
      ∀ s ∈ closedBall (2 : ℂ) (3 / 2), ‖heckeLFunctionC χ s‖ ≤ M * mN 𝔪 ^ (3 / 2 : ℝ) := by
  obtain ⟨M0, hM0, hint⟩ := exists_interp_bound K (δ := 1 / 2) (by norm_num)
  obtain ⟨C₁, _, hdir⟩ := norm_LSeries_unitary_le_exp_finrank
  set n := Module.finrank ℚ K
  refine ⟨max (M0 * 10 ^ n) (Real.exp (C₁ * n)), le_max_of_le_left
    (one_le_mul_of_one_le_of_one_le hM0 (one_le_pow₀ (by norm_num))), fun 𝔪 χ hχ s hs ↦ ?_⟩
  have hN1 : 1 ≤ mN 𝔪 := one_le_mN 𝔪
  have hN32 : 1 ≤ mN 𝔪 ^ (3 / 2 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
  have hds : ‖s - 2‖ ≤ 3 / 2 := by rw [← dist_eq_norm]; exact mem_closedBall.mp hs
  have hre : |(s - 2).re| ≤ 3 / 2 := (Complex.abs_re_le_norm _).trans hds
  rw [Complex.sub_re, abs_le] at hre
  have hre2 : (2 : ℂ).re = 2 := by norm_num
  rw [hre2] at hre
  by_cases h32 : s.re ≤ 3 / 2
  · have hb := hint 𝔪 χ hχ s (by linarith) (by linarith)
    have hs6 : ‖s + 6‖ ≤ 10 := by
      calc ‖s + 6‖ = ‖(s - 2) + 8‖ := by ring_nf
        _ ≤ ‖s - 2‖ + ‖(8 : ℂ)‖ := norm_add_le _ _
        _ ≤ 3 / 2 + 8 := by gcongr; norm_num
        _ ≤ 10 := by norm_num
    have hexp : mN 𝔪 ^ ((3 / 2 : ℝ) * (1 - (s.re - 1 / 2) / (1 + 1 / 2 - 1 / 2))) ≤
        mN 𝔪 ^ (3 / 2 : ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_le hN1
      have : 0 ≤ (s.re - 1 / 2) / (1 + 1 / 2 - 1 / 2) := div_nonneg (by linarith) (by norm_num)
      nlinarith
    calc ‖heckeLFunctionC χ s‖ ≤ M0 * ‖s + 6‖ ^ n *
          mN 𝔪 ^ ((3 / 2 : ℝ) * (1 - (s.re - 1 / 2) / (1 + 1 / 2 - 1 / 2))) := hb
      _ ≤ M0 * 10 ^ n * mN 𝔪 ^ (3 / 2 : ℝ) := by
          gcongr
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · push Not at h32
    rw [heckeLFunctionC_eq_LSeries χ (by linarith)]
    calc _ ≤ Real.exp (C₁ * n) := hdir K χ.toUnitaryIdealWeight h32.le
      _ ≤ max (M0 * 10 ^ n) (Real.exp (C₁ * n)) := le_max_right _ _
      _ = max (M0 * 10 ^ n) (Real.exp (C₁ * n)) * 1 := (mul_one _).symm
      _ ≤ _ := by gcongr

/-- Near `s = 1`: `‖L(χ, 1)‖ ≪_δ N^{3δ}` and `‖L(χ, 1) - L(χ, β)‖ ≪_δ N^{9δ} (1 - β)`. -/
theorem exists_near_one_bounds (K : Type) [Field K] [NumberField K] {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ ≤ 1 / 4) :
    ∃ M ≥ (1 : ℝ), ∀ (𝔪 : Modulus K) (χ : RayClassCharacter 𝔪), χ ≠ 1 →
      ‖heckeLFunctionC χ 1‖ ≤ M * mN 𝔪 ^ (3 * δ) ∧
      ∀ β : ℝ, 1 - δ ≤ β → β ≤ 1 →
        ‖heckeLFunctionC χ 1 - heckeLFunctionC χ β‖ ≤ M * mN 𝔪 ^ (9 * δ) * (1 - β) := by
  obtain ⟨M0, hM0, hint⟩ := exists_interp_bound K hδ
  set n := Module.finrank ℚ K
  set Cd : ℝ := M0 * 9 ^ n * (2 / δ)
  have hCd : 1 ≤ Cd := by
    have h1 : 1 ≤ M0 * 9 ^ n := one_le_mul_of_one_le_of_one_le hM0 (one_le_pow₀ (by norm_num))
    have h2 : 1 ≤ 2 / δ := by rw [le_div_iff₀ hδ]; linarith
    exact one_le_mul_of_one_le_of_one_le h1 h2
  refine ⟨max (M0 * 7 ^ n) Cd, le_max_of_le_right hCd, fun 𝔪 χ hχ ↦ ⟨?_, ?_⟩⟩
  · have hN1 : 1 ≤ mN 𝔪 := one_le_mN 𝔪
    have hb := hint 𝔪 χ hχ 1 (by norm_num) (by norm_num; linarith)
    have hexp := expo_le hδ (r := (1 : ℂ).re) (by norm_num; linarith)
    rw [Complex.one_re] at hexp hb
    have h7 : ‖(1 : ℂ) + 6‖ = 7 := by norm_num
    rw [h7] at hb
    calc _ ≤ _ := hb
      _ ≤ M0 * 7 ^ n * mN 𝔪 ^ (3 * δ) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · intro β hβ1 hβ2
    have hN1 : 1 ≤ mN 𝔪 := one_le_mN 𝔪
    have hL := differentiable_heckeLFunctionC hχ
    -- Cauchy estimate on circles of radius δ/2 about points of `[1 - δ, 1]`
    have hderiv : ∀ z : ℂ, z.im = 0 → 1 - δ ≤ z.re → z.re ≤ 1 →
        ‖deriv (heckeLFunctionC χ) z‖ ≤ Cd * mN 𝔪 ^ (9 * δ) := by
      intro z hzi hz1 hz2
      have hR : (0 : ℝ) < δ / 2 := by linarith
      have hbd : ∀ w ∈ sphere z (δ / 2), ‖heckeLFunctionC χ w‖ ≤
          M0 * 9 ^ n * mN 𝔪 ^ (9 * δ) := by
        intro w hw
        have hwz : ‖w - z‖ = δ / 2 := by rw [← dist_eq_norm]; exact mem_sphere.mp hw
        have hre : |(w - z).re| ≤ δ / 2 := (Complex.abs_re_le_norm _).trans hwz.le
        rw [Complex.sub_re, abs_le] at hre
        obtain ⟨hre1, hre2⟩ := hre
        have hw1 : 1 / 2 ≤ w.re := by linarith
        have hw2 : w.re ≤ 1 + δ := by linarith
        have hz : ‖z‖ ≤ 1 := by
          have : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [hzi])
          rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
          constructor <;> linarith
        have hw6 : ‖w + 6‖ ≤ 9 := by
          calc ‖w + 6‖ = ‖(w - z) + (z + 6)‖ := by ring_nf
            _ ≤ ‖w - z‖ + (‖z‖ + ‖(6 : ℂ)‖) := (norm_add_le _ _).trans
                (add_le_add le_rfl (norm_add_le _ _))
            _ ≤ δ / 2 + (1 + 6) := by rw [hwz]; gcongr; norm_num
            _ ≤ 9 := by linarith
        have hexp := expo_le hδ hw2
        calc ‖heckeLFunctionC χ w‖ ≤ M0 * ‖w + 6‖ ^ n *
              mN 𝔪 ^ ((3 / 2 : ℝ) * (1 - (w.re - 1 / 2) / (1 + δ - 1 / 2))) :=
              hint 𝔪 χ hχ w hw1 hw2
          _ ≤ M0 * 9 ^ n * mN 𝔪 ^ (9 * δ) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw6 n)
                (by linarith)) (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
                (by positivity) (by positivity)
      have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR
        (hL.diffContOnCl) hbd
      calc _ ≤ _ := hc
        _ = Cd * mN 𝔪 ^ (9 * δ) := by simp only [Cd]; field_simp
    have hseg : ∀ x ∈ segment ℝ (β : ℂ) 1, x.im = 0 ∧ 1 - δ ≤ x.re ∧ x.re ≤ 1 := by
      rintro x ⟨a, b, ha, hb, hab, rfl⟩
      simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]
      refine ⟨by ring, ?_, ?_⟩ <;> nlinarith
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := heckeLFunctionC χ)
      (s := segment ℝ (β : ℂ) 1) (x := (β : ℂ)) (y := 1) (C := Cd * mN 𝔪 ^ (9 * δ))
      (fun x _ ↦ hL x) (fun x hx ↦ hderiv x (hseg x hx).1 (hseg x hx).2.1 (hseg x hx).2.2)
      (convex_segment _ _) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    have hnb : ‖(1 : ℂ) - β‖ = 1 - β := by
      rw [show (1 : ℂ) - β = ((1 - β : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
    rw [hnb] at hmvt
    calc _ ≤ _ := hmvt
      _ ≤ max (M0 * 7 ^ n) Cd * mN 𝔪 ^ (9 * δ) * (1 - β) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by linarith)

end ManinKP.Kai
