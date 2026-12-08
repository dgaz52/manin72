module

public import Mathproof.Manin72Full.Kai.HeckeBridgeLIdele

import all TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.FiniteComponent
import all TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.InfinityType
import all TauCeti.RingTheory.DedekindDomain.Ideal.Basic
import all TauCeti.RingTheory.DedekindDomain.Ideal.Away
@[expose] public section

/-! # F3 bridge to L-functions, part 5: the Hecke character as a definition, and its infinity type

* `GrossenChar.heckeChar ψ hinf : HeckeCharacter K` (a choice of the character whose existence is
  `GrossenChar.exists_heckeCharacter`; it is in fact unique, being determined on the ideles
  congruent to one and on `K^×`).
* `shift_heckeChar`, `unitaryWeight_eq_restrictAway`, `unitaryHeckeWeight_heckeChar_apply`.
* The archimedean components are `λ_T⁻¹`: `coe_infiniteComponent_heckeChar`, hence
  `infinityType_heckeChar`, and the PaperLib parameters `heckeRealParity`, `heckeComplexFreq`,
  `heckeAvgImShift`, `heckeImagExp` in terms of `T`.
* `heckeChar_ne_normPow`: `ψ.heckeChar ≠ ‖·‖^{it}` unless `ψ = N^{-it}` on ideals prime to `𝔪`.
-/

namespace ManinKP.Kai

open TauCeti TauCeti.GlobalNumberFields TauCeti.LFunctions NumberField NumberField.InfinitePlace
  NumberField.InfinitePlace.Completion
  IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsDedekindDomain.FiniteAdeleRing
open scoped NumberField nonZeroDivisors

/-! ### Two computations with `locFun` -/

theorem locFun_radial_inv (t : ℝ) {r : ℝ} (hr : 0 < r) :
    (Complex.exp (Complex.I * ((t * Real.log r : ℝ) : ℂ)))⁻¹ =
      ((r : ℝ) : ℂ) ^ (-(Complex.I * (t : ℂ))) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'),
    ← Complex.ofReal_log hr.le, ← Complex.exp_neg]
  congr 1
  push_cast
  ring

theorem locFun_inv_real (k : ℤ) (t : ℝ) {x : ℝ} (hx : x ≠ 0) :
    (locFun k t (x : ℂ))⁻¹ =
      ((|x| : ℝ) : ℂ) ^ (-(Complex.I * (t : ℂ))) *
        (SignType.sign x : ℂ) ^ ((k : ZMod 2)).val := by
  have habs : 0 < |x| := abs_pos.mpr hx
  have hnorm : ‖(x : ℂ)‖ = |x| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have hang : (((x : ℂ) / ((|x| : ℝ) : ℂ)) ^ k)⁻¹ =
      (SignType.sign x : ℂ) ^ ((k : ZMod 2)).val := by
    rcases lt_or_gt_of_ne hx with h | h
    · have h1 : (x : ℂ) / ((|x| : ℝ) : ℂ) = -1 := by
        rw [abs_of_neg h, Complex.ofReal_neg, div_neg, div_self (Complex.ofReal_ne_zero.mpr hx)]
      rw [h1, sign_neg h, SignType.coe_neg_one]
      rcases Int.even_or_odd k with hk | hk
      · rw [ZMod.intCast_eq_zero_iff_even.mpr hk, ZMod.val_zero, pow_zero, hk.neg_zpow,
          one_zpow, inv_one]
      · rw [ZMod.intCast_eq_one_iff_odd.mpr hk, ZMod.val_one, pow_one, hk.neg_zpow, one_zpow,
          inv_neg, inv_one]
    · have h1 : (x : ℂ) / ((|x| : ℝ) : ℂ) = 1 := by
        rw [abs_of_pos h, div_self (Complex.ofReal_ne_zero.mpr hx)]
      rw [h1, one_zpow, inv_one, sign_pos h, SignType.coe_one, one_pow]
  unfold locFun
  rw [hnorm, mul_inv, hang, locFun_radial_inv t habs, mul_comm]

theorem locFun_inv_complex (k : ℤ) (t : ℝ) {z : ℂ} (hz : z ≠ 0) :
    (locFun k t z)⁻¹ =
      ((‖z‖ : ℝ) : ℂ) ^ (-(Complex.I * (t : ℂ))) * (z / (‖z‖ : ℂ)) ^ (-k) := by
  unfold locFun
  rw [mul_inv, locFun_radial_inv t (norm_pos_iff.mpr hz), zpow_neg, mul_comm]

variable {K : Type*} [Field K] [NumberField K] {𝔪 : Modulus K} {T : InfType K}

/-! ### The character as a definition -/

/-- The idele character of `ψ`: `ψ((x)) λ_T(x_∞)⁻¹` on ideles congruent to one, `1` on `K^×`. -/
noncomputable def GrossenChar.ideleHom (ψ : GrossenChar 𝔪 T) (hinf : 𝔪.infinitePart = ∅) :
    IdeleGroup (𝓞 K) K →* Circle :=
  Classical.choose (ψ.exists_ideleHom hinf)

theorem GrossenChar.ideleHom_congrOne (ψ : GrossenChar 𝔪 T) (hinf : 𝔪.infinitePart = ∅)
    (x : ideleCongrOneSubgroup 𝔪) :
    ψ.ideleHom hinf (x : IdeleGroup (𝓞 K) K) = ψ.wChar x :=
  (Classical.choose_spec (ψ.exists_ideleHom hinf)).1 x

theorem GrossenChar.ideleHom_unitEmbedding (ψ : GrossenChar 𝔪 T) (hinf : 𝔪.infinitePart = ∅)
    (α : Kˣ) : ψ.ideleHom hinf (IdeleGroup.unitEmbedding (𝓞 K) K α) = 1 :=
  (Classical.choose_spec (ψ.exists_ideleHom hinf)).2 α

theorem GrossenChar.continuous_ideleHom (ψ : GrossenChar 𝔪 T) (hinf : 𝔪.infinitePart = ∅) :
    Continuous (ψ.ideleHom hinf) :=
  ψ.continuous_of_extends _ (ψ.ideleHom_congrOne hinf)

theorem GrossenChar.ideleHom_of_mem_congruence (ψ : GrossenChar 𝔪 T)
    (hinf : 𝔪.infinitePart = ∅) {x : IdeleGroup (𝓞 K) K}
    (hx : x ∈ ideleCongruenceSubgroup 𝔪) : ψ.ideleHom hinf x = (T.ideleChar x)⁻¹ := by
  have h := ψ.ideleHom_congrOne hinf ⟨x, ideleCongruenceSubgroup_le_ideleCongrOneSubgroup 𝔪 hx⟩
  rw [ψ.wChar_apply, ideleIdeal_eq_one hx, map_one, one_mul] at h
  exact h

/-- **The Hecke character of a Grössencharacter** (modulus without real places). -/
noncomputable def GrossenChar.heckeChar (ψ : GrossenChar 𝔪 T) (hinf : 𝔪.infinitePart = ∅) :
    HeckeCharacter K :=
  heckeOfIdeleHom (ψ.ideleHom hinf) (ψ.continuous_ideleHom hinf) (ψ.ideleHom_unitEmbedding hinf)

theorem GrossenChar.shift_heckeChar (ψ : GrossenChar 𝔪 T) (hinf : 𝔪.infinitePart = ∅) :
    (ψ.heckeChar hinf).shift = 0 :=
  shift_heckeOfIdeleHom _ _ _

theorem GrossenChar.finiteComponent_heckeChar_unit (ψ : GrossenChar 𝔪 T)
    (hinf : 𝔪.infinitePart = ∅) {v : HeightOneSpectrum (𝓞 K)} (hv : ¬ v.asIdeal ∣ 𝔪.finitePart)
    (u : (v.adicCompletion K)ˣ) (hu : Valued.v (u : v.adicCompletion K) = 1) :
    (ψ.heckeChar hinf).finiteComponent v u = 1 := by
  apply Units.ext
  have h1 : (((ψ.heckeChar hinf).finiteComponent v u : ℂˣ) : ℂ) =
      (ψ.ideleHom hinf (IdeleGroup.ofAdicCompletion (𝓞 K) K v u) : ℂ) := rfl
  rw [h1, ψ.ideleHom_ofAdicCompletion_unit _ (ψ.ideleHom_congrOne hinf) hv u hu]
  rfl

theorem GrossenChar.finiteComponent_heckeChar_uniformizer (ψ : GrossenChar 𝔪 T)
    (hinf : 𝔪.infinitePart = ∅) {v : HeightOneSpectrum (𝓞 K)}
    (hv : v.asIdeal ∈ integralIdealsPrimeTo 𝔪) (u : (v.adicCompletion K)ˣ)
    (hu : Valued.v (u : v.adicCompletion K) = WithZero.exp (-1)) :
    (((ψ.heckeChar hinf).finiteComponent v u : ℂˣ) : ℂ) = ψ.val v.asIdeal := by
  have h1 : (((ψ.heckeChar hinf).finiteComponent v u : ℂˣ) : ℂ) =
      (ψ.ideleHom hinf (IdeleGroup.ofAdicCompletion (𝓞 K) K v u) : ℂ) := rfl
  rw [h1]
  exact ψ.ideleHom_ofAdicCompletion_uniformizer _ (ψ.ideleHom_congrOne hinf) hv u hu

/-- `ψ.heckeChar` is unramified outside `𝔪`. -/
theorem GrossenChar.not_dvd_finiteConductor_heckeChar (ψ : GrossenChar 𝔪 T)
    (hinf : 𝔪.infinitePart = ∅) {v : HeightOneSpectrum (𝓞 K)}
    (hv : ¬ v.asIdeal ∣ 𝔪.finitePart) : ¬ v.asIdeal ∣ (ψ.heckeChar hinf).finiteConductor := by
  rw [HeckeCharacter.dvd_finiteConductor_iff, not_not,
    HeckeCharacter.conductorExponent_eq_zero_iff]
  intro u hu
  rw [HeightOneSpectrum.mem_unitFiltration_adicCompletion_iff] at hu
  exact ψ.finiteComponent_heckeChar_unit hinf hv u hu.1

/-- **Coefficients**: the ideal weight of `ψ` is the PaperLib weight of `ψ.heckeChar` restricted
away from the primes of `𝔪`. -/
theorem GrossenChar.unitaryWeight_eq_restrictAway (ψ : GrossenChar 𝔪 T)
    (hinf : 𝔪.infinitePart = ∅) :
    ψ.unitaryWeight = (unitaryHeckeWeight (ψ.heckeChar hinf) (ψ.shift_heckeChar hinf)).restrictAway
      (𝔪.support : Set (HeightOneSpectrum (𝓞 K))) 𝔪.support.finite_toSet := by
  refine Subtype.ext (MultiplicativeIdealWeight.ext_heightOneSpectrum fun v => ?_)
  rw [UnitaryIdealWeight.val_restrictAway, MultiplicativeIdealWeight.restrictAway_apply,
    val_unitaryHeckeWeight]
  show ψ.val v.asIdeal = _
  by_cases hv : v.asIdeal ∈ integralIdealsPrimeTo 𝔪
  · have hv' : Ideal.IsPrimeTo v.asIdeal (𝔪.support : Set (HeightOneSpectrum (𝓞 K))) := hv
    rw [ite_eq_left hv']
    have hnd : ¬ v.asIdeal ∣ 𝔪.finitePart := not_dvd_finitePart_of_mem hv
    obtain ⟨u, hu⟩ := TauCeti.exists_isUniformizer (v.adicCompletion K)
    have hu' := v.isUniformizer_iff_valued_eq_exp_neg_one.mp hu
    rw [heckeMultiplicativeWeight_apply_prime _ (ψ.not_dvd_finiteConductor_heckeChar hinf hnd)
      u hu', ψ.finiteComponent_heckeChar_uniformizer hinf hv u hu']
  · have hv' : ¬ Ideal.IsPrimeTo v.asIdeal (𝔪.support : Set (HeightOneSpectrum (𝓞 K))) := hv
    rw [ite_eq_right hv', ψ.val_of_not_mem hv]

theorem GrossenChar.unitaryHeckeWeight_heckeChar_apply (ψ : GrossenChar 𝔪 T)
    (hinf : 𝔪.infinitePart = ∅) (J : Ideal (𝓞 K)) (hJ : J ∈ integralIdealsPrimeTo 𝔪) :
    (unitaryHeckeWeight (ψ.heckeChar hinf) (ψ.shift_heckeChar hinf)).1 J = ψ.val J := by
  have hJ' : Ideal.IsPrimeTo J (𝔪.support : Set (HeightOneSpectrum (𝓞 K))) := hJ
  have h1 : ψ.unitaryWeight.1 J =
      ((unitaryHeckeWeight (ψ.heckeChar hinf) (ψ.shift_heckeChar hinf)).restrictAway
        (𝔪.support : Set (HeightOneSpectrum (𝓞 K))) 𝔪.support.finite_toSet).1 J := by
    rw [← ψ.unitaryWeight_eq_restrictAway hinf]
  rw [UnitaryIdealWeight.val_restrictAway, MultiplicativeIdealWeight.restrictAway_apply,
    ite_eq_left hJ'] at h1
  exact h1.symm

/-! ### Archimedean components -/

theorem ofCompletion_mem_congruence (hinf : 𝔪.infinitePart = ∅) (w : InfinitePlace K)
    (u : w.Completionˣ) :
    IdeleGroup.ofCompletion (𝓞 K) K w u ∈ ideleCongruenceSubgroup 𝔪 := by
  refine mem_ideleCongruenceSubgroup_iff.mpr ⟨fun v _ ↦ by simp, fun v _ ↦ by simp,
    fun w' hw' ↦ ?_⟩
  rw [hinf] at hw'
  exact absurd hw' (Finset.notMem_empty _)

theorem InfType.ideleChar_ofCompletion (T : InfType K) (w : InfinitePlace K)
    (u : w.Completionˣ) :
    T.ideleChar (IdeleGroup.ofCompletion (𝓞 K) K w u) =
      locChar (T.k w) (T.t w) (Units.map (extensionEmbedding w).toMonoidHom u) := by
  rw [T.ideleChar_apply, Finset.prod_eq_single w]
  · unfold ideleCoordC
    rw [MonoidHom.comp_apply, InfinitePlace.ideleInfiniteCoord_ofCompletion_self]
  · intro w' _ hw'
    unfold ideleCoordC
    rw [MonoidHom.comp_apply, InfinitePlace.ideleInfiniteCoord_ofCompletion_of_ne w' hw',
      map_one, map_one]
  · intro h
    exact absurd (Finset.mem_univ w) h

/-- **The archimedean component of `ψ.heckeChar` at `w` is `λ_{T,w}⁻¹`.** -/
theorem GrossenChar.coe_infiniteComponent_heckeChar (ψ : GrossenChar 𝔪 T)
    (hinf : 𝔪.infinitePart = ∅) (w : InfinitePlace K) (u : w.Completionˣ) :
    (((ψ.heckeChar hinf).infiniteComponent w u : ℂˣ) : ℂ) =
      (locFun (T.k w) (T.t w) (extensionEmbedding w (u : w.Completion)))⁻¹ := by
  have h1 : (((ψ.heckeChar hinf).infiniteComponent w u : ℂˣ) : ℂ) =
      (ψ.ideleHom hinf (IdeleGroup.ofCompletion (𝓞 K) K w u) : ℂ) := rfl
  rw [h1, ψ.ideleHom_of_mem_congruence hinf (ofCompletion_mem_congruence hinf w u),
    T.ideleChar_ofCompletion, Circle.coe_inv, coe_locChar]
  rfl

theorem GrossenChar.realComponent_heckeChar (ψ : GrossenChar 𝔪 T) (hinf : 𝔪.infinitePart = ∅)
    (w : {w : InfinitePlace K // w.IsReal}) :
    (ψ.heckeChar hinf).realComponent w =
      realUnitsCharacter (-(Complex.I * (T.t w.1 : ℂ))) ((T.k w.1 : ℤ) : ZMod 2) := by
  refine ContinuousMonoidHom.ext fun x => Units.ext ?_
  rw [HeckeCharacter.realComponent_apply, ψ.coe_infiniteComponent_heckeChar,
    coe_realUnitsCharacter_apply]
  have h2 : extensionEmbedding w.1
      (((Units.mapContinuousMulEquiv (continuousMulEquivRealOfIsReal w.2)).symm x :
        w.1.Completionˣ) : w.1.Completion) = ((x : ℝ) : ℂ) := by
    rw [← extensionEmbeddingOfIsReal_apply w.2]
    congr 1
    exact extensionEmbeddingOfIsReal_continuousMulEquivRealOfIsReal_symm w.2 (x : ℝ)
  rw [h2]
  exact locFun_inv_real _ _ x.ne_zero

theorem GrossenChar.complexComponent_heckeChar (ψ : GrossenChar 𝔪 T)
    (hinf : 𝔪.infinitePart = ∅) (w : {w : InfinitePlace K // w.IsComplex}) :
    (ψ.heckeChar hinf).complexComponent w =
      complexUnitsCharacter (-(Complex.I * (T.t w.1 : ℂ))) (-T.k w.1) := by
  refine ContinuousMonoidHom.ext fun z => Units.ext ?_
  rw [HeckeCharacter.complexComponent_apply, ψ.coe_infiniteComponent_heckeChar,
    coe_complexUnitsCharacter_apply]
  have h2 : extensionEmbedding w.1
      (((Units.mapContinuousMulEquiv (continuousMulEquivComplexOfIsComplex w.2)).symm z :
        w.1.Completionˣ) : w.1.Completion) = (z : ℂ) :=
    extensionEmbedding_continuousMulEquivComplexOfIsComplex_symm w.2 (z : ℂ)
  rw [h2]
  exact locFun_inv_complex _ _ z.ne_zero

/-- **The infinity type of `ψ.heckeChar`**, read off `T` (the character is `λ_T⁻¹` at infinity). -/
theorem GrossenChar.infinityType_heckeChar (ψ : GrossenChar 𝔪 T) (hinf : 𝔪.infinitePart = ∅) :
    (ψ.heckeChar hinf).infinityType =
      { realExponent := fun w => -(Complex.I * (T.t w.1 : ℂ))
        realParity := fun w => ((T.k w.1 : ℤ) : ZMod 2)
        complexExponent := fun w => -(Complex.I * (T.t w.1 : ℂ))
        complexAngularFrequency := fun w => -T.k w.1 } :=
  HeckeCharacter.infinityType_eq_iff.2
    ⟨fun w => ψ.realComponent_heckeChar hinf w, fun w => ψ.complexComponent_heckeChar hinf w⟩

/-! ### The PaperLib archimedean parameters -/

theorem GrossenChar.heckeRealParity_heckeChar (ψ : GrossenChar 𝔪 T) (hinf : 𝔪.infinitePart = ∅)
    (w : {w : InfinitePlace K // w.IsReal}) :
    heckeRealParity (ψ.heckeChar hinf) w = true ↔ Odd (T.k w.1) := by
  rw [heckeRealParity_def, decide_eq_true_iff, ψ.infinityType_heckeChar hinf]
  show ((T.k w.1 : ℤ) : ZMod 2) ≠ 0 ↔ Odd (T.k w.1)
  rw [Ne, ZMod.intCast_eq_zero_iff_even, Int.not_even_iff_odd]

theorem GrossenChar.heckeComplexFreq_heckeChar (ψ : GrossenChar 𝔪 T)
    (hinf : 𝔪.infinitePart = ∅) (w : {w : InfinitePlace K // w.IsComplex}) :
    heckeComplexFreq (ψ.heckeChar hinf) w = T.k w.1 := by
  rw [heckeComplexFreq_def, ψ.infinityType_heckeChar hinf]
  exact neg_neg _

open Classical in
theorem GrossenChar.heckeRawIm_heckeChar (ψ : GrossenChar 𝔪 T) (hinf : 𝔪.infinitePart = ∅)
    (w : InfinitePlace K) :
    heckeRawIm (ψ.heckeChar hinf) w = if w.IsReal then -T.t w else -T.t w / 2 := by
  rw [heckeRawIm_def, ψ.infinityType_heckeChar hinf]
  by_cases hw : w.IsReal
  · rw [dif_pos hw, if_pos hw]
    show (-(Complex.I * ((T.t w : ℝ) : ℂ))).im = -T.t w
    simp
  · rw [dif_neg hw, if_neg hw]
    show (-(Complex.I * ((T.t w : ℝ) : ℂ))).im / 2 = -T.t w / 2
    simp

open Classical in
theorem GrossenChar.mult_mul_heckeRawIm_heckeChar (ψ : GrossenChar 𝔪 T)
    (hinf : 𝔪.infinitePart = ∅) (w : InfinitePlace K) :
    (mult w : ℝ) * heckeRawIm (ψ.heckeChar hinf) w = -T.t w := by
  rw [ψ.heckeRawIm_heckeChar hinf]
  by_cases hw : w.IsReal
  · rw [if_pos hw, hw.mult_eq_one, Nat.cast_one, one_mul]
  · have hm : mult w = 2 := if_neg hw
    rw [if_neg hw, hm]
    push_cast
    ring

/-- The average imaginary shift is `-(∑_w t_w)/[K:ℚ]` (unweighted sum over infinite places). -/
theorem GrossenChar.heckeAvgImShift_heckeChar (ψ : GrossenChar 𝔪 T) (hinf : 𝔪.infinitePart = ∅) :
    heckeAvgImShift (ψ.heckeChar hinf) =
      (-∑ w : InfinitePlace K, T.t w) / (Module.finrank ℚ K : ℝ) := by
  rw [heckeAvgImShift_def, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun w _ => ψ.mult_mul_heckeRawIm_heckeChar hinf w

/-- **F7-2's normalisation hypothesis** holds when `∑_w T.t w = 0`. -/
theorem GrossenChar.heckeAvgImShift_heckeChar_eq_zero (ψ : GrossenChar 𝔪 T)
    (hinf : 𝔪.infinitePart = ∅) (hT : ∑ w : InfinitePlace K, T.t w = 0) :
    heckeAvgImShift (ψ.heckeChar hinf) = 0 := by
  rw [ψ.heckeAvgImShift_heckeChar hinf, hT, neg_zero, zero_div]

open Classical in
theorem GrossenChar.heckeImagExp_heckeChar (ψ : GrossenChar 𝔪 T) (hinf : 𝔪.infinitePart = ∅)
    (hT : ∑ w : InfinitePlace K, T.t w = 0) (w : InfinitePlace K) :
    heckeImagExp (ψ.heckeChar hinf) w = if w.IsReal then T.t w else T.t w / 2 := by
  rw [heckeImagExp_def, ψ.heckeAvgImShift_heckeChar_eq_zero hinf hT, ψ.heckeRawIm_heckeChar hinf,
    zero_sub]
  split_ifs <;> ring

/-! ### Not a norm character -/

/-- **F7-2's non-triviality hypothesis**: `ψ.heckeChar` is not `‖·‖^{it}` unless `ψ = N^{-it}` on
all ideals prime to `𝔪`. -/
theorem GrossenChar.heckeChar_ne_normPow (ψ : GrossenChar 𝔪 T) (hinf : 𝔪.infinitePart = ∅)
    (hnt : ∀ t : ℝ, ∃ J ∈ integralIdealsPrimeTo 𝔪,
      ψ.val J ≠ ((Ideal.absNorm J : ℕ) : ℂ) ^ (-(Complex.I * (t : ℂ)))) :
    ∀ t : ℝ, ψ.heckeChar hinf ≠ HeckeCharacter.normPow K (Complex.I * t) := by
  intro t h
  obtain ⟨J, hJ, hne⟩ := hnt t
  apply hne
  have hJ0 : J ≠ ⊥ :=
    ((Modulus.mem_integralIdealsPrimeTo.trans Modulus.isCoprimeTo_iff_sup_eq_top).mp hJ).1
  rw [← ψ.unitaryHeckeWeight_heckeChar_apply hinf J hJ, val_unitaryHeckeWeight]
  have h1 : ψ.heckeChar hinf = 1 * HeckeCharacter.normPow K (Complex.I * t) := by
    rw [h]
    refine ContinuousMonoidHom.ext fun x => ?_
    rw [ContinuousMonoidHom.mul_apply, ContinuousMonoidHom.coe_one, Pi.one_apply, one_mul]
  have h2 := congrArg heckeMultiplicativeWeight h1
  have h3 := congrArg Subtype.val
    (unitaryHeckeWeight_mul_normPow (1 : HeckeCharacter K) HeckeCharacter.shift_one t)
  rw [val_unitaryHeckeWeight, UnitaryIdealWeight.val_normTwist, unitaryHeckeWeight_one,
    UnitaryIdealWeight.val_one] at h3
  rw [h2, h3, MultiplicativeIdealWeight.normTwist_apply, MultiplicativeIdealWeight.one_apply,
    if_neg hJ0, one_mul]

end ManinKP.Kai
