module

public import Mathproof.Manin72Full.Kai.HeckeBridgeDefs
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic
import all TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic

import all Mathlib.Analysis.Normed.Field.WithAbs
import all TauCeti.NumberTheory.NumberField.Global.Ideles.Basic
@[expose] public section

/-! # F3 bridge to L-functions, part 3: the archimedean character `λ_T` on the idele group

* `locChar k t : ℂˣ →* Circle`, `z ↦ (z/|z|)^k · |z|^{it}`, continuous.
* `InfType.ideleChar T : IdeleGroup (𝓞 K) K →* Circle`, the product over the infinite places `w`
  of `locChar (T.k w) (T.t w)` at the `w`-coordinate (read in `ℂ` through
  `InfinitePlace.Completion.extensionEmbedding`). It is continuous, and on a principal idele it
  is `λ_T` (`InfType.ideleChar_unitEmbedding`).
-/

namespace ManinKP.Kai

open TauCeti TauCeti.GlobalNumberFields NumberField NumberField.InfinitePlace IsDedekindDomain

/-- The function `z ↦ (z/|z|)^k · exp(i t log|z|)`. -/
noncomputable def locFun (k : ℤ) (t : ℝ) (z : ℂ) : ℂ :=
  (z / (‖z‖ : ℂ)) ^ k * Complex.exp (Complex.I * ((t * Real.log ‖z‖ : ℝ) : ℂ))

theorem norm_locFun (k : ℤ) (t : ℝ) {z : ℂ} (hz : z ≠ 0) : ‖locFun k t z‖ = 1 := by
  unfold locFun
  have h1 : ‖z / (‖z‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr hz)]
  rw [norm_mul, norm_zpow, h1, one_zpow, one_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]

theorem locFun_mul (k : ℤ) (t : ℝ) {z z' : ℂ} (hz : z ≠ 0) (hz' : z' ≠ 0) :
    locFun k t (z * z') = locFun k t z * locFun k t z' := by
  unfold locFun
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hn' : ‖z'‖ ≠ 0 := norm_ne_zero_iff.mpr hz'
  rw [norm_mul, Complex.ofReal_mul, mul_div_mul_comm, mul_zpow, Real.log_mul hn hn', mul_add,
    Complex.ofReal_add, mul_add, Complex.exp_add]
  ring

theorem locFun_one (k : ℤ) (t : ℝ) : locFun k t 1 = 1 := by
  simp [locFun]

/-- The unitary character `z ↦ (z/|z|)^k |z|^{it}` of `ℂˣ`. -/
noncomputable def locChar (k : ℤ) (t : ℝ) : ℂˣ →* Circle where
  toFun z := ⟨locFun k t (z : ℂ), mem_sphere_zero_iff_norm.2 (norm_locFun k t z.ne_zero)⟩
  map_one' := Circle.ext (by simpa using locFun_one k t)
  map_mul' z z' := Circle.ext (by
    show locFun k t ((z * z' : ℂˣ) : ℂ) = locFun k t (z : ℂ) * locFun k t (z' : ℂ)
    rw [Units.val_mul]
    exact locFun_mul k t z.ne_zero z'.ne_zero)

@[simp] theorem coe_locChar (k : ℤ) (t : ℝ) (z : ℂˣ) :
    (locChar k t z : ℂ) = locFun k t (z : ℂ) := rfl

theorem continuous_locChar (k : ℤ) (t : ℝ) : Continuous (locChar k t) := by
  refine continuous_induced_rng.mpr ?_
  show Continuous fun z : ℂˣ => locFun k t (z : ℂ)
  unfold locFun
  have hv : Continuous fun z : ℂˣ => (z : ℂ) := Units.continuous_val
  have hn : Continuous fun z : ℂˣ => ‖(z : ℂ)‖ := continuous_norm.comp hv
  have hn0 : ∀ z : ℂˣ, ‖(z : ℂ)‖ ≠ 0 := fun z => norm_ne_zero_iff.mpr z.ne_zero
  have hd : Continuous fun z : ℂˣ => (z : ℂ) / (‖(z : ℂ)‖ : ℂ) :=
    hv.div (Complex.continuous_ofReal.comp hn) fun z => Complex.ofReal_ne_zero.mpr (hn0 z)
  have hd0 : ∀ z : ℂˣ, (z : ℂ) / (‖(z : ℂ)‖ : ℂ) ≠ 0 := fun z =>
    div_ne_zero z.ne_zero (Complex.ofReal_ne_zero.mpr (hn0 z))
  refine (hd.zpow₀ k fun z => Or.inl (hd0 z)).mul (Complex.continuous_exp.comp ?_)
  exact continuous_const.mul
    (Complex.continuous_ofReal.comp (continuous_const.mul (hn.log hn0)))

variable {K : Type*} [Field K] [NumberField K]

/-- The `w`-coordinate of an idele, read in `ℂˣ`. -/
noncomputable def ideleCoordC (w : InfinitePlace K) : IdeleGroup (𝓞 K) K →* ℂˣ :=
  (Units.map (InfinitePlace.Completion.extensionEmbedding w).toMonoidHom).comp
    (w.ideleInfiniteCoord (R := 𝓞 K))

theorem continuous_ideleCoordC (w : InfinitePlace K) : Continuous (ideleCoordC w) := by
  have h1 : Continuous (w.ideleInfiniteCoord (R := 𝓞 K) (K := K)) :=
    Continuous.units_map _ ((continuous_apply w).comp continuous_fst)
  have h2 : Continuous (Units.map (InfinitePlace.Completion.extensionEmbedding w).toMonoidHom) :=
    Continuous.units_map _ (InfinitePlace.Completion.isometry_extensionEmbedding w).continuous
  exact h2.comp h1

theorem ideleCoordC_unitEmbedding (w : InfinitePlace K) (x : Kˣ) :
    ((ideleCoordC w (IdeleGroup.unitEmbedding (𝓞 K) K x) : ℂˣ) : ℂ) = w.embedding (x : K) := by
  unfold ideleCoordC
  rw [MonoidHom.comp_apply, InfinitePlace.ideleInfiniteCoord_unitEmbedding, Units.coe_map,
    Units.coe_map]
  have h := InfinitePlace.Completion.extensionEmbedding_coe w ((WithAbs.equiv w.1).symm (x : K))
  rw [RingEquiv.apply_symm_apply] at h
  exact h

/-- **The archimedean character `λ_T` on the idele group.** -/
noncomputable def InfType.ideleChar (T : InfType K) : IdeleGroup (𝓞 K) K →* Circle :=
  ∏ w : InfinitePlace K, (locChar (T.k w) (T.t w)).comp (ideleCoordC w)

theorem InfType.ideleChar_apply (T : InfType K) (y : IdeleGroup (𝓞 K) K) :
    T.ideleChar y = ∏ w : InfinitePlace K, locChar (T.k w) (T.t w) (ideleCoordC w y) := by
  unfold InfType.ideleChar
  rw [MonoidHom.finsetProd_apply]
  rfl

theorem InfType.continuous_ideleChar (T : InfType K) : Continuous T.ideleChar := by
  have h : (T.ideleChar : IdeleGroup (𝓞 K) K → Circle) =
      fun y => ∏ w : InfinitePlace K, locChar (T.k w) (T.t w) (ideleCoordC w y) :=
    funext T.ideleChar_apply
  rw [h]
  exact continuous_finsetProd _ fun w _ =>
    (continuous_locChar _ _).comp (continuous_ideleCoordC w)

/-- On a principal idele, the archimedean character is `λ_T`. -/
theorem InfType.ideleChar_unitEmbedding (T : InfType K) (x : Kˣ) :
    T.ideleChar (IdeleGroup.unitEmbedding (𝓞 K) K x) = T.evalCircle x := by
  apply Circle.ext
  rw [T.ideleChar_apply, InfType.coe_evalCircle]
  have h1 : ((∏ w : InfinitePlace K, locChar (T.k w) (T.t w)
        (ideleCoordC w (IdeleGroup.unitEmbedding (𝓞 K) K x)) : Circle) : ℂ) =
      ∏ w : InfinitePlace K, ((locChar (T.k w) (T.t w)
        (ideleCoordC w (IdeleGroup.unitEmbedding (𝓞 K) K x)) : Circle) : ℂ) :=
    map_prod Circle.coeHom _ _
  rw [h1]
  unfold InfType.eval
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [coe_locChar, ideleCoordC_unitEmbedding]
  rfl

/-- The archimedean character is trivial on ideles with trivial infinite coordinates. -/
theorem InfType.ideleChar_eq_one (T : InfType K) {y : IdeleGroup (𝓞 K) K}
    (hy : ∀ w : InfinitePlace K, w.ideleInfiniteCoord y = 1) : T.ideleChar y = 1 := by
  rw [T.ideleChar_apply]
  refine Finset.prod_eq_one fun w _ => ?_
  have h1 : ideleCoordC w y = 1 := by
    unfold ideleCoordC
    rw [MonoidHom.comp_apply, hy w, map_one]
  rw [h1, map_one]

end ManinKP.Kai
