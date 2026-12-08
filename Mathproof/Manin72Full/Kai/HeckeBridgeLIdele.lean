module

public import Mathproof.Manin72Full.Kai.HeckeBridgeLIdeal
public import Mathproof.Manin72Full.Kai.HeckeBridgeLArch
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.ClassQuotient
import all TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.ClassQuotient
public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.UnitaryHeckeWeight
import all PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.UnitaryHeckeWeight

import all TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.FiniteComponent
import all TauCeti.RingTheory.DedekindDomain.Ideal.Basic
import all TauCeti.RingTheory.DedekindDomain.Ideal.Away
@[expose] public section

/-! # F3 bridge to L-functions, part 4: the idelic Hecke character of a Grössencharacter

For a modulus `𝔪` without real places and `ψ : GrossenChar 𝔪 T` we build a continuous unitary
character `χ` of the idele class group (a TauCeti/PaperLib `HeckeCharacter K`) with

* `χ.shift = 0`;
* `χ` unramified at every finite place `v ∤ 𝔪`, with `χ_v(π_v) = ψ(𝔭_v)`;
* `ψ.unitaryWeight = (unitaryHeckeWeight χ _).restrictAway 𝔪.support`, i.e. the PaperLib ideal
  weight of `χ` agrees with `ψ.val` on every ideal prime to `𝔪`
  (`GrossenChar.exists_heckeCharacter`).

Construction: on the ideles `x` congruent to one modulo `𝔪` put
`g x = ψ((x)) · λ_T(x_∞)⁻¹`; this is trivial on the principal ideles congruent to one
(`fracHom_principal`), so it extends uniquely to the whole idele group, trivially on `K^×`
(weak approximation, here through `exists_circle_extension_of_hom`). It is continuous because on
the open subgroup `ideleCongruenceSubgroup 𝔪` it is `λ_T(x_∞)⁻¹`.
-/

namespace ManinKP.Kai

open TauCeti TauCeti.GlobalNumberFields TauCeti.LFunctions NumberField NumberField.InfinitePlace
  IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsDedekindDomain.FiniteAdeleRing
open scoped NumberField nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K] {𝔪 : Modulus K} {T : InfType K}

/-- The fractional ideal of an idele congruent to one, as an ideal prime to the modulus. -/
noncomputable def ideleIdeal (𝔪 : Modulus K) : ideleCongrOneSubgroup 𝔪 →* idealsPrimeTo 𝔪 :=
  MonoidHom.codRestrict
    ((toFractionalIdeal.comp (IdeleGroup.toFiniteIdele (𝓞 K) K)).comp
      (ideleCongrOneSubgroup 𝔪).subtype) (idealsPrimeTo 𝔪)
    fun x ↦ toFractionalIdeal_toFiniteIdele_mem_idealsPrimeTo x.2

theorem coe_ideleIdeal (x : ideleCongrOneSubgroup 𝔪) :
    ((ideleIdeal 𝔪 x : idealsPrimeTo 𝔪) : (FractionalIdeal (𝓞 K)⁰ K)ˣ) =
      toFractionalIdeal (IdeleGroup.toFiniteIdele (𝓞 K) K (x : IdeleGroup (𝓞 K) K)) := rfl

/-- The character on the ideles congruent to one: `x ↦ ψ((x)) · λ_T(x_∞)⁻¹`. -/
noncomputable def GrossenChar.wChar (ψ : GrossenChar 𝔪 T) : ideleCongrOneSubgroup 𝔪 →* Circle :=
  (ψ.fracHom.comp (ideleIdeal 𝔪)) * (T.ideleChar.comp (ideleCongrOneSubgroup 𝔪).subtype)⁻¹

theorem GrossenChar.wChar_apply (ψ : GrossenChar 𝔪 T) (x : ideleCongrOneSubgroup 𝔪) :
    ψ.wChar x = ψ.fracHom (ideleIdeal 𝔪 x) * (T.ideleChar (x : IdeleGroup (𝓞 K) K))⁻¹ := rfl

/-- `wChar` is trivial on principal ideles. -/
theorem GrossenChar.wChar_unitEmbedding (ψ : GrossenChar 𝔪 T) (hinf : 𝔪.infinitePart = ∅)
    (α : Kˣ) (h : IdeleGroup.unitEmbedding (𝓞 K) K α ∈ ideleCongrOneSubgroup 𝔪) :
    ψ.wChar ⟨_, h⟩ = 1 := by
  have hx : IsCongrOne 𝔪 α := unitEmbedding_mem_ideleCongrOneSubgroup_iff.mp h
  have h1 : ideleIdeal 𝔪 ⟨_, h⟩ =
      ⟨toPrincipalIdeal (𝓞 K) K α, hx.toPrincipalIdeal_mem_idealsPrimeTo⟩ := by
    apply Subtype.ext
    rw [coe_ideleIdeal]
    show toFractionalIdeal (IdeleGroup.toFiniteIdele (𝓞 K) K
      (IdeleGroup.unitEmbedding (𝓞 K) K α)) = toPrincipalIdeal (𝓞 K) K α
    rw [IdeleGroup.toFiniteIdele_unitEmbedding, toFractionalIdeal_unitEmbedding]
  rw [ψ.wChar_apply, h1, ψ.fracHom_principal hinf α hx]
  show T.evalCircle α * (T.ideleChar (IdeleGroup.unitEmbedding (𝓞 K) K α))⁻¹ = 1
  rw [T.ideleChar_unitEmbedding, mul_inv_cancel]

/-- **The idele character**: an extension of `wChar` to all ideles, trivial on `K^×`. -/
theorem GrossenChar.exists_ideleHom (ψ : GrossenChar 𝔪 T) (hinf : 𝔪.infinitePart = ∅) :
    ∃ g : IdeleGroup (𝓞 K) K →* Circle,
      (∀ x : ideleCongrOneSubgroup 𝔪, g (x : IdeleGroup (𝓞 K) K) = ψ.wChar x) ∧
      ∀ α : Kˣ, g (IdeleGroup.unitEmbedding (𝓞 K) K α) = 1 := by
  let φ : ideleCongrOneSubgroup 𝔪 × Kˣ →* IdeleGroup (𝓞 K) K :=
    MonoidHom.coprod (ideleCongrOneSubgroup 𝔪).subtype (IdeleGroup.unitEmbedding (𝓞 K) K)
  let f : ideleCongrOneSubgroup 𝔪 × Kˣ →* Circle :=
    ψ.wChar.comp (MonoidHom.fst _ _)
  have hφ : ∀ p : ideleCongrOneSubgroup 𝔪 × Kˣ,
      φ p = (p.1 : IdeleGroup (𝓞 K) K) * IdeleGroup.unitEmbedding (𝓞 K) K p.2 := fun p => rfl
  have hf : ∀ p : ideleCongrOneSubgroup 𝔪 × Kˣ, f p = ψ.wChar p.1 := fun p => rfl
  have hker : φ.ker ≤ f.ker := by
    intro p hp
    rw [MonoidHom.mem_ker, hφ] at hp
    rw [MonoidHom.mem_ker, hf]
    have h1 : (p.1 : IdeleGroup (𝓞 K) K) = IdeleGroup.unitEmbedding (𝓞 K) K p.2⁻¹ := by
      rw [map_inv]
      exact eq_inv_of_mul_eq_one_left hp
    have h2 : IdeleGroup.unitEmbedding (𝓞 K) K p.2⁻¹ ∈ ideleCongrOneSubgroup 𝔪 := by
      rw [← h1]
      exact p.1.2
    have h3 : p.1 = ⟨_, h2⟩ := Subtype.ext h1
    rw [h3]
    exact ψ.wChar_unitEmbedding hinf _ h2
  obtain ⟨g, hg⟩ := exists_circle_extension_of_hom φ f hker
  refine ⟨g, fun x => ?_, fun α => ?_⟩
  · have h := hg (x, 1)
    rw [hφ, hf] at h
    simpa using h
  · have h := hg (1, α)
    rw [hφ, hf] at h
    simpa using h

/-- The fractional ideal of an idele of the congruence subgroup is trivial. -/
theorem ideleIdeal_eq_one {x : IdeleGroup (𝓞 K) K} (hx : x ∈ ideleCongruenceSubgroup 𝔪) :
    ideleIdeal 𝔪 ⟨x, ideleCongruenceSubgroup_le_ideleCongrOneSubgroup 𝔪 hx⟩ = 1 := by
  apply Subtype.ext
  rw [coe_ideleIdeal]
  show toFractionalIdeal (IdeleGroup.toFiniteIdele (𝓞 K) K x) = 1
  rw [toFractionalIdeal_eq_one_iff]
  intro v
  rw [adicOrd_eq_zero_iff, IdeleGroup.coe_toFiniteIdele, ← HeightOneSpectrum.coe_ideleFiniteCoord]
  exact ideleCongruenceSubgroup.valued_ideleFiniteCoord_eq_one hx v

/-- Any extension of `wChar` is continuous: it is `λ_T⁻¹` on an open subgroup. -/
theorem GrossenChar.continuous_of_extends (ψ : GrossenChar 𝔪 T)
    (g : IdeleGroup (𝓞 K) K →* Circle)
    (hg : ∀ x : ideleCongrOneSubgroup 𝔪, g (x : IdeleGroup (𝓞 K) K) = ψ.wChar x) :
    Continuous g := by
  have hU : ∀ x ∈ ideleCongruenceSubgroup 𝔪, g x = (T.ideleChar x)⁻¹ := by
    intro x hx
    have h := hg ⟨x, ideleCongruenceSubgroup_le_ideleCongrOneSubgroup 𝔪 hx⟩
    rw [ψ.wChar_apply, ideleIdeal_eq_one hx, map_one, one_mul] at h
    exact h
  have hc : ContinuousAt (fun x : IdeleGroup (𝓞 K) K => (T.ideleChar x)⁻¹) 1 :=
    (T.continuous_ideleChar.inv).continuousAt
  have hev : (fun x : IdeleGroup (𝓞 K) K => (T.ideleChar x)⁻¹) =ᶠ[nhds 1] g :=
    Filter.eventuallyEq_of_mem
      ((isOpen_ideleCongruenceSubgroup 𝔪).mem_nhds (one_mem _)) fun x hx => (hU x hx).symm
  exact continuous_of_continuousAt_one g (hc.congr hev)

theorem continuous_circle_toUnits : Continuous (Circle.toUnits : Circle → ℂˣ) := by
  refine Units.continuous_iff.mpr ⟨?_, ?_⟩
  · exact continuous_subtype_val
  · have h : (fun z : Circle => ((Circle.toUnits z)⁻¹ : ℂˣ).val) =
        fun z : Circle => ((z⁻¹ : Circle) : ℂ) := by
      funext z
      rw [← map_inv]
      rfl
    rw [h]
    exact continuous_subtype_val.comp continuous_inv

/-- **The Hecke character attached to a continuous character of the ideles trivial on `K^×`.** -/
noncomputable def heckeOfIdeleHom (g : IdeleGroup (𝓞 K) K →* Circle) (hc : Continuous g)
    (h1 : ∀ α : Kˣ, g (IdeleGroup.unitEmbedding (𝓞 K) K α) = 1) : HeckeCharacter K where
  toMonoidHom := Circle.toUnits.comp
    (QuotientGroup.lift (IdeleGroup.principalSubgroup (𝓞 K) K) g (by
      rintro _ ⟨α, rfl⟩
      exact MonoidHom.mem_ker.mpr (h1 α)))
  continuous_toFun := by
    refine continuous_circle_toUnits.comp ?_
    exact (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr hc

theorem heckeOfIdeleHom_mk (g : IdeleGroup (𝓞 K) K →* Circle) (hc : Continuous g)
    (h1 : ∀ α : Kˣ, g (IdeleGroup.unitEmbedding (𝓞 K) K α) = 1) (y : IdeleGroup (𝓞 K) K) :
    ((heckeOfIdeleHom g hc h1 (QuotientGroup.mk y : IdeleClassGroup (𝓞 K) K) : ℂˣ) : ℂ) =
      (g y : ℂ) := rfl

theorem shift_heckeOfIdeleHom (g : IdeleGroup (𝓞 K) K →* Circle) (hc : Continuous g)
    (h1 : ∀ α : Kˣ, g (IdeleGroup.unitEmbedding (𝓞 K) K α) = 1) :
    (heckeOfIdeleHom g hc h1).shift = 0 := by
  rw [HeckeCharacter.shift_eq_zero_iff]
  intro c
  induction c using QuotientGroup.induction_on with
  | H y =>
    rw [heckeOfIdeleHom_mk]
    exact Circle.norm_coe _

theorem finiteComponent_heckeOfIdeleHom (g : IdeleGroup (𝓞 K) K →* Circle) (hc : Continuous g)
    (h1 : ∀ α : Kˣ, g (IdeleGroup.unitEmbedding (𝓞 K) K α) = 1)
    (v : HeightOneSpectrum (𝓞 K)) (u : (v.adicCompletion K)ˣ) :
    (((heckeOfIdeleHom g hc h1).finiteComponent v u : ℂˣ) : ℂ) =
      (g (IdeleGroup.ofAdicCompletion (𝓞 K) K v u) : ℂ) := by rfl

/-- A prime ideal prime to `𝔪` does not divide the finite part. -/
theorem not_dvd_finitePart_of_mem {v : HeightOneSpectrum (𝓞 K)}
    (hv : v.asIdeal ∈ integralIdealsPrimeTo 𝔪) : ¬ v.asIdeal ∣ 𝔪.finitePart := by
  intro hdvd
  exact (NumberFieldArithmetic.mem_integralIdealsAway_iff.mp hv).2 v
    ((Modulus.mem_support_iff 𝔪 v).mpr hdvd) dvd_rfl

/-- An idele concentrated at a place not dividing `𝔪` is congruent to one modulo `𝔪`. -/
theorem ofAdicCompletion_mem_congrOne {v : HeightOneSpectrum (𝓞 K)}
    (hv : ¬ v.asIdeal ∣ 𝔪.finitePart) (u : (v.adicCompletion K)ˣ) :
    IdeleGroup.ofAdicCompletion (𝓞 K) K v u ∈ ideleCongrOneSubgroup 𝔪 := by
  refine mem_ideleCongrOneSubgroup_iff.mpr ⟨fun v' hv' ↦ ?_, fun w _ ↦ ?_⟩
  · have hne : v' ≠ v := by
      rintro rfl
      exact hv hv'
    simp [HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_of_ne v' hne]
  · simp

/-- The value of an extension of `wChar` at an idele concentrated at `v ∤ 𝔪`. -/
theorem GrossenChar.ideleHom_ofAdicCompletion (ψ : GrossenChar 𝔪 T)
    (g : IdeleGroup (𝓞 K) K →* Circle)
    (hg : ∀ x : ideleCongrOneSubgroup 𝔪, g (x : IdeleGroup (𝓞 K) K) = ψ.wChar x)
    {v : HeightOneSpectrum (𝓞 K)} (hv : ¬ v.asIdeal ∣ 𝔪.finitePart)
    (u : (v.adicCompletion K)ˣ) :
    g (IdeleGroup.ofAdicCompletion (𝓞 K) K v u) =
      ψ.fracHom (ideleIdeal 𝔪 ⟨_, ofAdicCompletion_mem_congrOne hv u⟩) := by
  have h := hg ⟨_, ofAdicCompletion_mem_congrOne hv u⟩
  rw [ψ.wChar_apply] at h
  have h1 : T.ideleChar (IdeleGroup.ofAdicCompletion (𝓞 K) K v u) = 1 :=
    T.ideleChar_eq_one fun w => InfinitePlace.ideleInfiniteCoord_ofAdicCompletion w v u
  rw [h, show ((⟨_, ofAdicCompletion_mem_congrOne hv u⟩ : ideleCongrOneSubgroup 𝔪) :
    IdeleGroup (𝓞 K) K) = IdeleGroup.ofAdicCompletion (𝓞 K) K v u from rfl, h1, inv_one, mul_one]

/-- Unramified: at a unit of `K_v`, `v ∤ 𝔪`, the value is `1`. -/
theorem GrossenChar.ideleHom_ofAdicCompletion_unit (ψ : GrossenChar 𝔪 T)
    (g : IdeleGroup (𝓞 K) K →* Circle)
    (hg : ∀ x : ideleCongrOneSubgroup 𝔪, g (x : IdeleGroup (𝓞 K) K) = ψ.wChar x)
    {v : HeightOneSpectrum (𝓞 K)} (hv : ¬ v.asIdeal ∣ 𝔪.finitePart)
    (u : (v.adicCompletion K)ˣ) (hu : Valued.v (u : v.adicCompletion K) = 1) :
    g (IdeleGroup.ofAdicCompletion (𝓞 K) K v u) = 1 := by
  rw [ψ.ideleHom_ofAdicCompletion g hg hv u]
  have h1 : ideleIdeal 𝔪 ⟨_, ofAdicCompletion_mem_congrOne hv u⟩ = 1 := by
    apply Subtype.ext
    rw [coe_ideleIdeal]
    show toFractionalIdeal (IdeleGroup.toFiniteIdele (𝓞 K) K
      (IdeleGroup.ofAdicCompletion (𝓞 K) K v u)) = 1
    rw [toFractionalIdeal_toFiniteIdele_ofAdicCompletion, hu, WithZero.log_one, neg_zero,
      zpow_zero]
  rw [h1, map_one]

/-- At a uniformizer of `K_v`, `v ∤ 𝔪`, the value is `ψ(𝔭_v)`. -/
theorem GrossenChar.ideleHom_ofAdicCompletion_uniformizer (ψ : GrossenChar 𝔪 T)
    (g : IdeleGroup (𝓞 K) K →* Circle)
    (hg : ∀ x : ideleCongrOneSubgroup 𝔪, g (x : IdeleGroup (𝓞 K) K) = ψ.wChar x)
    {v : HeightOneSpectrum (𝓞 K)} (hv : v.asIdeal ∈ integralIdealsPrimeTo 𝔪)
    (u : (v.adicCompletion K)ˣ) (hu : Valued.v (u : v.adicCompletion K) = WithZero.exp (-1)) :
    (g (IdeleGroup.ofAdicCompletion (𝓞 K) K v u) : ℂ) = ψ.val v.asIdeal := by
  rw [ψ.ideleHom_ofAdicCompletion g hg (not_dvd_finitePart_of_mem hv) u, ψ.val_of_mem hv,
    ← ψ.fracHom_integral ⟨v.asIdeal, hv⟩]
  congr 2
  apply Subtype.ext
  apply Units.ext
  rw [coe_ideleIdeal, NumberFieldArithmetic.coe_integralIdealsAwayHom]
  show ((toFractionalIdeal (IdeleGroup.toFiniteIdele (𝓞 K) K
      (IdeleGroup.ofAdicCompletion (𝓞 K) K v u)) : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
        FractionalIdeal (𝓞 K)⁰ K) = ((v.asIdeal : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)
  rw [toFractionalIdeal_toFiniteIdele_ofAdicCompletion_of_eq_exp_neg_one v hu,
    HeightOneSpectrum.coe_unitOfPrime]

/-- **The idelic Hecke character of a Grössencharacter** (TauCeti-level statement): a Hecke
character of shift `0`, unramified outside `𝔪`, whose local component at a uniformizer of
`v ∤ 𝔪` is `ψ(𝔭_v)`. -/
theorem GrossenChar.exists_heckeCharacter_local (ψ : GrossenChar 𝔪 T)
    (hinf : 𝔪.infinitePart = ∅) :
    ∃ χ : HeckeCharacter K, χ.shift = 0 ∧
      (∀ v : HeightOneSpectrum (𝓞 K), ¬ v.asIdeal ∣ 𝔪.finitePart →
        ∀ u : (v.adicCompletion K)ˣ, Valued.v (u : v.adicCompletion K) = 1 →
          χ.finiteComponent v u = 1) ∧
      (∀ v : HeightOneSpectrum (𝓞 K), v.asIdeal ∈ integralIdealsPrimeTo 𝔪 →
        ∀ u : (v.adicCompletion K)ˣ, Valued.v (u : v.adicCompletion K) = WithZero.exp (-1) →
          ((χ.finiteComponent v u : ℂˣ) : ℂ) = ψ.val v.asIdeal) := by
  obtain ⟨g, hg, hg1⟩ := ψ.exists_ideleHom hinf
  have hc : Continuous g := ψ.continuous_of_extends g hg
  refine ⟨heckeOfIdeleHom g hc hg1, shift_heckeOfIdeleHom g hc hg1, fun v hv u hu => ?_,
    fun v hv u hu => ?_⟩
  · apply Units.ext
    rw [finiteComponent_heckeOfIdeleHom, ψ.ideleHom_ofAdicCompletion_unit g hg hv u hu]
    rfl
  · rw [finiteComponent_heckeOfIdeleHom]
    exact ψ.ideleHom_ofAdicCompletion_uniformizer g hg hv u hu

/-- **The PaperLib Hecke character of a Grössencharacter.** For a modulus without real places
(e.g. `qMod K q`), there is a `HeckeCharacter K` of shift `0` whose PaperLib unitary ideal weight,
restricted away from the primes of `𝔪`, is the ideal weight `J ↦ ψ.val J` of `ψ`. (The PaperLib
weight is the primitive one, so it can be nonzero at primes of `𝔪` where `ψ` is unramified; hence
the restriction.) -/
theorem GrossenChar.exists_heckeCharacter (ψ : GrossenChar 𝔪 T) (hinf : 𝔪.infinitePart = ∅) :
    ∃ (χ : HeckeCharacter K) (hχ : χ.shift = 0),
      ψ.unitaryWeight = (unitaryHeckeWeight χ hχ).restrictAway
        (𝔪.support : Set (HeightOneSpectrum (𝓞 K))) 𝔪.support.finite_toSet := by
  obtain ⟨χ, hχ, hunr, hval⟩ := ψ.exists_heckeCharacter_local hinf
  refine ⟨χ, hχ, Subtype.ext (MultiplicativeIdealWeight.ext_heightOneSpectrum fun v => ?_)⟩
  rw [UnitaryIdealWeight.val_restrictAway, MultiplicativeIdealWeight.restrictAway_apply,
    val_unitaryHeckeWeight]
  show ψ.val v.asIdeal = _
  by_cases hv : v.asIdeal ∈ integralIdealsPrimeTo 𝔪
  · have hv' : Ideal.IsPrimeTo v.asIdeal (𝔪.support : Set (HeightOneSpectrum (𝓞 K))) := hv
    rw [if_pos hv']
    have hnd : ¬ v.asIdeal ∣ 𝔪.finitePart := not_dvd_finitePart_of_mem hv
    have hcond : ¬ v.asIdeal ∣ χ.finiteConductor := by
      rw [HeckeCharacter.dvd_finiteConductor_iff, not_not,
        HeckeCharacter.conductorExponent_eq_zero_iff]
      intro u hu
      rw [HeightOneSpectrum.mem_unitFiltration_adicCompletion_iff] at hu
      exact hunr v hnd u hu.1
    obtain ⟨u, hu⟩ := TauCeti.exists_isUniformizer (v.adicCompletion K)
    have hu' := v.isUniformizer_iff_valued_eq_exp_neg_one.mp hu
    rw [heckeMultiplicativeWeight_apply_prime χ hcond u hu', hval v hv u hu']
  · have hv' : ¬ Ideal.IsPrimeTo v.asIdeal (𝔪.support : Set (HeightOneSpectrum (𝓞 K))) := hv
    rw [if_neg hv', ψ.val_of_not_mem hv]

/-- Pointwise form: the PaperLib weight of `χ` is `ψ.val` on every ideal prime to `𝔪`. -/
theorem GrossenChar.exists_heckeCharacter_apply (ψ : GrossenChar 𝔪 T)
    (hinf : 𝔪.infinitePart = ∅) :
    ∃ (χ : HeckeCharacter K) (hχ : χ.shift = 0),
      ∀ J : Ideal (𝓞 K), J ∈ integralIdealsPrimeTo 𝔪 →
        (unitaryHeckeWeight χ hχ).1 J = ψ.val J := by
  obtain ⟨χ, hχ, h⟩ := ψ.exists_heckeCharacter hinf
  refine ⟨χ, hχ, fun J hJ => ?_⟩
  have hJ' : Ideal.IsPrimeTo J (𝔪.support : Set (HeightOneSpectrum (𝓞 K))) := hJ
  have h1 : ψ.unitaryWeight.1 J = ((unitaryHeckeWeight χ hχ).restrictAway
      (𝔪.support : Set (HeightOneSpectrum (𝓞 K))) 𝔪.support.finite_toSet).1 J := by rw [← h]
  rw [UnitaryIdealWeight.val_restrictAway, MultiplicativeIdealWeight.restrictAway_apply,
    if_pos hJ'] at h1
  exact h1.symm

/-- The case of the campaign: `𝔪 = (q)`. -/
theorem GrossenChar.exists_heckeCharacter_qMod {q : ℕ} [NeZero q]
    (ψ : GrossenChar (qMod K q) T) :
    ∃ (χ : HeckeCharacter K) (hχ : χ.shift = 0),
      ∀ J : Ideal (𝓞 K), J ∈ integralIdealsPrimeTo (qMod K q) →
        (unitaryHeckeWeight χ hχ).1 J = ψ.val J :=
  ψ.exists_heckeCharacter_apply (qMod_infinitePart q)

end ManinKP.Kai
