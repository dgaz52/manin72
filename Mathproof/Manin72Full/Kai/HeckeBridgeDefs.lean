module

public import Mathproof.Manin72Full.Kai.BoxDetectChar
public import Mathproof.Manin72Full.Kai.HeckeBridgeExt
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Integral
import all TauCeti.NumberTheory.NumberField.Global.RayClass.Integral
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Finite
import all TauCeti.NumberTheory.NumberField.Global.RayClass.Finite
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Character.Weight
import all TauCeti.NumberTheory.NumberField.Global.RayClass.Character.Weight

@[expose] public section

/-! # F3 bridge, part 1: Grössencharacters with infinity type, on ideals

* `InfType.eval` is multiplicative and unitary on `K^×` (`InfType.evalCircle`).
* `qMod K q` is the modulus `(q)` with no infinite part.
* `GrossenChar 𝔪 T`: a unitary Grössencharacter mod `𝔪` with infinity type `λ_T`, in Hecke's
  ideal-theoretic form: a homomorphism `ψ` from the integral ideals prime to `𝔪` to the circle
  with `ψ((α)) = λ_T(α)` for every `α ∈ 𝓞 K`, `α ≡ 1 mod 𝔪` (positive at the real places of `𝔪`).
* `GrossenChar.twist`: multiplication by a ray class character of `𝔪`.
* `exists_grossenChar`: such a `ψ` exists as soon as `λ_T` is trivial on the units `≡ 1 mod 𝔪`.
-/

namespace ManinKP.Kai

open TauCeti TauCeti.GlobalNumberFields NumberField NumberField.InfinitePlace IsDedekindDomain
open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

/-! ### `λ_T` is a unitary character of `K^×` -/

theorem InfType.eval_one (T : InfType K) : T.eval (1 : K) = 1 := by
  simp [InfType.eval]

/-- `λ_T` as a homomorphism `K^× → S¹`. -/
noncomputable def InfType.evalCircle (T : InfType K) : Kˣ →* Circle where
  toFun x := ⟨T.eval (x : K), mem_sphere_zero_iff_norm.2 (T.norm_eval _ x.ne_zero)⟩
  map_one' := Circle.ext (by simpa using T.eval_one)
  map_mul' x y := Circle.ext (by
    show T.eval ((x * y : Kˣ) : K) = T.eval (x : K) * T.eval (y : K)
    rw [Units.val_mul]
    exact T.eval_mul _ _ x.ne_zero y.ne_zero)

@[simp] theorem InfType.coe_evalCircle (T : InfType K) (x : Kˣ) :
    (T.evalCircle x : ℂ) = T.eval (x : K) := rfl

/-! ### The modulus `(q)` -/

/-- The modulus `(q)`, with empty infinite part. -/
noncomputable def qMod (K : Type*) [Field K] [NumberField K] (q : ℕ) [NeZero q] : Modulus K where
  finitePart := Ideal.span {((q : ℕ) : 𝓞 K)}
  finitePart_ne_bot := by
    rw [Ne, Ideal.span_singleton_eq_bot, Nat.cast_eq_zero]
    exact NeZero.ne q
  infinitePart := ∅

@[simp] theorem qMod_finitePart (q : ℕ) [NeZero q] :
    (qMod K q).finitePart = Ideal.span {((q : ℕ) : 𝓞 K)} := rfl

@[simp] theorem qMod_infinitePart (q : ℕ) [NeZero q] : (qMod K q).infinitePart = ∅ := rfl

/-! ### Characters of finite groups, valued in the circle -/

/-- A character of a finite group, as a homomorphism to the circle. -/
noncomputable def circleOfChar {G : Type*} [CommGroup G] [Finite G] (η : G →* ℂˣ) :
    G →* Circle where
  toFun x := ⟨((η x : ℂˣ) : ℂ), mem_sphere_zero_iff_norm.2 (norm_char_eq_one η x)⟩
  map_one' := Circle.ext (by simp)
  map_mul' x y := Circle.ext (by
    show ((η (x * y) : ℂˣ) : ℂ) = ((η x : ℂˣ) : ℂ) * ((η y : ℂˣ) : ℂ)
    rw [map_mul, Units.val_mul])

@[simp] theorem coe_circleOfChar {G : Type*} [CommGroup G] [Finite G] (η : G →* ℂˣ) (x : G) :
    (circleOfChar η x : ℂ) = ((η x : ℂˣ) : ℂ) := rfl

/-! ### Grössencharacters -/

/-- **A unitary Grössencharacter mod `𝔪` with infinity type `λ_T`** (Hecke's ideal-theoretic
definition): `ψ` is multiplicative on the integral ideals prime to `𝔪`, of modulus one, and
`ψ((α)) = λ_T(α)` for `α ∈ 𝓞 K` with `α ≡ 1 mod 𝔪₀` and `α > 0` at the real places of `𝔪`. -/
structure GrossenChar (𝔪 : Modulus K) (T : InfType K) where
  /-- The character on integral ideals prime to `𝔪`. -/
  toHom : integralIdealsPrimeTo 𝔪 →* Circle
  /-- On principal ideals with a generator `≡ 1 mod 𝔪` it is `λ_T`. -/
  map_principal : ∀ (J : integralIdealsPrimeTo 𝔪) (α : 𝓞 K), α - 1 ∈ 𝔪.finitePart →
    (∀ w ∈ 𝔪.infinitePart, 0 < InfinitePlace.embedding_of_isReal w.2 (algebraMap (𝓞 K) K α)) →
    (J : Ideal (𝓞 K)) = Ideal.span {α} → (toHom J : ℂ) = T.eval (α : K)

namespace GrossenChar

variable {𝔪 : Modulus K} {T : InfType K}

open Classical in
/-- The value on all ideals, extended by `0` off the ideals prime to `𝔪`. -/
noncomputable def val (ψ : GrossenChar 𝔪 T) (J : Ideal (𝓞 K)) : ℂ :=
  if h : J ∈ integralIdealsPrimeTo 𝔪 then (ψ.toHom ⟨J, h⟩ : ℂ) else 0

theorem val_of_mem (ψ : GrossenChar 𝔪 T) {J : Ideal (𝓞 K)} (h : J ∈ integralIdealsPrimeTo 𝔪) :
    ψ.val J = (ψ.toHom ⟨J, h⟩ : ℂ) := by
  simp [val, h]

theorem val_of_not_mem (ψ : GrossenChar 𝔪 T) {J : Ideal (𝓞 K)}
    (h : J ∉ integralIdealsPrimeTo 𝔪) : ψ.val J = 0 := by
  simp [val, h]

theorem norm_val_of_mem (ψ : GrossenChar 𝔪 T) {J : Ideal (𝓞 K)}
    (h : J ∈ integralIdealsPrimeTo 𝔪) : ‖ψ.val J‖ = 1 := by
  rw [ψ.val_of_mem h]
  exact Circle.norm_coe _

theorem norm_val_le (ψ : GrossenChar 𝔪 T) (J : Ideal (𝓞 K)) : ‖ψ.val J‖ ≤ 1 := by
  by_cases h : J ∈ integralIdealsPrimeTo 𝔪
  · exact (ψ.norm_val_of_mem h).le
  · simp [ψ.val_of_not_mem h]

theorem val_one (ψ : GrossenChar 𝔪 T) : ψ.val 1 = 1 := by
  rw [ψ.val_of_mem (one_mem _)]
  have : (⟨1, one_mem _⟩ : integralIdealsPrimeTo 𝔪) = 1 := rfl
  rw [this, map_one]
  rfl

/-- `ψ` is completely multiplicative on all ideals. -/
theorem val_mul (ψ : GrossenChar 𝔪 T) (I J : Ideal (𝓞 K)) :
    ψ.val (I * J) = ψ.val I * ψ.val J := by
  by_cases hI : I ∈ integralIdealsPrimeTo 𝔪
  · by_cases hJ : J ∈ integralIdealsPrimeTo 𝔪
    · rw [ψ.val_of_mem hI, ψ.val_of_mem hJ, ψ.val_of_mem (mul_mem hI hJ)]
      have : (⟨I * J, mul_mem hI hJ⟩ : integralIdealsPrimeTo 𝔪) = ⟨I, hI⟩ * ⟨J, hJ⟩ := rfl
      rw [this, map_mul]
      rfl
    · have hIJ : I * J ∉ integralIdealsPrimeTo 𝔪 := fun h =>
        hJ (NumberFieldArithmetic.mem_integralIdealsAway_iff_isPrimeTo.mpr
          (Ideal.isPrimeTo_mul_iff.mp
            (NumberFieldArithmetic.mem_integralIdealsAway_iff_isPrimeTo.mp h)).2)
      rw [ψ.val_of_not_mem hIJ, ψ.val_of_not_mem hJ, mul_zero]
  · have hIJ : I * J ∉ integralIdealsPrimeTo 𝔪 := fun h =>
      hI (NumberFieldArithmetic.mem_integralIdealsAway_iff_isPrimeTo.mpr
        (Ideal.isPrimeTo_mul_iff.mp
          (NumberFieldArithmetic.mem_integralIdealsAway_iff_isPrimeTo.mp h)).1)
    rw [ψ.val_of_not_mem hIJ, ψ.val_of_not_mem hI, zero_mul]

/-- Twist by a ray class character of the same modulus. -/
noncomputable def twist (ψ : GrossenChar 𝔪 T) (η : RayClassCharacter 𝔪) : GrossenChar 𝔪 T where
  toHom := ψ.toHom * (circleOfChar η).comp (idealClass 𝔪)
  map_principal J α hα hpos hJ := by
    have h1 : idealClass 𝔪 J = 1 :=
      (idealClass_eq_one_iff_exists_generator J).mpr ⟨α, hα, hpos, hJ⟩
    rw [MonoidHom.mul_apply, MonoidHom.comp_apply, h1, map_one, mul_one]
    exact ψ.map_principal J α hα hpos hJ

theorem twist_val_of_mem (ψ : GrossenChar 𝔪 T) (η : RayClassCharacter 𝔪) {J : Ideal (𝓞 K)}
    (h : J ∈ integralIdealsPrimeTo 𝔪) :
    (ψ.twist η).val J = ψ.val J * ((η (idealClass 𝔪 ⟨J, h⟩) : ℂˣ) : ℂ) := by
  rw [val_of_mem _ h, val_of_mem _ h]
  rfl

end GrossenChar

/-! ### Existence -/

/-- A fractional principal ideal equal to `1` is generated by a unit of `𝓞 K`. -/
theorem exists_unit_of_spanSingleton_eq_one {x : Kˣ}
    (h : FractionalIdeal.spanSingleton (𝓞 K)⁰ (x : K) = 1) :
    ∃ u : (𝓞 K)ˣ, ((u : 𝓞 K) : K) = (x : K) := by
  have hx : (x : K) ∈ (1 : FractionalIdeal (𝓞 K)⁰ K) :=
    h ▸ FractionalIdeal.mem_spanSingleton_self _ _
  obtain ⟨a, ha⟩ := (FractionalIdeal.mem_one_iff _).mp hx
  have h' : FractionalIdeal.spanSingleton (𝓞 K)⁰ ((x⁻¹ : Kˣ) : K) = 1 := by
    have := FractionalIdeal.spanSingleton_mul_spanSingleton (S := (𝓞 K)⁰)
      (x : K) ((x⁻¹ : Kˣ) : K)
    rw [h, one_mul, Units.mul_inv, FractionalIdeal.spanSingleton_one] at this
    exact this
  have hx' : ((x⁻¹ : Kˣ) : K) ∈ (1 : FractionalIdeal (𝓞 K)⁰ K) :=
    h' ▸ FractionalIdeal.mem_spanSingleton_self _ _
  obtain ⟨b, hb⟩ := (FractionalIdeal.mem_one_iff _).mp hx'
  have hab : a * b = 1 := by
    apply RingOfIntegers.coe_injective
    have : algebraMap (𝓞 K) K (a * b) = 1 := by rw [map_mul, ha, hb, Units.mul_inv]
    simpa using this
  exact ⟨⟨a, b, hab, by rw [mul_comm]; exact hab⟩, ha⟩

/-- **Existence of a Grössencharacter with prescribed infinity type**: `λ_T` must be trivial on
the units `≡ 1 mod 𝔪`. -/
theorem exists_grossenChar (𝔪 : Modulus K) (T : InfType K)
    (hU : ∀ u : (𝓞 K)ˣ, (u : 𝓞 K) - 1 ∈ 𝔪.finitePart →
      (∀ w ∈ 𝔪.infinitePart,
        0 < InfinitePlace.embedding_of_isReal w.2 (algebraMap (𝓞 K) K (u : 𝓞 K))) →
      T.eval ((u : 𝓞 K) : K) = 1) :
    Nonempty (GrossenChar 𝔪 T) := by
  let lam : congruenceSubgroup 𝔪 →* Circle := T.evalCircle.comp (congruenceSubgroup 𝔪).subtype
  have hker : (rayHom 𝔪).ker ≤ lam.ker := by
    intro x hx
    rw [MonoidHom.mem_ker] at hx ⊢
    have h1 : toPrincipalIdeal (𝓞 K) K (x : Kˣ) = 1 := by
      rw [← coe_rayHom, hx]; rfl
    have h2 : FractionalIdeal.spanSingleton (𝓞 K)⁰ ((x : Kˣ) : K) = 1 := by
      have := congrArg (fun I : (FractionalIdeal (𝓞 K)⁰ K)ˣ => (I : FractionalIdeal (𝓞 K)⁰ K)) h1
      simpa using this
    obtain ⟨u, hu⟩ := exists_unit_of_spanSingleton_eq_one h2
    have hc : IsCongrOne 𝔪 (x : Kˣ) := mem_congruenceSubgroup.mp x.2
    apply Circle.ext
    show T.eval ((x : Kˣ) : K) = ((1 : Circle) : ℂ)
    rw [← hu, Circle.coe_one]
    refine hU u (sub_one_mem_of_isCongrOne hu.symm hc) fun w hw => ?_
    have := (isCongrOne_iff.mp hc).2 w hw
    rwa [← hu] at this
  obtain ⟨g, hg⟩ := exists_circle_extension_of_hom (rayHom 𝔪) lam hker
  refine ⟨{ toHom := g.comp (NumberFieldArithmetic.integralIdealsAwayHom K 𝔪.support)
            map_principal := fun J α hα hpos hJ => ?_ }⟩
  have hαne : algebraMap (𝓞 K) K α ≠ 0 := by
    have := ne_zero_of_coe_eq_span_singleton hJ
    simpa using this
  have hc : IsCongrOne 𝔪 (Units.mk0 _ hαne) := isCongrOne_of_sub_one_mem rfl hα hpos
  have hJx : NumberFieldArithmetic.integralIdealsAwayHom K 𝔪.support J =
      rayHom 𝔪 ⟨Units.mk0 _ hαne, mem_congruenceSubgroup.mpr hc⟩ := by
    apply Subtype.ext
    apply Units.ext
    rw [coe_rayHom, NumberFieldArithmetic.coe_integralIdealsAwayHom, hJ]
    simp
  rw [MonoidHom.comp_apply, hJx, hg]
  rfl

end ManinKP.Kai
