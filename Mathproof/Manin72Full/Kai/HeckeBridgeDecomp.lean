module

public import Mathproof.Manin72Full.Kai.HeckeBridgeDefs

@[expose] public section

/-! # F3 bridge, part 2: decomposition of `idealVal` into Grössencharacters

For `J` prime to `q` and `α ≡ 1 mod q`, `idealVal(J·(α)) = idealVal(J)·λ_T(α)`. So for any
Grössencharacter `ψ` mod `(q)` of infinity type `T`, `idealVal · conj ψ` is a function on the ray
class group mod `(q)`; finite Fourier analysis on that group writes `idealVal` on the ideals prime
to `q` as a combination of the twists `ψ·η`, with coefficients of modulus `≤ 1`
(`idealVal_decomp`). This does the torsor decomposition of `Φ` and the isolation of the ideal
class `[a]⁻¹` in one step. If no such `ψ` exists, `idealVal` vanishes identically
(`idealVal_eq_zero_of_isEmpty`).
-/

namespace ManinKP.Kai

open TauCeti TauCeti.GlobalNumberFields NumberField NumberField.InfinitePlace IsDedekindDomain
  Module
open scoped ComplexConjugate

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) {q : ℕ} [NeZero q] (Φ : (ι → ℤ) → ℂ) (T : InfType K)

/-- `Φ(xα) = Φ(x)` for `x ∈ a`, `α ≡ 1 mod q`. -/
theorem resPart_mul_congr (hΦ : QPeriodic q Φ) {x α : 𝓞 K} (hx : x ∈ a)
    (hα : α - 1 ∈ Ideal.span {((q : ℕ) : 𝓞 K)}) : resPart β Φ (x * α) = resPart β Φ x := by
  obtain ⟨γ, hγ⟩ := Ideal.mem_span_singleton'.mp hα
  have hxα : x * α ∈ a := a.mul_mem_right _ hx
  have hy : x * γ ∈ a := a.mul_mem_right _ hx
  have heq : (⟨x * α, hxα⟩ : a) = ⟨x, hx⟩ + ((q : ℕ) : ℤ) • (⟨x * γ, hy⟩ : a) := by
    apply Subtype.ext
    have hα' : α = 1 + γ * q := by rw [hγ]; ring
    show x * α = ((⟨x, hx⟩ + ((q : ℕ) : ℤ) • (⟨x * γ, hy⟩ : a) : a) : 𝓞 K)
    rw [Submodule.coe_add, AddSubgroupClass.coe_zsmul, zsmul_eq_mul, hα']
    push_cast
    ring
  unfold resPart
  rw [dif_pos hxα, dif_pos hx, heq, map_add, map_zsmul,
    ← hΦ (fun i => β.repr ⟨x, hx⟩ i) (fun i => β.repr ⟨x * γ, hy⟩ i)]
  congr 1

/-- `ψ(xα) = ψ(x) λ_T(α)` on elements, for `x ∈ a`, `α ≡ 1 mod q`. -/
theorem heckeVal_mul_congr (hΦ : QPeriodic q Φ) {x α : 𝓞 K} (hx : x ∈ a) (hx0 : x ≠ 0)
    (hα0 : α ≠ 0) (hα : α - 1 ∈ Ideal.span {((q : ℕ) : 𝓞 K)}) :
    heckeVal β Φ T (x * α) = heckeVal β Φ T x * T.eval (α : K) := by
  unfold heckeVal
  rw [resPart_mul_congr β Φ hΦ hx hα]
  have h : ((x * α : 𝓞 K) : K) = (x : K) * (α : K) := by simp
  rw [h, T.eval_mul _ _ (RingOfIntegers.coe_ne_zero_iff.mpr hx0)
    (RingOfIntegers.coe_ne_zero_iff.mpr hα0)]
  ring

/-- `idealVal(J·(α)) = idealVal(J)·λ_T(α)` for `α ≡ 1 mod q`. -/
theorem idealVal_mul_span (hΦ : QPeriodic q Φ) (hU : UnitTwisted β Φ T) (J : Ideal (𝓞 K))
    (hJ : a * J ≠ ⊥) {α : 𝓞 K} (hα0 : α ≠ 0) (hα : α - 1 ∈ Ideal.span {((q : ℕ) : 𝓞 K)}) :
    idealVal β Φ T (J * Ideal.span {α}) = idealVal β Φ T J * T.eval (α : K) := by
  by_cases hP : (a * J).IsPrincipal
  · obtain ⟨⟨x, hx⟩⟩ := hP
    have hx' : Ideal.span {x} = a * J := hx.symm
    have hx0 : x ≠ 0 := by
      rintro rfl
      apply hJ
      rw [← hx']
      simp
    have hxm : x ∈ a * J := by rw [← hx']; exact Ideal.mem_span_singleton_self x
    have hxa : x ∈ a := Ideal.mul_le_left hxm
    rw [idealVal_eq_of_span β Φ T hU J x hx0 hx',
      idealVal_eq_of_span β Φ T hU _ (x * α) (mul_ne_zero hx0 hα0)
        (by rw [← mul_assoc, ← hx', Ideal.span_singleton_mul_span_singleton])]
    exact heckeVal_mul_congr β Φ T hΦ hxa hx0 hα0 hα
  · have hP' : ¬ (a * (J * Ideal.span {α})).IsPrincipal := by
      rintro ⟨⟨y, hy⟩⟩
      have hy' : Ideal.span {y} = a * J * Ideal.span {α} := by rw [mul_assoc]; exact hy.symm
      have hymem : y ∈ a * J * Ideal.span {α} := by
        rw [← hy']; exact Ideal.mem_span_singleton_self y
      obtain ⟨z, hz, rfl⟩ := Ideal.mem_mul_span_singleton.mp hymem
      apply hP
      refine ⟨⟨z, ?_⟩⟩
      have hα' : Ideal.span {α} ≠ (⊥ : Ideal (𝓞 K)) := by
        rw [Ne, Ideal.span_singleton_eq_bot]; exact hα0
      rw [← Ideal.span_singleton_mul_span_singleton] at hy'
      exact (mul_right_cancel₀ hα' hy').symm
    unfold idealVal
    rw [dif_neg hP, dif_neg hP', zero_mul]

/-- If some unit `≡ 1 mod q` has `λ_T ≠ 1`, a unit-twisted `Φ λ_T` vanishes. -/
theorem idealVal_eq_zero_of_unit (hΦ : QPeriodic q Φ) (hU : UnitTwisted β Φ T) (u : (𝓞 K)ˣ)
    (hu : (u : 𝓞 K) - 1 ∈ Ideal.span {((q : ℕ) : 𝓞 K)}) (hne : T.eval ((u : 𝓞 K) : K) ≠ 1)
    (J : Ideal (𝓞 K)) (hJ : a * J ≠ ⊥) : idealVal β Φ T J = 0 := by
  by_cases hP : (a * J).IsPrincipal
  · obtain ⟨⟨x, hx⟩⟩ := hP
    have hx' : Ideal.span {x} = a * J := hx.symm
    have hx0 : x ≠ 0 := by
      rintro rfl
      apply hJ
      rw [← hx']
      simp
    have hxm : x ∈ a * J := by rw [← hx']; exact Ideal.mem_span_singleton_self x
    have hxa : x ∈ a := Ideal.mul_le_left hxm
    rw [idealVal_eq_of_span β Φ T hU J x hx0 hx']
    have h1 : heckeVal β Φ T (x * u) = heckeVal β Φ T x := by
      rw [mul_comm]; exact hU u x hxa hx0
    have h2 := heckeVal_mul_congr β Φ T hΦ hxa hx0 u.ne_zero hu
    rw [h1] at h2
    have h3 : heckeVal β Φ T x * (T.eval ((u : 𝓞 K) : K) - 1) = 0 := by
      rw [mul_sub, mul_one, ← h2, sub_self]
    exact (mul_eq_zero.mp h3).resolve_right (sub_ne_zero.mpr hne)
  · unfold idealVal
    rw [dif_neg hP]

/-- **Degenerate case.** If there is no Grössencharacter mod `(q)` of infinity type `T`, a
unit-twisted `Φ λ_T` vanishes on all nonzero ideals. -/
theorem idealVal_eq_zero_of_isEmpty (hΦ : QPeriodic q Φ) (hU : UnitTwisted β Φ T)
    (h : IsEmpty (GrossenChar (qMod K q) T)) (J : Ideal (𝓞 K)) (hJ : a * J ≠ ⊥) :
    idealVal β Φ T J = 0 := by
  by_contra hne
  have hex : Nonempty (GrossenChar (qMod K q) T) :=
    exists_grossenChar _ T fun u hu _ => by
      by_contra hu1
      exact hne (idealVal_eq_zero_of_unit β Φ T hΦ hU u hu hu1 J hJ)
  exact hex.elim fun ψ => h.false ψ

/-- `|idealVal| ≤ 1`. -/
theorem norm_idealVal_le (hb : ∀ v, ‖Φ v‖ ≤ 1) (hU : UnitTwisted β Φ T) (J : Ideal (𝓞 K))
    (hJ : a * J ≠ ⊥) : ‖idealVal β Φ T J‖ ≤ 1 := by
  by_cases hP : (a * J).IsPrincipal
  · obtain ⟨⟨x, hx⟩⟩ := hP
    have hx' : Ideal.span {x} = a * J := hx.symm
    have hx0 : x ≠ 0 := by
      rintro rfl
      apply hJ
      rw [← hx']
      simp
    rw [idealVal_eq_of_span β Φ T hU J x hx0 hx']
    unfold heckeVal
    rw [norm_mul, T.norm_eval _ (RingOfIntegers.coe_ne_zero_iff.mpr hx0), mul_one]
    unfold resPart
    split_ifs
    · exact hb _
    · simp
  · unfold idealVal
    rw [dif_neg hP]
    simp

theorem ne_bot_of_mem_integralIdealsPrimeTo {𝔪 : Modulus K} (J : integralIdealsPrimeTo 𝔪) :
    (J : Ideal (𝓞 K)) ≠ ⊥ :=
  (Modulus.isCoprimeTo_iff_sup_eq_top.mp (Modulus.mem_integralIdealsPrimeTo.mp J.2)).1

/-- `idealVal · conj ψ` on the ideals prime to `q`. -/
noncomputable def classG (ψ : GrossenChar (qMod K q) T) (J : integralIdealsPrimeTo (qMod K q)) :
    ℂ :=
  idealVal β Φ T (J : Ideal (𝓞 K)) * conj (ψ.toHom J : ℂ)

theorem classG_mul (ha : a ≠ ⊥) (hΦ : QPeriodic q Φ) (hU : UnitTwisted β Φ T)
    (ψ : GrossenChar (qMod K q) T) (J P : integralIdealsPrimeTo (qMod K q)) (α : 𝓞 K)
    (hα : α - 1 ∈ Ideal.span {((q : ℕ) : 𝓞 K)}) (hP : (P : Ideal (𝓞 K)) = Ideal.span {α}) :
    classG β Φ T ψ (J * P) = classG β Φ T ψ J := by
  have hα0 : α ≠ 0 := ne_zero_of_coe_eq_span_singleton hP
  have hJ0 : a * (J : Ideal (𝓞 K)) ≠ ⊥ := fun h =>
    (Ideal.mul_eq_bot.mp h).elim ha (ne_bot_of_mem_integralIdealsPrimeTo J)
  have hψ : (ψ.toHom P : ℂ) = T.eval (α : K) :=
    ψ.map_principal P α hα (fun w hw => absurd hw (Finset.notMem_empty _)) hP
  have h1 : T.eval (α : K) * conj (T.eval (α : K)) = 1 := by
    rw [Complex.mul_conj', T.norm_eval _ (RingOfIntegers.coe_ne_zero_iff.mpr hα0)]
    simp
  unfold classG
  rw [Submonoid.coe_mul, hP, idealVal_mul_span β Φ T hΦ hU _ hJ0 hα0 hα, map_mul, Circle.coe_mul,
    hψ, map_mul]
  calc idealVal β Φ T (J : Ideal (𝓞 K)) * T.eval (α : K) *
        (conj (ψ.toHom J : ℂ) * conj (T.eval (α : K)))
      = idealVal β Φ T (J : Ideal (𝓞 K)) * conj (ψ.toHom J : ℂ) *
          (T.eval (α : K) * conj (T.eval (α : K))) := by ring
    _ = _ := by rw [h1, mul_one]

/-- `idealVal · conj ψ` is a function of the ray class mod `(q)`. -/
theorem classG_congr (ha : a ≠ ⊥) (hΦ : QPeriodic q Φ) (hU : UnitTwisted β Φ T)
    (ψ : GrossenChar (qMod K q) T) {J J' : integralIdealsPrimeTo (qMod K q)}
    (h : idealClass (qMod K q) J = idealClass (qMod K q) J') :
    classG β Φ T ψ J = classG β Φ T ψ J' := by
  obtain ⟨J'', hJ''⟩ := idealClass_surjective (qMod K q) (idealClass (qMod K q) J')⁻¹
  have h1 : idealClass (qMod K q) (J * J'') = 1 := by rw [map_mul, hJ'', h, mul_inv_cancel]
  have h2 : idealClass (qMod K q) (J' * J'') = 1 := by rw [map_mul, hJ'', mul_inv_cancel]
  obtain ⟨α, hα, -, hαJ⟩ := (idealClass_eq_one_iff_exists_generator _).mp h1
  obtain ⟨α', hα', -, hαJ'⟩ := (idealClass_eq_one_iff_exists_generator _).mp h2
  rw [← classG_mul β Φ T ha hΦ hU ψ J (J' * J'') α' hα' hαJ',
    ← classG_mul β Φ T ha hΦ hU ψ J' (J * J'') α hα hαJ]
  congr 1
  exact mul_left_comm _ _ _

/-- The class function `r ↦ idealVal(J)·conj ψ(J)`, `J` any integral ideal in the ray class `r`. -/
noncomputable def classFn (ψ : GrossenChar (qMod K q) T) (r : RayClassGroup (qMod K q)) : ℂ :=
  classG β Φ T ψ (Classical.choose (idealClass_surjective (qMod K q) r))

theorem classFn_idealClass (ha : a ≠ ⊥) (hΦ : QPeriodic q Φ) (hU : UnitTwisted β Φ T)
    (ψ : GrossenChar (qMod K q) T) (J : integralIdealsPrimeTo (qMod K q)) :
    classFn β Φ T ψ (idealClass (qMod K q) J) = classG β Φ T ψ J :=
  classG_congr β Φ T ha hΦ hU ψ (Classical.choose_spec (idealClass_surjective (qMod K q) _))

/-- **Decomposition into Grössencharacters.** For a unit-twisted `Φ λ_T` and any Grössencharacter
`ψ` mod `(q)` of infinity type `T`, on the ideals prime to `q`
`idealVal = Σ_η c_η · (ψ η)`, `η` over the ray class characters mod `(q)`, with `|c_η| ≤ 1`; and
`#Cl_q · c_1 = Σ_r (idealVal · conj ψ)(r)`. -/
theorem idealVal_decomp (ha : a ≠ ⊥) (hΦ : QPeriodic q Φ) (hb : ∀ v, ‖Φ v‖ ≤ 1)
    (hU : UnitTwisted β Φ T) (ψ : GrossenChar (qMod K q) T) :
    ∃ c : RayClassCharacter (qMod K q) → ℂ, (∀ η, ‖c η‖ ≤ 1) ∧
      (∀ J ∈ integralIdealsPrimeTo (qMod K q),
        idealVal β Φ T J = ∑ η : RayClassCharacter (qMod K q), c η * (ψ.twist η).val J) ∧
      (Nat.card (RayClassGroup (qMod K q)) : ℂ) * c 1 =
        ∑ᶠ r : RayClassGroup (qMod K q), classFn β Φ T ψ r := by
  have hg : ∀ r, ‖classFn β Φ T ψ r‖ ≤ 1 := fun r => by
    unfold classFn classG
    rw [norm_mul, RCLike.norm_conj, Circle.norm_coe, mul_one]
    exact norm_idealVal_le β Φ T hb hU _ fun h =>
      (Ideal.mul_eq_bot.mp h).elim ha (ne_bot_of_mem_integralIdealsPrimeTo _)
  obtain ⟨c, hc, hdec, hc1⟩ := fourier_decomp (classFn β Φ T ψ) hg
  refine ⟨c, hc, fun J hJ => ?_, hc1⟩
  have h1 := hdec (idealClass (qMod K q) ⟨J, hJ⟩)
  rw [classFn_idealClass β Φ T ha hΦ hU ψ] at h1
  have hψ : conj (ψ.toHom ⟨J, hJ⟩ : ℂ) * (ψ.toHom ⟨J, hJ⟩ : ℂ) = 1 := by
    rw [Complex.conj_mul', Circle.norm_coe]
    simp
  have h2 : idealVal β Φ T J = classG β Φ T ψ ⟨J, hJ⟩ * (ψ.toHom ⟨J, hJ⟩ : ℂ) := by
    unfold classG
    rw [mul_assoc, hψ, mul_one]
  rw [h2, h1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [GrossenChar.twist_val_of_mem _ _ hJ, ψ.val_of_mem hJ]
  ring

end ManinKP.Kai
