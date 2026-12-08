module

public import Mathproof.Manin72Full.Kai.GrossenLGaussRoot

@[expose] public section

/-!
# Grössencharacter functional equation, step 7: one class-independent Gauss constant  (lane F15)

`heckeGaussW χ = W(y₀) · χ((y₀)𝔣𝔡)` with `W(y) = g(y) · λ̄(y)` (`heckeGaussTwist`).

* `heckeGaussW_spec`: `W(y) · χ((y)𝔣𝔡) = heckeGaussW χ` for EVERY `y` with `(y)𝔣𝔡` integral and prime
  to `𝔣`;
* `norm_heckeGaussW_sq`: `‖heckeGaussW χ‖² = N𝔣`;
* `heckeClassCoeff_mul_cosetDualWeight_mul_archChar` (G3): for every class representative `J`
  prime to `𝔣` and every `b ≠ 0`, `n ≠ 0` with `𝔟 = (b/n)·J𝔣𝔡` integral,
  `χ(J)⁻¹ · cosetDualWeight (scaleTrace (1/n) σ(b)) · λ̄(b) = heckeGaussW χ · conj χ(𝔟)`,
  where `χ(·) = heckeMultiplicativeWeight χ` vanishes off the ideals prime to `𝔣`.
-/

open Complex IsDedekindDomain NumberField NumberField.InfinitePlace
  NumberField.InfinitePlace.Completion NumberField.mixedEmbedding
  NumberField.Units Set Submodule
  TauCeti TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
  TauCeti.NumberField.mixedEmbedding TauCeti.LFunctions Topology
open scoped BigOperators ComplexConjugate NumberField nonZeroDivisors

namespace ManinKP.Kai

noncomputable section

attribute [local instance] Classical.propDecidable

variable {K : Type*} [Field K] [NumberField K]

/-! ### Elementary ideal lemmas -/

omit [NumberField K] in
theorem exists_mem_ne_zero_sub_one_mem {I 𝔣 : Ideal (𝓞 K)} (hI : I ≠ ⊥) (h : I ⊔ 𝔣 = ⊤) :
    ∃ e ∈ I, e ≠ 0 ∧ e - 1 ∈ 𝔣 := by
  obtain ⟨e, he, f, hf, hef⟩ :=
    Submodule.mem_sup.mp (h ▸ Submodule.mem_top : (1 : 𝓞 K) ∈ I ⊔ 𝔣)
  by_cases he0 : e = 0
  · have h𝔣 : 𝔣 = ⊤ := by
      rw [he0, zero_add] at hef
      rw [Ideal.eq_top_iff_one, ← hef]
      exact hf
    obtain ⟨e', he', he'0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    exact ⟨e', he', he'0, by rw [h𝔣]; exact Submodule.mem_top⟩
  · refine ⟨e, he, he0, ?_⟩
    have hsub : e - 1 = -f := by linear_combination hef
    rw [hsub]
    exact 𝔣.neg_mem hf

omit [NumberField K] in
theorem span_sup_eq_top_of_sub_one_mem {𝔣 : Ideal (𝓞 K)} {e : 𝓞 K} (h : e - 1 ∈ 𝔣) :
    Ideal.span {e} ⊔ 𝔣 = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  have h1 : (1 : 𝓞 K) = e + -(e - 1) := by ring
  rw [h1]
  exact Submodule.add_mem_sup (Ideal.mem_span_singleton_self e) (𝔣.neg_mem h)

theorem coprime_of_span_sup (χ : HeckeCharacter K) {a : 𝓞 K}
    (h : Ideal.span {a} ⊔ χ.finiteConductor = ⊤) :
    ∀ v ∈ (finiteConductorModulus χ).support, a ∉ v.asIdeal := by
  intro v hv ha
  have h𝔣 : χ.finiteConductor ≤ v.asIdeal :=
    Ideal.le_of_dvd ((mem_support_finiteConductorModulus_iff χ v).mp hv)
  have hle : (⊤ : Ideal (𝓞 K)) ≤ v.asIdeal :=
    h.symm.le.trans (sup_le ((Ideal.span_singleton_le_iff_mem (I := v.asIdeal)).mpr ha) h𝔣)
  exact v.isPrime.ne_top (top_le_iff.mp hle)

theorem isCoprimeTo_span_singleton (χ : HeckeCharacter K) {a : 𝓞 K} (ha0 : a ≠ 0)
    (h : Ideal.span {a} ⊔ χ.finiteConductor = ⊤) :
    (finiteConductorModulus χ).IsCoprimeTo (Ideal.span ({a} : Set (𝓞 K))) :=
  Modulus.isCoprimeTo_iff_sup_eq_top.mpr ⟨by rwa [Ne, Ideal.span_singleton_eq_bot], h⟩

theorem norm_heckeMultiplicativeWeight {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    {I : Ideal (𝓞 K)} (hI : (finiteConductorModulus χ).IsCoprimeTo I) :
    ‖heckeMultiplicativeWeight χ I‖ = 1 := by
  rw [heckeMultiplicativeWeight_apply_of_isCoprimeTo χ hI]
  exact norm_idealCharacter_apply hχ _

/-- `χ_f(a) · λ(a) = χ((a))`, in terms of the multiplicative ideal weight. -/
theorem heckeWeight_span_singleton {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (havg : heckeAvgImShift χ = 0) {a : 𝓞 K} (ha0 : a ≠ 0)
    (hcop : ∀ v ∈ (finiteConductorModulus χ).support, a ∉ v.asIdeal)
    (hcopI : (finiteConductorModulus χ).IsCoprimeTo (Ideal.span ({a} : Set (𝓞 K)))) :
    finiteCondWeightRing χ a *
        archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
          (mixedEmbedding K (algebraMap (𝓞 K) K a)) =
      heckeMultiplicativeWeight χ (Ideal.span ({a} : Set (𝓞 K))) := by
  have haK : ((a : 𝓞 K) : K) ≠ 0 := by exact_mod_cast ha0
  set aK : Kˣ := Units.mk0 (a : K) haK
  have hprin : toPrincipalIdeal (𝓞 K) K aK =
      FractionalIdeal.mk0 K ⟨Ideal.span {a},
        mem_nonZeroDivisors_of_ne_zero (Modulus.isCoprimeTo_iff.mp hcopI).1⟩ := by
    apply Units.ext
    rw [coe_toPrincipalIdeal]
    simp [aK]
  have hmem : toPrincipalIdeal (𝓞 K) K aK ∈ idealsPrimeTo (finiteConductorModulus χ) := by
    rw [hprin]; exact coe_mk0_mem_idealsPrimeTo hcopI
  rw [heckeMultiplicativeWeight_apply_of_isCoprimeTo χ hcopI]
  refine (finiteCondWeightRing_mul_archChar_eq_idealCharacter hχ havg ha0 hcop aK rfl hmem).trans
    ?_
  congr 2
  exact Subtype.ext hprin

/-- The conjugate infinity type is multiplicative up to conjugation. -/
theorem archChar_neg_mul {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (havg : heckeAvgImShift χ = 0) (x y : Kˣ) :
    archChar (heckeRealParity χ) (-heckeComplexFreq χ) (-heckeImagExp χ)
        (mixedEmbedding K ((x * y : Kˣ) : K)) =
      conj (archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
          (mixedEmbedding K (x : K))) *
        archChar (heckeRealParity χ) (-heckeComplexFreq χ) (-heckeImagExp χ)
          (mixedEmbedding K (y : K)) := by
  calc archChar (heckeRealParity χ) (-heckeComplexFreq χ) (-heckeImagExp χ)
        (mixedEmbedding K ((x * y : Kˣ) : K))
      = conj (archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
          (mixedEmbedding K ((x * y : Kˣ) : K))) := (conj_archChar _ _ _ _).symm
    _ = conj (archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
          (mixedEmbedding K (x : K))) *
        conj (archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
          (mixedEmbedding K (y : K))) := by
        rw [archChar_mixedEmbedding_mul hχ havg x y, map_mul]
    _ = conj (archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
          (mixedEmbedding K (x : K))) *
        archChar (heckeRealParity χ) (-heckeComplexFreq χ) (-heckeImagExp χ)
          (mixedEmbedding K (y : K)) :=
        congrArg₂ (· * ·) rfl (conj_archChar _ _ _ _)

theorem fracIdeal_cancel {S1 S2 Sβ Sy F D B0 B C : FractionalIdeal (𝓞 K)⁰ K}
    (hkey : S1 * S2 = Sβ * Sy) (h0 : S2 * F * D = B0) (h : Sy * F * D = B) (hβ : Sβ = B0 * C)
    (hB0 : B0 ≠ 0) : S1 = C * B := by
  refine mul_right_cancel₀ hB0 ?_
  calc S1 * B0 = (S1 * S2) * F * D := by rw [← h0]; ring
    _ = Sβ * (Sy * F * D) := by rw [hkey]; ring
    _ = C * B * B0 := by rw [h, hβ]; ring

omit [NumberField K] in
theorem fracIdeal_rel {Se Sη Sy F D Jf E B : FractionalIdeal (𝓞 K)⁰ K}
    (hy : Sy = Se * Sη) (hrel : Sη * Jf * F * D = B) (he : Se = Jf * E) :
    Sy * F * D = E * B := by
  rw [hy, he, ← hrel]; ring

theorem mul_conj_of_norm_one {z : ℂ} (hz : ‖z‖ = 1) : z * conj z = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp

theorem spec_aux {p q p' q' T T₀ B B₀ : ℂ} (hpp : p' = p) (hqq : q' = q)
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (h1 : conj p' * T = conj q' * T₀) (h2 : p * B = q * B₀) :
    T * B = T₀ * B₀ := by
  rw [hpp, hqq] at h1
  have hp' := mul_conj_of_norm_one hp
  have hq' := mul_conj_of_norm_one hq
  calc T * B = (p * conj p) * (T * B) := by rw [hp', one_mul]
    _ = (conj p * T) * (p * B) := by ring
    _ = (conj q * T₀) * (q * B₀) := by rw [h1, h2]
    _ = (q * conj q) * (T₀ * B₀) := by ring
    _ = T₀ * B₀ := by rw [hq', one_mul]

theorem main_aux {k Wc G Ab Aη Ay E' E wJ wE wB W : ℂ} (hk : k = wJ⁻¹) (hW1 : Wc = G)
    (hAb : Ab = Aη) (hA : Ay = conj E' * Aη) (hE : E' = E) (hEJ : E = wJ * wE)
    (hJ1 : ‖wJ‖ = 1) (hE1 : ‖E‖ = 1) (hspec : G * Ay * (wE * wB) = W) (hB1 : ‖wB‖ = 1) :
    k * Wc * Ab = W * conj wB := by
  have hJ0 : wJ ≠ 0 := norm_ne_zero_iff.mp (by rw [hJ1]; exact one_ne_zero)
  have hEc := mul_conj_of_norm_one hE1
  have hBc := mul_conj_of_norm_one hB1
  have hwE : wE = wJ⁻¹ * E := by rw [hEJ]; field_simp
  rw [hk, hW1, hAb, ← hspec, hA, hE, hwE]
  calc wJ⁻¹ * G * Aη = wJ⁻¹ * G * Aη * (E * conj E) * (wB * conj wB) := by
        rw [hEc, hBc]; ring
    _ = G * (conj E * Aη) * (wJ⁻¹ * E * wB) * conj wB := by ring

/-! ### The twisted Gauss sum and the constant `heckeGaussW` -/

/-- The `Fintype` structure on `𝓞 K ⧸ 𝔣` used for `heckeGaussTwist`. -/
@[instance_reducible] def heckeCondFintype (χ : HeckeCharacter K) :
    Fintype (𝓞 K ⧸ χ.finiteConductor) :=
  @Fintype.ofFinite _ (Ring.HasFiniteQuotients.finiteQuotient χ.finiteConductor_ne_bot)

/-- `W(y) = g(y) · λ̄(y)`: the Gauss sum of the finite part of `χ` against `t ↦ exp(2πi Tr(t y))`,
times the conjugate infinity type at `y`. -/
def heckeGaussTwist (χ : HeckeCharacter K) (y : K)
    (hy : y ∈ FractionalIdeal.dual ℤ ℚ (χ.finiteConductor : FractionalIdeal (𝓞 K)⁰ K)) : ℂ :=
  letI := heckeCondFintype χ
  gaussSum (heckeFiniteMulChar χ) (traceAddChar χ.finiteConductor y hy) *
    archChar (heckeRealParity χ) (-heckeComplexFreq χ) (-heckeImagExp χ) (mixedEmbedding K y)

/-- `W(y) · χ((y)𝔣𝔡)` does not depend on `y`. -/
theorem heckeGaussTwist_mul_weight_eq {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (havg : heckeAvgImShift χ = 0) (y y₀ : Kˣ)
    (hy : (y : K) ∈ FractionalIdeal.dual ℤ ℚ (χ.finiteConductor : FractionalIdeal (𝓞 K)⁰ K))
    (hy₀ : (y₀ : K) ∈ FractionalIdeal.dual ℤ ℚ (χ.finiteConductor : FractionalIdeal (𝓞 K)⁰ K))
    {𝔟 𝔟₀ : Ideal (𝓞 K)} (hcop : 𝔟 ⊔ χ.finiteConductor = ⊤)
    (hcop₀ : 𝔟₀ ⊔ χ.finiteConductor = ⊤)
    (heq : FractionalIdeal.spanSingleton (𝓞 K)⁰ (y : K) *
        (χ.finiteConductor : FractionalIdeal (𝓞 K)⁰ K) *
        (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) = (𝔟 : FractionalIdeal (𝓞 K)⁰ K))
    (heq₀ : FractionalIdeal.spanSingleton (𝓞 K)⁰ (y₀ : K) *
        (χ.finiteConductor : FractionalIdeal (𝓞 K)⁰ K) *
        (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) = (𝔟₀ : FractionalIdeal (𝓞 K)⁰ K)) :
    heckeGaussTwist χ (y : K) hy * heckeMultiplicativeWeight χ 𝔟 =
      heckeGaussTwist χ (y₀ : K) hy₀ * heckeMultiplicativeWeight χ 𝔟₀ := by
  let _ := heckeCondFintype χ
  have hF : ((χ.finiteConductor : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr χ.finiteConductor_ne_bot
  have hD : ((differentIdeal ℤ (𝓞 K) : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 K))
  have h𝔟₀ : 𝔟₀ ≠ ⊥ := fun hb ↦
    mul_ne_zero (mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr y₀.ne_zero) hF) hD
      (by rw [heq₀, hb, FractionalIdeal.coeIdeal_bot])
  have h𝔟₀' : ((𝔟₀ : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr h𝔟₀
  obtain ⟨β, hβmem, hβ0, hβ1⟩ := exists_mem_ne_zero_sub_one_mem h𝔟₀ hcop₀
  obtain ⟨𝔠, h𝔠⟩ : 𝔟₀ ∣ Ideal.span {β} := Ideal.dvd_span_singleton.mpr hβmem
  have hβsup : Ideal.span {β} ⊔ χ.finiteConductor = ⊤ := span_sup_eq_top_of_sub_one_mem hβ1
  have h𝔠sup : 𝔠 ⊔ χ.finiteConductor = ⊤ :=
    eq_top_iff.mpr (hβsup.symm.le.trans
      (sup_le_sup_right (Ideal.le_of_dvd ⟨𝔟₀, by rw [h𝔠, mul_comm]⟩) _))
  have hβK : algebraMap (𝓞 K) K β ≠ 0 := by
    have h : ((β : 𝓞 K) : K) ≠ 0 := by exact_mod_cast hβ0
    exact h
  have hS : FractionalIdeal.spanSingleton (𝓞 K)⁰
        (algebraMap (𝓞 K) K β * (y : K) / (y₀ : K)) =
      ((𝔠 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) *
        ((𝔟 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
    refine fracIdeal_cancel (S2 := FractionalIdeal.spanSingleton (𝓞 K)⁰ (y₀ : K))
      (Sβ := FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K β))
      (Sy := FractionalIdeal.spanSingleton (𝓞 K)⁰ (y : K)) ?_ heq₀ heq ?_ h𝔟₀'
    · rw [← map_mul, ← map_mul,
        div_mul_cancel₀ _ y₀.ne_zero]
    · rw [← FractionalIdeal.coeIdeal_span_singleton, h𝔠, FractionalIdeal.coeIdeal_mul]
  have hmem : algebraMap (𝓞 K) K β * (y : K) / (y₀ : K) ∈
      ((𝔠 * 𝔟 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [FractionalIdeal.coeIdeal_mul, ← hS]
    exact FractionalIdeal.mem_spanSingleton_self _ _
  obtain ⟨α, -, hα⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 K)⁰).mp hmem
  have hαspan : Ideal.span {α} = 𝔠 * 𝔟 :=
    (FractionalIdeal.coeIdeal_inj (K := K)).mp (by
      rw [FractionalIdeal.coeIdeal_span_singleton, hα, FractionalIdeal.coeIdeal_mul]
      exact hS)
  have hαK : algebraMap (𝓞 K) K α ≠ 0 := by
    rw [hα]
    exact div_ne_zero (mul_ne_zero hβK y.ne_zero) y₀.ne_zero
  have hα0 : α ≠ 0 := fun h ↦ hαK (by rw [h, map_zero])
  have hαsup : Ideal.span {α} ⊔ χ.finiteConductor = ⊤ := by
    rw [hαspan]
    exact Ideal.isCoprime_iff_sup_eq.mp
      ((Ideal.isCoprime_iff_sup_eq.mpr h𝔠sup).mul_left (Ideal.isCoprime_iff_sup_eq.mpr hcop))
  have hαcop := coprime_of_span_sup χ hαsup
  have hβcop := coprime_of_span_sup χ hβsup
  have hαI := isCoprimeTo_span_singleton χ hα0 hαsup
  have hβI := isCoprimeTo_span_singleton χ hβ0 hβsup
  have hunits : Units.mk0 (algebraMap (𝓞 K) K β) hβK * y =
      Units.mk0 (algebraMap (𝓞 K) K α) hαK * y₀ :=
    Units.ext (by
      rw [Units.val_mul, Units.val_mul, Units.val_mk0, Units.val_mk0, hα,
        div_mul_cancel₀ _ y₀.ne_zero])
  have hmulω : heckeMultiplicativeWeight χ (Ideal.span {β}) * heckeMultiplicativeWeight χ 𝔟 =
      heckeMultiplicativeWeight χ (Ideal.span {α}) * heckeMultiplicativeWeight χ 𝔟₀ := by
    rw [← map_mul, ← map_mul, hαspan, h𝔠]
    congr 1
    ring
  exact spec_aux (heckeWeight_span_singleton hχ havg hβ0 hβcop hβI)
    (heckeWeight_span_singleton hχ havg hα0 hαcop hαI)
    (norm_heckeMultiplicativeWeight hχ hβI) (norm_heckeMultiplicativeWeight hχ hαI)
    (heckeGaussTwist_ratio hχ havg hαcop hβcop (Units.mk0 _ hαK) (Units.mk0 _ hβK) rfl rfl
      y y₀ hy hy₀ hunits) hmulω

/-- **The root-number numerator** `W(y₀) · χ((y₀)𝔣𝔡)`; by `heckeGaussW_spec` it does not depend on
the choice of `y₀`. -/
def heckeGaussW (χ : HeckeCharacter K) : ℂ :=
  heckeGaussTwist χ
      ((exists_dual_mul_coprime χ.finiteConductor χ.finiteConductor_ne_bot).choose : K)
      (exists_dual_mul_coprime χ.finiteConductor
        χ.finiteConductor_ne_bot).choose_spec.choose_spec.2.2.1 *
    heckeMultiplicativeWeight χ
      (exists_dual_mul_coprime χ.finiteConductor χ.finiteConductor_ne_bot).choose_spec.choose

theorem heckeGaussW_spec {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (havg : heckeAvgImShift χ = 0) (y : Kˣ)
    (hy : (y : K) ∈ FractionalIdeal.dual ℤ ℚ (χ.finiteConductor : FractionalIdeal (𝓞 K)⁰ K))
    {𝔟 : Ideal (𝓞 K)} (hcop : 𝔟 ⊔ χ.finiteConductor = ⊤)
    (heq : FractionalIdeal.spanSingleton (𝓞 K)⁰ (y : K) *
        (χ.finiteConductor : FractionalIdeal (𝓞 K)⁰ K) *
        (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) = (𝔟 : FractionalIdeal (𝓞 K)⁰ K)) :
    heckeGaussTwist χ (y : K) hy * heckeMultiplicativeWeight χ 𝔟 = heckeGaussW χ :=
  heckeGaussTwist_mul_weight_eq hχ havg y _ hy _ hcop
    (exists_dual_mul_coprime χ.finiteConductor
      χ.finiteConductor_ne_bot).choose_spec.choose_spec.2.1 heq
    (exists_dual_mul_coprime χ.finiteConductor
      χ.finiteConductor_ne_bot).choose_spec.choose_spec.2.2.2

theorem norm_heckeGaussW_sq {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (havg : heckeAvgImShift χ = 0) :
    ‖heckeGaussW χ‖ ^ 2 = (Ideal.absNorm χ.finiteConductor : ℝ) := by
  obtain ⟨hne, hsup, hmem, heq⟩ := (exists_dual_mul_coprime χ.finiteConductor
    χ.finiteConductor_ne_bot).choose_spec.choose_spec
  rw [heckeGaussW, norm_mul, norm_heckeMultiplicativeWeight hχ
    (Modulus.isCoprimeTo_iff_sup_eq_top.mpr ⟨hne, hsup⟩), mul_one]
  exact @norm_heckeGaussTwist_sq K _ _ χ hχ havg (heckeCondFintype χ) _ hmem _ hsup heq

/-! ### G3 -/

/-- **G3: the Gauss-sum weight of every class is `heckeGaussW χ` times the conjugate character.**
With `𝔟 = (b/n)·J𝔣𝔡`:
`χ(J)⁻¹ · cosetDualWeight (scaleTrace (1/n) σ(b)) · λ̄(b) = heckeGaussW χ · conj χ(𝔟)`. -/
theorem heckeClassCoeff_mul_cosetDualWeight_mul_archChar {χ : HeckeCharacter K}
    (hχ : χ.shift = 0) (havg : heckeAvgImShift χ = 0) (J : (Ideal (𝓞 K))⁰)
    (hJ : (finiteConductorModulus χ).IsCoprimeTo (J : Ideal (𝓞 K)))
    [Fintype (idealLattice K (FractionalIdeal.mk0 K J) ⧸
      (idealLattice K (FractionalIdeal.mk0 K (J * ⟨χ.finiteConductor,
        mem_nonZeroDivisors_of_ne_zero χ.finiteConductor_ne_bot⟩))).comap
        (idealLattice K (FractionalIdeal.mk0 K J)).subtype)]
    {n : ℕ} (hn : n ≠ 0) {b : 𝓞 K} (hb : b ≠ 0) {𝔟 : Ideal (𝓞 K)}
    (hη : algebraMap (𝓞 K) K b / (n : K) ∈ FractionalIdeal.dual ℤ ℚ
      (((J : Ideal (𝓞 K)) * χ.finiteConductor : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K))
    (hrel : FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K b / (n : K)) *
        ((J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) *
        (χ.finiteConductor : FractionalIdeal (𝓞 K)⁰ K) *
        (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) = (𝔟 : FractionalIdeal (𝓞 K)⁰ K)) :
    ((χ.idealCharacter ⟨FractionalIdeal.mk0 K J, coe_mk0_mem_idealsPrimeTo hJ⟩)⁻¹ : ℂˣ) *
        cosetDualWeight
          (idealLattice K (FractionalIdeal.mk0 K (J * ⟨χ.finiteConductor,
            mem_nonZeroDivisors_of_ne_zero χ.finiteConductor_ne_bot⟩)))
          (idealLattice K (FractionalIdeal.mk0 K J)) (finiteCondLatticeWeight χ J)
          (scaleTrace K (n : ℝ)⁻¹ (mixedEmbedding K (algebraMap (𝓞 K) K b))) *
        archChar (heckeRealParity χ) (-heckeComplexFreq χ) (-heckeImagExp χ)
          (mixedEmbedding K (algebraMap (𝓞 K) K b)) =
      heckeGaussW χ * conj (heckeMultiplicativeWeight χ 𝔟) := by
  let _ := heckeCondFintype χ
  have hJne : (J : Ideal (𝓞 K)) ≠ ⊥ := nonZeroDivisors.ne_zero J.2
  have hJsup : (J : Ideal (𝓞 K)) ⊔ χ.finiteConductor = ⊤ :=
    (Modulus.isCoprimeTo_iff_sup_eq_top.mp hJ).2
  obtain ⟨e, heJ, he0, he1⟩ := exists_mem_ne_zero_sub_one_mem hJne hJsup
  obtain ⟨𝔢, h𝔢⟩ : (J : Ideal (𝓞 K)) ∣ Ideal.span {e} := Ideal.dvd_span_singleton.mpr heJ
  have hesup : Ideal.span {e} ⊔ χ.finiteConductor = ⊤ := span_sup_eq_top_of_sub_one_mem he1
  have h𝔢sup : 𝔢 ⊔ χ.finiteConductor = ⊤ :=
    eq_top_iff.mpr (hesup.symm.le.trans
      (sup_le_sup_right (Ideal.le_of_dvd ⟨(J : Ideal (𝓞 K)), by rw [h𝔢, mul_comm]⟩) _))
  have hecop := coprime_of_span_sup χ hesup
  have heI := isCoprimeTo_span_singleton χ he0 hesup
  have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hbK : algebraMap (𝓞 K) K b ≠ 0 := by
    have h : ((b : 𝓞 K) : K) ≠ 0 := by exact_mod_cast hb
    exact h
  have heK : algebraMap (𝓞 K) K e ≠ 0 := by
    have h : ((e : 𝓞 K) : K) ≠ 0 := by exact_mod_cast he0
    exact h
  have hηK : algebraMap (𝓞 K) K b / (n : K) ≠ 0 := div_ne_zero hbK hnK
  have hy := mul_mem_dual_conductor heJ hη
  have hF : ((χ.finiteConductor : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr χ.finiteConductor_ne_bot
  have hD : ((differentIdeal ℤ (𝓞 K) : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 K))
  have hJF : (((J : Ideal (𝓞 K)) : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr hJne
  have h𝔟ne : 𝔟 ≠ ⊥ := fun hb' ↦
    mul_ne_zero (mul_ne_zero (mul_ne_zero
      (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hηK) hJF) hF) hD
      (by rw [hrel, hb', FractionalIdeal.coeIdeal_bot])
  -- the scaling `σ(b) = n • σ(b / n)` does not change the infinity type
  have hv' : ∑ w : InfinitePlace K, (mult w : ℝ) * (-heckeImagExp χ) w = 0 := by
    simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, sum_mult_heckeImagExp_eq_zero,
      neg_zero]
  have hsm : mixedEmbedding K (algebraMap (𝓞 K) K b) =
      (n : ℝ) • mixedEmbedding K (algebraMap (𝓞 K) K b / (n : K)) := by
    have h1 : mixedEmbedding K ((n : K) * (algebraMap (𝓞 K) K b / (n : K))) =
        (n : ℝ) • mixedEmbedding K (algebraMap (𝓞 K) K b / (n : K)) := by
      rw [← nsmul_eq_mul, map_nsmul, Nat.cast_smul_eq_nsmul]
    rw [← h1]
    congr 1
    field_simp
  have hAb : archChar (heckeRealParity χ) (-heckeComplexFreq χ) (-heckeImagExp χ)
        (mixedEmbedding K (algebraMap (𝓞 K) K b)) =
      archChar (heckeRealParity χ) (-heckeComplexFreq χ) (-heckeImagExp χ)
        (mixedEmbedding K ((Units.mk0 _ hηK : Kˣ) : K)) := by
    rw [hsm]
    exact archChar_smul_pos _ _ _ hv' (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) _
  have hce : finiteCondWeightRing χ e = 1 :=
    (finiteCondWeightRing_eq_of_sub_mem χ he1).trans (finiteCondWeightRing_one χ)
  have hE : archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
        (mixedEmbedding K ((Units.mk0 _ heK : Kˣ) : K)) =
      heckeMultiplicativeWeight χ (Ideal.span {e}) := by
    have h := heckeWeight_span_singleton hχ havg he0 hecop heI
    rw [hce, one_mul] at h
    exact h
  have hEJ : heckeMultiplicativeWeight χ (Ideal.span {e}) =
      heckeMultiplicativeWeight χ (J : Ideal (𝓞 K)) * heckeMultiplicativeWeight χ 𝔢 := by
    rw [h𝔢, map_mul]
  have hk : (((χ.idealCharacter ⟨FractionalIdeal.mk0 K J, coe_mk0_mem_idealsPrimeTo hJ⟩)⁻¹ :
      ℂˣ) : ℂ) = (heckeMultiplicativeWeight χ (J : Ideal (𝓞 K)))⁻¹ := by
    rw [Units.val_inv_eq_inv_val, heckeMultiplicativeWeight_apply_of_isCoprimeTo χ hJ]
  have heqy : FractionalIdeal.spanSingleton (𝓞 K)⁰
        (algebraMap (𝓞 K) K e * (algebraMap (𝓞 K) K b / (n : K))) *
        (χ.finiteConductor : FractionalIdeal (𝓞 K)⁰ K) *
        (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) =
      ((𝔢 * 𝔟 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [FractionalIdeal.coeIdeal_mul]
    exact fracIdeal_rel (Se := FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K e))
      (map_mul (FractionalIdeal.spanSingleton (𝓞 K)⁰) _ _) hrel
      (by rw [← FractionalIdeal.coeIdeal_span_singleton, h𝔢, FractionalIdeal.coeIdeal_mul])
  have hW1 := cosetDualWeight_finiteCond_scaleTrace χ J hJ heJ he1 hn hη
  by_cases hB : 𝔟 ⊔ χ.finiteConductor = ⊤
  · have hcop𝔢𝔟 : 𝔢 * 𝔟 ⊔ χ.finiteConductor = ⊤ :=
      Ideal.isCoprime_iff_sup_eq.mp
        ((Ideal.isCoprime_iff_sup_eq.mpr h𝔢sup).mul_left (Ideal.isCoprime_iff_sup_eq.mpr hB))
    have hspec := heckeGaussW_spec hχ havg (Units.mk0 _ heK * Units.mk0 _ hηK) hy hcop𝔢𝔟 heqy
    rw [map_mul] at hspec
    exact main_aux hk hW1 hAb (archChar_neg_mul hχ havg (Units.mk0 _ heK) (Units.mk0 _ hηK)) hE
      hEJ (norm_heckeMultiplicativeWeight hχ hJ) (norm_heckeMultiplicativeWeight hχ heI) hspec
      (norm_heckeMultiplicativeWeight hχ (Modulus.isCoprimeTo_iff_sup_eq_top.mpr ⟨h𝔟ne, hB⟩))
  · have hB0 : heckeMultiplicativeWeight χ 𝔟 = 0 :=
      heckeMultiplicativeWeight_apply_of_not_isCoprimeTo χ
        (fun h ↦ hB (Modulus.isCoprimeTo_iff_sup_eq_top.mp h).2)
    have hG0 := gaussSum_traceAddChar_eq_zero χ hy (fun ⟨𝔟', h1, h2⟩ ↦ hB (by
      have hh : 𝔢 * 𝔟 = 𝔟' := (FractionalIdeal.coeIdeal_inj (K := K)).mp (heqy.symm.trans h2)
      have hle : 𝔟' ≤ 𝔟 := by rw [← hh]; exact Ideal.mul_le_right
      exact eq_top_iff.mpr (h1.symm.le.trans (sup_le_sup_right hle _))))
    rw [hW1, hG0, hB0]
    simp

end

end ManinKP.Kai
