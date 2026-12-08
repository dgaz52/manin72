module

public import Mathproof.Manin72Full.Kai.TypeIIIdealClass
public import Mathlib.NumberTheory.NumberField.ClassNumber

@[expose] public section

/-! # F2-2 (KaiCor92U2 campaign): the finitely many ideal-class data of the Type II estimate

* `exists_class_cover`: a finite set `s` of nonzero ideals such that every nonzero `𝔪` has some
  `b ∈ s` with `𝔪 b` principal (finiteness of the class group).
* `exists_class_data`: moreover every `b ∈ s` has a cofactor: `c ≠ 0`, `g ≠ 0` with
  `b c = (g) a`. These `(b, c, g)` are the data of `typeII_class_sq_le`; the bilinear map `m`
  is `exists_mulDivCoord` for any choice of bases.
-/

set_option linter.unusedSectionVars false

namespace ManinKP.Kai.TypeII

open ManinKP.PrimeAP3 NumberField Module Finset

open scoped Classical nonZeroDivisors

variable (K : Type*) [Field K] [NumberField K]

/-- Finitely many ideals represent the inverse of every ideal class. -/
theorem exists_class_cover : ∃ s : Finset (Ideal (𝓞 K)), (∀ b ∈ s, b ≠ ⊥) ∧
    ∀ 𝔪 : Ideal (𝓞 K), 𝔪 ≠ ⊥ → ∃ b ∈ s, Submodule.IsPrincipal (𝔪 * b) := by
  have hrep : ∀ C : ClassGroup (𝓞 K), ∃ I : (Ideal (𝓞 K))⁰, ClassGroup.mk0 I = C :=
    ClassGroup.mk0_surjective
  choose rep hrep using hrep
  refine ⟨Finset.univ.image (fun C => (rep C : Ideal (𝓞 K))), ?_, ?_⟩
  · intro b hb
    obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hb
    exact mem_nonZeroDivisors_iff_ne_zero.mp (rep C).2
  · intro 𝔪 h𝔪
    have h𝔪' : 𝔪 ∈ (Ideal (𝓞 K))⁰ := mem_nonZeroDivisors_iff_ne_zero.mpr h𝔪
    refine ⟨rep (ClassGroup.mk0 ⟨𝔪, h𝔪'⟩)⁻¹,
      Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩, ?_⟩
    have hmul : 𝔪 * (rep (ClassGroup.mk0 ⟨𝔪, h𝔪'⟩)⁻¹ : Ideal (𝓞 K)) ∈ (Ideal (𝓞 K))⁰ :=
      mul_mem h𝔪' (rep _).2
    rw [← ClassGroup.mk0_eq_one_iff hmul]
    have e : (⟨_, hmul⟩ : (Ideal (𝓞 K))⁰) =
        ⟨𝔪, h𝔪'⟩ * rep (ClassGroup.mk0 ⟨𝔪, h𝔪'⟩)⁻¹ := rfl
    rw [e, map_mul, hrep, mul_inv_cancel]

variable {K}

/-- **The ideal-class data of the Type II estimate.** -/
theorem exists_class_data {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) :
    ∃ s : Finset (Ideal (𝓞 K)),
      (∀ b ∈ s, b ≠ ⊥ ∧ ∃ (c : Ideal (𝓞 K)) (g : 𝓞 K), c ≠ ⊥ ∧ g ≠ 0 ∧
        b * c = Ideal.span {g} * a) ∧
      ∀ 𝔪 : Ideal (𝓞 K), 𝔪 ≠ ⊥ → ∃ b ∈ s, Submodule.IsPrincipal (𝔪 * b) := by
  obtain ⟨s, hs0, hs⟩ := exists_class_cover K
  refine ⟨s, fun b hb => ⟨hs0 b hb, ?_⟩, hs⟩
  obtain ⟨b', hb's, hprin⟩ := hs b (hs0 b hb)
  have hb'0 := hs0 b' hb's
  obtain ⟨g, hg⟩ := hprin.principal
  have hg' : b * b' = Ideal.span {g} := hg
  have hbb : b * b' ≠ ⊥ := mul_ne_zero (hs0 b hb) hb'0
  refine ⟨a * b', g, mul_ne_zero ha hb'0, ?_, ?_⟩
  · rintro rfl
    apply hbb
    rw [hg', Ideal.span_singleton_eq_bot]
  · rw [← hg', mul_comm a b', ← mul_assoc]

end ManinKP.Kai.TypeII
