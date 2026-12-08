module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Algebra.Category.Grp.Injective
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.GroupTheory.FiniteAbelian.CharacterOrthogonality
import all TauCeti.GroupTheory.FiniteAbelian.CharacterOrthogonality

@[expose] public section

/-! # F3 bridge, part 0: two abstract inputs

* `exists_circle_extension`: a unitary character of a subgroup of a commutative group extends to
  the whole group (the circle is divisible, hence injective).
* `fourier_decomp`: a function of modulus `≤ 1` on a finite commutative group is a combination of
  its characters with coefficients of modulus `≤ 1`.
-/

namespace ManinKP.Kai

/-- The circle is divisible. -/
noncomputable instance instDivisibleByAdditiveCircle : DivisibleBy (Additive Circle) ℤ :=
  Function.Surjective.divisibleBy (f := Circle.expHom)
    (fun x => by
      obtain ⟨t, ht⟩ := Circle.exp_surjective (Additive.toMul x)
      exact ⟨t, congrArg Additive.ofMul ht⟩)
    (fun a n => map_zsmul Circle.expHom n a)

/-- **Extension of unitary characters.** -/
theorem exists_circle_extension {A : Type*} [CommGroup A] (B : Subgroup A) (f : B →* Circle) :
    ∃ g : A →* Circle, ∀ b : B, g (b : A) = f b := by
  have hB : Module.Baer ℤ (Additive Circle) := Module.Baer.of_divisible _
  obtain ⟨h, hh⟩ := hB.extension_property_addMonoidHom (MonoidHom.toAdditive B.subtype)
    (fun x y hxy => Subtype.ext hxy) (MonoidHom.toAdditive f)
  refine ⟨MonoidHom.toAdditive.symm h, fun b => ?_⟩
  exact DFunLike.congr_fun hh (Additive.ofMul b)

/-- **Extension along a homomorphism**: a unitary character of `C` that is trivial on the kernel
of `φ : C → A` is the pull-back of a unitary character of `A`. -/
theorem exists_circle_extension_of_hom {C A : Type*} [Group C] [CommGroup A] (φ : C →* A)
    (f : C →* Circle) (h : φ.ker ≤ f.ker) : ∃ g : A →* Circle, ∀ c, g (φ c) = f c := by
  have hk : φ.rangeRestrict.ker ≤ f.ker := by rw [MonoidHom.ker_rangeRestrict]; exact h
  obtain ⟨g, hg⟩ := exists_circle_extension φ.range
    (φ.rangeRestrict.liftOfSurjective φ.rangeRestrict_surjective ⟨f, hk⟩)
  refine ⟨g, fun c => ?_⟩
  have h1 := hg (φ.rangeRestrict c)
  have h2 : ((φ.rangeRestrict c : φ.range) : A) = φ c := rfl
  rw [h2] at h1
  rw [h1]
  exact MonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨f, hk⟩ c

/-- Characters of a finite group have modulus one. -/
theorem norm_char_eq_one {G : Type*} [CommGroup G] [Finite G] (χ : G →* ℂˣ) (x : G) :
    ‖((χ x : ℂˣ) : ℂ)‖ = 1 := by
  have h : ((χ x : ℂˣ) : ℂ) ^ Nat.card G = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one', map_one, Units.val_one]
  exact Complex.norm_eq_one_of_pow_eq_one h Nat.card_pos.ne'

/-- **Finite Fourier decomposition with bounded coefficients.** -/
theorem fourier_decomp {G : Type*} [CommGroup G] [Finite G] (g : G → ℂ)
    (hg : ∀ x, ‖g x‖ ≤ 1) :
    ∃ c : (G →* ℂˣ) → ℂ, (∀ χ, ‖c χ‖ ≤ 1) ∧
      (∀ x, g x = ∑ χ : G →* ℂˣ, c χ * ((χ x : ℂˣ) : ℂ)) ∧
      (Nat.card G : ℂ) * c 1 = ∑ᶠ d : G, g d := by
  classical
  have := Fintype.ofFinite G
  have : NeZero (Monoid.exponent G : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  have hcard : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  refine ⟨fun χ => (Nat.card G : ℂ)⁻¹ * ∑ d, ((χ⁻¹ d : ℂˣ) : ℂ) * g d, fun χ => ?_, fun x => ?_, ?_⟩
  · rw [norm_mul, norm_inv, Complex.norm_natCast]
    have h1 : ‖∑ d, ((χ⁻¹ d : ℂˣ) : ℂ) * g d‖ ≤ (Nat.card G : ℝ) := by
      calc ‖∑ d, ((χ⁻¹ d : ℂˣ) : ℂ) * g d‖ ≤ ∑ d : G, ‖((χ⁻¹ d : ℂˣ) : ℂ) * g d‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _d : G, (1 : ℝ) := Finset.sum_le_sum fun d _ => by
            rw [norm_mul, norm_char_eq_one, one_mul]; exact hg d
        _ = (Nat.card G : ℝ) := by simp [Nat.card_eq_fintype_card]
    have hpos : (0 : ℝ) < Nat.card G := Nat.cast_pos.mpr Nat.card_pos
    rw [inv_mul_le_iff₀ hpos, mul_one]
    exact h1
  · have key := CommGroup.sum_inv_smul_sum_smul (M := ℂ) (u := g) x
    simp only [smul_eq_mul] at key
    have hre : ∑ χ : G →* ℂˣ, ((Nat.card G : ℂ)⁻¹ * ∑ d, ((χ⁻¹ d : ℂˣ) : ℂ) * g d) *
          ((χ x : ℂˣ) : ℂ) =
        ∑ χ : G →* ℂˣ, ((Nat.card G : ℂ)⁻¹ * ∑ d, ((χ d : ℂˣ) : ℂ) * g d) *
          (((χ x)⁻¹ : ℂˣ) : ℂ) := by
      refine Fintype.sum_equiv (Equiv.inv _) _ _ fun χ => ?_
      simp
    rw [hre]
    have : ∑ χ : G →* ℂˣ, ((Nat.card G : ℂ)⁻¹ * ∑ d, ((χ d : ℂˣ) : ℂ) * g d) *
          (((χ x)⁻¹ : ℂˣ) : ℂ) =
        (Nat.card G : ℂ)⁻¹ * ∑ χ : G →* ℂˣ, (((χ x)⁻¹ : ℂˣ) : ℂ) * ∑ d, ((χ d : ℂˣ) : ℂ) * g d := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun χ _ => by ring
    rw [this, key, ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]
  · beta_reduce
    rw [finsum_eq_sum_of_fintype, ← mul_assoc, mul_inv_cancel₀ hcard, one_mul]
    simp

end ManinKP.Kai
