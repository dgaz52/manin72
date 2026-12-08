module

public import Mathproof.ManinKPReduction
public import Mathproof.ManinKPFreerGateAdapter

@[expose] public section

open scoped BigOperators

namespace ManinBilinear

/-- The exact finite-free ring assertion now needs only the universal
number-ring Diophantine definability statement. Integer undecidability
is supplied by the checked DPRM development. -/
theorem koymansPaganoFiniteFree_of_numberRingIntegerDefinitions
    (h : NumberRingIntegerDefinitions) : KoymansPaganoFiniteFree :=
  koymansPaganoFiniteFree_iff_numberRings.mpr
    (koymansPaganoNumberRings_of_integerDefinitions KPDPRM.not_computablePred_integerGateSat h)

theorem manin_bilinear_of_numberRing_integer_definitions {m n p : ℕ}
    (B : (Fin m → ℤ) →ₗ[ℤ] (Fin n → ℤ) →ₗ[ℤ] (Fin p → ℤ)) (hB : B ≠ 0)
    (h : NumberRingIntegerDefinitions) : ¬ ComputablePred (rawSat B) :=
  manin_bilinear_of_koymans_pagano B hB
    (koymansPaganoFiniteFree_of_numberRingIntegerDefinitions h)

theorem primrec_basisEncode_intCast {R : Type*} [CommRing R] {d : ℕ}
    (b : Module.Basis (Fin d) ℤ R) :
    Primrec (fun c : ℤ => basisEncode b (c : R)) := by
  unfold basisEncode
  apply Primrec.list_ofFn
  intro j
  apply (Ripple.BoundedUniversality.BGP.primrec2_int_mul.comp
    Primrec.id (Primrec.const (b.repr (1 : R) j))).of_eq
  intro c
  rw [show (c : R) = c • (1 : R) by simp [zsmul_eq_mul]]
  simp only [id_eq, map_zsmul, Finsupp.smul_apply, Int.zsmul_eq_mul]

/-- An unconditional consequence for finite-free rings with an integer quotient.
Any unital homomorphism to the integers is automatically surjective. -/
theorem not_computablePred_gateSat_of_integer_quotient
    {R : Type*} [CommRing R] {d : ℕ} (b : Module.Basis (Fin d) ℤ R) (φ : R →+* ℤ) :
    ¬ ComputablePred (gateSat (basisDecode b)) := by
  have hφ : Function.Surjective φ := fun z => ⟨(z : R), by simp⟩
  obtain ⟨k, g, hg⟩ := finite_ideal_generators b (RingHom.ker φ)
  let code := basisEncode b ∘ g
  let lift (z : ℤ) := basisEncode b (z : R)
  let trans := compileQuotientGates (basisEncode b 0) code lift
  have hcomp : Computable trans :=
    (primrec_compileQuotientGates _ _ _ (primrec_basisEncode_intCast b)).to_comp
  have hcode : basisDecode b ∘ code = g := funext fun j => basisDecode_basisEncode b _
  have hker : Ideal.span (Set.range (basisDecode b ∘ code)) = RingHom.ker φ := by rw [hcode, hg]
  have hl (z : ℤ) : φ (basisDecode b (lift z)) = id z := by simp [lift]
  intro hd
  apply KPDPRM.not_computablePred_integerGateSat
  exact computablePred_pullback hcomp (fun gs =>
    (gateSat_compileQuotientGates φ hφ _ _ _ (basisDecode_basisEncode b 0)
      code lift hker hl gs).symm) hd

/-- For maps whose reduced adjoint center admits an integer quotient,
the Manin decision problem is unconditionally undecidable. -/
theorem manin_bilinear_of_center_integer_quotient {m n p : ℕ}
    (B : (Fin m → ℤ) →ₗ[ℤ] (Fin n → ℤ) →ₗ[ℤ] (Fin p → ℤ))
    (φ : Center (reduced B) →+* ℤ) : ¬ ComputablePred (rawSat B) := by
  apply rawSat_reduced_undecidable B
  let C := reduced B
  let (e, f) := reducedBasis B
  have hright (v : RightReduced B) (hv : ∀ u : LeftReduced B, C u v = 0) : v = 0 := by
    have he : (reduced B).flip v = (reduced B).flip 0 :=
      LinearMap.ext (fun u => by simpa [C] using hv u)
    exact reduced_right_injective B he
  obtain ⟨s, g, hg⟩ := adjointGenerators (β := C)
  let b := centerBasis (β := C) hright
  have hneg : Primrec (fun x : ℤ => -x) :=
    (Ripple.BoundedUniversality.BGP.primrec2_int_mul.comp
      (Primrec.const (-1 : ℤ)) Primrec.id).of_eq (fun x => by simp)
  have hcomp := (compileCenterSystem_primrec_of_int
    Ripple.BoundedUniversality.BGP.primrec2_int_add
    Ripple.BoundedUniversality.BGP.primrec2_int_mul hneg C e.2 f.2 g b.2).to_comp
  intro h
  apply not_computablePred_gateSat_of_integer_quotient b.2 φ
  exact computablePred_pullback hcomp
    (fun gs => (compileCenterSystem_correct C e.2 f.2 g b.2
      (reduced_left_injective B) (reduced_right_injective B) hg gs).symm) h

end ManinBilinear


