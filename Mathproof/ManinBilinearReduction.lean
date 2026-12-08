module

public import Mathproof.ManinBilinearEffectivity
public import Mathproof.ManinBilinearIntComputable
public import Mathproof.ManinBilinearLattices

@[expose] public section

namespace ManinBilinear

/-- Manin's integral conjecture follows from the finite-free case of the
Koymans–Pagano arithmetic theorem. The arithmetic input is explicit. -/
theorem manin_bilinear_of_koymans_pagano {m n p : ℕ}
    (B : (Fin m → ℤ) →ₗ[ℤ] (Fin n → ℤ) →ₗ[ℤ] (Fin p → ℤ)) (hB : B ≠ 0)
    (hKP : KoymansPaganoFiniteFree) :
    ¬ ComputablePred (rawSat B) := by
  apply rawSat_reduced_undecidable B
  let C := reduced B
  let (e, f) := reducedBasis B
  have hright (v : RightReduced B) (hv : ∀ u : LeftReduced B, C u v = 0) : v = 0 := by
    have he : (reduced B).flip v = (reduced B).flip 0 :=
      LinearMap.ext (fun u => by simpa [C] using hv u)
    exact reduced_right_injective B he
  obtain ⟨s, g, hg⟩ := adjointGenerators (β := C)
  let b := centerBasis (β := C) hright
  let : Nontrivial (LeftReduced B) := leftReduced_nontrivial B hB
  let : CharZero (Center C) := centerCharZero (β := C)
  let : Nontrivial (Center C) := by
    refine ⟨⟨(0 : Center C), 1, ?_⟩⟩
    intro h
    exact Nat.zero_ne_one (Nat.cast_injective (R := Center C) (by simp [h]))
  have hneg : Primrec (fun x : ℤ => -x) :=
    (Ripple.BoundedUniversality.BGP.primrec2_int_mul.comp
      (Primrec.const (-1 : ℤ)) Primrec.id).of_eq (fun x => by simp)
  have hcomp := (compileCenterSystem_primrec_of_int
    Ripple.BoundedUniversality.BGP.primrec2_int_add
    Ripple.BoundedUniversality.BGP.primrec2_int_mul hneg C e.2 f.2 g b.2).to_comp
  intro h
  apply hKP (Center C) b.1 b.2
  exact computablePred_pullback hcomp
    (fun gs => (compileCenterSystem_correct C e.2 f.2 g b.2
      (reduced_left_injective B) (reduced_right_injective B) hg gs).symm) h

end ManinBilinear

