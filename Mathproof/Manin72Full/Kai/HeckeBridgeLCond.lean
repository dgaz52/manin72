module

public import Mathproof.Manin72Full.Kai.HeckeBridgeLType
public import TauCeti.NumberTheory.LFunctions.Grossencharacter.Basic
import all TauCeti.NumberTheory.LFunctions.Grossencharacter.Basic

import all TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.FiniteComponent
@[expose] public section

/-! # F3 bridge to L-functions, part 8: the conductor of `ψ.heckeChar` divides the modulus

`GrossenChar.conductorExponent_heckeChar_le`: `a_v(ψ.heckeChar) ≤ 𝔪.exponent v` at every finite
place, and `GrossenChar.finiteConductor_heckeChar_dvd`:
`(ψ.heckeChar hinf).finiteConductor ∣ 𝔪.finitePart`. Hence
`N(𝔣_χ) ≤ N(𝔪_f)` (`GrossenChar.absNorm_finiteConductor_heckeChar_le`).
-/

namespace ManinKP.Kai

open TauCeti TauCeti.GlobalNumberFields TauCeti.LFunctions NumberField NumberField.InfinitePlace
  IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K] {𝔪 : Modulus K} {T : InfType K}

/-- On a principal unit of level `𝔪.exponent v` at `v`, `ψ.heckeChar` is trivial. -/
theorem GrossenChar.finiteComponent_heckeChar_eq_one (ψ : GrossenChar 𝔪 T)
    (hinf : 𝔪.infinitePart = ∅) (v : HeightOneSpectrum (𝓞 K)) (u : (v.adicCompletion K)ˣ)
    (hu : u ∈ TauCeti.unitFiltration (v.adicCompletion K) (𝔪.exponent v)) :
    (ψ.heckeChar hinf).finiteComponent v u = 1 := by
  apply Units.ext
  have h1 : (((ψ.heckeChar hinf).finiteComponent v u : ℂˣ) : ℂ) =
      (ψ.ideleHom hinf (IdeleGroup.ofAdicCompletion (𝓞 K) K v u) : ℂ) := rfl
  have h2 : T.ideleChar (IdeleGroup.ofAdicCompletion (𝓞 K) K v u) = 1 :=
    T.ideleChar_eq_one fun w => InfinitePlace.ideleInfiniteCoord_ofAdicCompletion w v u
  rw [h1, ψ.ideleHom_of_mem_congruence hinf
    (ofAdicCompletion_mem_ideleCongruenceSubgroup_iff.mpr hu), h2, inv_one]
  rfl

theorem GrossenChar.conductorExponent_heckeChar_le (ψ : GrossenChar 𝔪 T)
    (hinf : 𝔪.infinitePart = ∅) (v : HeightOneSpectrum (𝓞 K)) :
    (ψ.heckeChar hinf).conductorExponent v ≤ 𝔪.exponent v :=
  ((ψ.heckeChar hinf).conductorExponent_le_iff v _).mpr fun u hu =>
    ψ.finiteComponent_heckeChar_eq_one hinf v u hu

/-- **The finite conductor of `ψ.heckeChar` divides the finite part of the modulus.** -/
theorem GrossenChar.finiteConductor_heckeChar_dvd (ψ : GrossenChar 𝔪 T)
    (hinf : 𝔪.infinitePart = ∅) : (ψ.heckeChar hinf).finiteConductor ∣ 𝔪.finitePart := by
  rw [Ideal.dvd_iff_le]
  refine (le_iInf fun v ↦ ?_).trans
    (Ideal.iInf_maxPowDividing_eq (ψ.heckeChar hinf).finiteConductor_ne_bot).le
  rw [HeightOneSpectrum.maxPowDividing, (ψ.heckeChar hinf).count_finiteConductor]
  exact (Ideal.dvd_iff_le.mp (𝔪.pow_exponent_dvd_finitePart v)).trans
    (Ideal.pow_le_pow_right (ψ.conductorExponent_heckeChar_le hinf v))

/-- `N(𝔣_χ) ≤ N(𝔪_f)`. -/
theorem GrossenChar.absNorm_finiteConductor_heckeChar_le (ψ : GrossenChar 𝔪 T)
    (hinf : 𝔪.infinitePart = ∅) :
    Ideal.absNorm (ψ.heckeChar hinf).finiteConductor ≤ Ideal.absNorm 𝔪.finitePart := by
  have h0 : Ideal.absNorm 𝔪.finitePart ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact 𝔪.finitePart_ne_bot
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero h0)
    (Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp (ψ.finiteConductor_heckeChar_dvd hinf)))

end ManinKP.Kai
