module

public import Mathproof.Manin72Full.QuadSplit
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.Contraction
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.Contraction

@[expose] public section

/-!
# Discharge of `MultiquadraticFrobenius` (lane P1, 2026-12-07)

`ManinKP.multiquadraticFrobenius_proved : ManinKP.ZywinaSelmer.MultiquadraticFrobenius`.

The algebra (quadratic splitting, Hensel bridge to `IsLocSq`, Fourier over `(ℤ/2)^m`) is in
`Mathproof.Manin72Full.QuadSplit`. The analytic inputs come from the mechanical port of the
TauCeti Dirichlet-density library (Apache-2.0, `Mathproof.TauCetiPort.*`):
`TauCeti.summable_absNorm_rpow_primes_of_one_lt`, `NumberField.Set.hasDirichletDensity_univ`,
`NumberField.Set.hasDirichletDensity_of_finite` and
`NumberField.Set.hasDirichletDensity_contraction`.
-/

open IsDedekindDomain NumberField

namespace ManinKP

theorem contractionStmt_proved (K : Type) [Field K] [NumberField K] :
    QuadSplit.ContractionStmt K := by
  intro F _ _ _ T S Z c hZ hmaps hc hfiber δ
  exact NumberField.Set.hasDirichletDensity_contraction hZ hmaps hc hfiber

theorem densityInputs_proved (K : Type) [Field K] [NumberField K] :
    MultiquadDensity.DensityInputs K :=
  ⟨fun _ hs => TauCeti.summable_absNorm_rpow_primes_of_one_lt hs,
   NumberField.Set.hasDirichletDensity_univ,
   fun _ hS => NumberField.Set.hasDirichletDensity_of_finite hS,
   fun x hx hns => QuadSplit.hasDirichletDensity_residue_square (contractionStmt_proved K)
     (fun _ _ _ => NumberField.Set.hasDirichletDensity_univ)
     (fun _ hS => NumberField.Set.hasDirichletDensity_of_finite hS) x hx hns⟩

/-- **Zywina's multiquadratic Chebotarev input, proved.** -/
theorem multiquadraticFrobenius_proved : ZywinaSelmer.MultiquadraticFrobenius :=
  MultiquadDensity.multiquadraticFrobenius_of_densityInputs densityInputs_proved

end ManinKP
