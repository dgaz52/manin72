module

public import Mathproof.Manin72Full.Kai.ExplicitFormula
public import Mathproof.Manin72Full.Kai.ExplicitFormulaInstLam
public import Mathproof.Manin72Full.Kai.ExplicitFormulaInstWeight

@[expose] public section

/-!
# The explicit formula for unitary ideal weights

`explicit_formula_sqrtLog` with its two arithmetic hypotheses discharged for
`d.coeff = normCoeff K w`, `w` a unitary ideal weight:

* `lam := lamOf w` (`ExplicitFormulaInstLam`);
* `M := [K:ℚ] · hlConst` (`norm_logDeriv_normCoeff_two_le`).

The constant `efConst` is the absolute constant of `explicit_formula_sqrtLog`.
-/

open Complex MeasureTheory Set Filter Topology
open TauCeti TauCeti.LFunctions PaperLib.LSeries
open IsDedekindDomain
open scoped Real NumberField

namespace ManinKP.Kai

/-- The absolute constant of `explicit_formula_sqrtLog`. -/
noncomputable def efConst : ℝ := Classical.choose explicit_formula_sqrtLog

theorem efConst_pos : 0 < efConst := (Classical.choose_spec explicit_formula_sqrtLog).1

variable {K : Type*} [Field K] [NumberField K]

/-- **Smoothed explicit formula for a unitary ideal weight**, with the standard `√log` error,
uniform in the weight, the shift height `H`, the smooth weight `wt` and the zero-free data. -/
theorem explicit_formula_sqrtLog_weight (w : UnitaryIdealWeight K) (d : AnalyticLFunctionData)
    (hcoeff : d.coeff = normCoeff K w.1.toIdealArithmeticFunction) {H : ℝ}
    (hd : StandardL d) (hH : ShiftBound d H) (hH0 : 0 ≤ H)
    {wt : ℝ → ℂ} {b B : ℝ} (hw : SmoothWeight wt b B)
    (E : Finset ℂ) {c₀ Q D : ℝ} (hc₀ : 0 < c₀) (hQ : 0 ≤ Q) (hD : 0 < D)
    (hzf : ∀ ρ : ℂ, d.entireCompletion ρ = 0 → ρ ∉ E →
      c₀ / (Q + D * Real.log (2 * |ρ.im| + H + 5)) ≤ 1 - ρ.re)
    {x : ℝ} (hx : 3 ≤ x) (hcond : Q + D * Real.log (H + 5) ≤ Real.sqrt (Real.log x)) :
    ‖(∑' n : ℕ, lamOf w.1 n * wt (n / x)) - poleTerm d wt x +
        ∑ ρ ∈ E, (zmult d ρ : ℂ) * (x : ℂ) ^ ρ * mellin wt ρ‖ ≤
      efConst * B * lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) * x *
        Real.exp (-(min (1 / 2) (c₀ / (1 + 2 * D))) * Real.sqrt (Real.log x)) := by
  have hM : ‖logDeriv (LSeries d.coeff) 2‖ ≤ (Module.finrank ℚ K : ℝ) * hlConst := by
    rw [hcoeff]; exact norm_logDeriv_normCoeff_two_le w
  have hlam : ∀ t : ℝ, LSeries (lamOf w.1) (2 + t * I) =
      -logDeriv (LSeries d.coeff) (2 + t * I) := fun t ↦ by
    rw [hcoeff]; exact LSeries_lamOf_two_line w t
  exact (Classical.choose_spec explicit_formula_sqrtLog).2 d H _ hd hH hH0 hM (lamOf w.1)
    (lseriesSummable_lamOf_two w) hlam wt b B hw E c₀ Q D hc₀ hQ hD hzf x hx hcond

end ManinKP.Kai
