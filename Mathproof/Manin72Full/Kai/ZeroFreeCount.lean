module

public import Mathproof.Manin72Full.Kai.ZeroFree

@[expose] public section

/-!
# K1 (Kai campaign): zeros in unit windows, with shifted gamma factors

The Lagarias–Odlyzko / Landau count needed by every explicit formula: the number of zeros
(with multiplicity) of the entire completion with `|Im ρ - T| ≤ 1` is
`≤ 5 (½ log N + C · deg · log(|T| + H + 5) + Σ_p m_p + M)`, where `Σ_p m_p` is the total polar
order and `M` bounds `|L'/L|` on the line `Re s = 2` (for a Hecke L-function over `K`,
`M = [K:ℚ] · |ζ'/ζ(2)|`). The constant `C` is the absolute constant of Landau's inequality.
-/

open Complex ComplexConjugate Filter Topology
open TauCeti.LFunctions PaperLib.LSeries

namespace ManinKP.Kai

/-- **Zeros in a unit window**, uniformly in the conductor, the degree and the shift height. -/
theorem zeroCount_window :
    ∃ C > (0 : ℝ), ∀ (d : AnalyticLFunctionData) (H : ℝ), StandardL d → ShiftBound d H → 0 ≤ H →
      ∀ M : ℝ, (∀ t : ℝ, ‖logDeriv (LSeries d.coeff) (2 + t * I)‖ ≤ M) →
      ∀ (T : ℝ) (F : Finset ℂ), (∀ ρ ∈ F, d.entireCompletion ρ = 0 ∧ |ρ.im - T| ≤ 1) →
        (∑ ρ ∈ F, (zmult d ρ : ℝ)) ≤
          5 * (Real.log ((d.conductor : ℕ) : ℝ) / 2 +
            C * (d.degree : ℝ) * Real.log (|T| + H + 5) +
            (∑ p ∈ d.polarOrder.support, (d.polarOrder p : ℝ)) + M) := by
  obtain ⟨C, hC, hLan⟩ := exists_landauBound
  refine ⟨C, hC, fun d H hd hH hH0 M hM T F hF ↦ ?_⟩
  set s : ℂ := 2 + (T : ℂ) * I with hsdef
  have hsre : s.re = 2 := by simp [hsdef]
  have hsim : s.im = T := by simp [hsdef]
  have hA := hLan d H hd hH hH0 s (by rw [hsre]; norm_num) (by rw [hsre]) F
  rw [hsim] at hA
  -- poles: each `Re 1/(s - p) ≤ 1`
  have hpole : (∑ p ∈ d.polarOrder.support, (d.polarOrder p : ℝ) * ((s - p)⁻¹).re) ≤
      ∑ p ∈ d.polarOrder.support, (d.polarOrder p : ℝ) := by
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hpre := hd.pole_re p (Finsupp.mem_support_iff.mp hp)
    have h1 : ((s - p)⁻¹).re ≤ 1 := re_inv_le_one (by simp [hsre]; linarith)
    have := Nat.cast_nonneg (α := ℝ) (d.polarOrder p)
    nlinarith
  -- the Dirichlet series term
  have hLs : (logDeriv (LSeries d.coeff) s).re ≤ M :=
    (Complex.re_le_norm _).trans (hM T)
  -- each zero contributes at least `m/5`
  have hterm : ∀ ρ ∈ F, (zmult d ρ : ℝ) * (1 / 5) ≤ (zmult d ρ : ℝ) * ((s - ρ)⁻¹).re := by
    intro ρ hρF
    obtain ⟨hz, hw⟩ := hF ρ hρF
    have hβ := hd.re_mem_Ioo hz
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [Complex.inv_re, Complex.normSq_apply]
    have hx : (s - ρ).re = 2 - ρ.re := by simp [hsre]
    have hy : (s - ρ).im = T - ρ.im := by simp [hsim]
    rw [hx, hy]
    have hx1 : 1 ≤ 2 - ρ.re := by linarith [hβ.2]
    have hx2 : 2 - ρ.re ≤ 2 := by linarith [hβ.1]
    have hy1 : (T - ρ.im) * (T - ρ.im) ≤ 1 := by
      have : |T - ρ.im| ≤ 1 := by rw [abs_sub_comm]; exact hw
      have h0 : 0 ≤ |T - ρ.im| := abs_nonneg _
      have : |T - ρ.im| * |T - ρ.im| ≤ 1 := by nlinarith
      rwa [← abs_mul, abs_mul_self] at this
    rw [le_div_iff₀ (by nlinarith)]
    nlinarith
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.sum_mul] at hsum
  linarith

end ManinKP.Kai
