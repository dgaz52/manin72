module

public import Mathproof.Manin72Full.Kai.ZeroFreeLandau
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.Basic
import all TauCeti.NumberTheory.LFunctions.Zeros.Completion.Basic
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Calculus.DSlope

import all Mathlib.Data.Real.Basic
import all Mathlib.Data.Complex.Basic
import all TauCeti.NumberTheory.LFunctions.Data.Basic
@[expose] public section

/-!
# The `StandardL` card from an entire `Ξ` with a functional equation  (lane F16, abstract part)

Pure complex analysis, no number fields.  Input: an entire function `Ξ` of order `≤ 1` with
`Ξ(z) = z (z - 1) f(z)` on `Re z > 0` (`f` continuous at `1`, nonvanishing on `Re z ≥ 1`), a
Dirichlet-series identity for `Ξ(s + iθ)` on `Re s > 1`, and a functional equation
`Ξ(1 - z) = ε · N^z · 2^{-2 r₂ z} · conj Ξ(conj z)` with SOME constant `ε`.
Output: `StandardL` for the card with completed function
`N^{s/2} · c₀⁻¹ · 2^{-r₂ (s + iθ)} · Ξ(s + iθ) / ((s + iθ)(s + iθ - 1))`.
The root number is recovered as `Λ(2) / conj Λ(-1)`; `|ε'| = 1` follows from applying the
functional equation twice, so no absolute value of a Gauss sum is needed.
-/

open Complex ComplexConjugate Filter Topology
open TauCeti.LFunctions

namespace ManinKP.Kai

noncomputable section

/-- `Ξ(z) / (z (z - 1))` as an everywhere defined function (double difference quotient). -/
def divZeroOne (Ξ : ℂ → ℂ) : ℂ → ℂ := dslope (dslope Ξ 0) 1

theorem differentiable_divZeroOne {Ξ : ℂ → ℂ} (h : Differentiable ℂ Ξ) :
    Differentiable ℂ (divZeroOne Ξ) := by
  have h1 : Differentiable ℂ (dslope Ξ 0) :=
    differentiableOn_univ.mp
      ((Complex.differentiableOn_dslope Filter.univ_mem).mpr h.differentiableOn)
  exact differentiableOn_univ.mp
    ((Complex.differentiableOn_dslope Filter.univ_mem).mpr h1.differentiableOn)

theorem mul_divZeroOne {Ξ : ℂ → ℂ} (h0 : Ξ 0 = 0) (h1 : Ξ 1 = 0) (z : ℂ) :
    z * (z - 1) * divZeroOne Ξ z = Ξ z := by
  have a1 : (z - 1) • dslope (dslope Ξ 0) 1 z = dslope Ξ 0 z - dslope Ξ 0 1 :=
    sub_smul_dslope _ _ _
  have a2 : (z - 0) • dslope Ξ 0 z = Ξ z - Ξ 0 := sub_smul_dslope _ _ _
  have a3 : dslope Ξ 0 1 = 0 := by
    rw [dslope_of_ne _ one_ne_zero, slope_def_field, h0, h1]
    simp
  simp only [smul_eq_mul, sub_zero] at a1 a2
  rw [a3, sub_zero] at a1
  rw [h0, sub_zero] at a2
  unfold divZeroOne
  rw [mul_assoc, a1, a2]

theorem orderLE_divZeroOne {Ξ : ℂ → ℂ} (h0 : Ξ 0 = 0) (h1 : Ξ 1 = 0)
    (ho : TauCeti.OrderLE Ξ 1) : TauCeti.OrderLE (divZeroOne Ξ) 1 := by
  refine Asymptotics.IsBigO.orderLE ?_ ho
  refine Asymptotics.IsBigO.of_bound 1 ?_
  have hev : ∀ᶠ z : ℂ in Bornology.cobounded ℂ, 2 ≤ ‖z‖ :=
    tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop 2)
  filter_upwards [hev] with z hz
  have hmul := mul_divZeroOne h0 h1 z
  have hz1 : 1 ≤ ‖z - 1‖ := by
    have h := norm_sub_norm_le z 1
    rw [norm_one] at h
    linarith
  have hprod : 1 ≤ ‖z‖ * ‖z - 1‖ := by nlinarith
  rw [← hmul, one_mul, norm_mul, norm_mul]
  exact le_mul_of_one_le_left (norm_nonneg _) hprod

theorem conj_natCast_cpow_conj (n : ℕ) (w : ℂ) : conj ((n : ℂ) ^ conj w) = (n : ℂ) ^ w := by
  rw [Complex.cpow_conj _ _ (by rw [Complex.natCast_arg]; exact Real.pi_ne_zero.symm),
    Complex.conj_conj, Complex.conj_natCast]

theorem conj_two_cpow_conj (w : ℂ) : conj ((2 : ℂ) ^ conj w) = (2 : ℂ) ^ w := by
  simpa using conj_natCast_cpow_conj 2 w

/-- The completed function of the card. -/
def cardCompleted (Ξ : ℂ → ℂ) (N r₂ : ℕ) (c₀ : ℂ) (θ : ℝ) (s : ℂ) : ℂ :=
  (N : ℂ) ^ (s / 2) * c₀⁻¹ *
    ((2 : ℂ) ^ (-((r₂ : ℂ) * (s + I * θ))) * divZeroOne Ξ (s + I * θ))

/-- The card: coefficients `a`, conductor `N`, gamma shifts `R`, `C`, no poles, root number
`Λ(2) / conj Λ(-1)`. -/
def cardData (Ξ : ℂ → ℂ) (a : ℕ → ℂ) (N : ℕ+) (R C : Multiset ℂ) (r₂ : ℕ) (c₀ : ℂ) (θ : ℝ) :
    AnalyticLFunctionData where
  coeff := a
  conductor := N
  gammaR := R
  gammaC := C
  rootNumber := cardCompleted Ξ N r₂ c₀ θ 2 / conj (cardCompleted Ξ N r₂ c₀ θ (-1))
  completed := cardCompleted Ξ N r₂ c₀ θ
  polarOrder := 0

section main

variable {Ξ : ℂ → ℂ} {a : ℕ → ℂ} {N : ℕ+} {R C : Multiset ℂ} {r₂ : ℕ} {c₀ : ℂ} {θ : ℝ}

theorem differentiable_cardCompleted (hΞd : Differentiable ℂ Ξ) :
    Differentiable ℂ (cardCompleted Ξ N r₂ c₀ θ) := by
  have hN0 : ((N : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr N.pos.ne'
  have h1 : Differentiable ℂ fun s : ℂ ↦ ((N : ℕ) : ℂ) ^ (s / 2) :=
    (differentiable_id.div_const 2).const_cpow (Or.inl hN0)
  have h2 : Differentiable ℂ fun s : ℂ ↦ (2 : ℂ) ^ (-((r₂ : ℂ) * (s + I * θ))) :=
    (((differentiable_const (r₂ : ℂ)).mul (differentiable_id.add_const _)).neg).const_cpow
      (Or.inl two_ne_zero)
  have h3 : Differentiable ℂ fun s : ℂ ↦ divZeroOne Ξ (s + I * θ) :=
    (differentiable_divZeroOne hΞd).comp (differentiable_id.add_const _)
  exact (h1.mul_const _).mul (h2.mul h3)

/-- **The abstract card theorem.** -/
theorem standardL_cardData (hΞd : Differentiable ℂ Ξ) (hΞo : TauCeti.OrderLE Ξ 1)
    (ha1 : a 1 = 1) (hdeg : 0 < R.card + 2 * C.card) (hc₀ : c₀ ≠ 0)
    (f : ℂ → ℂ) (hf1 : ContinuousAt f 1) (hfne : ∀ z : ℂ, 1 ≤ z.re → f z ≠ 0)
    (hΞf : ∀ z : ℂ, 0 < z.re → Ξ z = z * (z - 1) * f z)
    (hdir : ∀ s : ℂ, 1 < s.re →
      Ξ (s + I * θ) = (s + I * θ) * (s + I * θ - 1) *
        (c₀ * (2 : ℂ) ^ ((r₂ : ℂ) * (s + I * θ)) *
          ((R.map fun μ ↦ Gammaℝ (s + μ)).prod * (C.map fun ν ↦ Gammaℂ (s + ν)).prod *
            LSeries a s)))
    (hfe : ∃ ε : ℂ, ∀ z : ℂ,
      Ξ (1 - z) = ε * (((N : ℕ) : ℂ) ^ z * (2 : ℂ) ^ (-(2 * (r₂ : ℂ) * z))) * conj (Ξ (conj z))) :
    StandardL (cardData Ξ a N R C r₂ c₀ θ) := by
  obtain ⟨ε, hfe⟩ := hfe
  have hN0 : ((N : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr N.pos.ne'
  have h1 : Ξ 1 = 0 := by
    have h := hΞf 1 (by simp)
    rw [h]; ring
  have h0 : Ξ 0 = 0 := by
    have h := hfe 1
    rw [sub_self, map_one, h1, map_zero, mul_zero] at h
    exact h
  have hmul := mul_divZeroOne h0 h1
  have hΛd := differentiable_divZeroOne hΞd
  have hΛo := orderLE_divZeroOne h0 h1 hΞo
  -- `Λ = f` on `Re > 0`
  have hΛf : ∀ z : ℂ, 0 < z.re → divZeroOne Ξ z = f z := by
    have hne1 : ∀ z : ℂ, 0 < z.re → z ≠ 1 → divZeroOne Ξ z = f z := by
      intro z hz hz1
      have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
      have h := (hmul z).trans (hΞf z hz)
      exact mul_left_cancel₀ (mul_ne_zero hz0 (sub_ne_zero.mpr hz1)) h
    intro z hz
    by_cases hz1 : z = 1
    · subst hz1
      have hopen : {w : ℂ | 0 < w.re} ∈ 𝓝 (1 : ℂ) :=
        (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
      have hev : divZeroOne Ξ =ᶠ[𝓝[≠] (1 : ℂ)] f := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hopen] with w hw1 hw
        exact hne1 w hw hw1
      exact tendsto_nhds_unique
        ((hΛd.continuous.continuousAt (x := (1 : ℂ))).tendsto.mono_left nhdsWithin_le_nhds)
        ((hf1.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm)
    · exact hne1 z hz hz1
  -- functional equation for `Λ`
  have hΛfe : ∀ u : ℂ, divZeroOne Ξ (1 - u) =
      ε * (((N : ℕ) : ℂ) ^ u * (2 : ℂ) ^ (-(2 * (r₂ : ℂ) * u))) *
        conj (divZeroOne Ξ (conj u)) := by
    have hcl : Continuous fun u : ℂ ↦ divZeroOne Ξ (1 - u) :=
      hΛd.continuous.comp (continuous_const.sub continuous_id)
    have hcN : Continuous fun u : ℂ ↦ ((N : ℕ) : ℂ) ^ u :=
      (differentiable_id.const_cpow (Or.inl hN0)).continuous
    have hc2 : Continuous fun u : ℂ ↦ (2 : ℂ) ^ (-(2 * (r₂ : ℂ) * u)) :=
      (((differentiable_const (2 * (r₂ : ℂ))).mul differentiable_id).neg.const_cpow
        (Or.inl two_ne_zero)).continuous
    have hcc : Continuous fun u : ℂ ↦ conj (divZeroOne Ξ (conj u)) :=
      Complex.continuous_conj.comp (hΛd.continuous.comp Complex.continuous_conj)
    have hcr : Continuous fun u : ℂ ↦
        ε * (((N : ℕ) : ℂ) ^ u * (2 : ℂ) ^ (-(2 * (r₂ : ℂ) * u))) *
          conj (divZeroOne Ξ (conj u)) :=
      (continuous_const.mul (hcN.mul hc2)).mul hcc
    have hdense : Dense ({0, 1}ᶜ : Set ℂ) :=
      ((Set.countable_singleton (1 : ℂ)).insert 0).dense_compl ℝ
    have hon : Set.EqOn (fun u : ℂ ↦ divZeroOne Ξ (1 - u))
        (fun u : ℂ ↦ ε * (((N : ℕ) : ℂ) ^ u * (2 : ℂ) ^ (-(2 * (r₂ : ℂ) * u))) *
          conj (divZeroOne Ξ (conj u))) ({0, 1}ᶜ : Set ℂ) := by
      intro u hu
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hu
      have hne : u * (u - 1) ≠ 0 := mul_ne_zero hu.1 (sub_ne_zero.mpr hu.2)
      have hA := hmul (1 - u)
      have hB := hmul (conj u)
      have hF := hfe u
      have hB' : conj (Ξ (conj u)) = u * (u - 1) * conj (divZeroOne Ξ (conj u)) := by
        rw [← hB]
        simp only [map_mul, map_sub, map_one, Complex.conj_conj]
      apply mul_left_cancel₀ hne
      change u * (u - 1) * divZeroOne Ξ (1 - u) = u * (u - 1) * _
      have hA' : u * (u - 1) * divZeroOne Ξ (1 - u) = Ξ (1 - u) := by
        rw [← hA]; ring
      rw [hA', hF, hB']
      ring
    intro u
    exact congrFun (Continuous.ext_on hdense hcl hcr hon) u
  -- functional equation for the completed function
  set G := cardCompleted Ξ N r₂ c₀ θ with hG
  have hGd : Differentiable ℂ G := differentiable_cardCompleted hΞd
  set ε' : ℂ := ε * ((N : ℕ) : ℂ) ^ ((1 : ℂ) / 2 - I * θ) * (2 : ℂ) ^ (-(r₂ : ℂ)) *
    (conj c₀ * c₀⁻¹) with hε'
  have hGfe : ∀ s : ℂ, G (1 - s) = ε' * conj (G (conj s)) := by
    intro s
    have e1 : 1 - s + I * θ = 1 - (s - I * θ) := by ring
    have e2 : conj s + I * θ = conj (s - I * θ) := by
      rw [map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
    have e3 : conj s / 2 = conj (s / 2) := by
      rw [map_div₀]; congr 1; exact (Complex.conj_ofNat 2).symm
    have e4 : -((r₂ : ℂ) * conj (s - I * θ)) = conj (-((r₂ : ℂ) * (s - I * θ))) := by
      rw [map_neg, map_mul, Complex.conj_natCast]
    have hL : G (1 - s) = ((N : ℕ) : ℂ) ^ ((1 - s) / 2) * c₀⁻¹ *
        ((2 : ℂ) ^ (-((r₂ : ℂ) * (1 - (s - I * θ)))) *
          (ε * (((N : ℕ) : ℂ) ^ (s - I * θ) * (2 : ℂ) ^ (-(2 * (r₂ : ℂ) * (s - I * θ)))) *
            conj (divZeroOne Ξ (conj (s - I * θ))))) := by
      rw [hG, cardCompleted, e1, hΛfe]
    have hR : conj (G (conj s)) = ((N : ℕ) : ℂ) ^ (s / 2) * (conj c₀)⁻¹ *
        ((2 : ℂ) ^ (-((r₂ : ℂ) * (s - I * θ))) * conj (divZeroOne Ξ (conj (s - I * θ)))) := by
      rw [hG, cardCompleted, e2, e3, e4]
      simp only [map_mul, map_inv₀]
      rw [conj_natCast_cpow_conj, conj_two_cpow_conj]
    have hN : ((N : ℕ) : ℂ) ^ ((1 - s) / 2) * ((N : ℕ) : ℂ) ^ (s - I * θ) =
        ((N : ℕ) : ℂ) ^ ((1 : ℂ) / 2 - I * θ) * ((N : ℕ) : ℂ) ^ (s / 2) := by
      rw [← Complex.cpow_add _ _ hN0, ← Complex.cpow_add _ _ hN0]
      congr 1; ring
    have h2 : (2 : ℂ) ^ (-((r₂ : ℂ) * (1 - (s - I * θ)))) *
          (2 : ℂ) ^ (-(2 * (r₂ : ℂ) * (s - I * θ))) =
        (2 : ℂ) ^ (-(r₂ : ℂ)) * (2 : ℂ) ^ (-((r₂ : ℂ) * (s - I * θ))) := by
      rw [← Complex.cpow_add _ _ two_ne_zero, ← Complex.cpow_add _ _ two_ne_zero]
      congr 1; ring
    have hcc : conj c₀ * (conj c₀)⁻¹ = 1 :=
      mul_inv_cancel₀ ((map_ne_zero (starRingEnd ℂ)).mpr hc₀)
    rw [hL, hR, hε']
    generalize ((N : ℕ) : ℂ) ^ ((1 - s) / 2) = Nα at hN ⊢
    generalize ((N : ℕ) : ℂ) ^ (s - I * θ) = Nu at hN ⊢
    generalize ((N : ℕ) : ℂ) ^ ((1 : ℂ) / 2 - I * θ) = K1 at hN ⊢
    generalize ((N : ℕ) : ℂ) ^ (s / 2) = Ns at hN ⊢
    generalize (2 : ℂ) ^ (-((r₂ : ℂ) * (1 - (s - I * θ)))) = Tα at h2 ⊢
    generalize (2 : ℂ) ^ (-(2 * (r₂ : ℂ) * (s - I * θ))) = Tu at h2 ⊢
    generalize (2 : ℂ) ^ (-(r₂ : ℂ)) = K2 at h2 ⊢
    generalize (2 : ℂ) ^ (-((r₂ : ℂ) * (s - I * θ))) = Ts at h2 ⊢
    generalize conj (divZeroOne Ξ (conj (s - I * θ))) = cΛ
    generalize conj c₀ = cc at hcc ⊢
    linear_combination (c₀⁻¹ * ε * cΛ * Tα * Tu) * hN + (c₀⁻¹ * ε * cΛ * K1 * Ns) * h2 -
      (c₀⁻¹ * ε * cΛ * K1 * Ns * K2 * Ts) * hcc
  -- nonvanishing on `Re ≥ 1`
  have hGne : ∀ s : ℂ, 1 ≤ s.re → G s ≠ 0 := by
    intro s hs
    have hre : (s + I * θ).re = s.re := by simp
    have hz : 0 < (s + I * θ).re := by rw [hre]; linarith
    rw [hG, cardCompleted, hΛf _ hz]
    refine mul_ne_zero (mul_ne_zero ?_ (inv_ne_zero hc₀)) (mul_ne_zero ?_ (hfne _ (by rw [hre]; exact hs)))
    · exact (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by
        intro h
        have : s.re = 0 := by
          have h' := congrArg Complex.re h
          simpa using h'
        linarith)).mpr hN0 |> fun h ↦ h
    · rw [Complex.cpow_def_of_ne_zero two_ne_zero]; exact Complex.exp_ne_zero _
  have hG2 : G 2 ≠ 0 := hGne 2 (by simp)
  -- `G s = ε' conj (G (1 - conj s))`
  have hGfe' : ∀ s : ℂ, G s = ε' * conj (G (1 - conj s)) := by
    intro s
    have h := hGfe (1 - s)
    rw [sub_sub_cancel, map_sub, map_one] at h
    exact h
  have hεnorm : ε' * conj ε' = 1 := by
    have ha := hGfe' 2
    have hb := hGfe' (1 - conj (2 : ℂ))
    rw [map_sub, map_one, Complex.conj_conj, sub_sub_cancel] at hb
    rw [hb, map_mul, Complex.conj_conj] at ha
    have : G 2 * 1 = G 2 * (ε' * conj ε') := by
      rw [mul_one]; conv_lhs => rw [ha]
      ring
    exact (mul_left_cancel₀ hG2 this).symm
  have hroot : G 2 / conj (G (-1)) = ε' := by
    have ha := hGfe' 2
    have e : (1 : ℂ) - conj (2 : ℂ) = -1 := by
      rw [Complex.conj_ofNat]; norm_num
    rw [e] at ha
    have hden : conj (G (-1)) ≠ 0 := by
      intro h0'
      rw [h0', mul_zero] at ha
      exact hG2 ha
    rw [ha, mul_div_assoc, div_self hden, mul_one]
  have hmero : (cardData Ξ a N R C r₂ c₀ θ).HasMeromorphicContinuation :=
    { meromorphic := fun x ↦ (hGd.analyticAt x).meromorphicAt
      meromorphicOrderAt_eq := fun p hp ↦ absurd rfl hp
      analyticAt := fun p _ ↦ hGd.analyticAt p }
  have hentire : (cardData Ξ a N R C r₂ c₀ θ).entireCompletion = G := by
    funext s
    rw [hmero.entireCompletion_eq rfl, AnalyticLFunctionData.polarPolynomial_eval]
    simp [cardData, hG]
  refine
    { dir := ?_
      mero := hmero
      fe := ?_
      order := ?_
      ne_zero := ?_
      pole_re := fun p hp ↦ absurd rfl hp }
  · refine ⟨ha1, hdeg, fun s hs ↦ ?_⟩
    have hre : (s + I * θ).re = s.re := by simp
    have hz0 : s + I * θ ≠ 0 := fun h ↦ by
      have h' := congrArg Complex.re h
      rw [hre] at h'; simp at h'; linarith
    have hz1 : s + I * θ - 1 ≠ 0 := fun h ↦ by
      have h' := congrArg Complex.re h
      rw [Complex.sub_re, hre] at h'; simp at h'; linarith
    have hΛ := mul_left_cancel₀ (mul_ne_zero hz0 hz1) ((hmul (s + I * θ)).trans (hdir s hs))
    have h2ne : (2 : ℂ) ^ ((r₂ : ℂ) * (s + I * θ)) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero two_ne_zero]; exact Complex.exp_ne_zero _
    change cardCompleted Ξ N r₂ c₀ θ s = ((N : ℕ) : ℂ) ^ (s / 2) *
      ((R.map fun μ ↦ Gammaℝ (s + μ)).prod * (C.map fun ν ↦ Gammaℂ (s + ν)).prod) * LSeries a s
    rw [cardCompleted, hΛ, Complex.cpow_neg]
    field_simp
  · refine ⟨?_, fun s ↦ rfl, fun s _ _ ↦ ?_⟩
    · change ‖G 2 / conj (G (-1))‖ = 1
      rw [hroot]
      have h := congrArg (fun x : ℂ ↦ ‖x‖) hεnorm
      simp only [norm_mul, RCLike.norm_conj, norm_one] at h
      nlinarith [norm_nonneg ε']
    · change G s = G 2 / conj (G (-1)) * conj (G (conj (1 - s)))
      rw [hroot, map_sub, map_one]
      exact hGfe' s
  · rw [hentire]
    have hNo : TauCeti.OrderLE (fun s : ℂ ↦ ((N : ℕ) : ℂ) ^ (s / 2)) 1 := by
      have hfun : (fun s : ℂ ↦ ((N : ℕ) : ℂ) ^ (s / 2)) =
          fun s : ℂ ↦ Complex.exp (Complex.log ((N : ℕ) : ℂ) / 2 * s) :=
        funext fun s ↦ by
          rw [Complex.cpow_def_of_ne_zero hN0]; congr 1; ring
      rw [hfun]
      exact TauCeti.orderLE_cexp_mul _
    have h2o : TauCeti.OrderLE (fun z : ℂ ↦ (2 : ℂ) ^ (-((r₂ : ℂ) * z))) 1 := by
      have hfun : (fun z : ℂ ↦ (2 : ℂ) ^ (-((r₂ : ℂ) * z))) =
          fun z : ℂ ↦ Complex.exp (-(Complex.log 2 * (r₂ : ℂ)) * z) :=
        funext fun z ↦ by
          rw [Complex.cpow_def_of_ne_zero two_ne_zero]; congr 1; ring
      rw [hfun]
      exact TauCeti.orderLE_cexp_mul _
    have hH := (h2o.mul hΛo).comp_mul_add 1 (I * θ)
    simp only [one_mul] at hH
    exact (hNo.mul (TauCeti.orderLE_const c₀⁻¹ 1)).mul hH
  · intro z hz
    rw [hentire]
    exact hGne z hz

end main

end

end ManinKP.Kai
