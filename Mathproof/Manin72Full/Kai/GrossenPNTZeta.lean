module

public import Mathproof.Manin72Full.Kai.GrossenPNTAnalytic
public import TauCeti.NumberTheory.NumberField.DedekindZeta
import all TauCeti.NumberTheory.NumberField.DedekindZeta

import all TauCeti.RingTheory.DedekindDomain.Ideal.Basic
@[expose] public section

/-!
# F19: the prime ideal theorem from a `ZetaCard` (`DedekindPsi` is not a hypothesis)

F14's `DedekindPsi` was a separate hypothesis only because F1's `lamOf_sharp_sqrtLog` asked for
poles at `s = 1` only, which the completed Dedekind zeta function (poles at `0` and `1`) never
satisfies. With `lamOf_sharp_sqrtLog01` (poles at `0` and `1`) the PNT for `ζ_K` follows from a
`ZetaCard` alone:

* `weight_eq_one_of_primes`, `toIAF_eq_of_primes` : a multiplicative weight equal to `1` at every
  prime is the Dedekind zeta weight;
* `zetaCard_polarOrder_one` : a `ZetaCard` has `polarOrder 1 = 1` (otherwise Landau's inequality
  bounds `-ζ_K'/ζ_K(σ)` as `σ → 1⁺`, against the simple pole of `ζ_K` with residue
  `dedekindZeta_residue K ≠ 0`);
* `zeroFree_zeta_high` : the de la Vallée Poussin region for a polar card with `Pos341 d d d`, at
  height `|γ| ≥ 1` (K1's `core341` asks for an entire `d₁`; here the poles of `d` at `σ + iγ`,
  `σ + 2iγ` contribute `O(1)` because `|γ| ≥ 1`);
* `exists_low_gap` : the zeros with `|γ| ≤ 1` stay a fixed distance from `Re s = 1` (compactness
  and `StandardL.ne_zero`); the constant depends on the card, i.e. on `K`, which is all that
  `DedekindPsi` asks for;
* `dedekindPsi_of_zetaCard`, `dedekindPsi_of_zetaCards : (∀ K, ∃ ZetaCard) → DedekindPsi`.
-/

open Complex Filter Topology
open TauCeti TauCeti.LFunctions IsDedekindDomain PaperLib.LSeries
open scoped NumberField

namespace ManinKP.Kai

variable {K : Type} [Field K] [NumberField K]

/-! ### The Dedekind zeta weight -/

/-- A multiplicative ideal weight equal to `1` at every prime is `1` at every nonzero ideal. -/
theorem weight_eq_one_of_primes (w : MultiplicativeIdealWeight K)
    (h : ∀ P : HeightOneSpectrum (𝓞 K), w P.asIdeal = 1) (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    w I = 1 := by
  have hcoe : ∀ J : Ideal (𝓞 K), w J = w.toMonoidWithZeroHom J := fun _ ↦ rfl
  have key : ∀ J : Ideal (𝓞 K), J ≠ ⊥ → w J = 1 := by
    intro J
    refine UniqueFactorizationMonoid.induction_on_prime J ?_ ?_ ?_
    · intro h0
      exact absurd Ideal.zero_eq_bot h0
    · intro x hx _
      rw [hcoe, Ideal.isUnit_iff.mp hx, ← Ideal.one_eq_top, map_one]
    · intro a p ha hp ih _
      have hp0 : p ≠ ⊥ := fun hb ↦ hp.ne_zero (hb.trans Ideal.zero_eq_bot.symm)
      have hp1 : w p = 1 := h ⟨p, Ideal.isPrime_of_prime hp, hp0⟩
      have ha1 : w a = 1 := ih fun hb ↦ ha (hb.trans Ideal.zero_eq_bot.symm)
      rw [hcoe, map_mul, ← hcoe, ← hcoe, hp1, ha1, mul_one]
  exact key I hI

/-- A weight equal to `1` at every prime has the ideal arithmetic function of `ζ_K`. -/
theorem toIAF_eq_of_primes (w : MultiplicativeIdealWeight K)
    (h : ∀ P : HeightOneSpectrum (𝓞 K), w P.asIdeal = 1) :
    w.toIdealArithmeticFunction =
      (MultiplicativeIdealWeight.ofBadPrimes
        ((∅ : Finset (HeightOneSpectrum (𝓞 K))) : Set (HeightOneSpectrum (𝓞 K)))
        (∅ : Finset (HeightOneSpectrum (𝓞 K))).finite_toSet).toIdealArithmeticFunction := by
  funext I
  have hI : (I : Ideal (𝓞 K)) ≠ ⊥ := fun hb ↦
    nonZeroDivisors.coe_ne_zero I (hb.trans Ideal.zero_eq_bot.symm)
  rw [MultiplicativeIdealWeight.toIdealArithmeticFunction_apply,
    MultiplicativeIdealWeight.toIdealArithmeticFunction_apply, weight_eq_one_of_primes w h _ hI,
    MultiplicativeIdealWeight.ofBadPrimes_apply]
  split_ifs with hp
  · rfl
  · exact absurd ⟨hI, by simp⟩ hp

theorem ppSum_congr_primes (w w' : MultiplicativeIdealWeight K)
    (h : ∀ P : HeightOneSpectrum (𝓞 K), w P.asIdeal = w' P.asIdeal) (N : ℕ) :
    ppSum w N = ppSum w' N := by
  unfold ppSum
  refine Finset.sum_congr rfl fun pe _ ↦ ?_
  unfold ppC
  rw [h pe.1]

/-! ### The pole at `s = 1` -/

/-- **A `ZetaCard` has a pole of order exactly `1` at `s = 1`.** -/
theorem zetaCard_polarOrder_one {w₀ : UnitaryIdealWeight K} {d₀ : AnalyticLFunctionData} {D : ℝ}
    (hZ : ZetaCard w₀ d₀ D) : d₀.polarOrder 1 = 1 := by
  by_contra hne
  have h1 : d₀.polarOrder 1 = 0 := by
    have := hZ.poles.2.2
    omega
  obtain ⟨C, hC, hLan⟩ := exists_landauBound
  have hH0 : (0 : ℝ) ≤ max D 0 := le_max_right _ _
  have hH : ShiftBound d₀ (max D 0) := shiftBound_mono hZ.shift (le_max_left _ _)
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = Real.log ((d₀.conductor : ℕ) : ℝ) / 2 +
      C * (d₀.degree : ℝ) * Real.log (max D 0 + 5) + 1 := ⟨_, rfl⟩
  -- Landau: `-Re L'/L(σ) ≤ B` on `(1, 2]` when there is no pole at `1`
  have hLB : ∀ σ : ℝ, 1 < σ → σ ≤ 2 → -(logDeriv (LSeries d₀.coeff) (σ : ℂ)).re ≤ B := by
    intro σ hσ1 hσ2
    have hL := hLan d₀ (max D 0) hZ.std hH hH0 (σ : ℂ) (by simpa using hσ1)
      (by simpa using hσ2) ∅
    rw [Finset.sum_empty, sub_zero, Complex.ofReal_im, abs_zero, zero_add] at hL
    have hPS : ∑ p ∈ d₀.polarOrder.support, (d₀.polarOrder p : ℝ) * (((σ : ℂ) - p)⁻¹).re ≤ 1 := by
      classical
      have hsub : d₀.polarOrder.support ⊆ {0} := fun p hp ↦ by
        have hp' := Finsupp.mem_support_iff.mp hp
        rcases hZ.poles.1 p hp' with h | h
        · simp [h]
        · rw [h] at hp'
          exact absurd h1 hp'
      have hσinv0 : 0 ≤ (((σ : ℂ) - 0)⁻¹).re := re_inv_nonneg (by simp; linarith)
      have hσinv1 : (((σ : ℂ) - 0)⁻¹).re ≤ 1 := re_inv_le_one (by simp; linarith)
      have hm0 : (d₀.polarOrder 0 : ℝ) ≤ 1 := by exact_mod_cast hZ.poles.2.1
      have hn0 := Nat.cast_nonneg (α := ℝ) (d₀.polarOrder 0)
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ ↦ ?_).trans ?_
      · rw [Finset.mem_singleton] at hp
        rw [hp]
        exact mul_nonneg hn0 hσinv0
      · rw [Finset.sum_singleton]
        calc (d₀.polarOrder 0 : ℝ) * (((σ : ℂ) - 0)⁻¹).re ≤ 1 * 1 :=
              mul_le_mul hm0 hσinv1 hσinv0 zero_le_one
          _ = 1 := one_mul 1
    rw [hB]
    linarith
  -- the simple pole of `ζ_K`
  obtain ⟨G, hG, hGL0⟩ := exists_differentiableOn_eq_LSeries_ofBadPrimes_sub K
    (∅ : Finset (HeightOneSpectrum (𝓞 K)))
  obtain ⟨r, hr⟩ : ∃ r : ℂ, r = (NumberField.dedekindZeta_residue K : ℂ) := ⟨_, rfl⟩
  have hr0 : r ≠ 0 := by
    rw [hr]
    exact Complex.ofReal_ne_zero.mpr (NumberField.dedekindZeta_residue_ne_zero K)
  have hGL : ∀ s : ℂ, 1 < s.re → G s = LSeries d₀.coeff s - r / (s - 1) := by
    intro s hs
    have h := hGL0 s hs
    rw [Finset.prod_empty, mul_one] at h
    rw [hZ.coeff, toIAF_eq_of_primes w₀.1 hZ.one, hr]
    exact h
  obtain ⟨V, hV⟩ : ∃ V : Set ℂ, V = {s : ℂ | 1 - 1 / (Module.finrank ℚ K : ℝ) < s.re} :=
    ⟨_, rfl⟩
  rw [← hV] at hG
  have hVo : IsOpen V := by
    rw [hV]
    exact isOpen_lt continuous_const Complex.continuous_re
  have hV1 : ∀ z : ℂ, 1 ≤ z.re → z ∈ V := fun z hz ↦ by
    rw [hV]
    have hpos : (0 : ℝ) < 1 / (Module.finrank ℚ K : ℝ) :=
      one_div_pos.mpr (Nat.cast_pos.mpr Module.finrank_pos)
    show 1 - 1 / (Module.finrank ℚ K : ℝ) < z.re
    linarith
  obtain ⟨Hf, hHf⟩ : ∃ Hf : ℂ → ℂ, Hf = fun z ↦ (z - 1) * G z + r := ⟨_, rfl⟩
  have hHd : DifferentiableOn ℂ Hf V := by
    rw [hHf]
    exact ((differentiableOn_id.sub_const 1).mul hG).add_const r
  have hH1 : Hf 1 = r := by
    rw [hHf]
    simp
  have h1V : (1 : ℂ) ∈ V := hV1 1 (by simp)
  have hc : ContinuousAt Hf 1 := (hHd.differentiableAt (hVo.mem_nhds h1V)).continuousAt
  have hcd : ContinuousAt (deriv Hf) 1 :=
    ((hHd.deriv hVo).differentiableAt (hVo.mem_nhds h1V)).continuousAt
  have hlc : ContinuousAt (fun z ↦ deriv Hf z / Hf z) 1 :=
    hcd.div hc (by rw [hH1]; exact hr0)
  obtain ⟨δ, hδ, hδP⟩ := Metric.continuousAt_iff.mp hlc 1 one_pos
  obtain ⟨ε, hε, hεP⟩ :=
    Metric.eventually_nhds_iff.mp (hc.eventually_ne (by rw [hH1]; exact hr0))
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ‖deriv Hf 1 / Hf 1‖ + 1 := ⟨_, rfl⟩
  have hM0 : 1 ≤ M := by
    rw [hM]
    linarith [norm_nonneg (deriv Hf 1 / Hf 1)]
  have hX : 1 ≤ |B| + M + 1 := by linarith [abs_nonneg B]
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = min (min (δ / 2) (ε / 2)) (1 / (|B| + M + 1)) := ⟨_, rfl⟩
  have ht0 : 0 < t := by
    rw [ht]
    exact lt_min (lt_min (by linarith) (by linarith)) (one_div_pos.mpr (by linarith))
  have htδ : t < δ := by
    have h : t ≤ δ / 2 := by
      rw [ht]
      exact (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have htε : t < ε := by
    have h : t ≤ ε / 2 := by
      rw [ht]
      exact (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have htX : t ≤ 1 / (|B| + M + 1) := by
    rw [ht]
    exact min_le_right _ _
  have ht1 : t ≤ 1 := htX.trans (by rw [div_le_one (by linarith)]; exact hX)
  have htinv : |B| + M + 1 ≤ t⁻¹ := by
    rw [le_inv_comm₀ (by linarith) ht0]
    rwa [one_div] at htX
  have hσ1 : (1 : ℝ) < 1 + t := by linarith
  have hσ2 : 1 + t ≤ 2 := by linarith
  have hsub1 : ((1 + t : ℝ) : ℂ) - 1 = ((t : ℝ) : ℂ) := by
    push_cast
    ring
  have hdist : dist ((1 + t : ℝ) : ℂ) 1 = t := by
    rw [Complex.dist_eq, hsub1, Complex.norm_real, Real.norm_of_nonneg ht0.le]
  have hHσ : Hf ((1 + t : ℝ) : ℂ) ≠ 0 :=
    hεP (show dist ((1 + t : ℝ) : ℂ) 1 < ε by rw [hdist]; exact htε)
  have hnear : ‖deriv Hf ((1 + t : ℝ) : ℂ) / Hf ((1 + t : ℝ) : ℂ) - deriv Hf 1 / Hf 1‖ < 1 := by
    have h := hδP (show dist ((1 + t : ℝ) : ℂ) 1 < δ by rw [hdist]; exact htδ)
    rwa [dist_eq_norm] at h
  have hre : 1 < (((1 + t : ℝ) : ℂ)).re := by
    rw [Complex.ofReal_re]
    exact hσ1
  have hU : {z : ℂ | 1 < z.re} ∈ 𝓝 (((1 + t : ℝ) : ℂ)) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hre
  have heq : LSeries d₀.coeff =ᶠ[𝓝 (((1 + t : ℝ) : ℂ))] (Hf / fun z : ℂ ↦ z - 1) := by
    filter_upwards [hU] with z hz
    have hz' : 1 < z.re := hz
    have hz1 : z - 1 ≠ 0 := fun h ↦ by
      have h2 : z = 1 := sub_eq_zero.mp h
      rw [h2, Complex.one_re] at hz'
      exact lt_irrefl _ hz'
    have e : r / (z - 1) * (z - 1) = r := div_mul_cancel₀ r hz1
    show LSeries d₀.coeff z = Hf z / (z - 1)
    rw [eq_div_iff hz1, hHf]
    show LSeries d₀.coeff z * (z - 1) = (z - 1) * G z + r
    rw [hGL z hz']
    linear_combination e
  have hd1 : HasDerivAt (fun z : ℂ ↦ z - 1) 1 ((1 + t : ℝ) : ℂ) :=
    (hasDerivAt_id' _).sub_const 1
  have hld : logDeriv (LSeries d₀.coeff) ((1 + t : ℝ) : ℂ) =
      logDeriv Hf ((1 + t : ℝ) : ℂ) - ((t : ℝ) : ℂ)⁻¹ := by
    have h1' : logDeriv (LSeries d₀.coeff) ((1 + t : ℝ) : ℂ) =
        logDeriv (Hf / fun z : ℂ ↦ z - 1) ((1 + t : ℝ) : ℂ) := by
      rw [logDeriv_apply, logDeriv_apply, heq.deriv_eq, heq.eq_of_nhds]
    have h2 : logDeriv (fun z : ℂ ↦ z - 1) ((1 + t : ℝ) : ℂ) = ((t : ℝ) : ℂ)⁻¹ := by
      rw [logDeriv_apply, hd1.deriv, hsub1, one_div]
    rw [h1', logDeriv_div _ hHσ (by rw [hsub1]; exact Complex.ofReal_ne_zero.mpr ht0.ne')
      (hHd.differentiableAt (hVo.mem_nhds (hV1 _ hre.le))) hd1.differentiableAt, h2]
  have hLBσ := hLB (1 + t) hσ1 hσ2
  rw [hld, Complex.sub_re, re_inv_ofReal] at hLBσ
  have hnorm : ‖logDeriv Hf ((1 + t : ℝ) : ℂ)‖ ≤ M := by
    rw [logDeriv_apply, hM]
    have h3 := norm_sub_norm_le (deriv Hf ((1 + t : ℝ) : ℂ) / Hf ((1 + t : ℝ) : ℂ))
      (deriv Hf 1 / Hf 1)
    linarith
  have hre2 := Complex.re_le_norm (logDeriv Hf ((1 + t : ℝ) : ℂ))
  have hB' := le_abs_self B
  linarith

/-! ### The zero-free region for a polar card -/

theorem re_inv_le_two {w : ℂ} (h0 : 0 ≤ w.re) (h2 : w.re ≤ 2) (him : 1 ≤ |w.im|) :
    (w⁻¹).re ≤ 2 := by
  have hne : w.im ≠ 0 := fun h ↦ by
    rw [h, abs_zero] at him
    linarith
  have h1 : (1 : ℝ) ≤ w.im ^ 2 := by
    rw [← sq_abs]
    nlinarith
  exact (re_inv_le_of_im h0 hne).trans ((div_le_self h0 h1).trans h2)

/-- **De la Vallée Poussin region for a card with poles at `0`, `1`** (`d₀ = d₁ = d₂ = d`), at
height `|γ| ≥ 1`. -/
theorem zeroFree_zeta_high {C : ℝ} (hC : 0 ≤ C) (hLan : LandauBound C)
    {d : AnalyticLFunctionData} {H : ℝ} (hH0 : 0 ≤ H) (hd : StandardL d) (hH : ShiftBound d H)
    (hP : PolesInZeroOne d) (h341 : Pos341 d d d) {ρ : ℂ} (hρ : d.entireCompletion ρ = 0)
    (hγ : 1 ≤ |ρ.im|) :
    1 / (14 * (27 + 8 * C) * Real.log ((d.conductor : ℕ) : ℝ) +
        14 * (27 + 8 * C) * (d.degree : ℝ) * Real.log (2 * |ρ.im| + H + 5)) ≤ 1 - ρ.re := by
  obtain ⟨lN, hlN⟩ : ∃ lN : ℝ, lN = Real.log ((d.conductor : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = (d.degree : ℝ) := ⟨_, rfl⟩
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = Real.log (2 * |ρ.im| + H + 5) := ⟨_, rfl⟩
  rw [← hlN, ← hn, ← hlam]
  have hlN0 : 0 ≤ lN := by
    rw [hlN]
    exact log_conductor_nonneg d
  have hn1 : 1 ≤ n := by
    rw [hn]
    exact_mod_cast hd.dir.degree_pos
  have hlam1 : 1 ≤ lam := by
    rw [hlam]
    exact one_le_log_add_five (by have := abs_nonneg ρ.im; linarith)
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = (27 + 8 * C) * (lN + n * lam) := ⟨_, rfl⟩
  have hnl : 1 ≤ n * lam := by nlinarith
  have hCn : 0 ≤ C * n * lam := mul_nonneg (mul_nonneg hC (by linarith)) (by linarith)
  have hClN : 0 ≤ C * lN := mul_nonneg hC hlN0
  have hEexp : E = 27 * lN + 27 * (n * lam) + 8 * (C * n * lam) + 8 * (C * lN) := by
    rw [hE]
    ring
  have hE27 : 27 ≤ E := by linarith
  have hEpos : 0 < E := by linarith
  have hden : 14 * (27 + 8 * C) * lN + 14 * (27 + 8 * C) * n * lam = 14 * E := by
    rw [hE]
    ring
  rw [hden]
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 1 / (2 * E) := ⟨_, rfl⟩
  have hηpos : 0 < η := by
    rw [hη]
    positivity
  have hηinv : η⁻¹ = 2 * E := by rw [hη, one_div, inv_inv]
  have hη1 : η ≤ 1 := by
    rw [hη, div_le_one (by positivity)]
    linarith
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = 1 + η := ⟨_, rfl⟩
  have hσ1 : 1 < σ := by linarith
  have hσ2 : σ ≤ 2 := by linarith
  have hβ := hd.re_mem_Ioo hρ
  by_contra hcon
  push Not at hcon
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = σ - ρ.re := ⟨_, rfl⟩
  have hxpos : 0 < x := by
    rw [hx]
    linarith [hβ.2]
  have hxE : x * (7 * E) < 4 := by
    have h1 : (1 - ρ.re) * (14 * E) < 1 := by rwa [lt_div_iff₀ (by positivity)] at hcon
    have h2 : η * (2 * E) = 1 := by
      rw [hη]
      field_simp
    have h3 : x = η + (1 - ρ.re) := by
      rw [hx, hσ]
      ring
    rw [h3]
    linarith
  have hxinv : 7 * E / 4 < x⁻¹ := by
    rw [← one_div, lt_div_iff₀ hxpos]
    linarith
  -- Landau at the three points
  have hA0 := landau_mono hC hLan hd hH hH0 (s := (σ : ℂ)) (by simpa using hσ1)
    (by simpa using hσ2) (T := 2 * |ρ.im|) (by simp) ∅
  have hA1 := landau_mono hC hLan hd hH hH0 (s := (σ : ℂ) + (ρ.im : ℂ) * I)
    (by simpa using hσ1) (by simpa using hσ2) (T := 2 * |ρ.im|)
    (by simp; linarith [abs_nonneg ρ.im]) {ρ}
  have hA2 := landau_mono hC hLan hd hH hH0 (s := (σ : ℂ) + 2 * (ρ.im : ℂ) * I)
    (by simpa using hσ1) (by simpa using hσ2) (T := 2 * |ρ.im|)
    (by simp [abs_mul]) ∅
  simp only [Finset.sum_empty, sub_zero, Finset.sum_singleton] at hA0 hA1 hA2
  rw [← hlN, ← hn, ← hlam] at hA0 hA1 hA2
  -- the poles at `σ`
  have hP0 := poleSum_le hP (s := (σ : ℂ)) (by simpa using hσ1)
  have hσinv : (((σ : ℂ))⁻¹).re ≤ 1 := re_inv_le_one (by simp; linarith)
  have hσ1inv : (((σ : ℂ) - 1)⁻¹).re = η⁻¹ := by
    have h : (σ : ℂ) - 1 = ((η : ℝ) : ℂ) := by
      rw [hσ]
      push_cast
      ring
    rw [h, re_inv_ofReal]
  -- the poles at `σ + iγ`
  have hP1 := poleSum_le hP (s := (σ : ℂ) + (ρ.im : ℂ) * I) (by simpa using hσ1)
  have r1 : ((σ : ℂ) + (ρ.im : ℂ) * I).re = σ := by simp
  have i1 : ((σ : ℂ) + (ρ.im : ℂ) * I).im = ρ.im := by simp
  have r1' : ((σ : ℂ) + (ρ.im : ℂ) * I - 1).re = σ - 1 := by simp
  have i1' : ((σ : ℂ) + (ρ.im : ℂ) * I - 1).im = ρ.im := by simp
  have b1 := re_inv_le_two (w := (σ : ℂ) + (ρ.im : ℂ) * I) (by rw [r1]; linarith)
    (by rw [r1]; linarith) (by rw [i1]; exact hγ)
  have b1' := re_inv_le_two (w := (σ : ℂ) + (ρ.im : ℂ) * I - 1) (by rw [r1']; linarith)
    (by rw [r1']; linarith) (by rw [i1']; exact hγ)
  -- the poles at `σ + 2iγ`
  have hP2 := poleSum_le hP (s := (σ : ℂ) + 2 * (ρ.im : ℂ) * I) (by simpa using hσ1)
  have r2 : ((σ : ℂ) + 2 * (ρ.im : ℂ) * I).re = σ := by simp
  have i2 : ((σ : ℂ) + 2 * (ρ.im : ℂ) * I).im = 2 * ρ.im := by simp
  have r2' : ((σ : ℂ) + 2 * (ρ.im : ℂ) * I - 1).re = σ - 1 := by simp
  have i2' : ((σ : ℂ) + 2 * (ρ.im : ℂ) * I - 1).im = 2 * ρ.im := by simp
  have hγ2 : 1 ≤ |2 * ρ.im| := by
    rw [abs_mul, abs_two]
    linarith
  have b2 := re_inv_le_two (w := (σ : ℂ) + 2 * (ρ.im : ℂ) * I) (by rw [r2]; linarith)
    (by rw [r2]; linarith) (by rw [i2]; exact hγ2)
  have b2' := re_inv_le_two (w := (σ : ℂ) + 2 * (ρ.im : ℂ) * I - 1) (by rw [r2']; linarith)
    (by rw [r2']; linarith) (by rw [i2']; exact hγ2)
  -- the zero
  have hsρ : (σ : ℂ) + (ρ.im : ℂ) * I - ρ = ((x : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [hx]
  rw [hsρ, re_inv_ofReal] at hA1
  have hm : (1 : ℝ) ≤ (zmult d ρ : ℝ) := by exact_mod_cast hd.one_le_zmult hρ
  have hmx : x⁻¹ ≤ (zmult d ρ : ℝ) * x⁻¹ := by
    have h : 0 ≤ x⁻¹ := (inv_pos.mpr hxpos).le
    nlinarith
  have hpos := h341 σ hσ1 ρ.im
  linarith

/-- The zeros of height `≤ 1` stay away from `Re s = 1`. -/
theorem exists_low_gap {d : AnalyticLFunctionData} (hd : StandardL d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ρ : ℂ, d.entireCompletion ρ = 0 → |ρ.im| ≤ 1 → δ ≤ 1 - ρ.re := by
  have hcont : Continuous d.entireCompletion :=
    hd.mero.differentiable_entireCompletion.continuous
  obtain ⟨S, hS⟩ : ∃ S : Set ℂ,
      S = {ρ : ℂ | d.entireCompletion ρ = 0} ∩ {ρ : ℂ | |ρ.im| ≤ 1} := ⟨_, rfl⟩
  have hmem : ∀ ρ : ℂ, ρ ∈ S ↔ d.entireCompletion ρ = 0 ∧ |ρ.im| ≤ 1 := fun ρ ↦ by
    rw [hS]
    exact Iff.rfl
  have hcl : IsClosed S := by
    rw [hS]
    exact (isClosed_eq hcont continuous_const).inter
      (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const)
  have hbd : Bornology.IsBounded S := by
    refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 2)).subset fun ρ hρ ↦ ?_
    rw [mem_closedBall_zero_iff]
    obtain ⟨hz, him⟩ := (hmem ρ).mp hρ
    have h1 := hd.re_mem_Ioo hz
    calc ‖ρ‖ ≤ |ρ.re| + |ρ.im| := Complex.norm_le_abs_re_add_abs_im ρ
      _ ≤ 1 + 1 := add_le_add (abs_le.mpr ⟨by linarith [h1.1], h1.2.le⟩) him
      _ = 2 := by norm_num
  have hcomp : IsCompact S := Metric.isCompact_of_isClosed_isBounded hcl hbd
  rcases S.eq_empty_or_nonempty with hem | hne
  · refine ⟨1, one_pos, fun ρ hρ him ↦ ?_⟩
    have h : ρ ∈ S := (hmem ρ).mpr ⟨hρ, him⟩
    rw [hem] at h
    exact absurd h (Set.notMem_empty ρ)
  · obtain ⟨ρ₀, hρ₀, hmax⟩ := hcomp.exists_isMaxOn hne Complex.continuous_re.continuousOn
    have h0 := hd.re_mem_Ioo ((hmem ρ₀).mp hρ₀).1
    refine ⟨1 - ρ₀.re, by linarith [h0.2], fun ρ hρ him ↦ ?_⟩
    have h : ρ.re ≤ ρ₀.re := isMaxOn_iff.mp hmax ρ ((hmem ρ).mpr ⟨hρ, him⟩)
    linarith

/-! ### The prime ideal theorem -/

/-- **Prime ideal theorem from a `ZetaCard`**, with any power-of-log saving. -/
theorem dedekindPsi_of_zetaCard {w₀ : UnitaryIdealWeight K} {d₀ : AnalyticLFunctionData} {D : ℝ}
    (hZ : ZetaCard w₀ d₀ D) (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
      ‖ppSum w₀.1 ⌊x⌋₊ - (x : ℂ)‖ ≤ C * x * Real.log x ^ (-A) := by
  obtain ⟨CL, hCL, hLan⟩ := exists_landauBound
  obtain ⟨H, hHdef⟩ : ∃ H : ℝ, H = max D 0 := ⟨_, rfl⟩
  have hH0 : 0 ≤ H := by
    rw [hHdef]
    exact le_max_right _ _
  have hH : ShiftBound d₀ H :=
    shiftBound_mono hZ.shift (by rw [hHdef]; exact le_max_left _ _)
  have h341 : Pos341 d₀ d₀ d₀ := pos341_of_weights w₀ w₀ w₀ hZ.coeff hZ.coeff hZ.coeff hZ.one
    (fun P _ ↦ by rw [hZ.one P]; norm_num)
  have hord : d₀.polarOrder 1 = 1 := zetaCard_polarOrder_one hZ
  obtain ⟨δ, hδ, hlow⟩ := exists_low_gap hZ.std
  obtain ⟨Qz, hQz⟩ : ∃ Qz : ℝ,
      Qz = 14 * (27 + 8 * CL) * Real.log ((d₀.conductor : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨Dz, hDz⟩ : ∃ Dz : ℝ, Dz = 14 * (27 + 8 * CL) * (d₀.degree : ℝ) := ⟨_, rfl⟩
  have hdeg : (1 : ℝ) ≤ (d₀.degree : ℝ) := by exact_mod_cast hZ.std.dir.degree_pos
  have hQz0 : 0 ≤ Qz := by
    rw [hQz]
    exact mul_nonneg (by linarith) (log_conductor_nonneg d₀)
  have hDz1 : 1 ≤ Dz := by
    rw [hDz]
    nlinarith [mul_nonneg hCL.le (show (0 : ℝ) ≤ (d₀.degree : ℝ) by linarith)]
  have hDz0 : 0 < Dz := by linarith
  obtain ⟨c₀, hc₀def⟩ : ∃ c₀ : ℝ, c₀ = min 1 δ := ⟨_, rfl⟩
  have hc₀ : 0 < c₀ := by
    rw [hc₀def]
    exact lt_min one_pos hδ
  have hzf : ∀ ρ : ℂ, d₀.entireCompletion ρ = 0 → ρ ∉ (∅ : Finset ℂ) →
      c₀ / (Qz + Dz * Real.log (2 * |ρ.im| + H + 5)) ≤ 1 - ρ.re := by
    intro ρ hρ _
    have hl1 : 1 ≤ Real.log (2 * |ρ.im| + H + 5) :=
      one_le_log_add_five (by have := abs_nonneg ρ.im; linarith)
    have hden : 1 ≤ Qz + Dz * Real.log (2 * |ρ.im| + H + 5) := by
      have h : 1 * 1 ≤ Dz * Real.log (2 * |ρ.im| + H + 5) :=
        mul_le_mul hDz1 hl1 zero_le_one hDz0.le
      linarith
    by_cases hγ : 1 ≤ |ρ.im|
    · have h1 := zeroFree_zeta_high hCL.le hLan hH0 hZ.std hH hZ.poles h341 hρ hγ
      rw [← hQz, ← hDz] at h1
      refine (div_le_div_of_nonneg_right ?_ (by linarith)).trans h1
      rw [hc₀def]
      exact min_le_left _ _
    · have h1 := hlow ρ hρ (not_le.mp hγ).le
      calc c₀ / (Qz + Dz * Real.log (2 * |ρ.im| + H + 5)) ≤ c₀ := div_le_self hc₀.le hden
        _ ≤ δ := by rw [hc₀def]; exact min_le_right _ _
        _ ≤ 1 - ρ.re := h1
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = min (1 / 2) (c₀ / (1 + 2 * Dz)) / 10 := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by
    rw [hκ]
    have h1 : 0 < c₀ / (1 + 2 * Dz) := div_pos hc₀ (by linarith)
    have h2 : 0 < min (1 / 2 : ℝ) (c₀ / (1 + 2 * Dz)) := lt_min (by norm_num) h1
    linarith
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = lcond d₀ H ((Module.finrank ℚ K : ℝ) * hlConst) +
      (Module.finrank ℚ K : ℝ) + (d₀.polarOrder 1 : ℝ) + excW d₀ ∅ := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by
    have h1 : 0 ≤ lcond d₀ H ((Module.finrank ℚ K : ℝ) * hlConst) :=
      lcond_nonneg d₀ hH0 (mul_nonneg (Nat.cast_nonneg _) hlConst_nonneg)
    have h2 : (0 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := Nat.cast_nonneg _
    have h3 : (0 : ℝ) ≤ (d₀.polarOrder 1 : ℝ) := Nat.cast_nonneg _
    have h4 : excW d₀ ∅ = 0 := by simp [excW]
    rw [hW, h4]
    linarith
  obtain ⟨L₁, hL₁1, hL₁⟩ := exists_log_le_sqrt (Qz + Dz * Real.log (H + 5)) 0
  obtain ⟨L₂, hL₂1, hL₂⟩ := exists_exp_sqrt_le κ 1 A hκ0
  obtain ⟨X₀, hX₀⟩ : ∃ X₀ : ℝ, X₀ = max (Real.exp (max L₁ L₂)) 9 := ⟨_, rfl⟩
  have hX₀9 : 9 ≤ X₀ := by
    rw [hX₀]
    exact le_max_right _ _
  obtain ⟨Ct, hCt0, hCt⟩ := trivialPsi K
  have hlogX₀ : 0 < Real.log X₀ := Real.log_pos (by linarith)
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = Ct * X₀ * (1 + Real.log X₀) + X₀ := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by
    rw [hT]
    have h := mul_nonneg (mul_nonneg hCt0 (by linarith : (0 : ℝ) ≤ X₀))
      (by linarith : (0 : ℝ) ≤ 1 + Real.log X₀)
    linarith
  refine ⟨max (sharpConst * W) (T * Real.log X₀ ^ A), fun x hx ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hxL : 0 ≤ x * Real.log x ^ (-A) := mul_nonneg hx0.le (Real.rpow_nonneg hlogx.le _)
  rcases le_or_gt X₀ x with hbig | hsmall
  · -- large `x`: the explicit formula
    have hx9 : 9 ≤ x := hX₀9.trans hbig
    obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log x := ⟨_, rfl⟩
    have hLmax : max L₁ L₂ ≤ L := by
      rw [hL]
      exact le_log_of_exp_le hx0 (((le_max_left _ _).trans_eq hX₀.symm).trans hbig)
    have hLL₁ : L₁ ≤ L := (le_max_left _ _).trans hLmax
    have hLL₂ : L₂ ≤ L := (le_max_right _ _).trans hLmax
    have hcond : Qz + Dz * Real.log (H + 5) ≤ Real.sqrt (Real.log x) / 2 := by
      have h := hL₁ L hLL₁
      rw [zero_mul, add_zero, hL] at h
      exact h
    have h := lamOf_sharp_sqrtLog01 w₀ d₀ hZ.coeff hZ.std hH hH0 hZ.poles.1 ∅ (by simp) hc₀
      hQz0 hDz0 hzf hx9 hcond
    rw [← ppSum_eq_sum_lamOf, Finset.sum_empty, add_zero, ← hW, ← hκ, ← hL, hord, Nat.cast_one,
      one_mul] at h
    have hE2 := hL₂ L hLL₂
    have hL1 : 1 ≤ L := hL₁1.trans hLL₁
    have hexp0 : 0 ≤ L * Real.exp (-κ * Real.sqrt L) :=
      mul_nonneg (by linarith) (Real.exp_pos _).le
    have hsq : 0 ≤ Real.sqrt L := Real.sqrt_nonneg L
    have hLE : L * Real.exp (-κ * Real.sqrt L) ≤ L ^ (-A) := by
      refine le_trans ?_ hE2
      have e : (Real.sqrt L / 2 + 1) * L * Real.exp (-κ * Real.sqrt L) =
          L * Real.exp (-κ * Real.sqrt L) +
            Real.sqrt L / 2 * (L * Real.exp (-κ * Real.sqrt L)) := by ring
      rw [e]
      have h5 := mul_nonneg (by linarith : (0 : ℝ) ≤ Real.sqrt L / 2) hexp0
      linarith
    have hsc := sharpConst_pos
    calc ‖ppSum w₀.1 ⌊x⌋₊ - (x : ℂ)‖
        ≤ sharpConst * W * x * L * Real.exp (-κ * Real.sqrt L) := h
      _ = sharpConst * W * x * (L * Real.exp (-κ * Real.sqrt L)) := by ring
      _ ≤ sharpConst * W * x * L ^ (-A) :=
          mul_le_mul_of_nonneg_left hLE (mul_nonneg (mul_nonneg hsc.le hW0) hx0.le)
      _ = sharpConst * W * (x * L ^ (-A)) := by ring
      _ ≤ max (sharpConst * W) (T * Real.log X₀ ^ A) * (x * L ^ (-A)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by rw [hL]; exact hxL)
      _ = max (sharpConst * W) (T * Real.log X₀ ^ A) * x * Real.log x ^ (-A) := by
          rw [hL]
          ring
  · -- bounded `x`: the trivial bound
    have hN2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
    have hNx : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0.le
    have hN0 : (0 : ℝ) < (⌊x⌋₊ : ℝ) := by exact_mod_cast (by omega : 0 < ⌊x⌋₊)
    have hlogN : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log X₀ :=
      Real.log_le_log hN0 (hNx.trans hsmall.le)
    have hlogN0 : 0 ≤ Real.log (⌊x⌋₊ : ℝ) := Real.log_natCast_nonneg _
    have h1 := hCt w₀ ⌊x⌋₊
    have h2 : Ct * (⌊x⌋₊ : ℝ) * (1 + Real.log (⌊x⌋₊ : ℝ)) ≤ Ct * X₀ * (1 + Real.log X₀) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hNx.trans hsmall.le) hCt0) (by linarith)
        (by linarith) (mul_nonneg hCt0 (by linarith))
    have h3 : ‖ppSum w₀.1 ⌊x⌋₊ - (x : ℂ)‖ ≤ T := by
      calc ‖ppSum w₀.1 ⌊x⌋₊ - (x : ℂ)‖ ≤ ‖ppSum w₀.1 ⌊x⌋₊‖ + ‖(x : ℂ)‖ := norm_sub_le _ _
        _ ≤ Ct * X₀ * (1 + Real.log X₀) + X₀ := by
            rw [Complex.norm_real, Real.norm_of_nonneg hx0.le]
            linarith
        _ = T := hT.symm
    have hlogle : Real.log x ≤ Real.log X₀ := Real.log_le_log hx0 hsmall.le
    have hpow : Real.log X₀ ^ (-A) ≤ Real.log x ^ (-A) :=
      Real.rpow_le_rpow_of_nonpos hlogx hlogle (by linarith)
    have hone : Real.log X₀ ^ A * Real.log X₀ ^ (-A) = 1 := by
      rw [← Real.rpow_add hlogX₀, add_neg_cancel, Real.rpow_zero]
    have hXA : 0 ≤ Real.log X₀ ^ A := Real.rpow_nonneg hlogX₀.le _
    calc ‖ppSum w₀.1 ⌊x⌋₊ - (x : ℂ)‖ ≤ T := h3
      _ = T * Real.log X₀ ^ A * (1 * Real.log X₀ ^ (-A)) := by
          rw [one_mul, mul_assoc, hone, mul_one]
      _ ≤ T * Real.log X₀ ^ A * (x * Real.log x ^ (-A)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (by linarith) hpow (Real.rpow_nonneg hlogX₀.le _) hx0.le)
            (mul_nonneg hT0 hXA)
      _ ≤ max (sharpConst * W) (T * Real.log X₀ ^ A) * (x * Real.log x ^ (-A)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hxL
      _ = max (sharpConst * W) (T * Real.log X₀ ^ A) * x * Real.log x ^ (-A) := by ring

/-- **`DedekindPsi` from Dedekind zeta cards**: F14's prime ideal theorem hypothesis follows from
the existence of a `ZetaCard` for every number field. -/
theorem dedekindPsi_of_zetaCards
    (h : ∀ (K : Type) [Field K] [NumberField K], ∃ (D : ℝ) (w₀ : UnitaryIdealWeight K)
      (d₀ : AnalyticLFunctionData), ZetaCard w₀ d₀ D) : DedekindPsi := by
  intro K _ _ w hw A hA
  obtain ⟨D, w₀, d₀, hZ⟩ := h K
  obtain ⟨C, hC⟩ := dedekindPsi_of_zetaCard hZ A hA
  refine ⟨C, fun x hx ↦ ?_⟩
  rw [ppSum_congr_primes w.1 w₀.1 (fun P ↦ (hw P).trans (hZ.one P).symm)]
  exact hC x hx

end ManinKP.Kai
