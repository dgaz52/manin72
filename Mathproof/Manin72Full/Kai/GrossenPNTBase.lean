module

public import Mathproof.Manin72Full.Kai.ZeroFree
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.Deriv
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.Deriv
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates

@[expose] public section

/-!
# F14 (neutral layer): prime-power sums of ideal weights and the weight-level PNT Props

This file imports only K1's `ZeroFree` (for `StandardL`, `ShiftBound`, `PolesInZeroOne`) and
TauCeti. It can be imported together with either the explicit-formula chain or the Hecke bridge
chain (those two chains cannot be imported together: `ManinKP.Kai.absNorm_pos` is declared in both
`ZeroFreePos` and `MinorIdeals`).

* `ppS K N` : the prime powers `(𝔭, k)` with `N𝔭^{k+1} ≤ N`; `ppSum w N = ∑ log N𝔭 · w(𝔭)^{k+1}`;
* `sum_ppS_mul_eq_abel` : Abel summation over `ppS`;
* `CardFor`, `ZetaCard`, and the weight-level Props `GenericPNT`, `RealPNT`, `TrivialPsi`
  (`WeightPNT` is their conjunction) and `DedekindPsi`.
-/

open Complex
open TauCeti TauCeti.LFunctions IsDedekindDomain
open scoped NumberField

namespace ManinKP.Kai

variable {K : Type*} [Field K] [NumberField K]

/-- The norm of the prime power `P^(k+1)`. -/
noncomputable def ppN (pe : HeightOneSpectrum (𝓞 K) × ℕ) : ℕ :=
  Ideal.absNorm pe.1.asIdeal ^ (pe.2 + 1)

/-- `log N(P) · w(P)^(k+1)`. -/
noncomputable def ppC (w : MultiplicativeIdealWeight K)
    (pe : HeightOneSpectrum (𝓞 K) × ℕ) : ℂ :=
  Complex.log (Ideal.absNorm pe.1.asIdeal : ℂ) * w pe.1.asIdeal ^ (pe.2 + 1)

theorem ppN_two_le_absNorm (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]; exact v.isPrime.ne_top
  omega

theorem ppN_pos (pe : HeightOneSpectrum (𝓞 K) × ℕ) : 0 < ppN pe :=
  pow_pos (lt_of_lt_of_le (by norm_num) (ppN_two_le_absNorm pe.1)) _

theorem absNorm_le_ppN (pe : HeightOneSpectrum (𝓞 K) × ℕ) :
    Ideal.absNorm pe.1.asIdeal ≤ ppN pe := by
  unfold ppN
  exact Nat.le_self_pow (Nat.succ_ne_zero _) _

theorem two_pow_le_ppN (pe : HeightOneSpectrum (𝓞 K) × ℕ) :
    2 ^ (pe.2 + 1) ≤ ppN pe := by
  unfold ppN
  exact Nat.pow_le_pow_left (ppN_two_le_absNorm pe.1) _

theorem finite_ppN_le (N : ℕ) :
    {pe : HeightOneSpectrum (𝓞 K) × ℕ | ppN pe ≤ N}.Finite := by
  have hS : {I : Ideal (𝓞 K) | Ideal.absNorm I ≤ N}.Finite :=
    Ring.HasFiniteQuotients.finite_absNorm_le (S := 𝓞 K) N
  have hinj : Function.Injective
      (fun pe : HeightOneSpectrum (𝓞 K) × ℕ => (pe.1.asIdeal, pe.2)) := by
    intro pe pe' h
    have h1 : pe.1.asIdeal = pe'.1.asIdeal := (Prod.mk.inj h).1
    have h2 : pe.2 = pe'.2 := (Prod.mk.inj h).2
    exact Prod.ext (HeightOneSpectrum.ext h1) h2
  refine ((hS.prod (Set.finite_Iio N)).preimage (hinj.injOn)).subset ?_
  intro pe hpe
  have hpe' : ppN pe ≤ N := hpe
  refine Set.mem_preimage.mpr (Set.mem_prod.mpr ⟨?_, ?_⟩)
  · exact (absNorm_le_ppN pe).trans hpe'
  · have h1 := two_pow_le_ppN pe
    have h2 : pe.2 + 1 < 2 ^ (pe.2 + 1) := Nat.lt_two_pow_self
    show pe.2 < N
    omega

/-- The prime powers `(𝔭, k)` with `N𝔭^{k+1} ≤ N`. -/
noncomputable def ppS (K : Type*) [Field K] [NumberField K] (N : ℕ) :
    Finset (HeightOneSpectrum (𝓞 K) × ℕ) :=
  (finite_ppN_le (K := K) N).toFinset

theorem mem_ppS {N : ℕ} {pe : HeightOneSpectrum (𝓞 K) × ℕ} :
    pe ∈ ppS K N ↔ ppN pe ≤ N := by
  unfold ppS
  rw [Set.Finite.mem_toFinset]
  exact Iff.rfl

theorem ppS_mono {M N : ℕ} (h : M ≤ N) : ppS K M ⊆ ppS K N :=
  fun _ hpe => mem_ppS.mpr ((mem_ppS.mp hpe).trans h)

theorem ppS_zero : ppS K 0 = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun pe hpe => ?_
  have := mem_ppS.mp hpe
  have := ppN_pos pe
  omega

/-- `∑_{N𝔭^{k+1} ≤ N} log N𝔭 · w(𝔭)^{k+1}` (this is `∑_{N J ≤ N} Λ_K(J) w(J)`). -/
noncomputable def ppSum (w : MultiplicativeIdealWeight K) (N : ℕ) : ℂ :=
  ∑ pe ∈ ppS K N, ppC w pe

theorem ppSum_zero (w : MultiplicativeIdealWeight K) : ppSum w 0 = 0 := by
  unfold ppSum
  rw [ppS_zero, Finset.sum_empty]

theorem norm_ppC_le (w : UnitaryIdealWeight K) (pe : HeightOneSpectrum (𝓞 K) × ℕ) :
    ‖ppC w.1 pe‖ ≤ Real.log (ppN pe) := by
  unfold ppC
  have hl : 0 ≤ Real.log (Ideal.absNorm pe.1.asIdeal : ℝ) := Real.log_natCast_nonneg _
  rw [norm_mul, norm_pow, ← Complex.natCast_log, Complex.norm_real, Real.norm_of_nonneg hl]
  have h1 : ‖w.1 pe.1.asIdeal‖ ^ (pe.2 + 1) ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) (w.norm_le_one _)
  have h2 : Real.log (Ideal.absNorm pe.1.asIdeal : ℝ) ≤ Real.log (ppN pe) :=
    Real.log_le_log (by exact_mod_cast lt_of_lt_of_le (by norm_num) (ppN_two_le_absNorm pe.1))
      (by exact_mod_cast absNorm_le_ppN pe)
  calc Real.log (Ideal.absNorm pe.1.asIdeal : ℝ) * ‖w.1 pe.1.asIdeal‖ ^ (pe.2 + 1)
      ≤ Real.log (Ideal.absNorm pe.1.asIdeal : ℝ) * 1 := mul_le_mul_of_nonneg_left h1 hl
    _ ≤ Real.log (ppN pe) := by rw [mul_one]; exact h2

/-- One step of the summation: passing from `N` to `N + 1`. -/
theorem sum_ppS_succ (c : HeightOneSpectrum (𝓞 K) × ℕ → ℂ) (f : ℕ → ℂ) (N : ℕ) :
    ∑ pe ∈ ppS K (N + 1), c pe * f (ppN pe) =
      (∑ pe ∈ ppS K N, c pe * f (ppN pe)) +
        f (N + 1) * ((∑ pe ∈ ppS K (N + 1), c pe) - ∑ pe ∈ ppS K N, c pe) := by
  classical
  have hsub : ppS K N ⊆ ppS K (N + 1) := ppS_mono (Nat.le_succ N)
  have h1 := Finset.sum_sdiff (f := fun pe => c pe * f (ppN pe)) hsub
  have h2 := Finset.sum_sdiff (f := c) hsub
  have h3 : ∑ pe ∈ ppS K (N + 1) \ ppS K N, c pe * f (ppN pe) =
      f (N + 1) * ∑ pe ∈ ppS K (N + 1) \ ppS K N, c pe := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun pe hpe => ?_
    obtain ⟨ha, hb⟩ := Finset.mem_sdiff.mp hpe
    have ha' := mem_ppS.mp ha
    have hb' : ¬ ppN pe ≤ N := fun h => hb (mem_ppS.mpr h)
    have he : ppN pe = N + 1 := by omega
    rw [he, mul_comm]
  rw [← h1, ← h2, h3]
  ring

/-- **Abel summation over prime powers.** -/
theorem sum_ppS_mul_eq_abel (c : HeightOneSpectrum (𝓞 K) × ℕ → ℂ) (f : ℕ → ℂ) (N : ℕ) :
    ∑ pe ∈ ppS K N, c pe * f (ppN pe) =
      f N * (∑ pe ∈ ppS K N, c pe) -
        ∑ j ∈ Finset.range N, (f (j + 1) - f j) * ∑ pe ∈ ppS K j, c pe := by
  induction N with
  | zero => simp [ppS_zero]
  | succ N ih =>
    rw [sum_ppS_succ, ih, Finset.sum_range_succ]
    ring

/-- Abel summation for the constant sequence: `∑_{j=1}^N f j`. -/
theorem sum_Icc_eq_abel (f : ℕ → ℂ) (N : ℕ) :
    ∑ j ∈ Finset.Icc 1 N, f j =
      f N * (N : ℂ) - ∑ j ∈ Finset.range N, (f (j + 1) - f j) * (j : ℂ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 N), ih, Finset.sum_range_succ]
    push_cast
    ring

/-! ### Cards and the weight-level statements -/

/-- `d` is a `StandardL` card of the unitary weight `w`, shift height `H`, degree `≤ D`,
conductor `≤ D q^D`. -/
structure CardFor (w : UnitaryIdealWeight K) (d : AnalyticLFunctionData) (H D : ℝ) (q : ℕ) :
    Prop where
  coeff : d.coeff = normCoeff K w.1.toIdealArithmeticFunction
  std : StandardL d
  shift : ShiftBound d H
  deg : (d.degree : ℝ) ≤ D
  cond : ((d.conductor : ℕ) : ℝ) ≤ D * (q : ℝ) ^ D

/-- A card of the Dedekind zeta function (weight `1` at every prime). -/
structure ZetaCard (w₀ : UnitaryIdealWeight K) (d₀ : AnalyticLFunctionData) (D : ℝ) : Prop where
  one : ∀ P : HeightOneSpectrum (𝓞 K), w₀.1 P.asIdeal = 1
  coeff : d₀.coeff = normCoeff K w₀.1.toIdealArithmeticFunction
  std : StandardL d₀
  shift : ShiftBound d₀ D
  poles : PolesInZeroOne d₀

/-- PNT for a weight `w₁` with non-polar cards for `w₁` and its square `w₂`, uniform in the
conductor exponent `q ≤ (log x)^B` and the shift height `S ≤ (log x)^B`. -/
def GenericPNT : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (D A B : ℝ), 1 ≤ D → 0 < A → 0 < B →
    ∀ (w₀ : UnitaryIdealWeight K) (d₀ : AnalyticLFunctionData), ZetaCard w₀ d₀ D →
      ∃ C X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ B →
        ∀ S : ℝ, 0 ≤ S → S ≤ Real.log x ^ B →
          ∀ (w₁ w₂ : UnitaryIdealWeight K) (d₁ d₂ : AnalyticLFunctionData),
            (∀ P : HeightOneSpectrum (𝓞 K), w₁.1 P.asIdeal ≠ 0 →
              w₂.1 P.asIdeal = w₁.1 P.asIdeal ^ 2) →
            CardFor w₁ d₁ (D * (S + 1)) D q → CardFor w₂ d₂ (D * (S + 1)) D q →
            d₁.polarOrder = 0 → d₂.polarOrder = 0 →
              ‖ppSum w₁.1 ⌊x⌋₊‖ ≤ C * x * Real.log x ^ (-A)

/-- PNT for a real weight `w₁` with a self-dual non-polar card whose real zeros obey Siegel's
bound `β ≤ 1 - sg(ε) q^{-ε}`, uniform in `q ≤ (log x)^B`. -/
def RealPNT : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (D A B : ℝ), 1 ≤ D → 0 < A → 0 < B →
    ∀ (w₀ : UnitaryIdealWeight K) (d₀ : AnalyticLFunctionData), ZetaCard w₀ d₀ D →
      ∀ sg : ℝ → ℝ, (∀ ε : ℝ, 0 < ε → 0 < sg ε) →
        ∃ C X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ B →
          ∀ (w₁ : UnitaryIdealWeight K) (d₁ : AnalyticLFunctionData),
            (∀ P : HeightOneSpectrum (𝓞 K), w₁.1 P.asIdeal ≠ 0 → w₁.1 P.asIdeal ^ 2 = 1) →
            CardFor w₁ d₁ D D q → d₁.polarOrder = 0 → d₁.dual = d₁ →
            (∀ ε : ℝ, 0 < ε → ∀ β : ℝ, d₁.entireCompletion (β : ℂ) = 0 →
              β ≤ 1 - sg ε * (q : ℝ) ^ (-ε)) →
              ‖ppSum w₁.1 ⌊x⌋₊‖ ≤ C * x * Real.log x ^ (-A)

/-- Chebyshev-type trivial bound, uniform in the weight. -/
def TrivialPsi : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ C : ℝ, 0 ≤ C ∧
    ∀ (w : UnitaryIdealWeight K) (N : ℕ), ‖ppSum w.1 N‖ ≤ C * N * (1 + Real.log N)

/-- The weight-level analytic statements (proved in `GrossenPNTAnalytic`). -/
def WeightPNT : Prop := GenericPNT ∧ RealPNT ∧ TrivialPsi

/-- **Prime ideal theorem** with a power-of-log saving, for the Dedekind zeta weight. -/
def DedekindPsi : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (w₀ : UnitaryIdealWeight K),
    (∀ P : HeightOneSpectrum (𝓞 K), w₀.1 P.asIdeal = 1) → ∀ A : ℝ, 0 < A →
      ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
        ‖ppSum w₀.1 ⌊x⌋₊ - (x : ℂ)‖ ≤ C * x * Real.log x ^ (-A)

end ManinKP.Kai
