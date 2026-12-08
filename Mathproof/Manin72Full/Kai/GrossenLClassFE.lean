module

public import Mathproof.Manin72Full.Kai.GrossenLCard

@[expose] public section

/-!
# The class-sum functional equation of `Ξ_χ`  (lane F16, step C3)

`heckeXiFE_of_dualClassFE`: the functional equation `HeckeXiFE χ` of the entire function
`heckeXi χ` follows from the PER-CLASS dual identity `HeckeDualClassFE χ hχ`:

for each class `c` (with its representative `J_c`) and `Re s > 1`,
`χ(J_c)⁻¹ · N(J_c)^{1-s} · mellin (g_c - g₀_c) (s/2)
   = κ · A^s 4^{-r₂ s} · w · conj γ(conj s) · conj L_{σ c}(conj s)`,

`g_c` the dual theta kernel of `heckeFEPair χ J_c`, `A = |d_K| N𝔣`, with ONE constant `κ` and a
permutation `σ` of the class group (`σ c = [𝔣𝔡] c⁻¹` in Hecke's proof).  This is exactly what the
dual unfolding (F9 `mellin_weightedDualMellinKernel_sub_const`) and the Gauss sum evaluation
(F15) give after the norm bookkeeping; the present file does the class sum, the Mellin functional
equation `Λ(1/2 - s) = Λ^∨(s)` and the analytic continuation of the identity from `Re s > 1` to
`ℂ`.
-/

open Complex ComplexConjugate Filter IsDedekindDomain NumberField NumberField.InfinitePlace
  NumberField.mixedEmbedding NumberField.Units Set
  TauCeti TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
  TauCeti.NumberField.mixedEmbedding TauCeti.LFunctions Topology
open scoped BigOperators NumberField nonZeroDivisors

namespace ManinKP.Kai

noncomputable section

attribute [local instance] Classical.propDecidable

variable {K : Type*} [Field K] [NumberField K]

/-- `Ψ(1 - s) = s (s - 1) · mellin (g - g₀) (s/2)` on `Re s > 1` (Mellin functional equation
`Λ₀(1/2 - s) = Λ₀^∨(s)` of a pair of weight `1/2` with `ε = 1`). -/
theorem heckePsi_one_sub_eq_mellin (P : WeakFEPair ℂ) (hk : P.k = 1 / 2) (hε : P.ε = 1) {s : ℂ}
    (hs : 1 < s.re) :
    heckePsi P (1 - s) = s * (s - 1) * mellin (fun u : ℝ ↦ P.g u - P.g₀) (s / 2) := by
  have h1 : heckePsi P.symm s =
      s * (s - 1) * mellin (fun u : ℝ ↦ P.symm.f u - P.symm.f₀) (s / 2) :=
    heckePsi_eq_mellin P.symm hk (by change P.ε⁻¹ = 1; rw [hε, inv_one]) hs
  have h2 : heckePsi P (1 - s) = heckePsi P.symm s := by
    have hfe := P.functional_equation₀ (s / 2)
    rw [hk, hε, one_smul] at hfe
    push_cast at hfe
    have e : (1 - s) / 2 = (1 / 2 : ℂ) - s / 2 := by ring
    change (1 - s) * (1 - s - 1) * P.Λ₀ ((1 - s) / 2) - 2 * (1 - s - 1) * P.f₀ +
        2 * (1 - s) * P.g₀ =
      s * (s - 1) * P.symm.Λ₀ (s / 2) - 2 * (s - 1) * P.g₀ + 2 * s * P.f₀
    rw [e, hfe]
    ring
  exact h2.trans h1

/-- **The per-class dual identity** (output of the dual unfolding and the Gauss sum). -/
def HeckeDualClassFE (χ : HeckeCharacter K) (hχ : χ.shift = 0) : Prop :=
  ∃ (κ : ℂ) (σ : ClassGroup (𝓞 K) ≃ ClassGroup (𝓞 K)), ∀ (c : ClassGroup (𝓞 K)) (s : ℂ),
    1 < s.re →
    heckeClassCoeff χ (heckeClassRep χ c) (heckeClassRep_coprime χ c) *
        ((Ideal.absNorm (heckeClassRep χ c : Ideal (𝓞 K)) : ℂ) ^ (1 - s)) *
        mellin (fun u : ℝ ↦
          (heckeFEPair χ (heckeClassRep χ c) (heckeClassRep_coprime χ c)).g u -
            (heckeFEPair χ (heckeClassRep χ c) (heckeClassRep_coprime χ c)).g₀) (s / 2) =
      κ * ((((heckeCondNat χ : ℕ+) : ℕ) : ℂ) ^ s *
          (2 : ℂ) ^ (-(2 * (Fintype.card {w : InfinitePlace K // w.IsComplex} : ℂ) * s))) *
        ((torsionOrder K : ℂ) *
          conj (heckeGammaFactor (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
            (conj s)) *
          conj (heckeClassL χ hχ (σ c) (conj s)))

/-- **C3: the class-sum functional equation** from the per-class dual identity. -/
theorem heckeXiFE_of_dualClassFE {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (havg : heckeAvgImShift χ = 0) (h : HeckeDualClassFE χ hχ) : HeckeXiFE χ := by
  obtain ⟨κ, σ, hκ⟩ := h
  refine ⟨κ, ?_⟩
  have hA0 : ((((heckeCondNat χ : ℕ+) : ℕ) : ℂ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (heckeCondNat χ).pos.ne'
  have ht0 : (torsionOrder K : ℂ) ≠ 0 := by
    have hpos : 0 < torsionOrder K := by
      rw [torsionOrder]; exact Nat.card_pos
    exact Nat.cast_ne_zero.mpr hpos.ne'
  -- the identity on `Re s > 1`
  have hhalf : ∀ s : ℂ, 1 < s.re → heckeXi χ (1 - s) =
      κ * ((((heckeCondNat χ : ℕ+) : ℕ) : ℂ) ^ s *
        (2 : ℂ) ^ (-(2 * (Fintype.card {w : InfinitePlace K // w.IsComplex} : ℂ) * s))) *
        conj (heckeXi χ (conj s)) := by
    intro s hs
    have hsc : 1 < (conj s).re := by rw [Complex.conj_re]; exact hs
    have hR := heckeXi_eq hχ havg hsc
    rw [LSeries_eq_sum_heckeClassL χ hχ hsc] at hR
    have hterm (c : ClassGroup (𝓞 K)) :
        heckeClassCoeff χ (heckeClassRep χ c) (heckeClassRep_coprime χ c) *
            ((Ideal.absNorm (heckeClassRep χ c : Ideal (𝓞 K)) : ℂ) ^ (1 - s)) *
            heckePsi (heckeFEPair χ (heckeClassRep χ c) (heckeClassRep_coprime χ c)) (1 - s) =
          s * (s - 1) * (κ * ((((heckeCondNat χ : ℕ+) : ℕ) : ℂ) ^ s *
              (2 : ℂ) ^ (-(2 * (Fintype.card {w : InfinitePlace K // w.IsComplex} : ℂ) * s))) *
            ((torsionOrder K : ℂ) *
              conj (heckeGammaFactor (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
                (conj s)) *
              conj (heckeClassL χ hχ (σ c) (conj s)))) := by
      rw [heckePsi_one_sub_eq_mellin _ (heckeFEPair_k χ _ _) (heckeFEPair_ε χ _ _) hs,
        ← hκ c s hs]
      ring
    have hsum : (∑ c : ClassGroup (𝓞 K),
          s * (s - 1) * (κ * ((((heckeCondNat χ : ℕ+) : ℕ) : ℂ) ^ s *
              (2 : ℂ) ^ (-(2 * (Fintype.card {w : InfinitePlace K // w.IsComplex} : ℂ) * s))) *
            ((torsionOrder K : ℂ) *
              conj (heckeGammaFactor (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
                (conj s)) *
              conj (heckeClassL χ hχ (σ c) (conj s))))) =
        s * (s - 1) * (κ * ((((heckeCondNat χ : ℕ+) : ℕ) : ℂ) ^ s *
              (2 : ℂ) ^ (-(2 * (Fintype.card {w : InfinitePlace K // w.IsComplex} : ℂ) * s))) *
            ((torsionOrder K : ℂ) *
              conj (heckeGammaFactor (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
                (conj s)))) *
          ∑ c : ClassGroup (𝓞 K), conj (heckeClassL χ hχ c (conj s)) := by
      rw [← Equiv.sum_comp σ (fun c ↦ conj (heckeClassL χ hχ c (conj s))), Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      ring
    have hw : (torsionOrder K : ℂ)⁻¹ * (torsionOrder K : ℂ) = 1 := inv_mul_cancel₀ ht0
    rw [heckeXi, Finset.sum_congr rfl fun c _ ↦ hterm c, hsum, hR]
    simp only [map_mul, map_sub, map_one, map_sum, Complex.conj_conj]
    linear_combination (s * (s - 1) * κ * ((((heckeCondNat χ : ℕ+) : ℕ) : ℂ) ^ s *
        (2 : ℂ) ^ (-(2 * (Fintype.card {w : InfinitePlace K // w.IsComplex} : ℂ) * s))) *
      conj (heckeGammaFactor (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
        (conj s)) *
      ∑ c : ClassGroup (𝓞 K), conj (heckeClassL χ hχ c (conj s))) * hw
  -- continuation to all of `ℂ`
  have hd1 : Differentiable ℂ fun s : ℂ ↦ heckeXi χ (1 - s) :=
    (differentiable_heckeXi χ).comp ((differentiable_const 1).sub differentiable_id)
  have hcc : Differentiable ℂ (conj ∘ heckeXi χ ∘ conj) := fun x ↦
    differentiableAt_conj_conj_iff.mpr (differentiable_heckeXi χ _)
  have hB : Differentiable ℂ fun s : ℂ ↦ ((((heckeCondNat χ : ℕ+) : ℕ) : ℂ) ^ s *
      (2 : ℂ) ^ (-(2 * (Fintype.card {w : InfinitePlace K // w.IsComplex} : ℂ) * s))) :=
    (differentiable_id.const_cpow (Or.inl hA0)).mul
      (((differentiable_const _).mul differentiable_id).neg.const_cpow (Or.inl two_ne_zero))
  have hd2 : Differentiable ℂ fun s : ℂ ↦
      κ * ((((heckeCondNat χ : ℕ+) : ℕ) : ℂ) ^ s *
        (2 : ℂ) ^ (-(2 * (Fintype.card {w : InfinitePlace K // w.IsComplex} : ℂ) * s))) *
        conj (heckeXi χ (conj s)) :=
    ((differentiable_const κ).mul hB).mul hcc
  have hev : (fun s : ℂ ↦ heckeXi χ (1 - s)) =ᶠ[𝓝 (2 : ℂ)] fun s : ℂ ↦
      κ * ((((heckeCondNat χ : ℕ+) : ℕ) : ℂ) ^ s *
        (2 : ℂ) ^ (-(2 * (Fintype.card {w : InfinitePlace K // w.IsComplex} : ℂ) * s))) *
        conj (heckeXi χ (conj s)) := by
    have hmem : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    filter_upwards [hmem] with z hz
    exact hhalf z hz
  have hEq := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (fun z (_ : z ∈ (Set.univ : Set ℂ)) ↦ hd1.analyticAt z)
    (fun z (_ : z ∈ (Set.univ : Set ℂ)) ↦ hd2.analyticAt z)
    isPreconnected_univ (Set.mem_univ (2 : ℂ)) hev
  intro z
  exact hEq (Set.mem_univ z)

/-- **The card from the per-class dual identity.** -/
theorem standardL_heckeCard_of_dualClassFE {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (hnt : ∀ t : ℝ, χ ≠ HeckeCharacter.normPow K (Complex.I * t))
    (h : HeckeDualClassFE (heckeNormalize χ) (shift_heckeNormalize hχ)) :
    StandardL (heckeCard χ hχ) :=
  standardL_heckeCard hχ hnt
    (heckeXiFE_of_dualClassFE (shift_heckeNormalize hχ) (heckeAvgImShift_heckeNormalize χ) h)

end

end ManinKP.Kai
