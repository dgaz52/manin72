module

public import Mathproof.Manin72Full.Kai.Interface

@[expose] public section

/-! # K3: the Type I count statement (Mitsui's dual-lattice lemma), as a Prop

`TypeICount` is the exact Type I input of the minor-arc bound. Here it is a STATEMENT only: K3 is
proving it, and other lanes may take it as a hypothesis. It is not an axiom and it is not used as
one.

In `β`-coordinates of `a`, for `θ` off the major arcs at level `(log N)^B`, the sum over
nonzero ideals `𝔡` with `N𝔡 ≤ U` of `|Σ_{v ∈ S ∩ [±N]^n, v ∈ 𝔡a} e(⟨θ, v⟩)|` is at most
`C N^n (log N)^{−A}`, for `U ≤ N^{2n/3}` (the range Vaughan's identity needs with
`U = V = N^{n/3}`: the moduli `𝔡𝔢` of `conv3 μ_{≤U} Λ_{≤V}` have norm `≤ UV`).

Sanity check over `K = ℚ`, `a = ℤ`: this is
`Σ_{d ≤ U} |Σ_{|m| ≤ N/d, dm ∈ S} e(θdm)| ≪ Σ_{d≤U} min(N/d, 1/‖dθ‖) ≪ (N/q + U + q) log N`,
with `q ∈ [L, N/L]` from Dirichlet on the minor arcs (`L = (log N)^B`), which is
`≪ N (log N)^{1−B}` for `U ≤ N^{2/3}`.
-/

namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField Module Finset

open Classical in
/-- Nonzero ideals of norm at most `U`. -/
noncomputable def idealsNormLe (K : Type*) [Field K] [NumberField K] (U : ℝ) :
    Finset (Ideal (𝓞 K)) :=
  ((Ring.HasFiniteQuotients.finite_absNorm_le (S := 𝓞 K) ⌊U⌋₊).toFinset).filter (· ≠ ⊥)

open Classical in
/-- **Type I count (Mitsui's dual-lattice lemma)**, the statement K3 is proving. -/
def TypeICount : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (CK : ℝ), 1 < CK → ∀ (a : Ideal (𝓞 K)), a ≠ ⊥ → ∀ (β : Basis ι ℤ a),
    NormLengthCompatible CK β → ∀ A : ℝ, 0 < A → ∃ B C N₀ : ℝ, 0 < B ∧ ∀ N : ℝ, N₀ ≤ N →
      ∀ U : ℝ, U ≤ N ^ (2 * (Fintype.card ι : ℝ) / 3) →
      ∀ S : Set (ι → ℝ), Convex ℝ S → S ⊆ {v | ∀ i, |v i| ≤ N} →
      ∀ θ : ι → ℝ, ¬ MajorArc (Real.log N ^ B) N θ →
        ∑ d ∈ idealsNormLe K U,
          ‖∑ v ∈ (boxPts N S 1 0).filter (fun v => pt β v ∈ d * a), eC (dot θ v)‖ ≤
          C * N ^ Fintype.card ι * Real.log N ^ (-A)

end ManinKP.Kai
