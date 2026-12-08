module

public import Mathproof.Manin72Full.DischargePrimeAP3Kai
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

/-! # KaiCor92U2 campaign, lane K4: the arc interface

Target: `ManinKP.PrimeAP3.KaiCor92U2` (Kai, arXiv 2306.16983v5, Cor. 9.2 with `s = 1`).

The `U²` norm of `f = 1_Ω (Λ^a − Λ^a_{Cramér,Q})` on `[±N]^n_a` is controlled by the sup of its
linear-phase sums (`U²⁴ ≤ sup_θ |f̂(θ)|² ‖f‖₂² / #quads`). The linear-phase sums are split by the
circle method into major and minor arcs, for the prime side `Λ^a` and the Cramér side separately.
All four statements below are in `β`-coordinates `v ∈ ℤ^ι` of the integral ideal `a`.

* `BoxPNTError`: prime elements of `a` in a convex `S ⊆ [−N,N]^n` and a coordinate class
  `v ≡ c (mod q)`, `q ≤ (log N)^B` (Mitsui's prime number theorem for prime elements in boxes and
  residue classes, Siegel–Walfisz range; Kai §6 with no Siegel zero for `q ≤ (log N)^B`). Main term
  `vol(S) · δ(q, c)`, where `δ(q,c)` is the Cramér density of the class: the average of
  `Λ^a_{Cramér,Q}` over the class within one period `(q P(Q))^n` (`classDensity`). This is the
  local-density main term `vol(S) · res⁻¹ / φ_K(q)` on classes `c` with `c a⁻¹` prime to `q`, and
  `0` on the other classes, written without guessing constants.
* `CramerBoxCount`: the same for `Λ^a_{Cramér,Q}` (fundamental lemma of sieve theory, Kai §5/§7).
* `MinorArcPrimeBound`: for `θ` not within `(log N)^B / N` of a rational point with denominator
  `≤ (log N)^B` (`MajorArc`), `|Σ_{v ∈ S} Λ^a(v) e(⟨θ, v⟩)| ≤ C N^n (log N)^{−A}` (Mitsui's
  minor-arc estimate; Vaughan's identity over `𝓞_K`). `B` may depend on `A`.
* `CramerMinorArc`: the same for `Λ^a_{Cramér,Q}`.

Integer-denominator major arcs in coordinates are equivalent (up to replacing `B` by `O(B)`) to
Mitsui's major arcs `γ ≈ λ/𝔡` in `K ⊗ ℝ`: `θ_i = Tr(γ β_i)`, and `γ ∈ q⁻¹ a^∨` iff
`θ ∈ q⁻¹ ℤ^n`.
-/

namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField Module Finset

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The element of `a ⊆ 𝓞_K` with `β`-coordinates `v`. -/
noncomputable def pt {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (v : ι → ℤ) : 𝓞 K :=
  ((β.equivFun.symm v : a) : 𝓞 K)

/-- `Λ^a_K` in `β`-coordinates. -/
noncomputable def lam {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (v : ι → ℤ) : ℝ :=
  vonMangoldtA a (pt β v)

/-- `Λ^a_{Cramér,Q}` in `β`-coordinates. -/
noncomputable def cram (Q : ℝ) {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (v : ι → ℤ) : ℝ :=
  cramerA Q a (pt β v)

/-- `⟨θ, v⟩ = Σ_i θ_i v_i`. -/
noncomputable def dot (θ : ι → ℝ) (v : ι → ℤ) : ℝ := ∑ i, θ i * (v i : ℝ)

open Classical in
/-- Lattice points `v ∈ [−⌊N⌋, ⌊N⌋]^ι` with `v ∈ S` and `v ≡ c (mod q)` coordinatewise. -/
noncomputable def boxPts (N : ℝ) (S : Set (ι → ℝ)) (q : ℕ) (c : ι → ℤ) : Finset (ι → ℤ) :=
  (Fintype.piFinset fun _ : ι => Finset.Icc (-⌊N⌋) ⌊N⌋).filter
    fun v => (fun i => (v i : ℝ)) ∈ S ∧ ∀ i, (q : ℤ) ∣ v i - c i

open Classical in
/-- Cramér density of the class `c mod q` per unit volume: the sum of `Λ^a_{Cramér,Q}` over the
class inside one period `{0,…,qP(Q)−1}^ι`, divided by the period volume `(q P(Q))^n`
(`Λ^a_{Cramér,Q}` is `P(Q)`-periodic in coordinates). -/
noncomputable def classDensity (Q : ℝ) {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ)
    (c : ι → ℤ) : ℝ :=
  (((q * primorialLt Q : ℕ) : ℝ) ^ Fintype.card ι)⁻¹ *
    ∑ u ∈ grid ι (q * primorialLt Q),
      if ∀ i, (q : ℤ) ∣ (u i : ℤ) - c i then cram Q β (fun i => (u i : ℤ)) else 0

/-- Local-density main term `vol(S) · δ(q, c)`. -/
noncomputable def mainTerm (Q : ℝ) {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (S : Set (ι → ℝ))
    (q : ℕ) (c : ι → ℤ) : ℝ :=
  (MeasureTheory.volume S).toReal * classDensity Q β q c

/-- Major arcs at level `L`: `θ` is within `L/N` (each coordinate) of `r/q` with `1 ≤ q ≤ L`. -/
def MajorArc (L N : ℝ) (θ : ι → ℝ) : Prop :=
  ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ L ∧ ∃ r : ι → ℤ, ∀ i, |θ i - (r i : ℝ) / q| ≤ L / N

/-- **Prime elements in boxes and residue classes** (Mitsui; Kai §6, Siegel–Walfisz range):
`Σ_{v ∈ S ∩ [±N]^n, v ≡ c (q)} Λ^a(v) = vol(S) δ(q,c) + O_{A,B}(N^n (log N)^{−A})`
for `q ≤ (log N)^B`, uniformly in convex `S ⊆ [−N,N]^n`, `c`, and `Q` in Kai's range. -/
def BoxPNTError : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (CK : ℝ), 1 < CK → ∀ (a : Ideal (𝓞 K)), a ≠ ⊥ → ∀ (β : Basis ι ℤ a),
    NormLengthCompatible CK β → ∀ A B : ℝ, 1 < A → 0 < B → ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      ∀ Q : ℝ, Real.exp (Real.log N ^ ((1 : ℝ) / 100)) < Q →
        Q < Real.exp (Real.log N ^ ((1 : ℝ) / 3)) →
      ∀ S : Set (ι → ℝ), Convex ℝ S → S ⊆ {v | ∀ i, |v i| ≤ N} →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log N ^ B → ∀ c : ι → ℤ,
        |∑ v ∈ boxPts N S q c, lam β v - mainTerm Q β S q c| ≤
          C * N ^ Fintype.card ι * Real.log N ^ (-A)

/-- **The Cramér model in boxes and residue classes** (fundamental lemma of sieve theory):
the same statement as `BoxPNTError` for `Λ^a_{Cramér,Q}`. -/
def CramerBoxCount : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (CK : ℝ), 1 < CK → ∀ (a : Ideal (𝓞 K)), a ≠ ⊥ → ∀ (β : Basis ι ℤ a),
    NormLengthCompatible CK β → ∀ A B : ℝ, 1 < A → 0 < B → ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      ∀ Q : ℝ, Real.exp (Real.log N ^ ((1 : ℝ) / 100)) < Q →
        Q < Real.exp (Real.log N ^ ((1 : ℝ) / 3)) →
      ∀ S : Set (ι → ℝ), Convex ℝ S → S ⊆ {v | ∀ i, |v i| ≤ N} →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log N ^ B → ∀ c : ι → ℤ,
        |∑ v ∈ boxPts N S q c, cram Q β v - mainTerm Q β S q c| ≤
          C * N ^ Fintype.card ι * Real.log N ^ (-A)

/-- **Minor-arc bound for prime elements** (Mitsui; Vaughan's identity over `𝓞_K`): for every
`A` there is `B` such that off the major arcs at level `(log N)^B`,
`|Σ_{v ∈ S ∩ [±N]^n} Λ^a(v) e(⟨θ, v⟩)| ≤ C N^n (log N)^{−A}`, uniformly in convex `S`. -/
def MinorArcPrimeBound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (CK : ℝ), 1 < CK → ∀ (a : Ideal (𝓞 K)), a ≠ ⊥ → ∀ (β : Basis ι ℤ a),
    NormLengthCompatible CK β → ∀ A : ℝ, 1 < A → ∃ B C N₀ : ℝ, 0 < B ∧ ∀ N : ℝ, N₀ ≤ N →
      ∀ S : Set (ι → ℝ), Convex ℝ S → S ⊆ {v | ∀ i, |v i| ≤ N} →
      ∀ θ : ι → ℝ, ¬ MajorArc (Real.log N ^ B) N θ →
        ‖∑ v ∈ boxPts N S 1 0, (lam β v : ℂ) * eC (dot θ v)‖ ≤
          C * N ^ Fintype.card ι * Real.log N ^ (-A)

/-- **Minor-arc bound for the Cramér model**: the same as `MinorArcPrimeBound` for
`Λ^a_{Cramér,Q}`, `Q` in Kai's range. -/
def CramerMinorArc : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (CK : ℝ), 1 < CK → ∀ (a : Ideal (𝓞 K)), a ≠ ⊥ → ∀ (β : Basis ι ℤ a),
    NormLengthCompatible CK β → ∀ A : ℝ, 1 < A → ∃ B C N₀ : ℝ, 0 < B ∧ ∀ N : ℝ, N₀ ≤ N →
      ∀ Q : ℝ, Real.exp (Real.log N ^ ((1 : ℝ) / 100)) < Q →
        Q < Real.exp (Real.log N ^ ((1 : ℝ) / 3)) →
      ∀ S : Set (ι → ℝ), Convex ℝ S → S ⊆ {v | ∀ i, |v i| ≤ N} →
      ∀ θ : ι → ℝ, ¬ MajorArc (Real.log N ^ B) N θ →
        ‖∑ v ∈ boxPts N S 1 0, (cram Q β v : ℂ) * eC (dot θ v)‖ ≤
          C * N ^ Fintype.card ι * Real.log N ^ (-A)

end ManinKP.Kai
