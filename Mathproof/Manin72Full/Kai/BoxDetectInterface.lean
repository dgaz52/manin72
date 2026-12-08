module

public import Mathproof.Manin72Full.Kai.Interface
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

@[expose] public section

/-! # K4-2: the Hecke interface below `BoxPNTError`

`HeckePrimeSumError` is the prime number theorem, in Siegel–Walfisz form, for Grössencharacters
with infinity type and conductor dividing `q·∞`, restricted to one ideal class. Everything is
written on elements and ideals, with no idèles:

* An infinity type `T` (`InfType`) is `k_w ∈ ℤ`, `t_w ∈ ℝ` for each infinite place `w`. It gives
  the unitary character `λ_T(x) = ∏_w (σ_w x/|σ_w x|)^{k_w} |σ_w x|^{i t_w}` of `K_ℝ^×`, and every
  continuous unitary character of `K_ℝ^×` has this form (at a real place only the parity of
  `k_w` matters).
* The finite part is a `q`-periodic function `Φ` of the `β`-coordinates of `x ∈ a`, so a function on
  `a/qa`, with `|Φ| ≤ 1`. If `Φ` is a character of the `(𝓞/q)^×`-torsor of generators of `a/qa`,
  then `ψ = Φ · λ_T` is a Grössencharacter mod `q·∞`. A general `Φ` is a combination of at most
  `φ_K(q)` such characters, each with coefficient of modulus `≤ max |Φ|`.
* `UnitTwisted`: `ψ(εx) = ψ(x)` for units `ε`. Then `ψ(J) := ψ(x)` for any generator `x` of `aJ`
  is well defined on the ideals `J` of the class `[a]⁻¹` (`idealVal`).
* Main term (`heckeMain`): `ψ` contains the principal character exactly when `λ_T = |N|^{it}`
  (`IsNormType T t`). In that case the main term is `avg_gen(Φ) · N(a)^{it} · X^{1+it} / ((1+it) h_K)` (`N(a)^{it}` because `λ_T` is read at a generator of `aJ`, `|N x| = N(a) N(J)`), where
  `avg_gen(Φ)` is the mean of `Φ` over the generators of `a/qa`. Otherwise it is `0`.

Truth: by Hecke, each primitive `ψ` has continuation and functional equation. The
de la Vallée Poussin–Weiss region (K1) with analytic conductor `≤ (log X)^{O(B)}` gives
`X exp(−c log X / (B log log X))`. Siegel's (ineffective) bound covers the possible exceptional
zero of a real `ψ`, which has finite order. Partial summation handles prime powers. Finite Fourier
analysis on the torsor costs `φ_K(q) ≤ (log X)^{nB}`. The class `[a]⁻¹` is isolated by class-group
characters, which is where `1/h_K` comes from.
-/

namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField Module Finset NumberField.InfinitePlace

/-- An infinity type: `k_w ∈ ℤ` (angular), `t_w ∈ ℝ` (radial) at each infinite place. -/
structure InfType (K : Type*) [Field K] [NumberField K] where
  k : InfinitePlace K → ℤ
  t : InfinitePlace K → ℝ

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `λ_T(x) = ∏_w (σ_w x/|σ_w x|)^{k_w} · |σ_w x|^{i t_w}`. -/
noncomputable def InfType.eval (T : InfType K) (x : K) : ℂ :=
  ∏ w : InfinitePlace K, (w.embedding x / (‖w.embedding x‖ : ℂ)) ^ T.k w *
    Complex.exp (Complex.I * ((T.t w * Real.log ‖w.embedding x‖ : ℝ) : ℂ))

/-- Size of an infinity type: `Σ_w (|k_w| + |t_w|)`. -/
noncomputable def InfType.size (T : InfType K) : ℝ := ∑ w : InfinitePlace K, (|(T.k w : ℝ)| + |T.t w|)

/-- `λ_T = |N(·)|^{it}`: `t_w = t · mult(w)`, `k_w` even at real places, `0` at complex ones. -/
def InfType.IsNormType (T : InfType K) (t : ℝ) : Prop :=
  ∀ w : InfinitePlace K, T.t w = t * (mult w : ℝ) ∧ (w.IsReal → Even (T.k w)) ∧
    (w.IsComplex → T.k w = 0)

open Classical in
/-- Finite part: `Φ` of the `β`-coordinates of `x ∈ a` (and `0` off `a`). -/
noncomputable def resPart {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (Φ : (ι → ℤ) → ℂ) (x : 𝓞 K) : ℂ :=
  if hx : x ∈ a then Φ (fun i => β.repr ⟨x, hx⟩ i) else 0

/-- `ψ(x) = Φ(x) λ_T(x)` on elements. -/
noncomputable def heckeVal {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (Φ : (ι → ℤ) → ℂ) (T : InfType K)
    (x : 𝓞 K) : ℂ :=
  resPart β Φ x * T.eval (x : K)

/-- `Φ` is a function on `a/qa`. -/
def QPeriodic (q : ℕ) (Φ : (ι → ℤ) → ℂ) : Prop := ∀ v w : ι → ℤ, Φ (v + (q : ℤ) • w) = Φ v

/-- `ψ(εx) = ψ(x)` for every unit `ε` and nonzero `x ∈ a`. -/
def UnitTwisted {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (Φ : (ι → ℤ) → ℂ) (T : InfType K) : Prop :=
  ∀ (ε : (𝓞 K)ˣ) (x : 𝓞 K), x ∈ a → x ≠ 0 →
    heckeVal β Φ T ((ε : 𝓞 K) * x) = heckeVal β Φ T x

open Classical in
/-- `ψ(J) = ψ(x)` for a generator `x` of `aJ` (`J` in the class `[a]⁻¹`), else `0`. -/
noncomputable def idealVal {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (Φ : (ι → ℤ) → ℂ) (T : InfType K)
    (J : Ideal (𝓞 K)) : ℂ :=
  if h : (a * J).IsPrincipal then
    heckeVal β Φ T (@Submodule.IsPrincipal.generator _ _ _ _ _ (a * J) h)
  else 0

/-- Ideals of norm `≤ X`. -/
noncomputable def idealsUpTo (K : Type*) [Field K] [NumberField K] (X : ℝ) :
    Finset (Ideal (𝓞 K)) :=
  (Ring.HasFiniteQuotients.finite_absNorm_le (S := 𝓞 K) ⌊X⌋₊).toFinset

/-- `Σ_{N J ≤ X} Λ_K(J) ψ(J)`. -/
noncomputable def heckeSum {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (Φ : (ι → ℤ) → ℂ) (T : InfType K)
    (X : ℝ) : ℂ :=
  ∑ J ∈ idealsUpTo K X, (vonMangoldtK J : ℂ) * idealVal β Φ T J

open Classical in
/-- Coordinates `u ∈ {0,…,q−1}^ι` of the generators of `a/qa` (`x 𝓞 + q a = a`). -/
noncomputable def genGrid {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) : Finset (ι → ℕ) :=
  (grid ι q).filter fun u =>
    Ideal.span {pt β (fun i => (u i : ℤ))} ⊔ Ideal.span {((q : ℕ) : 𝓞 K)} * a = a

/-- Mean of `Φ` over the generators of `a/qa`. -/
noncomputable def genAvg {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) (Φ : (ι → ℤ) → ℂ) : ℂ :=
  (∑ u ∈ genGrid β q, Φ (fun i => (u i : ℤ))) / ((genGrid β q).card : ℂ)

open Classical in
/-- Main term: `avg_gen(Φ) · N(a)^{it} · X^{1+it} / ((1+it) h_K)` if `λ_T = |N|^{it}`, else `0`. -/
noncomputable def heckeMain {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) (Φ : (ι → ℤ) → ℂ)
    (T : InfType K) (X : ℝ) : ℂ :=
  if h : ∃ t : ℝ, T.IsNormType t then
    genAvg β q Φ * ((Ideal.absNorm a : ℝ) : ℂ) ^ ((h.choose : ℂ) * Complex.I) *
      (X : ℂ) ^ (1 + (h.choose : ℂ) * Complex.I) /
      ((1 + (h.choose : ℂ) * Complex.I) * (classNumber K : ℂ))
  else 0

/-- **Prime number theorem for Grössencharacters with infinity type, in one ideal class,
Siegel–Walfisz form.** For each `A, B` there are `C, X₀` such that, for `X ≥ X₀`, every modulus
`q ≤ (log X)^B`, every `q`-periodic `|Φ| ≤ 1` and every infinity type `T` of size `≤ (log X)^B`
with `Φ λ_T` unit-invariant:
`|Σ_{N J ≤ X} Λ_K(J) ψ(J) − main| ≤ C X (log X)^{−A}`. -/
def HeckePrimeSumError : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (a : Ideal (𝓞 K)), a ≠ ⊥ → ∀ (β : Basis ι ℤ a), ∀ A B : ℝ, 1 < A → 0 < B →
    ∃ C X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ (Φ : (ι → ℤ) → ℂ) (T : InfType K), QPeriodic q Φ → (∀ v, ‖Φ v‖ ≤ 1) →
        UnitTwisted β Φ T → T.size ≤ Real.log X ^ B →
        ‖heckeSum β Φ T X - heckeMain β q Φ T X‖ ≤ C * X * Real.log X ^ (-A)

end ManinKP.Kai
