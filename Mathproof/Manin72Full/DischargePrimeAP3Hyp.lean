module

public import Mathproof.Manin72Full.DischargePrimeAP3Fourier
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.NumberTheory.NumberField.Basic

@[expose] public section

/-! # Lane P4c: the two analytic inputs (Mitsui) and the circle-method core

Coordinates: a ℤ-basis `b : Basis ι ℤ (𝓞 K)` identifies `𝓞 K ≅ ℤ^ι`. A *box* is the set of
`x` with `l i ≤ b.repr x i < u i` (`l u : ι → ℤ`); its volume in coordinates is `∏ (u i - l i)`.
Boxes are parallelepipeds in `K ⊗ ℝ`, hence convex bodies, as in the sources.

*Prime weight* relative to a nonzero ideal `I` (Kai's `Λ^𝔞`, prime ideals only):
`primeWeight I x = log N(J)` if `(x) = I·J` with `J` a nonzero prime ideal, else `0`.

## The two named hypotheses (TRUE published theorems; see the docstrings)

* `MitsuiBoxPNT` — Siegel–Walfisz form of Mitsui's prime number theorem for prime elements in
  convex bodies ∩ residue classes, with the explicit main term `vol / (res ζ_K · N(I) · φ(𝔮))`.
* `MitsuiMinorArc` — Vinogradov-type minor-arc bound for `Σ θ_I(x) e(⟨θ, x⟩)` over a box.

Neither is a convenience statement: each is a specialisation (boxes instead of convex bodies,
`N(𝔮) ≤ (log N)^B` instead of `exp((log N)^{1/200})`, `(log N)^{-A}` instead of
`exp(-(log N)^c)`, prime ideals instead of prime powers) of the cited theorems.

## The core (`CircleMethodCore`)

The ℤ^n-level statement that the circle method proves from the two hypotheses: for compatible
residue data (`I_j`, classes `c_j` mod `I_j 𝔪`) and any two target points `u, v` and width `δ`,
for all large `N` there are `x ∈ N·u + [-δN, δN]^n`, `y ∈ N·v + [-δN, δN]^n` with
`x, y, x + 2y` prime relative to `I₀, I₁, I₂` in the prescribed classes.
-/

namespace ManinKP.PrimeAP3

open NumberField Module

section Defs

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `x` lies in the integer box `[l, u)` in `b`-coordinates. -/
def InBox (b : Basis ι ℤ (𝓞 K)) (l u : ι → ℤ) (x : 𝓞 K) : Prop :=
  ∀ i, l i ≤ b.repr x i ∧ b.repr x i < u i

/-- The lattice points of the box `[l, u)`. -/
noncomputable def boxFinset (b : Basis ι ℤ (𝓞 K)) (l u : ι → ℤ) : Finset (𝓞 K) :=
  (Fintype.piFinset fun i => Finset.Ico (l i) (u i)).map b.equivFun.symm.toEquiv.toEmbedding

lemma mem_boxFinset (b : Basis ι ℤ (𝓞 K)) (l u : ι → ℤ) (x : 𝓞 K) :
    x ∈ boxFinset b l u ↔ InBox b l u x := by
  unfold boxFinset InBox
  simp only [Finset.mem_map, Fintype.mem_piFinset, Finset.mem_Ico]
  constructor
  · rintro ⟨y, hy, rfl⟩ i
    have h := congrFun (b.equivFun.apply_symm_apply y) i
    rw [Basis.equivFun_apply] at h
    simp only [Equiv.coe_toEmbedding, LinearEquiv.coe_toEquiv]
    rw [h]; exact hy i
  · intro h
    refine ⟨b.equivFun x, fun i => ?_, ?_⟩
    · simpa [Basis.equivFun_apply] using h i
    · simp only [Equiv.coe_toEmbedding, LinearEquiv.coe_toEquiv, LinearEquiv.symm_apply_apply]
/-- Coordinate volume of the box `[l, u)`. -/
def boxVol (l u : ι → ℤ) : ℝ := ∏ i, ((u i : ℝ) - l i)

/-- Prime weight relative to `I`: `log N(J)` when `(x) = I·J`, `J` a nonzero prime. -/
noncomputable def primeWeight (I : Ideal (𝓞 K)) (x : 𝓞 K) : ℝ :=
  open Classical in
  if ∃ J : Ideal (𝓞 K), J.IsPrime ∧ J ≠ ⊥ ∧ Ideal.span {x} = I * J then
    Real.log ((Ideal.absNorm (Ideal.span {x}) : ℝ) / Ideal.absNorm I)
  else 0

/-- `x ∈ I` and `x ≡ c (mod I𝔮)`. -/
def InClass (I 𝔮 : Ideal (𝓞 K)) (c x : 𝓞 K) : Prop := x ∈ I ∧ x - c ∈ I * 𝔮

/-- `c` generates `I / I𝔮` as an `𝓞 K`-module (i.e. `c I⁻¹` is coprime to `𝔮`). -/
def IsGenerator (I 𝔮 : Ideal (𝓞 K)) (c : 𝓞 K) : Prop := Ideal.span {c} ⊔ I * 𝔮 = I

/-- `φ(𝔮) = #(𝓞 K ⧸ 𝔮)ˣ`. -/
noncomputable def phiK (𝔮 : Ideal (𝓞 K)) : ℕ := Nat.card (𝓞 K ⧸ 𝔮)ˣ

/-- The prime-weight sum over a box and a residue class. -/
noncomputable def classSum (b : Basis ι ℤ (𝓞 K)) (I 𝔮 : Ideal (𝓞 K)) (c : 𝓞 K)
    (l u : ι → ℤ) : ℝ :=
  open Classical in
  ∑ x ∈ (boxFinset b l u).filter (InClass I 𝔮 c), primeWeight I x

/-- The twisted prime-weight sum `Σ θ_I(x) e(⟨θ, b.repr x⟩)` over a box and a residue class. -/
noncomputable def classExpSum (b : Basis ι ℤ (𝓞 K)) (I 𝔮 : Ideal (𝓞 K)) (c : 𝓞 K)
    (l u : ι → ℤ) (θ : ι → ℝ) : ℂ :=
  open Classical in
  ∑ x ∈ (boxFinset b l u).filter (InClass I 𝔮 c),
    (primeWeight I x : ℂ) * eC (∑ i, θ i * (b.repr x i : ℝ))

/-- The box `[l, u)` lies in `[-N, N]^ι`. -/
def BoxIn (N : ℝ) (l u : ι → ℤ) : Prop := ∀ i, -N ≤ l i ∧ l i ≤ u i ∧ (u i : ℝ) ≤ N

/-- `θ` is on the minor arcs at level `Q`: no `a / q` with `1 ≤ q ≤ Q` is within `Q / N` of `θ`
in every coordinate. -/
def MinorArc (N Q : ℝ) (θ : ι → ℝ) : Prop :=
  ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Q → ∀ a : ι → ℤ, ∃ i, Q / N < |(q : ℝ) * θ i - a i|

end Defs

/-- **Mitsui's prime number theorem for prime elements in boxes and residue classes**
(Siegel–Walfisz range).

For every number field `K`, ℤ-basis `b` of `𝓞 K`, nonzero ideal `I` and `A, B > 0` there are
`C, N₀` such that for `N ≥ N₀`, every nonzero ideal `𝔮` with `N(𝔮) ≤ (log N)^B`, every `c ∈ I`
and every box `[l, u) ⊆ [-N, N]^n`:
`|Σ_{x ∈ box, x ∈ I, x ≡ c (I𝔮)} θ_I(x) − [c generates I/I𝔮] · vol / (res_{s=1} ζ_K · N(I) · φ(𝔮))|
  ≤ C N^n (log N)^{-A}`.

Fidelity (P4d, 2026-12-07, checked against the papers on disk). This is TRUE, but it is NOT
verbatim Mitsui. Mitsui's own statements cover POLAR regions only:
* T. Mitsui, *Generalized prime number theorem*, Japan. J. Math. 26 (1956/57) 1–42, §4 "Main
  Theorem", (4.1): ideal numbers `ω ≡ ρ (mod 𝔞)`, `(ρ, 𝔞) = 1`, `|ω^{(q)}| ≤ Y_q` (`q ≤ r+1`),
  `0 ≤ arg ω^{(p)} < 2πϑ_p` at complex places, balanced `Y_i ≤ Y_j^a`, `N𝔞 ≤ log^A(Y₁⋯Y_n)`,
  unweighted count `= (ϑ⋯w)/(2^{r₁} h φ(𝔞) R) ∫⋯∫ dt/log(t₁⋯t_{r+1}) + O(Y₁⋯Y_n e^{-c√log(Y₁⋯Y_n)})`
  with constants independent of `𝔞, ρ, ϑ`. No sign condition at real places there.
* T. Mitsui, *On the Goldbach problem in an algebraic number field II*, J. Math. Soc. Japan 12
  (1960) 325–372, Lemma 6.1 (quoted from the 1957 paper): the same with `0 < ω^{(q)} ≤ N_q` at real
  places and `ρ` totally positive, for prime numbers (principal prime ideals).
* Qualitative ancestor, with sign conditions at real places and non-principal classes:
  E. Hecke, *Eine neue Art von Zetafunktionen und ihre Beziehungen zur Verteilung der Primzahlen
  II*, Math. Z. 6 (1920) 11–51, §7, (52) on p. 38. It counts prime ideals `(π̂)`, `π̂` an IDEAL
  NUMBER, with `π̂ ≡ ρ̂ (mod 𝔣)`, `π̂/ρ̂` totally positive, `|N π̂| ≤ x`, and unit-angle coordinates
  `w_q(π̂)` in a region `𝔍 ⊆ (ℝ/ℤ)^{n-1}`: the count is `~ 𝔍 · x / (h₀(𝔣) log x)`, with no error
  term. The sign characters appear explicitly in §10 (p. 49). The theorem is built on the
  Größencharacters of Math. Z. 1 (1918) 357–376.
The general form used here (arbitrary convex bodies, which our coordinate boxes are; a general
fractional ideal `𝔞 = I`; `Λ^𝔞` weights; every class mod `𝔮𝔞`) is
W. Kai, *Linear patterns of prime elements in number fields*, arXiv 2306.16983,
Proposition 6.4 (which cites Kai, *Notes on Mitsui's prime number theorem with Siegel zeros*,
arXiv, Theorem 5.1 = Kai's (6.3)), together with Kai's Theorem 6.1(3) (Siegel). Boxes are covered by
unions and differences of polar regions only after an approximation argument that Mitsui does not
state, so Kai's convex-body statement is the citation of record. Details: for a fractional ideal
`𝔞`, convex `Ω ⊆ (K ⊗ ℝ)_{N·N(𝔞)^{1/n}}`, `N(𝔮) < exp((log N)^{1/200})`, the sum of `Λ^𝔞` over
`x ∈ 𝔞 ∩ Ω, x ≡ a (𝔮𝔞)` equals the Siegel-model sum up to `O_K(N^n exp(-(log N)^{1/201}))`, with
main term (6.3) `(N(𝔞) φ_K(𝔮))⁻¹ · 2^{r₂} / (res ζ_K · √|D_K|) · vol(Ω)` for generators
(`2^{r₂}/√|D_K|` is `1 / covol(𝓞 K)`, so per coordinate volume this is `1/(res ζ_K N(𝔞) φ(𝔮))`),
and `0` for non-generators. Kai's Theorem 6.1 (Siegel's theorem over `K`) gives
`N(𝔮_Siegel) ≫_A (log N)^A`, so for `N(𝔮) ≤ (log N)^B` and `N` large the Siegel term is absent.
Removing prime powers `x 𝔞⁻¹ = 𝔭^m, m ≥ 2` costs `O(N^{n/2} (log N)^{O(1)})`. -/
def MitsuiBoxPNT : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℤ (𝓞 K)) (I : Ideal (𝓞 K)), I ≠ ⊥ → ∀ A B : ℝ, 0 < A → 0 < B →
    ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ 𝔮 : Ideal (𝓞 K), 𝔮 ≠ ⊥ →
      (Ideal.absNorm 𝔮 : ℝ) ≤ Real.log N ^ B → ∀ c ∈ I, ∀ l u : ι → ℤ, BoxIn N l u →
        |classSum b I 𝔮 c l u -
            (open Classical in if IsGenerator I 𝔮 c then
              boxVol l u / (dedekindZeta_residue K * Ideal.absNorm I * phiK 𝔮) else 0)| ≤
          C * N ^ Fintype.card ι * Real.log N ^ (-A)

/-- **Minor-arc bound for prime elements** (Vinogradov's estimate over number fields).

For every `K`, basis `b`, nonzero ideals `I, 𝔪` and `A > 0` there are `B > 0` and `C, N₀` such
that for `N ≥ N₀`, every `c ∈ I`, every box `[l, u) ⊆ [-N, N]^n` and every `θ ∈ ℝ^n` on the minor
arcs at level `Q = (log N)^B` (no `a/q`, `q ≤ Q`, within `Q/N` of `θ`):
`‖Σ_{x ∈ box, x ∈ I, x ≡ c (I𝔪)} θ_I(x) e(⟨θ, x⟩)‖ ≤ C N^n (log N)^{-A}`.

Fidelity (P4d, 2026-12-07, checked against the papers on disk). This is believed TRUE but is
NOT a verbatim published theorem. It is a standard extension, and that is FLAGGED here.
* Verbatim source, narrower: T. Mitsui, *On the Goldbach problem in an algebraic number field II*,
  J. Math. Soc. Japan 12 (1960) 325–372, **Theorem 5.1**: for `z ∈ E⁰` (the minor part of the
  Farey division of Part I §2, (2.4), with `H = N/(log N)^{σ₁}`, `T = (log N)^{σ₃}` as in II (4.8),
  constants per II (4.5)–(4.7)), `S(z; λ) = Σ_{ω ∈ Ω(λ)} e^{2πi Tr(ωz)} ≪ N^n/(log N)^σ` for any
  `σ ≥ 3`. Here `ω` runs over PRIME NUMBERS (principal prime ideals, so `I = (1)`), UNWEIGHTED,
  with NO congruence condition, over the region `Ω(λ)` of II (4.1):
  `0 < ω^{(q)} ≤ λ^{(q)}` at real places, `|ω^{(p)}| ≤ |λ^{(p)}|` at complex places, and
  `cN < |λ^{(j)}| ≤ N` (II (4.4)). The proof rests on Part I Lemma 2.2 (Siegel's Dirichlet
  approximation) and Part I Theorems 3.1–3.5 (Type I/II sums).
* Minor-arc translation, which IS checked: `θ_i = Tr(z b_i)`. A Siegel major arc
  `B_γ ⊇ E_γ` (II (4.9)), with `γ` of denominator `𝔞`, `N𝔞 ≤ T^n` and `|z_j − γ^{(j)}| ≤ T^{n-1}/H`,
  gives a coordinate approximation `a/q` with `q ≪ T^n` within `≪ T^{n-1}(log N)^{σ₁}/N`. So for
  `B` large, coordinate-minor at level `(log N)^B` implies `z ∈ E⁰`.
* Extensions NOT stated by Mitsui: (i) `Λ`-weights (partial summation); (ii) the class
  `x ≡ c (I𝔪)` (additive characters mod `I𝔪`, a fixed rational shift of `z`); (iii) a
  NON-PRINCIPAL `I`, i.e. prime ideals `x I⁻¹` in a fixed class. Mitsui II uses prime numbers;
  the 1957 paper's ideal numbers are the natural route, but Theorem 5.1 is not stated for them;
  (iv) arbitrary coordinate boxes in place of `Ω(λ)`. For small boxes the bound is trivial; large
  boxes need `B` larger by `O(A)` (the box-scale arcs `Q'/L` sit inside the `Q/N` arcs).
* Alternative route, also not verbatim: W. Kai, arXiv 2306.16983, **Theorem 9.1** with `s = 1`
  (convex `Ω`, any fractional ideal `𝔞`, any class `a + 𝔮𝔞`:
  `‖1_{a+𝔮𝔞}·1_Ω·(Λ^𝔞 − Λ^𝔞_{Siegel,Q})‖_{U²} ≪ exp(−(log N)^{c})`; `U²` controls every linear phase
  uniformly in `θ`), plus the minor-arc Fourier decay of the Siegel model `Λ_{Siegel,Q}`. Kai does
  not state that decay. -/
def MitsuiMinorArc : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℤ (𝓞 K)) (I 𝔪 : Ideal (𝓞 K)), I ≠ ⊥ → 𝔪 ≠ ⊥ → ∀ A : ℝ, 0 < A →
    ∃ B C N₀ : ℝ, 0 < B ∧ ∀ N : ℝ, N₀ ≤ N → ∀ c ∈ I, ∀ l u : ι → ℤ, BoxIn N l u →
      ∀ θ : ι → ℝ, MinorArc N (Real.log N ^ B) θ →
        ‖classExpSum b I 𝔪 c l u θ‖ ≤ C * N ^ Fintype.card ι * Real.log N ^ (-A)

/-- **The circle-method core** (ℤ^n level). Data: ideals `D, 𝔪 ≠ ⊥`, `k : ℕ`, three nonzero ideals
`I j` with the same valuation as `D` away from `𝔪` (`D 𝔪^k ≤ I j` and `𝔪^k I j ≤ D`), three class
moduli `𝔪c j` with the same prime support as `𝔪` (`𝔪c j ≤ 𝔪`, i.e. `𝔪 ∣ 𝔪c j`, and
`𝔪^k ≤ 𝔪c j`, i.e. `𝔪c j ∣ 𝔪^k`), classes `c j` generating `I j / I j 𝔪c j`, compatible with
`x + 2y` (`x ∈ c₀ + I₀𝔪c₀`, `y ∈ c₁ + I₁𝔪c₁` force `x + 2y ∈ c₂ + I₂𝔪c₂`). Conclusion: for any
targets `u, v ∈ ℝ^n`, `δ > 0` and all large `N`, there are `x, y` with `|x_i − N u_i| ≤ δ N`,
`|y_i − N v_i| ≤ δ N` such that `x, y, x + 2y` are prime relative to `I₀, I₁, I₂` and lie in the
classes `c₀, c₁, c₂`.

This is what the circle method gives: the weighted count is `𝔖 · (δN)^{2n} (1 + o(1))` with
`𝔖 > 0`. Local solvability: at `𝔭 ∣ 𝔪` all three classes are imposed, are generators and are
compatible (the pair `(c₀, c₁)` is a local solution); at `𝔭 ∤ 𝔪` the three `I j` have the same
valuation `e = v_𝔭(D)` and one needs `x/π^e, y/π^e, (x + 2y)/π^e` units, possible since
`N𝔭 ≥ 3` or `𝔭 ∣ 2` (then `x + 2y ≡ x`).

Template in the literature, for `ω₁ + ⋯ + ω_s = μ` (`s ≥ 3`), not for `x + 2y = z`: Mitsui II
(J. Math. Soc. Japan 12 (1960) 325–372). Major arcs: Theorem 6.1 (`S(z;λ)` on `B_γ` equals
`w μ(𝔞)/(2^{r₁} h R φ(𝔞)) · ∫ … + o(N^n/(log N)^{a-b+1})`, `𝔞` the denominator of `γ`). Assembly:
(7.1)–(7.5) (singular series `Σ_{N𝔞 ≤ T^n} μ(𝔞)^s/φ(𝔞)^s G(𝔞, μ)`). Tail: Lemma 7.1. The final
statements are Theorems 10.1 and 11.1 (§§10–11 of the series, announced in Part I §1). The coefficient `2` and the sign `−1` change only
the local factors.

(P4d, 2026-12-07) The class moduli are now `𝔪c : Fin 3 → Ideal`. P4c's version had one common
`𝔪`, which cannot express `p`-adic balls of different radii around `a₀ − b₀, a₀, a₀ + b₀` when
`v_p(a₀ + b₀) > min(v_p(a₀), v_p(b₀ − a₀))`. The common-support condition keeps local
solvability automatic: a prime dividing one class modulus but not another can create a local
obstruction that compatibility does not see. -/
def CircleMethodCore : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℤ (𝓞 K)) (D 𝔪 : Ideal (𝓞 K)) (k : ℕ) (I 𝔪c : Fin 3 → Ideal (𝓞 K))
    (c : Fin 3 → 𝓞 K), D ≠ ⊥ → 𝔪 ≠ ⊥ →
    (∀ j, I j ≠ ⊥ ∧ D * 𝔪 ^ k ≤ I j ∧ 𝔪 ^ k * I j ≤ D) →
    (∀ j, 𝔪c j ≤ 𝔪 ∧ 𝔪 ^ k ≤ 𝔪c j) →
    (∀ j, c j ∈ I j ∧ IsGenerator (I j) (𝔪c j) (c j)) →
    (∀ x y : 𝓞 K, InClass (I 0) (𝔪c 0) (c 0) x → InClass (I 1) (𝔪c 1) (c 1) y →
      InClass (I 2) (𝔪c 2) (c 2) (x + 2 * y)) →
    ∀ (u v : ι → ℝ) (δ : ℝ), 0 < δ → ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      ∃ x y : 𝓞 K, (∀ i, |(b.repr x i : ℝ) - N * u i| ≤ δ * N) ∧
        (∀ i, |(b.repr y i : ℝ) - N * v i| ≤ δ * N) ∧
        InClass (I 0) (𝔪c 0) (c 0) x ∧ InClass (I 1) (𝔪c 1) (c 1) y ∧
        InClass (I 2) (𝔪c 2) (c 2) (x + 2 * y) ∧
        0 < primeWeight (I 0) x ∧ 0 < primeWeight (I 1) y ∧ 0 < primeWeight (I 2) (x + 2 * y)

end ManinKP.PrimeAP3
