module

public import Mathproof.Manin72Full.Kai.TypeIIIdealLam

@[expose] public section

/-! # F2-3 (KaiCor92U2 campaign): the final Type II estimate, as a STATEMENT, and a packing count

* `TypeIIFinal`: the Type II estimate for Vaughan's bilinear term, the statement lane F11 takes as
  a hypothesis. It is a `Prop`, NOT proved here and NOT an axiom. The bilinear term is literally
  the last term of `lam_sum_vaughan_restricted` with `R = ⌊N⌋`.

  For every `A > 0` there are `B, c, C, N₀` such that for `N ≥ N₀`, all `U, V ≥ (log N)^c`, every
  `X`, every convex `S` and every `θ` off the major arcs at level `(log N)^B`,
  `|Σ_{N𝔪 > U} Σ_{N𝔢 > V} (Σ_{𝔡|𝔪} μ_{>U}(𝔡)) Λ_{>V}(𝔢) Σ_{v ∈ S ∩ [±N]^n, (pt β v) = a𝔪𝔢} e(⟨θ,v⟩)|
     ≤ C N^n (log N)^{−A}`  (`𝔪, 𝔢` over nonzero ideals of norm `≤ X`).

  Sanity check over `K = ℚ`: this is Vaughan's Type II sum
  `Σ_{U < m} Σ_{V < k, mk ≤ N} a_m Λ(k) e(θmk) ≪ N (log N)^4 (U^{-1/2} + V^{-1/2} + q^{-1/2} +
  (q/N)^{1/2})` with `q ∈ [(log N)^B, N (log N)^{-B}]` from Dirichlet on the minor arcs.

* `card_le_of_separated`: at most `(2E/s + 1)^n` points of the cube `θ + [−E, E]^n` are pairwise
  `s`-separated in the sup norm. (The packing step of the Vinogradov count of approximants in the
  middle window `N𝔪 ≈ N𝔢 ≈ N^{n/2}`.)
-/

set_option linter.unusedSectionVars false

namespace ManinKP.Kai.TypeII

open ManinKP.PrimeAP3 NumberField Module Finset

open Classical in
/-- **The final Type II estimate** (statement only; consumed by the assembly lane). -/
def TypeIIFinal : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (CK : ℝ), 1 < CK → ∀ (a : Ideal (𝓞 K)), a ≠ ⊥ → ∀ (β : Basis ι ℤ a),
    NormLengthCompatible CK β → ∀ A : ℝ, 0 < A → ∃ B c C N₀ : ℝ, 0 < B ∧ 0 < c ∧
      ∀ N : ℝ, N₀ ≤ N → ∀ U V : ℝ, Real.log N ^ c ≤ U → Real.log N ^ c ≤ V →
      ∀ (X : ℝ) (S : Set (ι → ℝ)), Convex ℝ S →
      ∀ θ : ι → ℝ, ¬ MajorArc (Real.log N ^ B) N θ →
        ‖∑ 𝔪 ∈ (idealsNormLe K X).filter (fun 𝔪 => U < (Ideal.absNorm 𝔪 : ℝ)),
            ∑ 𝔢 ∈ (idealsNormLe K X).filter (fun 𝔢 => V < (Ideal.absNorm 𝔢 : ℝ)),
              ((∑ d ∈ idealDivs 𝔪, truncGt U mobiusK d : ℝ) : ℂ) *
                ((truncGt V vonMangoldtK 𝔢 : ℝ) : ℂ) *
              ∑ v ∈ (latticeIn S ⌊N⌋).filter (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢),
                eK (ph θ v)‖ ≤
          C * N ^ Fintype.card ι * Real.log N ^ (-A)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Packing in a cube**: pairwise `s`-separated points (sup norm) of `θ + [−E, E]^ι`. -/
theorem card_le_of_separated (θ : ι → ℝ) {E s : ℝ} (hs : 0 < s) (hE : 0 ≤ E)
    (X : Finset (ι → ℝ)) (hX : ∀ x ∈ X, ∀ i, |x i - θ i| ≤ E)
    (hsep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∃ i, s ≤ |x i - y i|) :
    (X.card : ℝ) ≤ (2 * E / s + 1) ^ Fintype.card ι := by
  set L : ℤ := ⌊2 * E / s⌋ with hL
  have hL0 : 0 ≤ L := Int.floor_nonneg.mpr (by positivity)
  have hL0r : (0 : ℝ) ≤ L := by exact_mod_cast hL0
  set f : (ι → ℝ) → (ι → ℤ) := fun x i => ⌊(x i - θ i + E) / s⌋ with hf
  have hmaps : ∀ x ∈ X, f x ∈ Fintype.piFinset (fun _ : ι => Finset.Icc (0 : ℤ) L) := by
    intro x hx
    rw [Fintype.mem_piFinset]
    intro i
    have h := abs_le.mp (hX x hx i)
    rw [Finset.mem_Icc]
    refine ⟨Int.floor_nonneg.mpr (div_nonneg (by linarith) hs.le), Int.floor_le_floor ?_⟩
    exact div_le_div_of_nonneg_right (by linarith) hs.le
  have hinj : Set.InjOn f X := by
    intro x hx y hy hxy
    by_contra hne
    obtain ⟨i, hi⟩ := hsep x hx y hy hne
    have h1 : ⌊(x i - θ i + E) / s⌋ = ⌊(y i - θ i + E) / s⌋ := congrFun hxy i
    have h2 := Int.abs_sub_lt_one_of_floor_eq_floor h1
    have h3 : (x i - θ i + E) / s - (y i - θ i + E) / s = (x i - y i) / s := by ring
    rw [h3, abs_div, abs_of_pos hs, div_lt_one hs] at h2
    linarith
  have hcard := Finset.card_le_card_of_injOn f hmaps hinj
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Int.card_Icc] at hcard
  have h4 : ((L + 1 - 0).toNat : ℝ) = (L : ℝ) + 1 := by
    have : ((L + 1 - 0).toNat : ℤ) = L + 1 := by
      rw [Int.toNat_of_nonneg (by omega)]; ring
    exact_mod_cast this
  calc (X.card : ℝ) ≤ (((L + 1 - 0).toNat ^ Fintype.card ι : ℕ) : ℝ) := by
        exact_mod_cast hcard
    _ = ((L : ℝ) + 1) ^ Fintype.card ι := by rw [Nat.cast_pow, h4]
    _ ≤ (2 * E / s + 1) ^ Fintype.card ι :=
        pow_le_pow_left₀ (by linarith) (by have := Int.floor_le (2 * E / s); linarith) _

end ManinKP.Kai.TypeII
