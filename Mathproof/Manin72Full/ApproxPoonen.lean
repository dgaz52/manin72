module

public import Mathproof.Manin72Full.ApproxGlobal

@[expose] public section

/-!
# Lane 3 deliverable: `CoprimeFractionApproximation` of Poonen's set

`approxPoonenSet W L N` has literally the formula of the ledger's `S`
(and of lane 2's `poonenSet`, with `tCoord` in place of `ellipticT`; both
are `| 0 => 0 | some x y _ => x / y`).
-/

namespace ManinKP

open WeierstrassCurve WeierstrassCurve.Affine Approx
open scoped NumberField WeierstrassCurve.Affine

/-- Poonen's set, ledger formula. -/
def approxPoonenSet {K : Type*} [Field K] (W : WeierstrassCurve.Affine K) (L : Type*) [Field L]
    [Algebra K L] [DecidableEq L] (N : ℕ) : Set L :=
  { s | ∃ R₁ R₂ : (W⁄L).Point, tCoord (N • R₁) ≠ 0 ∧ tCoord (N • R₂) ≠ 0 ∧
      s = tCoord (N • R₁) / tCoord (N • R₂) }

/-- For a short model, ellipticity is `4 a₄³ + 27 a₆² ≠ 0`. -/
theorem short_disc_ne_zero {K : Type*} [Field K] (W : WeierstrassCurve K) [W.IsElliptic]
    (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0) : 4 * W.a₄ ^ 3 + 27 * W.a₆ ^ 2 ≠ 0 := by
  have hΔ := W.isUnit_Δ.ne_zero
  intro h
  apply hΔ
  rw [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, h1, h2, h3]
  linear_combination (-16) * h

/-- **Lane 3 deliverable** (Poonen's approximation lemma). -/
theorem coprimeFractionApproximation_of_nonTorsion {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [DecidableEq K] [DecidableEq L]
    (W : WeierstrassCurve.Affine K) (hW : IsShort W)
    (hΔ : 4 * W.a₄ ^ 3 + 27 * W.a₆ ^ 2 ≠ 0)
    (ha : IsIntegral ℤ W.a₄) (hb : IsIntegral ℤ W.a₆) (N : ℕ) (hN : 0 < N)
    (P : (W⁄K).Point) (hP : ∀ n : ℕ, 0 < n → n • P ≠ 0) :
    CoprimeFractionApproximation (approxPoonenSet W L N) := by
  obtain ⟨h1, h2, h3⟩ := hW
  have hW' : IsShort (W⁄L) := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [h1, h2, h3]
  have ha' : IsIntegral ℤ (W⁄L).a₄ := by
    simpa using ha.algebraMap (B := L)
  have hb' : IsIntegral ℤ (W⁄L).a₆ := by
    simpa using hb.algebraMap (B := L)
  have hΔ' : 4 * (4 * (W⁄L).a₄ ^ 3 + 27 * (W⁄L).a₆ ^ 2) ≠ 0 := by
    have : (4 : L) * (4 * (W⁄L).a₄ ^ 3 + 27 * (W⁄L).a₆ ^ 2) =
        algebraMap K L (4 * (4 * W.a₄ ^ 3 + 27 * W.a₆ ^ 2)) := by simp only [map_mul, map_add, map_pow, map_ofNat, baseChange_a₄, baseChange_a₆]
    rw [this]
    exact (map_ne_zero _).mpr (mul_ne_zero (by norm_num : (4:K) ≠ 0) hΔ)
  set P' : (W⁄L).Point := Point.baseChange (W' := W) K L P with hP'
  have hnt : ∀ k : ℕ, 0 < k → k • (N • P') ≠ 0 := by
    intro k hk h
    have h0 : Point.baseChange (W' := W) K L ((k * N) • P) = 0 := by
      rw [map_nsmul, ← smul_smul]; exact h
    have := Point.map_injective (W' := W) (Algebra.ofId K L) (h0.trans (map_zero _).symm)
    exact hP _ (Nat.mul_pos hk hN) this
  intro j m hm
  obtain ⟨k₁, k₂, ht1, ht2, b, d, hb0, hd0, he, hcop, hdvd⟩ :=
    core_approx hW' ha' hb' hΔ' hnt j m hm
  refine ⟨b, d, hb0, hd0, ⟨k₁ • P', k₂ • P', ?_, ?_, ?_⟩, hcop, hdvd⟩
  · rw [smul_comm]; exact ht1
  · rw [smul_comm]; exact ht2
  · rw [smul_comm N k₁, smul_comm N k₂]; exact he

end ManinKP

