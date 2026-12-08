module

public import Mathproof.Manin72Full.TotallyRealPositivity

@[expose] public section

/-!
# Siegel four squares bridge (lane P2)

`Manin72Full.SiegelFourSquares` from diagonal rank-five Hasse–Minkowski (`DiagonalRankFiveHasse`),
applied to `⟨1,1,1,1,-x⟩`.
-/

namespace ManinKP.DischargeSiegel

open NumberField InfinitePlace

/-- **Hasse–Minkowski for diagonal forms of rank five** (TauCeti/PaperLib
`hasseMinkowski_rank_five` + local `not_anisotropic_of_five_le_finrank`: every rank-five form is
isotropic at every finite place, so only the real places matter). -/
def DiagonalRankFiveHasse : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (c : Fin 5 → K), (∀ i, c i ≠ 0) →
    (∀ (w : InfinitePlace K) (hw : w.IsReal), ∃ y : Fin 5 → ℝ, y ≠ 0 ∧
        ∑ i, embedding_of_isReal hw (c i) * y i ^ 2 = 0) →
      ∃ y : Fin 5 → K, y ≠ 0 ∧ ∑ i, c i * y i ^ 2 = 0

theorem four_sq_of_null {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (x p q r s : K) (hp : p ≠ 0)
    (h : p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 = 0) :
    ∃ a b c d : K, x = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  refine ⟨(x + 1) / 2, q / p * ((x - 1) / 2), r / p * ((x - 1) / 2), s / p * ((x - 1) / 2), ?_⟩
  have hq : q ^ 2 + r ^ 2 + s ^ 2 = - p ^ 2 := by linear_combination h
  field_simp
  linear_combination -(x - 1) ^ 2 * h

/-- Siegel's four-square theorem from diagonal rank-five Hasse–Minkowski. -/
theorem siegelFourSquares_of_rankFiveHasse (H : DiagonalRankFiveHasse) :
    Manin72Full.SiegelFourSquares := by
  intro K _ _ x hx
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  by_cases hx0 : x = 0
  · exact ⟨0, 0, 0, 0, by simp [hx0]⟩
  obtain ⟨y, hy, hsum⟩ := H K ![1, 1, 1, 1, -x]
    (fun i => by fin_cases i <;> simp [hx0]) (fun w hw => by
      refine ⟨![Real.sqrt (embedding_of_isReal hw x), 0, 0, 0, 1], ?_, ?_⟩
      · intro h0
        have := congrFun h0 4
        simp at this
      · have hpos := hx w hw
        simp [Fin.sum_univ_five, Real.sq_sqrt hpos.le])
  have hsum2 : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 - x * y 4 ^ 2 = 0 := by
    have h := hsum
    simp [Fin.sum_univ_five] at h
    linear_combination h
  clear hsum
  have hsum := hsum2
  by_cases h4 : y 4 = 0
  · rw [h4] at hsum
    have hs : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 = 0 := by linear_combination hsum
    by_cases h0 : y 0 = 0
    · by_cases h1 : y 1 = 0
      · by_cases h2' : y 2 = 0
        · have h3 : y 3 ≠ 0 := by
            intro h3
            apply hy
            ext i
            fin_cases i <;> simp [h0, h1, h2', h3, h4]
          exact four_sq_of_null h2 x (y 3) (y 0) (y 1) (y 2) h3 (by linear_combination hs)
        · exact four_sq_of_null h2 x (y 2) (y 0) (y 1) (y 3) h2' (by linear_combination hs)
      · exact four_sq_of_null h2 x (y 1) (y 0) (y 2) (y 3) h1 (by linear_combination hs)
    · exact four_sq_of_null h2 x (y 0) (y 1) (y 2) (y 3) h0 hs
  · refine ⟨y 0 / y 4, y 1 / y 4, y 2 / y 4, y 3 / y 4, ?_⟩
    field_simp
    linear_combination -hsum

end ManinKP.DischargeSiegel
