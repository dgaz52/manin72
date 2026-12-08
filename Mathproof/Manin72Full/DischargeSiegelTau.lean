module

public import Mathproof.Manin72Full.DischargeSiegel
public import PaperLib.Shlapentokh.HasseMinkowski
import all PaperLib.Shlapentokh.HasseMinkowski
public import TauCeti.LinearAlgebra.QuadraticForm.RegularFormClass.Basic
import all TauCeti.LinearAlgebra.QuadraticForm.RegularFormClass.Basic
public import TauCeti.NumberTheory.QuadraticForm.Global.Predicates
import all TauCeti.NumberTheory.QuadraticForm.Global.Predicates
public import TauCeti.NumberTheory.QuadraticForm.Global.AnisotropicPlaces
import all TauCeti.NumberTheory.QuadraticForm.Global.AnisotropicPlaces
public import TauCeti.NumberTheory.QuadraticForm.Global.Signature
import all TauCeti.NumberTheory.QuadraticForm.Global.Signature

@[expose] public section

/-!
# Siegel's four-square theorem, discharged (lane P2-UP, Lean v4.36, native TauCeti)

Rank-five Hasse–Minkowski over any number field is `PaperLib.Shlapentokh.hasseMinkowski_rank_five`
(google-deepmind/formal-papers @642cfe6, `PaperLib/Shlapentokh/HasseMinkowski.lean`, copied byte-for-byte
and built on TauCeti @d91980b, which is the same rev formal-papers pins; credit to its authors).
Local isotropy at finite places comes from TauCeti's
`QuadraticForm.not_anisotropic_atFinitePlace_of_five_le_finrank`, and the real-place signature from
`QuadraticForm.anisotropic_atRealPlace_weightedSumSquares_iff`.
-/

namespace ManinKP.DischargeSiegel

open IsDedekindDomain NumberField NumberField.InfinitePlace TauCeti

/-- **Diagonal rank-five Hasse–Minkowski**, from PaperLib's `hasseMinkowski_rank_five` and
TauCeti's local isotropy of rank-five forms at every finite place. -/
theorem diagonalRankFiveHasse_proved : DiagonalRankFiveHasse := by
  intro K _ _ c hc hreal
  let wu : Fin 5 → Kˣ := fun i => Units.mk0 (c i) (hc i)
  let Q : _root_.QuadraticForm K (Fin 5 → K) := QuadraticMap.weightedSumSquares K c
  have hcoeff : c = fun i => (wu i : K) := by
    ext i; simp [wu]
  have hQ_nondeg : Q.Nondegenerate := by
    rw [show Q = presentedForm ⟨5, wu⟩ by
      rw [presentedForm_eq_weightedSumSquares_coe]; simp [Q, hcoeff]]
    let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
    exact nondegenerate_presentedForm ⟨5, wu⟩
  have hloc : Q.IsLocallyIsotropic := by
    rw [QuadraticForm.isLocallyIsotropic_iff]
    refine ⟨fun v => QuadraticForm.not_anisotropic_atFinitePlace_of_five_le_finrank Q
      (by rw [Module.finrank_fin_fun]) v, fun w' hani => ?_⟩
    rw [QuadraticForm.anisotropic_atRealPlace_weightedSumSquares_iff] at hani
    obtain ⟨y, hy0, hy⟩ := hreal w'.1 w'.2
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hy0
    have hyj : 0 < y j ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hj))
    rcases hani with hpos | hneg
    · have : 0 < ∑ i, embedding_of_isReal w'.2 (c i) * y i ^ 2 :=
        Finset.sum_pos' (fun i _ => mul_nonneg (hpos i).le (sq_nonneg _))
          ⟨j, Finset.mem_univ _, mul_pos (hpos j) hyj⟩
      linarith
    · have : ∑ i, embedding_of_isReal w'.2 (c i) * y i ^ 2 < 0 :=
        Finset.sum_neg' (fun i _ => mul_nonpos_of_nonpos_of_nonneg (hneg i).le (sq_nonneg _))
          ⟨j, Finset.mem_univ _, mul_neg_of_neg_of_pos (hneg j) hyj⟩
      linarith
  have hiso := PaperLib.Shlapentokh.hasseMinkowski_rank_five hQ_nondeg
    (by rw [Module.finrank_fin_fun]) hloc
  rw [QuadraticMap.not_anisotropic_iff_exists] at hiso
  obtain ⟨v, hv_ne, hv_zero⟩ := hiso
  refine ⟨v, hv_ne, ?_⟩
  simpa [Q, QuadraticMap.weightedSumSquares_apply, smul_eq_mul, sq] using hv_zero

/-- **Siegel's four-square theorem** (Siegel 1921), proved: every totally positive element of a
number field is a sum of four squares. -/
theorem siegelFourSquares_proved : Manin72Full.SiegelFourSquares :=
  siegelFourSquares_of_rankFiveHasse diagonalRankFiveHasse_proved

end ManinKP.DischargeSiegel
