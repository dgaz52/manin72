module

public import Mathproof.Manin72Full.Manin72Unconditional

public section

/-!
# Manin's Conjecture 7.2: the proved theorem

The statement is the one in `Challenge.lean`, with the same name and the same type. The
definitions `ManinBilinear.RawTerm`, `RawEquation`, `RawSystem`, `rhsVector`, `evalTerms` and
`rawSat` used in it come from `Mathproof.ManinBilinearInput`, where they are declared exactly as in
`Challenge.lean`. The proof is `ManinKP.Manin72Unconditional.manin72_proved`.
-/

/-- **Manin's Conjecture 7.2** [Man23, Conjecture 7.2]. For every nonzero `ℤ`-bilinear map
`B : ℤ^m × ℤ^n → ℤ^p`, the problem `Q-BLIN(B)` is undecidable. -/
theorem ManinKP.Manin72Unconditional.manin72 :
    ∀ {m n p : ℕ} (B : (Fin m → ℤ) →ₗ[ℤ] (Fin n → ℤ) →ₗ[ℤ] (Fin p → ℤ)), B ≠ 0 →
      ¬ ComputablePred (ManinBilinear.rawSat B) :=
  ManinKP.Manin72Unconditional.manin72_proved
