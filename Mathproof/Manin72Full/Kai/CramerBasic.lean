module

public import Mathproof.Manin72Full.Kai.Interface
public import Mathproof.Manin72Full.Kai.U2Fourier

@[expose] public section

/-! # KaiCor92U2 campaign, lane P4f-4: basic structure of the Cramér weight in coordinates

`cram Q β v = W(Q) · 1[(pt β v) a⁻¹ coprime to P(Q)]` with the constant
`W(Q) = (res ζ_K)⁻¹ P(Q)^n / φ_K(P(Q))` (`cram_eq`), and `cram Q β` is `P(Q)`-periodic in the
`β`-coordinates (`cram_periodic`). These are the inputs of the sieve route to `CramerBoxCount`
and `CramerMinorArc`: the sifting condition at the primes of `P(Q)` is a union of sublattice
cosets of index `N𝔭`, and only the class of `v` modulo `P(Q)` matters.
-/

namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField Module Finset

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The constant value of the Cramér weight on its support. -/
noncomputable def cramW (K : Type*) [Field K] [NumberField K] (Q : ℝ) : ℝ :=
  (dedekindZeta_residue K)⁻¹ * ((primorialLt Q : ℝ) ^ finrank ℚ K /
    (phiK (Ideal.span {((primorialLt Q : ℕ) : 𝓞 K)}) : ℝ))

/-- The sifting condition: `(x) + P(Q)·a = a`, i.e. `x a⁻¹` is coprime to `P(Q)`. -/
def Sifted (Q : ℝ) (a : Ideal (𝓞 K)) (x : 𝓞 K) : Prop :=
  Ideal.span {x} ⊔ Ideal.span {((primorialLt Q : ℕ) : 𝓞 K)} * a = a

open Classical in
lemma cramerA_eq (Q : ℝ) (a : Ideal (𝓞 K)) (x : 𝓞 K) :
    cramerA Q a x = if Sifted Q a x then cramW K Q else 0 := by
  unfold cramerA cramW Sifted
  rfl

open Classical in
lemma cram_eq (Q : ℝ) {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (v : ι → ℤ) :
    cram Q β v = if Sifted Q a (pt β v) then cramW K Q else 0 := by
  unfold cram
  exact cramerA_eq Q a (pt β v)

lemma cramW_nonneg (Q : ℝ) : 0 ≤ cramW K Q := by
  unfold cramW
  have := dedekindZeta_residue_pos K
  positivity

lemma cram_nonneg (Q : ℝ) {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (v : ι → ℤ) :
    0 ≤ cram Q β v := by
  classical
  rw [cram_eq]
  split_ifs
  · exact cramW_nonneg Q
  · exact le_rfl

lemma cram_le (Q : ℝ) {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (v : ι → ℤ) :
    cram Q β v ≤ cramW K Q := by
  classical
  rw [cram_eq]
  split_ifs
  · exact le_rfl
  · exact cramW_nonneg Q

/-- `pt` is additive and `ℤ`-linear. -/
lemma pt_add_smul {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (v w : ι → ℤ) (m : ℤ) :
    pt β (v + m • w) = pt β v + (m : 𝓞 K) * pt β w := by
  unfold pt
  rw [map_add, map_zsmul]
  push_cast
  rw [zsmul_eq_mul]

/-- Adding an element of `J` does not change `(x) ⊔ J`. -/
lemma span_add_sup {J : Ideal (𝓞 K)} (x z : 𝓞 K) (hz : z ∈ J) :
    Ideal.span {x + z} ⊔ J = Ideal.span {x} ⊔ J := by
  apply le_antisymm
  · refine sup_le ?_ le_sup_right
    rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self x))
      (Ideal.mem_sup_right hz)
  · refine sup_le ?_ le_sup_right
    rw [Ideal.span_singleton_le_iff_mem]
    have h := Ideal.sub_mem (Ideal.span {x + z} ⊔ J)
      (Ideal.mem_sup_left (Ideal.mem_span_singleton_self (x + z)))
      (Ideal.mem_sup_right hz : z ∈ Ideal.span {x + z} ⊔ J)
    simpa using h

/-- **Periodicity**: the Cramér weight depends only on `v mod P(Q)`. -/
theorem cram_periodic (Q : ℝ) {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (v w : ι → ℤ) :
    cram Q β (v + (primorialLt Q : ℤ) • w) = cram Q β v := by
  classical
  rw [cram_eq, cram_eq, pt_add_smul]
  have hz : ((primorialLt Q : ℤ) : 𝓞 K) * pt β w ∈
      Ideal.span {((primorialLt Q : ℕ) : 𝓞 K)} * a := by
    apply Ideal.mul_mem_mul
    · rw [Int.cast_natCast]; exact Ideal.mem_span_singleton_self _
    · exact pt_mem β w
  unfold Sifted
  rw [span_add_sup _ _ hz]

end ManinKP.Kai
