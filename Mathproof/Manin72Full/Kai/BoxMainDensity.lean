module

public import Mathproof.Manin72Full.Kai.CramerDensity
public import TauCeti.RingTheory.DedekindDomain.Totient
import all TauCeti.RingTheory.DedekindDomain.Totient

@[expose] public section

/-! # KaiCor92U2 campaign, lane F6 (box PNT step 5): the class density is `res⁻¹ / φ_K(q)`

K4's main term is `mainTerm Q β S q c = vol(S) · classDensity Q β q c`, with `classDensity` the
Cramér average of the class. F4 (`CramerDensity.lean`) evaluated it as
`[c a⁻¹ coprime to q] · cramW · q^{-n} · ∏_{𝔭 ∣ P(Q), 𝔭 ∤ q} (1 − 1/N𝔭)`.
Here the Euler products are removed with TauCeti's totient formula for ideals
(`Ideal.card_units_quotient_eq_absNorm_mul_prod`):

* `phiK_span_natCast_eq`: `φ_K((m)) = m^n ∏_{𝔭 ∋ m} (1 − 1/N𝔭)`, `n = [K:ℚ]`.
* `phiK_span_natCast_pos`: `φ_K((m)) > 0` for `m ≥ 1`.
* `classDensity_eq_residue`: if every prime factor of `q` is `< Q`,
  `classDensity Q β q c = res⁻¹ / φ_K((q))` when `(pt β c) + q a = a`, and `0` otherwise.
* `mainTerm_eq_residue`: `mainTerm Q β S q c = vol(S) · res⁻¹ / φ_K((q))` or `0`.

So the main term of `BoxPNTError` is the literal Siegel–Walfisz main term over `K`: no `Q`
remains in it.
-/

namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField Module Finset
open IsDedekindDomain

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `φ_K((m)) > 0` for `m ≥ 1`. -/
theorem phiK_span_natCast_pos (m : ℕ) (hm : 0 < m) :
    0 < phiK (Ideal.span {(m : 𝓞 K)}) := by
  have hm0 : (m : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have hI : Ideal.span {(m : 𝓞 K)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact hm0
  haveI : Finite (𝓞 K ⧸ Ideal.span {(m : 𝓞 K)}) := Ring.HasFiniteQuotients.finiteQuotient hI
  unfold phiK
  exact Nat.card_pos

/-- **Euler's totient for `(m) ⊆ 𝓞_K`**: `φ_K((m)) = m^n ∏_{𝔭 ∋ m} (1 − 1/N𝔭)`. -/
theorem phiK_span_natCast_eq (m : ℕ) (hm : 0 < m) (T : Finset (Ideal (𝓞 K)))
    (hT : ∀ 𝔭, 𝔭 ∈ T ↔ 𝔭.IsMaximal ∧ (m : 𝓞 K) ∈ 𝔭) :
    (phiK (Ideal.span {(m : 𝓞 K)}) : ℝ) =
      (m : ℝ) ^ finrank ℚ K * ∏ 𝔭 ∈ T, (1 - (Ideal.absNorm 𝔭 : ℝ)⁻¹) := by
  classical
  have hm0 : (m : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have hI : Ideal.span {(m : 𝓞 K)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact hm0
  haveI : Finite (𝓞 K ⧸ Ideal.span {(m : 𝓞 K)}) := Ring.HasFiniteQuotients.finiteQuotient hI
  let S : Finset (HeightOneSpectrum (𝓞 K)) := (Ideal.finite_factors hI).toFinset
  have hS : ∀ v, v ∈ S ↔ v.asIdeal ∣ Ideal.span {(m : 𝓞 K)} := fun v => by
    simp only [S, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
  have h1 := Ideal.card_units_quotient_eq_absNorm_mul_prod (F := ℝ) (Ideal.span {(m : 𝓞 K)}) hS
  have hprod : ∏ v ∈ S, (1 - (Ideal.absNorm v.asIdeal : ℝ)⁻¹) =
      ∏ 𝔭 ∈ T, (1 - (Ideal.absNorm 𝔭 : ℝ)⁻¹) := by
    refine Finset.prod_bij (fun v _ => v.asIdeal) ?_ ?_ ?_ ?_
    · intro v hv
      rw [hT]
      refine ⟨v.isMaximal, ?_⟩
      have h := (hS v).1 hv
      rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem] at h
      exact h
    · intro v _ w _ h
      exact HeightOneSpectrum.ext h
    · intro 𝔭 h𝔭
      obtain ⟨hmax, hmem⟩ := (hT 𝔭).1 h𝔭
      have hne : 𝔭 ≠ ⊥ := fun h => hm0 (by rw [h, Ideal.mem_bot] at hmem; exact hmem)
      refine ⟨⟨𝔭, hmax.isPrime, hne⟩, ?_, rfl⟩
      rw [hS, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
      exact hmem
    · intro v _
      rfl
  unfold phiK
  rw [h1, hprod, Ideal.absNorm_span_natCast, RingOfIntegers.rank, Nat.cast_pow]

open Classical in
/-- **The class density is `res⁻¹ / φ_K(q)`.** If every prime factor of `q` is `< Q` (true for
`q ≤ (log N)^B`, `N ≥ N₀(B)`: F4's `exists_small_primes`), the Cramér density of the class
`c mod q` is `(res_{s=1} ζ_K)⁻¹ / φ_K((q))` when `c a⁻¹` is coprime to `q`, and `0` otherwise. -/
theorem classDensity_eq_residue (Q : ℝ) {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a)
    {q : ℕ} (hq : 1 ≤ q) (hsmall : ∀ p : ℕ, p.Prime → p ∣ q → (p : ℝ) < Q) (c : ι → ℤ) :
    classDensity Q β q c =
      if Ideal.span {pt β c} ⊔ Ideal.span {(q : 𝓞 K)} * a = a then
        (dedekindZeta_residue K)⁻¹ / (phiK (Ideal.span {(q : 𝓞 K)}) : ℝ)
      else 0 := by
  rw [classDensity_eq_of_small Q ha β hq hsmall c]
  split_ifs with h
  · have hn : finrank ℚ K = Fintype.card ι := by
      rw [← RingOfIntegers.rank]
      exact (Ideal.finrank_eq_finrank (Module.Free.chooseBasis ℤ (𝓞 K)) a ha).symm.trans
        (Module.finrank_eq_card_basis β)
    have hP := phiK_span_natCast_eq (K := K) (primorialLt Q) (primorial_pos Q) (cramPrimes K Q)
      (fun 𝔭 => mem_cramPrimes)
    have hq' := phiK_span_natCast_eq (K := K) q hq (cramPrimesIn K Q q)
      (fun 𝔭 => mem_cramPrimesIn_iff hq hsmall)
    have hsplit : ∏ 𝔭 ∈ cramPrimes K Q, (1 - (Ideal.absNorm 𝔭 : ℝ)⁻¹) =
        (∏ 𝔭 ∈ cramPrimesIn K Q q, (1 - (Ideal.absNorm 𝔭 : ℝ)⁻¹)) *
          ∏ 𝔭 ∈ cramPrimesOut K Q q, (1 - (Ideal.absNorm 𝔭 : ℝ)⁻¹) := by
      unfold cramPrimesIn cramPrimesOut
      exact (Finset.prod_filter_mul_prod_filter_not (cramPrimes K Q)
        (fun 𝔭 => (q : 𝓞 K) ∈ 𝔭) _).symm
    have hPpos : (0 : ℝ) < (phiK (Ideal.span {((primorialLt Q : ℕ) : 𝓞 K)}) : ℝ) := by
      exact_mod_cast phiK_span_natCast_pos (K := K) (primorialLt Q) (primorial_pos Q)
    rw [hn] at hP hq'
    rw [hsplit] at hP
    set A := ∏ 𝔭 ∈ cramPrimesIn K Q q, (1 - (Ideal.absNorm 𝔭 : ℝ)⁻¹) with hA
    set Bo := ∏ 𝔭 ∈ cramPrimesOut K Q q, (1 - (Ideal.absNorm 𝔭 : ℝ)⁻¹) with hBo
    have hne : ((primorialLt Q : ℕ) : ℝ) ^ Fintype.card ι * (A * Bo) ≠ 0 := by
      rw [← hP]; exact hPpos.ne'
    have hPn : ((primorialLt Q : ℕ) : ℝ) ^ Fintype.card ι ≠ 0 := left_ne_zero_of_mul hne
    have hA0 : A ≠ 0 := left_ne_zero_of_mul (right_ne_zero_of_mul hne)
    have hB0 : Bo ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul hne)
    have hq0 : ((q : ℕ) : ℝ) ^ Fintype.card ι ≠ 0 := by
      have : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
      positivity
    unfold cramW
    rw [hn, hP, hq']
    field_simp
  · rw [zero_mul, zero_mul]

open Classical in
/-- **The main term of `BoxPNTError` in closed form**: `vol(S) · res⁻¹ / φ_K((q))` on classes
with `c a⁻¹` coprime to `q`, and `0` on the others. -/
theorem mainTerm_eq_residue (Q : ℝ) {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a)
    {q : ℕ} (hq : 1 ≤ q) (hsmall : ∀ p : ℕ, p.Prime → p ∣ q → (p : ℝ) < Q)
    (S : Set (ι → ℝ)) (c : ι → ℤ) :
    mainTerm Q β S q c =
      (MeasureTheory.volume S).toReal *
        (if Ideal.span {pt β c} ⊔ Ideal.span {(q : 𝓞 K)} * a = a then
          (dedekindZeta_residue K)⁻¹ / (phiK (Ideal.span {(q : 𝓞 K)}) : ℝ)
        else 0) := by
  unfold mainTerm
  rw [classDensity_eq_residue Q ha β hq hsmall c]

end ManinKP.Kai
