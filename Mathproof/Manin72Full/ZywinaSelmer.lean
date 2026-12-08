module

public import Mathproof.Manin72Full.GlueStollSelmerGroup
import all Mathproof.Manin72Full.GlueStollSelmerGroup

@[expose] public section

/-! # Zywina's global φ-Selmer computation (lane 9 = blueprint §5 "Lane C")

Zywina, *Rank one elliptic curves and rank stability*, arXiv 2505.16960, §3.2–3.3,
Lemmas 3.2, 3.4, 3.5, 3.7, 3.10.

## The three classical inputs (exact statements, for lanes 11/12)

* `MultiquadraticFrobenius` / `RayClassSplitPrime`, together `FrobeniusAvailability`
  (Zywina's uses of Chebotarev: Lemmas 3.2 (third bullet), 3.4, 3.5).
* `WeakApproxSquareClasses` (weak approximation for square classes; Zywina (3.6), (3.10)).
* `QuadraticReciprocityK` (Hilbert reciprocity for `K`; Zywina's use of Neukirch IV.8.3 in Lemma 3.7).

## The global Selmer computation

`selmer_eq_of_data` is the global argument of Zywina's Lemma 3.10, for an arbitrary subgroup
`Sel ≤ Kˣ/Kˣ²` (instantiate with the φ_d-Selmer group of lane 8): the local facts it needs about
`Sel` are explicit hypotheses, each of which is one of Zywina's local inclusions
`Im δ_{d,v} ⊆ Λ_{d,v}` (Lemma 2.1(iii), 2.2(i),(ii), 3.6).
-/

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField

namespace ManinKP.ZywinaSelmer

/-! ## Local squares -/

section Local

variable {K : Type*} [Field K] [NumberField K]

/-- `x` is a square in the completion `K_p`. -/
def IsLocSq (p : HeightOneSpectrum (𝓞 K)) (x : K) : Prop :=
  IsSquare (algebraMap K (p.adicCompletion K) x)

/-- `x` is a square in the completion `K_w` at an infinite place (for real `w`: `w(x) ≥ 0`). -/
def IsInfSq (w : InfinitePlace K) (x : K) : Prop :=
  IsSquare (algebraMap K w.Completion x)

/-- The conic `a X² + b Y² = Z²` has a nontrivial point over `F`, i.e. the Hilbert symbol
`(a, b)_F` is `+1`. -/
def HilbertSolvable (F : Type*) [Field F] (a b : F) : Prop :=
  ∃ x y z : F, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ a * x ^ 2 + b * y ^ 2 = z ^ 2

end Local

/-! ## The three classical hypotheses -/

/-- **Chebotarev for multiquadratic extensions** (Zywina Lemmas 3.4, 3.5; Neukirch VII.13.4 +
Kummer theory). For nonzero `u₁, …, u_m ∈ K` and a sign pattern `ε ∈ (ℤ/2)^m` that is consistent
(it kills every product of the `uᵢ` that is a square in `K`, i.e. it is a character of
`⟨u₁,…,u_m⟩Kˣ²/Kˣ² ≅ Gal(K(√u₁,…,√u_m)/K)^∨`), there are infinitely many primes `p` (so one
outside any finite set `T`) with `uᵢ` a square in `K_p` exactly when `εᵢ = 0`. -/
def MultiquadraticFrobenius : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (m : ℕ) (u : Fin m → K) (ε : Fin m → ZMod 2),
    (∀ i, u i ≠ 0) →
    (∀ s : Finset (Fin m), IsSquare (∏ i ∈ s, u i) → ∑ i ∈ s, ε i = 0) →
    ∀ T : Finset (HeightOneSpectrum (𝓞 K)),
      ∃ p : HeightOneSpectrum (𝓞 K), p ∉ T ∧ ∀ i, (IsLocSq p (u i) ↔ ε i = 0)

/-- **Chebotarev in a ray class field** (Zywina Lemma 3.2, third bullet). For a finite set `T`
of primes and finitely many `u₁, …, u_m ∈ K`, there is a principal prime `p = (π) ∉ T` such that
`π` is a square in `K_q` for every `q ∈ T` and in `K_w` for every infinite `w`, and every `uᵢ` is a
square in `K_p`. (A prime splitting completely in the compositum of the ray class field of
modulus `∏_{q∈T} q^N · ∞` (`N` large, so that `1 + q^N` consists of squares) with
`K(√u₁,…,√u_m)`: it lies in the trivial ray class, so `p = (π)` with `π ≡ 1 mod q^N`
totally positive.) -/
def RayClassSplitPrime : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (T : Finset (HeightOneSpectrum (𝓞 K)))
    (m : ℕ) (u : Fin m → K),
    ∃ (π : 𝓞 K) (p : HeightOneSpectrum (𝓞 K)), p ∉ T ∧ p.asIdeal = Ideal.span {π} ∧
      (∀ q ∈ T, IsLocSq q (π : K)) ∧ (∀ w : InfinitePlace K, IsInfSq w (π : K)) ∧
      ∀ i, IsLocSq p (u i)

/-- **Frobenius availability** = Zywina's Chebotarev inputs Z5(c,d). -/
def FrobeniusAvailability : Prop :=
  MultiquadraticFrobenius ∧ RayClassSplitPrime

/-- **Weak approximation for square classes** (Zywina (3.6), (3.10); Neukirch II.3.4 + squares
are open in each `K_v^×`): `Kˣ → ∏_{v ∈ T ∪ S_∞} K_v^×/K_v^{×2}` is surjective. -/
def WeakApproxSquareClasses : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (T : Finset (HeightOneSpectrum (𝓞 K)))
    (t : ∀ p : HeightOneSpectrum (𝓞 K), (p.adicCompletion K)ˣ)
    (s : ∀ w : InfinitePlace K, (w.Completion)ˣ),
    ∃ x : K, x ≠ 0 ∧
      (∀ p ∈ T, IsSquare (algebraMap K (p.adicCompletion K) x * ((t p : p.adicCompletion K))⁻¹)) ∧
      ∀ w : InfinitePlace K, IsSquare (algebraMap K w.Completion x * ((s w : w.Completion))⁻¹)

/-- **Hilbert reciprocity for `K`** (Hilbert's product formula `∏_v (a,b)_v = 1`; Neukirch VI.8.1,
O'Meara 71:18). Equivalent, via the local symbols at odd primes, to the general quadratic
reciprocity law Neukirch IV.8.3 used in Zywina Lemma 3.7. For `a, b ∈ Kˣ` the set of places where
`aX² + bY² = Z²` has no nontrivial local point is finite of even cardinality. -/
def QuadraticReciprocityK : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (a b : K), a ≠ 0 → b ≠ 0 →
    ∃ (Sf : Finset (HeightOneSpectrum (𝓞 K))) (Si : Finset (InfinitePlace K)),
      (∀ p, p ∈ Sf ↔
        ¬ HilbertSolvable (p.adicCompletion K) (algebraMap K _ a) (algebraMap K _ b)) ∧
      (∀ w, w ∈ Si ↔ ¬ HilbertSolvable w.Completion (algebraMap K _ a) (algebraMap K _ b)) ∧
      Even (Sf.card + Si.card)

/-! ## Restriction of square classes to `K_p` -/

section Res

variable {K : Type*} [Field K] [NumberField K]

/-- Restriction `Kˣ/Kˣ² → K_pˣ/K_pˣ²` (Zywina's `ρ_p`; definitionally lane 8's `resM`). -/
noncomputable def locRes (p : HeightOneSpectrum (𝓞 K)) :
    Units.modPow K 2 →* Units.modPow (p.adicCompletion K) 2 :=
  Units.modPow.map (algebraMap K (p.adicCompletion K)).toMonoidHom 2

theorem locRes_mk_eq_one_iff (p : HeightOneSpectrum (𝓞 K)) (u : Kˣ) :
    locRes p (QuotientGroup.mk u) = 1 ↔ IsLocSq p (u : K) := by
  rw [locRes, Units.modPow.map_mk, Units.modPow.mk_eq_one_iff_isSquare]
  rfl

theorem zmod2_cases (x : Multiplicative (ZMod 2)) : x = 1 ∨ x = Multiplicative.ofAdd 1 := by
  have h : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases h (Multiplicative.toAdd x) with h | h
  · left; rw [← ofAdd_toAdd x, h]; rfl
  · right; rw [← ofAdd_toAdd x, h]

theorem modPow_two_mul_self (x : Units.modPow K 2) : x * x = 1 := by
  rw [← sq]; exact Units.modPow.pow_eq_one x

end Res

/-! ## The global argument of Zywina's Lemma 3.10 -/

section Core

variable {K : Type*} [Field K] [NumberField K]

/-- **Zywina, Lemma 3.10, global argument**, for an arbitrary subgroup `Sel ≤ Kˣ/Kˣ²`.

Dictionary (Zywina §3.3, `T = S₀ ∪ S₁ ∪ S₂`): `A = [a]` with `a O_{K,S} = q₁`, `g = [2a(a+b)]`
(the Kummer image of `(0,0) ∈ E'_d(K)`), `q₂` the prime of `a+b`, `P = [π₁]`. The hypotheses:
* `hSel` : every Selmer class has even valuation outside `T ∪ {q₁, q₂}` (Lemma 2.2(i),(ii) at
  the good primes and at `S₃ ∪ {q₃}`);
* `hA`, `hA₁`, `hA₂`, `hg₂` : the valuations of `a`, `a+b` mod 2 (from (3.13));
* `hT₀`, `hA₀`, `hSel₀` : Lemma 3.5 (`K(T,2)` is locally trivial at `p₀`), the `U_{p₀}` condition
  (`a` is not a square in `K_{p₀}`) and `Λ_{d,p₀} = 1`;
* `hkill` : Lemma 3.4 together with `Λ_{d,p} = 1` (`p ∈ S₃`);
* `hP` : Lemma 3.7 (`π₁` is not a square at `q₃`, while every Selmer class is). With `P = 1`
  it is trivial.
Conclusion: `Sel = {1, g}`. -/
theorem selmer_eq_of_data (T : Set (HeightOneSpectrum (𝓞 K)))
    (q₁ q₂ p₀ : HeightOneSpectrum (𝓞 K)) (hq₁ : q₁ ∉ T) (hq₂ : q₂ ∉ T)
    (Sel : Subgroup (Units.modPow K 2)) (A g P : Units.modPow K 2)
    (hSel : Sel ≤ selmerGroup (R := 𝓞 K) (K := K) (S := T ∪ {q₁, q₂}) (n := 2))
    (hA : A ∈ selmerGroup (R := 𝓞 K) (K := K) (S := T ∪ {q₁, q₂}) (n := 2))
    (hA₁ : q₁.valuationOfNeZeroMod 2 A = Multiplicative.ofAdd 1)
    (hA₂ : q₂.valuationOfNeZeroMod 2 A = 1)
    (hg : g ∈ Sel) (hg₂ : q₂.valuationOfNeZeroMod 2 g = Multiplicative.ofAdd 1)
    (hT₀ : ∀ τ ∈ selmerGroup (R := 𝓞 K) (K := K) (S := T) (n := 2), locRes p₀ τ = 1)
    (hA₀ : locRes p₀ A ≠ 1) (hSel₀ : ∀ σ ∈ Sel, locRes p₀ σ = 1)
    (hkill : ∀ τ ∈ selmerGroup (R := 𝓞 K) (K := K) (S := T) (n := 2), τ ∈ Sel → τ = 1 ∨ τ = P)
    (hP : P ∈ Sel → P = 1) :
    (Sel : Set (Units.modPow K 2)) = {1, g} := by
  classical
  have hnot : ∀ v, v ∉ T → v ≠ q₁ → v ≠ q₂ → v ∉ T ∪ {q₁, q₂} := by
    intro v hv h1 h2
    simp [hv, h1, h2]
  -- the key claim: a Selmer class with even valuation at `q₂` is trivial
  have key : ∀ σ ∈ Sel, q₂.valuationOfNeZeroMod 2 σ = 1 → σ = 1 := by
    intro σ hσ hσ₂
    have hσS := hSel hσ
    have hy : q₁.valuationOfNeZeroMod 2 σ = 1 := by
      by_contra hne
      have hy' := (zmod2_cases _).resolve_left hne
      have hτ : σ * A ∈ selmerGroup (R := 𝓞 K) (K := K) (S := T) (n := 2) := by
        refine fun v hv => ?_
        by_cases h1 : v = q₁
        · subst h1; rw [map_mul, hy', hA₁]; decide
        by_cases h2 : v = q₂
        · subst h2; rw [map_mul, hσ₂, hA₂, one_mul]
        · rw [map_mul, hσS v (hnot v hv h1 h2), hA v (hnot v hv h1 h2), one_mul]
      have h1 := hT₀ _ hτ
      rw [map_mul, hSel₀ σ hσ, one_mul] at h1
      exact hA₀ h1
    have hσT : σ ∈ selmerGroup (R := 𝓞 K) (K := K) (S := T) (n := 2) := by
      refine fun v hv => ?_
      by_cases h1 : v = q₁
      · subst h1; exact hy
      by_cases h2 : v = q₂
      · subst h2; exact hσ₂
      · exact hσS v (hnot v hv h1 h2)
    rcases hkill σ hσT hσ with h | h
    · exact h
    · subst h; exact hP hσ
  ext σ
  simp only [SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hσ
    by_cases h : q₂.valuationOfNeZeroMod 2 σ = 1
    · exact Or.inl (key σ hσ h)
    · right
      have h' := (zmod2_cases _).resolve_left h
      have h1 := key _ (Sel.mul_mem hσ hg) (by rw [map_mul, h', hg₂]; decide)
      calc σ = σ * g * g := by rw [mul_assoc, modPow_two_mul_self, mul_one]
        _ = g := by rw [h1, one_mul]
  · rintro (rfl | rfl)
    · exact Sel.one_mem
    · exact hg

/-- The `π₁`-variant of the hypothesis `hP` of `selmer_eq_of_data`, as Zywina discharges it:
every Selmer class is a square at `q₃` (Lemma 2.2(ii)) while `π₁` is not (Lemma 3.7). -/
theorem hP_of_q₃ (Sel : Subgroup (Units.modPow K 2)) (P : Units.modPow K 2)
    (q₃ : HeightOneSpectrum (𝓞 K)) (hSel₃ : ∀ σ ∈ Sel, locRes q₃ σ = 1)
    (hP₃ : locRes q₃ P ≠ 1) : P ∈ Sel → P = 1 :=
  fun h => absurd (hSel₃ P h) hP₃

end Core

/-! ## The auxiliary primes `p₀` (Lemma 3.5) and `S₃` (Lemma 3.4) from Frobenius availability -/

section Primes

variable {K : Type} [Field K] [NumberField K]

/-- **Zywina, Lemma 3.5** (for any finite group of square classes, e.g. `K(T,2)`): there is a
prime `p₀` outside any finite set at which every class of `H` is a local square. -/
theorem exists_prime_locRes_trivial (hF : MultiquadraticFrobenius)
    (H : Subgroup (Units.modPow K 2)) [Finite H] (F : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ p : HeightOneSpectrum (𝓞 K), p ∉ F ∧ ∀ τ ∈ H, locRes p τ = 1 := by
  classical
  haveI : Fintype H := Fintype.ofFinite H
  have hrep : ∀ h : H, ∃ u : Kˣ, (QuotientGroup.mk u : Units.modPow K 2) = h :=
    fun h => QuotientGroup.mk_surjective _
  choose rep hrep using hrep
  let e := Fintype.equivFin H
  obtain ⟨p, hpF, hpat⟩ := hF K (Fintype.card H) (fun i => ((rep (e.symm i) : Kˣ) : K))
    (fun _ => 0) (fun i => (rep (e.symm i)).ne_zero) (fun s _ => by simp) F
  refine ⟨p, hpF, fun τ hτ => ?_⟩
  have h1 := (hpat (e ⟨τ, hτ⟩)).2 rfl
  simp only [Equiv.symm_apply_apply] at h1
  rw [show τ = QuotientGroup.mk (rep ⟨τ, hτ⟩) from (hrep ⟨τ, hτ⟩).symm, locRes_mk_eq_one_iff]
  exact h1

/-- **Zywina, Lemma 3.4** (in the form needed for Lemma 3.10; no minimality of `|S₃|`): for a
finite group `H` of square classes and `π ∈ Kˣ` there is a finite set `S₃` of primes, avoiding any
finite set `F`, at which `π` is a local square, such that every class of `H` that is locally
trivial at all of `S₃` is `1` or `[π]`. -/
theorem exists_killing_primes (hF : MultiquadraticFrobenius)
    (H : Subgroup (Units.modPow K 2)) [Finite H] (π : Kˣ)
    (F : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ S₃ : Finset (HeightOneSpectrum (𝓞 K)), (∀ p ∈ S₃, p ∉ F) ∧
      (∀ p ∈ S₃, locRes p (QuotientGroup.mk π) = 1) ∧
      ∀ τ ∈ H, (∀ p ∈ S₃, locRes p τ = 1) → τ = 1 ∨ τ = QuotientGroup.mk π := by
  classical
  haveI : Fintype H := Fintype.ofFinite H
  let bad : H → Prop := fun h =>
    (h : Units.modPow K 2) ≠ 1 ∧ (h : Units.modPow K 2) ≠ QuotientGroup.mk π
  have hp : ∀ h : H, bad h → ∃ p : HeightOneSpectrum (𝓞 K), p ∉ F ∧
      locRes p (QuotientGroup.mk π) = 1 ∧ locRes p (h : Units.modPow K 2) ≠ 1 := by
    rintro ⟨h, hH⟩ hbad
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective h
    have hs4 : ∀ s : Finset (Fin 2), s = ∅ ∨ s = {0} ∨ s = {1} ∨ s = {0, 1} := by decide
    obtain ⟨p, hpF, hpat⟩ := hF K 2 ![(u : K), (π : K)] ![1, 0]
      (fun i => by fin_cases i <;> simp) (fun s hsq => by
        rcases hs4 s with rfl | rfl | rfl | rfl
        · simp
        · exfalso
          simp only [Finset.prod_singleton, Matrix.cons_val_zero] at hsq
          exact hbad.1 (Units.modPow.mk_eq_one_iff_isSquare.2 hsq)
        · simp
        · exfalso
          rw [Finset.prod_pair (by decide)] at hsq
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hsq
          have h1 : (QuotientGroup.mk (u * π) : Units.modPow K 2) = 1 :=
            Units.modPow.mk_eq_one_iff_isSquare.2 (by simpa using hsq)
          rw [QuotientGroup.mk_mul] at h1
          apply hbad.2
          calc (QuotientGroup.mk u : Units.modPow K 2)
              = QuotientGroup.mk u * (QuotientGroup.mk π * QuotientGroup.mk π) := by
                rw [modPow_two_mul_self, mul_one]
            _ = QuotientGroup.mk π := by rw [← mul_assoc, h1, one_mul]) F
    refine ⟨p, hpF, ?_, ?_⟩
    · rw [locRes_mk_eq_one_iff]
      simpa using (hpat 1).2 (by simp)
    · rw [Ne, locRes_mk_eq_one_iff]
      intro hsq
      have := (hpat 0).1 (by simpa using hsq)
      simp at this
  choose f hf using hp
  refine ⟨(Finset.univ : Finset {h : H // bad h}).image (fun x => f x.1 x.2), ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hp
    exact (hf x.1 x.2).1
  · intro p hp
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hp
    exact (hf x.1 x.2).2.1
  · intro τ hτ hloc
    by_contra hne
    push_neg at hne
    have hb : bad ⟨τ, hτ⟩ := hne
    exact (hf ⟨τ, hτ⟩ hb).2.2 (hloc _ (Finset.mem_image.2 ⟨⟨⟨τ, hτ⟩, hb⟩, Finset.mem_univ _, rfl⟩))

end Primes

/-! ## Zywina's Lemma 3.10 -/

section Main

variable {K : Type} [Field K] [NumberField K]

/-- **Zywina, Lemma 3.10: `Sel^{φ_d}(E'_d/K) = {1, 2a(a+b)}`**, from `MultiquadraticFrobenius`
alone.

For every finite set `T` of primes (Zywina's `S₀ ∪ S₁ ∪ S₂`) and every finite set `F` to avoid,
there are a prime `p₀` and a finite set `S₃` of primes, both outside `F` and chosen BEFORE `a, b`,
such that for every subgroup `Sel ≤ Kˣ/Kˣ²` and all classes `A = [a]`, `g = [2a(a+b)]` and primes
`q₁ = (a)`, `q₂ = (a+b)` (in `O_{K,S}`) satisfying the local conditions below, `Sel = {1, g}`.
The conditions are what lane 8's local images give for `Sel = Sel^{φ_d}(E'_d/K)`:
* `Sel ⊆ K(T ∪ {q₁, q₂}, 2)` (Lemma 2.2(i),(ii));
* `[a] ∈ K(T ∪ {q₁, q₂}, 2)`, `v_{q₁}(a)` odd, `v_{q₂}(a)` even; `[2a(a+b)] ∈ Sel` with
  `v_{q₂}(2a(a+b))` odd;
* `a` not a square in `K_{p₀}` and `Sel` locally trivial at `p₀` and at every `p ∈ S₃`
  (`U_p` with valuations `(0,0,1)`, Lemma 2.2(ii)).

Here `S₃` kills all of `K(T,2)`, so `π₁` is not needed (take `π₁ = 1`): neither reciprocity
(Lemma 3.7) nor the ray-class prime (Lemma 3.2) enters the Selmer computation. They enter only
through the cardinality bookkeeping of Lemma 3.9 (Cassels' ratio). -/
theorem phiSelmer_eq (hF : MultiquadraticFrobenius)
    (T F : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ (p₀ : HeightOneSpectrum (𝓞 K)) (S₃ : Finset (HeightOneSpectrum (𝓞 K))),
      p₀ ∉ F ∧ (∀ p ∈ S₃, p ∉ F) ∧
      ∀ (Sel : Subgroup (Units.modPow K 2)) (A g : Units.modPow K 2)
        (q₁ q₂ : HeightOneSpectrum (𝓞 K)), q₁ ∉ T → q₂ ∉ T →
        Sel ≤ selmerGroup (R := 𝓞 K) (K := K) (S := (↑T ∪ {q₁, q₂} : Set _)) (n := 2) →
        A ∈ selmerGroup (R := 𝓞 K) (K := K) (S := (↑T ∪ {q₁, q₂} : Set _)) (n := 2) →
        q₁.valuationOfNeZeroMod 2 A = Multiplicative.ofAdd 1 →
        q₂.valuationOfNeZeroMod 2 A = 1 →
        g ∈ Sel → q₂.valuationOfNeZeroMod 2 g = Multiplicative.ofAdd 1 →
        locRes p₀ A ≠ 1 → (∀ σ ∈ Sel, locRes p₀ σ = 1) →
        (∀ σ ∈ Sel, ∀ p ∈ S₃, locRes p σ = 1) →
        (Sel : Set (Units.modPow K 2)) = {1, g} := by
  classical
  haveI : Finite (selmerGroup (R := 𝓞 K) (K := K) (S := (↑T : Set _)) (n := 2)) :=
    finite_selmerGroup_of_numberField_stoll K _ 2 T.finite_toSet
  obtain ⟨p₀, hp₀F, hp₀⟩ := exists_prime_locRes_trivial hF
    (selmerGroup (R := 𝓞 K) (K := K) (S := (↑T : Set _)) (n := 2)) F
  obtain ⟨S₃, hS₃F, -, hS₃⟩ := exists_killing_primes hF
    (selmerGroup (R := 𝓞 K) (K := K) (S := (↑T : Set _)) (n := 2)) 1 F
  refine ⟨p₀, S₃, hp₀F, hS₃F, ?_⟩
  intro Sel A g q₁ q₂ hq₁ hq₂ hSel hA hA₁ hA₂ hg hg₂ hA₀ hSel₀ hSel₃
  refine selmer_eq_of_data (↑T) q₁ q₂ p₀ hq₁ hq₂ Sel A g 1 hSel hA hA₁ hA₂ hg hg₂ hp₀ hA₀ hSel₀
    (fun τ hτ hτS => ?_) (fun _ => rfl)
  rcases hS₃ τ hτ (hSel₃ τ hτS) with h | h
  · exact Or.inl h
  · exact Or.inl (h.trans (by simp))

end Main

end ManinKP.ZywinaSelmer

