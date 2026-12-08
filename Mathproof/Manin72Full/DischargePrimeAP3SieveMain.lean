module

public import Mathproof.Manin72Full.DischargePrimeAP3SieveNT
public import Mathproof.Manin72Full.DischargePrimeAP3SieveBox
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! # Lane P6: `SieveTripleLower` (the unweighted sieve count of T4)

`sieveTripleLower : SieveTripleLower`, exactly the statement of the P4f-2 T4 INTERFACE.

Route. Fix `M₀ = (6n)! · ∏_j N(I_j 𝔪c_j)` and work on `ι ⊕ ι` (pairs `(x, y)` in coordinates).
* Base condition (periodic mod `M₀²`): `x, y` in their classes and `x, y, x + 2y` prime to `M₀`
  relative to `I 0, I 1, I 2`; it has a solution by `exists_base_point` (local solvability).
* Sieve by the primes `p < Q`, `p ∤ M₀` (all `> 6n`): the event `E_p` is "one of `x, y, x + 2y`
  is a non-unit mod `p`", periodic mod `p`, of density `g(p) ≤ 3n/p` (`card_pattern_resBox_le`).
* Brun's pure sieve in the box (`sieve_box_lower`) with `L ≍ log log N`, the dyadic Mertens bound
  `Σ_{p<2^K} 1/p ≤ 4(1 + log K)` and `Q ≤ exp(√log N)` give the count
  `≥ c₀ N^{2n} (log N)^{-12n}`.
* Sifted pairs are `SieveAdm` (`primorial_good`).
No sorry, no new axioms, no native_decide.
-/

namespace ManinKP.PrimeAP3

open NumberField Module Finset

section Adm

variable {K : Type*} [Field K] [NumberField K]

/-- Sieve-admissible elements: in the class, and `(x) I⁻¹` coprime to `P(Q)`. -/
def SieveAdm (I 𝔮 : Ideal (𝓞 K)) (c : 𝓞 K) (Q : ℝ) (x : 𝓞 K) : Prop :=
  InClass I 𝔮 c x ∧
    Ideal.span {x} ⊔ Ideal.span {((primorialLt Q : ℕ) : 𝓞 K)} * I = I

/-- Prime to `M₀` relative to `I`, and a unit mod every `p < Q` with `p ∤ M₀`, gives
`(x) + P(Q) I = I`. -/
theorem primorial_good {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) {x : 𝓞 K} (hx : x ∈ I) {M0 : ℕ} {Q : ℝ}
    (hG : Ideal.span {x} ⊔ Ideal.span {((M0 : ℕ) : 𝓞 K)} * I = I)
    (hU : ∀ p : ℕ, p.Prime → (p : ℝ) < Q → ¬ p ∣ M0 →
      IsUnit (Ideal.Quotient.mk (Ideal.span {((p : ℤ) : 𝓞 K)}) x)) :
    Ideal.span {x} ⊔ Ideal.span {((primorialLt Q : ℕ) : 𝓞 K)} * I = I := by
  classical
  refine good_of_forall_not_mem hI hx fun 𝔭 hmax hle hxm => ?_
  have hP : ((primorialLt Q : ℕ) : 𝓞 K) ∈ 𝔭 := hle (Ideal.mem_span_singleton_self _)
  rw [primorialLt, Nat.cast_prod] at hP
  haveI := hmax.isPrime
  obtain ⟨p, hp, hp𝔭⟩ := Ideal.IsPrime.prod_mem_iff.1 hP
  rw [mem_filter] at hp
  by_cases hd : p ∣ M0
  · obtain ⟨t, ht⟩ := hd
    have hM : ((M0 : ℕ) : 𝓞 K) ∈ 𝔭 := by
      rw [ht, Nat.cast_mul]; exact Ideal.mul_mem_right _ _ hp𝔭
    exact not_mem_of_good hI hmax.ne_top ((Ideal.span_singleton_le_iff_mem _).2 hM) hG hxm
  · have hu := hU p hp.2.1 hp.2.2 hd
    have hq : ((p : ℤ) : 𝓞 K) ∈ 𝔭 := by rw [Int.cast_natCast]; exact hp𝔭
    exact not_mem_of_isUnit_mk hu hmax.ne_top hq (Ideal.mul_le_left hxm)

lemma inClass_congr_s {I 𝔮 : Ideal (𝓞 K)} {c x x' : 𝓞 K} (h : x - x' ∈ I * 𝔮) :
    InClass I 𝔮 c x ↔ InClass I 𝔮 c x' := by
  have hI : x - x' ∈ I := Ideal.mul_le_left h
  unfold InClass
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have : x' = x - (x - x') := by ring
      rw [this]; exact Ideal.sub_mem _ h1 hI
    · have : x' - c = (x - c) - (x - x') := by ring
      rw [this]; exact Ideal.sub_mem _ h2 h
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have : x = x' + (x - x') := by ring
      rw [this]; exact Ideal.add_mem _ h1 hI
    · have : x - c = (x' - c) + (x - x') := by ring
      rw [this]; exact Ideal.add_mem _ h2 h

end Adm

open Classical in
/-- **P4f-2 T4 INTERFACE**: the unweighted sieve count. -/
def SieveTripleLower : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℤ (𝓞 K)) (D 𝔪 : Ideal (𝓞 K)) (k : ℕ) (I 𝔪c : Fin 3 → Ideal (𝓞 K))
    (c : Fin 3 → 𝓞 K), D ≠ ⊥ → 𝔪 ≠ ⊥ →
    (∀ j, I j ≠ ⊥ ∧ D * 𝔪 ^ k ≤ I j ∧ 𝔪 ^ k * I j ≤ D) →
    (∀ j, 𝔪c j ≤ 𝔪 ∧ 𝔪 ^ k ≤ 𝔪c j) →
    (∀ j, c j ∈ I j ∧ IsGenerator (I j) (𝔪c j) (c j)) →
    (∀ x y : 𝓞 K, InClass (I 0) (𝔪c 0) (c 0) x → InClass (I 1) (𝔪c 1) (c 1) y →
      InClass (I 2) (𝔪c 2) (c 2) (x + 2 * y)) →
    ∀ (u v : ι → ℝ) (δ : ℝ), 0 < δ → ∃ c₀ C N₀ : ℝ, 0 < c₀ ∧ ∀ N : ℝ, N₀ ≤ N →
      ∀ Q : ℝ, 2 ≤ Q → Q ≤ Real.exp (Real.log N ^ ((1 : ℝ) / 2)) →
      c₀ * N ^ (2 * Fintype.card ι) * Real.log N ^ (-C) ≤
        ((((ibox (N • u) (δ * N)) ×ˢ (ibox (N • v) (δ * N))).filter
          fun p : (ι → ℤ) × (ι → ℤ) =>
          SieveAdm (I 0) (𝔪c 0) (c 0) Q (el b p.1) ∧
          SieveAdm (I 1) (𝔪c 1) (c 1) Q (el b p.2) ∧
          SieveAdm (I 2) (𝔪c 2) (c 2) Q (el b p.1 + 2 * el b p.2)).card : ℝ)

section Preds

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The base condition on `w = (x, y)` in coordinates. -/
def sBase (b : Basis ι ℤ (𝓞 K)) (I 𝔪c : Fin 3 → Ideal (𝓞 K)) (c : Fin 3 → 𝓞 K) (M0 : ℕ)
    (w : ι ⊕ ι → ℤ) : Prop :=
  InClass (I 0) (𝔪c 0) (c 0) (el b (lft w)) ∧ InClass (I 1) (𝔪c 1) (c 1) (el b (rgt w)) ∧
    Ideal.span {el b (lft w)} ⊔ Ideal.span {((M0 : ℕ) : 𝓞 K)} * I 0 = I 0 ∧
    Ideal.span {el b (rgt w)} ⊔ Ideal.span {((M0 : ℕ) : 𝓞 K)} * I 1 = I 1 ∧
    Ideal.span {el b (lft w) + 2 * el b (rgt w)} ⊔ Ideal.span {((M0 : ℕ) : 𝓞 K)} * I 2 = I 2

/-- The sieving event at `p`. -/
def sE (b : Basis ι ℤ (𝓞 K)) (p : ℕ) (w : ι ⊕ ι → ℤ) : Prop :=
  ¬ IsUnit (Ideal.Quotient.mk (Ideal.span {((p : ℤ) : 𝓞 K)}) (el b (lft w))) ∨
  ¬ IsUnit (Ideal.Quotient.mk (Ideal.span {((p : ℤ) : 𝓞 K)}) (el b (rgt w))) ∨
  ¬ IsUnit (Ideal.Quotient.mk (Ideal.span {((p : ℤ) : 𝓞 K)}) (el b (lft w) + 2 * el b (rgt w)))

lemma sBase_periodic (b : Basis ι ℤ (𝓞 K)) (I 𝔪c : Fin 3 → Ideal (𝓞 K)) (c : Fin 3 → 𝓞 K)
    (M0 Mb : ℕ) (hMbI : ∀ j, ((Mb : ℕ) : 𝓞 K) ∈ I j * 𝔪c j)
    (hMbG : ∀ j, ((Mb : ℕ) : 𝓞 K) ∈ Ideal.span {((M0 : ℕ) : 𝓞 K)} * I j) :
    PeriodicMod Mb (sBase b I 𝔪c c M0) := by
  intro w w' h
  have hl : ∀ i, lft w i ≡ lft w' i [ZMOD Mb] := fun i => h (Sum.inl i)
  have hr : ∀ i, rgt w i ≡ rgt w' i [ZMOD Mb] := fun i => h (Sum.inr i)
  have dz : el b (lft w) + 2 * el b (rgt w) - (el b (lft w') + 2 * el b (rgt w')) ∈
      Ideal.span {((M0 : ℕ) : 𝓞 K)} * I 2 := by
    have e : el b (lft w) + 2 * el b (rgt w) - (el b (lft w') + 2 * el b (rgt w')) =
        (el b (lft w) - el b (lft w')) + 2 * (el b (rgt w) - el b (rgt w')) := by ring
    rw [e]
    exact Ideal.add_mem _ (el_sub_mem b (hMbG 2) hl)
      (Ideal.mul_mem_left _ _ (el_sub_mem b (hMbG 2) hr))
  unfold sBase
  rw [inClass_congr_s (el_sub_mem b (hMbI 0) hl), inClass_congr_s (el_sub_mem b (hMbI 1) hr),
    span_sup_congr (el_sub_mem b (hMbG 0) hl), span_sup_congr (el_sub_mem b (hMbG 1) hr),
    span_sup_congr dz]

lemma sE_periodic (b : Basis ι ℤ (𝓞 K)) (p : ℕ) : PeriodicMod p (sE b p) := by
  intro w w' h
  have hl : ∀ i, lft w i ≡ lft w' i [ZMOD p] := fun i => h (Sum.inl i)
  have hr : ∀ i, rgt w i ≡ rgt w' i [ZMOD p] := fun i => h (Sum.inr i)
  have dx := el_sub_mem b (natCast_mem_span_p (K := K) p) hl
  have dy := el_sub_mem b (natCast_mem_span_p (K := K) p) hr
  have dz : el b (lft w) + 2 * el b (rgt w) - (el b (lft w') + 2 * el b (rgt w')) ∈
      Ideal.span {((p : ℤ) : 𝓞 K)} := by
    have e : el b (lft w) + 2 * el b (rgt w) - (el b (lft w') + 2 * el b (rgt w')) =
        (el b (lft w) - el b (lft w')) + 2 * (el b (rgt w) - el b (rgt w')) := by ring
    rw [e]
    exact Ideal.add_mem _ dx (Ideal.mul_mem_left _ _ dy)
  unfold sE
  rw [isUnit_mk_congr p dx, isUnit_mk_congr p dy, isUnit_mk_congr p dz]

end Preds

section Real

lemma box_len_le (x r : ℝ) : (((⌊x + r⌋ + 1 - ⌈x - r⌉ : ℤ)) : ℝ) ≤ 2 * r + 1 := by
  push_cast
  have := Int.floor_le (x + r)
  have := Int.le_ceil (x - r)
  linarith

lemma box_len_ge (x r : ℝ) : 2 * r - 1 ≤ (((⌊x + r⌋ + 1 - ⌈x - r⌉ : ℤ)) : ℝ) := by
  push_cast
  have := Int.lt_floor_add_one (x + r)
  have := Int.ceil_lt_add_one (x - r)
  linarith

/-- The Brun tail is at most half the main product once `L + 1 ≥ 2 e² S₁`. -/
lemma tail_small (Sg S1 : ℝ) (L n : ℕ) (h0 : 0 ≤ Sg) (h1 : Sg ≤ S1) (hS1 : 1 ≤ S1)
    (hL : 2 * Real.exp 2 * S1 ≤ (L : ℝ) + 1) :
    ∑ k ∈ Ioc L n, Sg ^ k / (k.factorial : ℝ) ≤ Real.exp (-2 * S1) / 2 := by
  set T : ℝ := ((L : ℝ) + 1) / 2 with hT
  have he2 : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  have hT0 : 0 < T := by rw [hT]; positivity
  have hTS : Real.exp 2 * S1 ≤ T := by rw [hT]; linarith
  have hST : Sg ≤ T := by nlinarith
  have h := tail_exp_le Sg T h0 hT0 hST L n
  have hq : Sg / T ≤ Real.exp (-2) := by
    rw [div_le_iff₀ hT0, Real.exp_neg]
    have : Sg ≤ S1 := h1
    have hpos : 0 < Real.exp 2 := Real.exp_pos 2
    rw [inv_mul_eq_div, le_div_iff₀ hpos]
    nlinarith
  have hq0 : 0 ≤ Sg / T := div_nonneg h0 hT0.le
  have h2 : (Sg / T) ^ (L + 1) ≤ Real.exp (-2) ^ (L + 1) := pow_le_pow_left₀ hq0 hq _
  rw [← Real.exp_nat_mul] at h2
  have h3 : (Sg / T) ^ (L + 1) * Real.exp T ≤ Real.exp (((L + 1 : ℕ) : ℝ) * -2 + T) := by
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
  have h4 : ((L + 1 : ℕ) : ℝ) * -2 + T ≤ -2 * S1 - Real.log 2 := by
    push_cast
    rw [hT]
    have hl2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    nlinarith
  calc _ ≤ _ := h
    _ ≤ _ := h3
    _ ≤ Real.exp (-2 * S1 - Real.log 2) := Real.exp_le_exp.2 h4
    _ = Real.exp (-2 * S1) / 2 := by
        rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2)]

lemma log_three_mul_le (t : ℝ) (ht : 1 ≤ t) : Real.log (3 * t) ≤ 4 * Real.sqrt t := by
  have h3t : 0 ≤ 3 * t := by linarith
  have hs : Real.log (3 * t) = 2 * Real.log (Real.sqrt (3 * t)) := by
    rw [Real.log_sqrt h3t]; ring
  have hpos : 0 < Real.sqrt (3 * t) := Real.sqrt_pos.2 (by linarith)
  have h1 := Real.log_le_sub_one_of_pos hpos
  have hsq : Real.sqrt (3 * t) = Real.sqrt 3 * Real.sqrt t := Real.sqrt_mul (by norm_num) t
  have h3 : Real.sqrt 3 ≤ 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  have hst : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
  rw [hs]
  nlinarith

end Real

set_option maxHeartbeats 10000000 in
open Classical in
/-- **P6: the unweighted sieve count** (P4f-2 T4 INTERFACE). -/
theorem sieveTripleLower : SieveTripleLower := by
  intro K _ _ ι _ _ b D 𝔪 k I 𝔪c c hD h𝔪 hI h𝔪c hc hcls u v δ hδ
  set n := Fintype.card ι with hn
  haveI : Nonempty ι := b.index_nonempty
  have hn1 : 1 ≤ n := Fintype.card_pos
  have hκ : Fintype.card (ι ⊕ ι) = 2 * n := by rw [Fintype.card_sum, hn]; ring
  -- the fixed modulus
  have h𝔪c0 : ∀ j, 𝔪c j ≠ ⊥ := by
    intro j h0
    have h1 : 𝔪 ^ k ≤ ⊥ := h0 ▸ (h𝔪c j).2
    rw [le_bot_iff, ← Ideal.zero_eq_bot] at h1
    exact h𝔪 (by rw [← Ideal.zero_eq_bot]; exact (pow_eq_zero_iff'.1 h1).1)
  have hIm : ∀ j, I j * 𝔪c j ≠ ⊥ := fun j => by
    rw [← Ideal.zero_eq_bot]
    exact mul_ne_zero (ne_zero_of_ne_bot' (hI j).1) (ne_zero_of_ne_bot' (h𝔪c0 j))
  set M0 : ℕ := (6 * n).factorial * ∏ j : Fin 3, Ideal.absNorm (I j * 𝔪c j) with hM0def
  have hM0 : 0 < M0 := Nat.mul_pos (Nat.factorial_pos _)
    (prod_pos fun j _ => Nat.pos_of_ne_zero fun h => hIm j (Ideal.absNorm_eq_zero_iff.1 h))
  have hdvdM0 : ∀ j, Ideal.absNorm (I j * 𝔪c j) ∣ M0 := fun j =>
    Dvd.dvd.mul_left (dvd_prod_of_mem _ (mem_univ j)) _
  have hdvdI : ∀ j, Ideal.absNorm (I j) ∣ M0 := fun j =>
    (Dvd.intro _ (map_mul Ideal.absNorm (I j) (𝔪c j)).symm).trans (hdvdM0 j)
  have hsmall : ∀ p : ℕ, p.Prime → p ≤ 6 * n → p ∣ M0 := fun p hp hle =>
    Dvd.dvd.mul_right (Nat.dvd_factorial hp.pos hle) _
  set Mb : ℕ := M0 * M0 with hMbdef
  have hMb : 0 < Mb := Nat.mul_pos hM0 hM0
  have hMbI : ∀ j, ((Mb : ℕ) : 𝓞 K) ∈ I j * 𝔪c j := by
    intro j
    obtain ⟨t, ht⟩ := Dvd.dvd.mul_right (hdvdM0 j) M0
    rw [hMbdef, ht, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)
  have hM0I : ∀ j, ((M0 : ℕ) : 𝓞 K) ∈ I j := by
    intro j
    obtain ⟨t, ht⟩ := hdvdI j
    rw [ht, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)
  have hMbG : ∀ j, ((Mb : ℕ) : 𝓞 K) ∈ Ideal.span {((M0 : ℕ) : 𝓞 K)} * I j := by
    intro j
    rw [show ((Mb : ℕ) : 𝓞 K) = ((M0 : ℕ) : 𝓞 K) * ((M0 : ℕ) : 𝓞 K) from by rw [hMbdef]; exact Nat.cast_mul M0 M0]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (hM0I j)
  have hBper := sBase_periodic b I 𝔪c c M0 Mb hMbI hMbG
  -- a base point (local solvability)
  have hM0K : ((M0 : ℕ) : 𝓞 K) ≠ 0 := by exact_mod_cast hM0.ne'
  obtain ⟨x0, y0, hx0, hy0, hgx, hgy, hgz⟩ :=
    exists_base_point (M := ((M0 : ℕ) : 𝓞 K)) hM0K hD h𝔪 hI h𝔪c hc hcls
  have hres0 : 1 ≤ ((resBox (κ := ι ⊕ ι) Mb).filter (sBase b I 𝔪c c M0)).card := by
    set w0 : ι ⊕ ι → ℤ := Sum.elim (b.equivFun x0) (b.equivFun y0) with hw0
    have ex : el b (lft w0) = x0 := by
      exact b.equivFun.symm_apply_apply x0
    have ey : el b (rgt w0) = y0 := by
      exact b.equivFun.symm_apply_apply y0
    have hb0 : sBase b I 𝔪c c M0 w0 := by
      unfold sBase
      rw [ex, ey]
      exact ⟨hx0, hy0, hgx, hgy, hgz⟩
    have hb1 : sBase b I 𝔪c c M0 (fun j => w0 j % (Mb : ℤ)) :=
      (hBper _ _ fun j => (Int.mod_modEq (w0 j) Mb).symm).1 hb0
    exact card_pos.2 ⟨_, mem_filter.2 ⟨emod_mem_resBox Mb hMb _, hb1⟩⟩
  -- constants
  set d : ℕ := 2 * n with hd
  set c1 : ℝ := δ ^ d / (Mb : ℝ) ^ d * Real.exp (-(24 * n : ℝ)) / (3 : ℝ) ^ (24 * n) / 2
    with hc1
  have hc1pos : 0 < c1 := by
    have : (0 : ℝ) < Mb := by exact_mod_cast hMb
    rw [hc1]; positivity
  set c0 : ℝ := c1 / 2 with hc0
  have hc0pos : 0 < c0 := by rw [hc0]; positivity
  set C3 : ℝ := d * (2 * δ + 2) ^ (d - 1) * 2 ^ (12 * n + 1) * ((12 * n + 1).factorial : ℝ) / c0
    with hC3
  have hC3pos : 0 ≤ C3 := by rw [hC3]; positivity
  set t0 : ℝ := max (max 1 ((16000 * n : ℝ) ^ 2))
    (max (2 * Real.sqrt (Real.log Mb)) (Real.sqrt C3)) with ht0
  set N0 : ℝ := max (Real.exp (t0 ^ 2)) (1 / δ) with hN0
  refine ⟨c0, ((12 * n : ℕ) : ℝ), N0, hc0pos, fun N hN Q hQ2 hQ => ?_⟩
  -- the scale `t = √(log N)`
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) ≤ Real.exp (t0 ^ 2) := Real.one_le_exp (sq_nonneg _)
    exact this.trans ((le_max_left _ _).trans hN)
  have hNpos : 0 < N := by linarith
  have hδN : 1 ≤ δ * N := by
    have h1 : 1 / δ ≤ N := (le_max_right _ _).trans hN
    rw [div_le_iff₀ hδ] at h1; linarith
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN1
  set t : ℝ := Real.sqrt (Real.log N) with htdef
  have htN : Real.log N ^ ((1 : ℝ) / 2) = t := by rw [htdef, Real.sqrt_eq_rpow]
  rw [htN] at hQ
  have ht0pos : 0 ≤ t0 := (zero_le_one.trans (le_max_left _ _)).trans (le_max_left _ _)
  have htt0 : t0 ≤ t := by
    rw [htdef]
    refine Real.le_sqrt_of_sq_le ?_
    have : Real.exp (t0 ^ 2) ≤ N := (le_max_left _ _).trans hN
    have h2 := Real.log_le_log (Real.exp_pos _) this
    rwa [Real.log_exp] at h2
  have ht1 : 1 ≤ t := ((le_max_left _ _).trans (le_max_left _ _)).trans htt0
  have htpos : 0 < t := by linarith
  have htsq : t ^ 2 = Real.log N := Real.sq_sqrt hlogN
  have hNexp : N = Real.exp (t ^ 2) := by rw [htsq, Real.exp_log hNpos]
  set s : ℝ := Real.exp (t ^ 2 / 2) with hs
  have hss : s * s = N := by rw [hs, ← Real.exp_add, hNexp]; ring_nf
  have hs1 : 1 ≤ s := Real.one_le_exp (by positivity)
  have hsN : s ≤ N := by nlinarith
  -- the dyadic scale `K`
  have hlog2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hlog2' : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  set K : ℕ := ⌈t / Real.log 2⌉₊ with hK
  have hK1 : 1 ≤ K := Nat.one_le_iff_ne_zero.2 (by
    rw [hK]; exact (Nat.ceil_pos.2 (div_pos htpos (by linarith))).ne')
  have hKt : (K : ℝ) ≤ 3 * t := by
    have h1 : (K : ℝ) < t / Real.log 2 + 1 :=
      Nat.ceil_lt_add_one (div_nonneg htpos.le (by linarith : (0 : ℝ) ≤ Real.log 2))
    have h2 : t / Real.log 2 ≤ 2 * t := by rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have hQK : Q ≤ (2 : ℝ) ^ K := by
    refine hQ.trans ?_
    have h1 : t / Real.log 2 ≤ K := Nat.le_ceil _
    rw [div_le_iff₀ (by linarith)] at h1
    calc Real.exp t ≤ Real.exp (K * Real.log 2) := Real.exp_le_exp.2 h1
      _ = (2 : ℝ) ^ K := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  set S1 : ℝ := 12 * n * (1 + Real.log K) with hS1
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg (by exact_mod_cast hK1)
  have hS1ge : 1 ≤ S1 := by
    rw [hS1]; have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    nlinarith
  have hS1le : S1 ≤ 60 * n * Real.sqrt t := by
    have h1 : Real.log K ≤ Real.log (3 * t) :=
      Real.log_le_log (by exact_mod_cast hK1) hKt
    have h2 := log_three_mul_le t ht1
    have h3 : 1 ≤ Real.sqrt t := by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt ht1
    have : (0 : ℝ) ≤ n := by positivity
    have h5 : 1 + Real.log K ≤ 5 * Real.sqrt t := by linarith
    calc S1 = 12 * n * (1 + Real.log K) := hS1
      _ ≤ 12 * n * (5 * Real.sqrt t) := mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = 60 * n * Real.sqrt t := by ring
  -- the truncation level
  set L : ℕ := 2 * ⌈Real.exp 2 * S1⌉₊ + 1 with hLdef
  have hLodd : Odd L := ⟨_, rfl⟩
  have hL1 : 2 * Real.exp 2 * S1 ≤ (L : ℝ) + 1 := by
    have := Nat.le_ceil (Real.exp 2 * S1)
    rw [hLdef]; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]; linarith
  have he2 : Real.exp 2 < 8 := by
    have := Real.exp_one_lt_d9
    have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h2]; nlinarith [Real.exp_pos 1]
  have hL2 : (L : ℝ) ≤ 1000 * n * Real.sqrt t := by
    have hS0 : 0 ≤ S1 := by linarith
    have h1 : (⌈Real.exp 2 * S1⌉₊ : ℝ) < Real.exp 2 * S1 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h3 : 1 ≤ Real.sqrt t := by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt ht1
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have h4 : Real.exp 2 * S1 ≤ 8 * S1 := mul_le_mul_of_nonneg_right he2.le hS0
    have h5 : (1 : ℝ) ≤ n * Real.sqrt t := by nlinarith
    have hLc : (L : ℝ) = 2 * (⌈Real.exp 2 * S1⌉₊ : ℝ) + 1 := by rw [hLdef]; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    rw [hLc]
    nlinarith
  -- `E1`: `M_b B^{2L} ≤ √N`
  set B : ℝ := 2 * Real.exp t with hBdef
  have hB1 : 1 ≤ B := by rw [hBdef]; nlinarith [Real.one_le_exp htpos.le]
  have hQB : Q ≤ B := by rw [hBdef]; nlinarith [Real.exp_pos t]
  have hE1 : (Mb : ℝ) * B ^ (2 * L) ≤ s := by
    have hMbpos : (0 : ℝ) < Mb := by exact_mod_cast hMb
    have hB : B ^ (2 * L) = Real.exp (((2 * L : ℕ) : ℝ) * (Real.log 2 + t)) := by
      rw [Real.exp_nat_mul, Real.exp_add, Real.exp_log (by norm_num), hBdef]
    rw [hB, hs, ← Real.exp_log hMbpos, ← Real.exp_add, Real.exp_le_exp]
    have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt htpos.le
    have hsqt : (16000 * n : ℝ) ≤ Real.sqrt t := by
      have : (16000 * n : ℝ) ^ 2 ≤ t := ((le_max_right _ _).trans (le_max_left _ _)).trans htt0
      calc (16000 * n : ℝ) = Real.sqrt ((16000 * n : ℝ) ^ 2) := by
            rw [Real.sqrt_sq (by positivity)]
        _ ≤ Real.sqrt t := Real.sqrt_le_sqrt this
    have hlogMb : 4 * Real.log Mb ≤ t ^ 2 := by
      have h0 : 0 ≤ Real.log Mb := Real.log_nonneg (by exact_mod_cast hMb)
      have h1 : 2 * Real.sqrt (Real.log Mb) ≤ t :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans htt0
      have h2 := Real.sq_sqrt h0
      nlinarith [Real.sqrt_nonneg (Real.log Mb)]
    have hlt : Real.log 2 + t ≤ 2 * t := by linarith
    have hn0 : (0 : ℝ) ≤ n := by positivity
    have hL0 : (0 : ℝ) ≤ L := by positivity
    push_cast
    have h1 : 2 * (L : ℝ) * (Real.log 2 + t) ≤ 2 * (1000 * n * Real.sqrt t) * (2 * t) := by
      have : 0 ≤ Real.log 2 + t := by linarith
      have := mul_le_mul hL2 hlt this (by positivity)
      nlinarith
    have h2 : 2 * (1000 * n * Real.sqrt t) * (2 * t) ≤ t ^ 2 / 4 := by
      have : 4000 * n * Real.sqrt t * t ≤ Real.sqrt t * Real.sqrt t * t / 4 := by
        have hst : 0 ≤ Real.sqrt t * t := by positivity
        nlinarith
      rw [hsq] at this
      nlinarith
    nlinarith
  -- the sieve setup
  set P : Finset ℕ := ((range ⌈Q⌉₊).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < Q)).filter
    (fun p : ℕ => ¬ p ∣ M0) with hPdef
  have hPmem : ∀ p ∈ P, p.Prime ∧ (p : ℝ) < Q ∧ ¬ p ∣ M0 := by
    intro p hp
    rw [hPdef, mem_filter, mem_filter] at hp
    exact ⟨hp.1.2.1, hp.1.2.2, hp.2⟩
  have hP : ∀ p ∈ P, p.Prime ∧ Nat.Coprime Mb p := by
    intro p hp
    obtain ⟨h1, -, h3⟩ := hPmem p hp
    have : Nat.Coprime M0 p := ((Nat.Prime.coprime_iff_not_dvd h1).2 h3).symm
    exact ⟨h1, Nat.coprime_mul_iff_left.2 ⟨this, this⟩⟩
  have hPbig : ∀ p ∈ P, 6 * n < p := by
    intro p hp
    obtain ⟨h1, -, h3⟩ := hPmem p hp
    by_contra h
    exact h3 (hsmall p h1 (not_lt.1 h))
  set a : ι ⊕ ι → ℤ := Sum.elim (lowB (N • u) (δ * N)) (lowB (N • v) (δ * N)) with ha
  set c' : ι ⊕ ι → ℤ := Sum.elim (upB (N • u) (δ * N)) (upB (N • v) (δ * N)) with hc'
  have hlen : ∀ i, 2 * (δ * N) - 1 ≤ ((c' i - a i : ℤ) : ℝ) ∧
      ((c' i - a i : ℤ) : ℝ) ≤ 2 * (δ * N) + 1 := by
    intro i
    cases i with
    | inl j =>
      simp only [ha, hc', Sum.elim_inl, lowB, upB]
      exact ⟨box_len_ge _ _, box_len_le _ _⟩
    | inr j =>
      simp only [ha, hc', Sum.elim_inr, lowB, upB]
      exact ⟨box_len_ge _ _, box_len_le _ _⟩
  have hac : ∀ i, a i ≤ c' i := by
    intro i
    have h := (hlen i).1
    have : (0 : ℝ) < ((c' i - a i : ℤ) : ℝ) + 1 := by linarith
    have h2' : ((-1 : ℤ) : ℝ) < ((c' i - a i : ℤ) : ℝ) := by
      rw [Int.cast_neg, Int.cast_one]; linarith
    have h2 : (-1 : ℤ) < c' i - a i := Int.cast_lt.1 h2'
    omega
  set Λ : ℝ := Mb * B ^ L with hΛdef
  have hΛ : ∀ U ∈ P.powerset, U.card ≤ L → ((Mb * ∏ p ∈ U, p : ℕ) : ℝ) ≤ Λ := by
    intro U hU hUL
    push_cast
    rw [hΛdef]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ∏ p ∈ U, (p : ℝ) ≤ ∏ _p ∈ U, B := prod_le_prod₀ (fun _ _ => by positivity)
          (fun p hp => ((hPmem p (mem_powerset.1 hU hp)).2.1.le).trans hQB)
      _ = B ^ U.card := prod_const _
      _ ≤ B ^ L := pow_le_pow_right₀ hB1 hUL
  set g : ℕ → ℝ := fun p => (((resBox (κ := ι ⊕ ι) p).filter (sE b p)).card : ℝ) /
    (p : ℝ) ^ Fintype.card (ι ⊕ ι) with hgdef
  set X : ℝ := (((resBox (κ := ι ⊕ ι) Mb).filter (sBase b I 𝔪c c M0)).card : ℝ) /
    (Mb : ℝ) ^ Fintype.card (ι ⊕ ι) * ∏ i, ((c' i - a i : ℤ) : ℝ) with hXdef
  have hsieve := sieve_box_lower (by rw [hκ]; omega) Mb hMb (sBase b I 𝔪c c M0) hBper
    (fun p => sE b p) (fun p => sE_periodic b p) P hP a c' hac (2 * (δ * N) + 1)
    (fun i => (hlen i).2) L hLodd Λ hΛ X rfl g (fun p => rfl)
  -- local densities
  have hg0 : ∀ p ∈ P, 0 ≤ g p := fun p _ =>
    div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)
  have hg3 : ∀ p ∈ P, g p ≤ 3 * n * (1 / (p : ℝ)) := by
    intro p hp
    have hpp := (hPmem p hp).1
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hc : ((resBox (κ := ι ⊕ ι) p).filter (sE b p)).card ≤
        3 * (n * p ^ (n - 1)) * p ^ n := by
      have := card_pattern_resBox_le b p hpp
      convert this using 2
      exact Finset.filter_congr fun w _ => Iff.rfl
    have hc': (((resBox (κ := ι ⊕ ι) p).filter (sE b p)).card : ℝ) ≤
        3 * (n * (p : ℝ) ^ (n - 1)) * (p : ℝ) ^ n := by
      exact_mod_cast hc
    show (((resBox (κ := ι ⊕ ι) p).filter (sE b p)).card : ℝ) /
      (p : ℝ) ^ Fintype.card (ι ⊕ ι) ≤ 3 * n * (1 / (p : ℝ))
    rw [hκ, div_le_iff₀ (by positivity)]
    have hpow : (p : ℝ) ^ d = (p : ℝ) ^ (n - 1) * (p : ℝ) ^ n * p := by
      rw [← pow_add, ← pow_succ, hd]; congr 1; omega
    rw [hpow]
    have e : 3 * (n : ℝ) * (1 / (p : ℝ)) * ((p : ℝ) ^ (n - 1) * (p : ℝ) ^ n * p) =
        3 * (n * (p : ℝ) ^ (n - 1)) * (p : ℝ) ^ n := by
      field_simp
    rw [e]
    exact hc'
  have hghalf : ∀ p ∈ P, 0 ≤ g p ∧ g p ≤ 1 / 2 := by
    intro p hp
    refine ⟨hg0 p hp, (hg3 p hp).trans ?_⟩
    have h6 : (6 * n : ℝ) < p := by exact_mod_cast hPbig p hp
    have hp0 : (0 : ℝ) < p := by linarith [show (0 : ℝ) ≤ 6 * n by positivity]
    rw [mul_one_div, div_le_iff₀ hp0]
    linarith
  have hSgm : ∑ p ∈ P, g p ≤ S1 := by
    calc ∑ p ∈ P, g p ≤ ∑ p ∈ P, 3 * n * (1 / (p : ℝ)) := sum_le_sum hg3
      _ = 3 * n * ∑ p ∈ P, (1 / (p : ℝ)) := by rw [mul_sum]
      _ ≤ 3 * n * ∑ p ∈ (range (2 ^ K)).filter Nat.Prime, (1 / (p : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ?_ ?_) (by positivity)
          · intro p hp
            obtain ⟨h1, h2, -⟩ := hPmem p hp
            refine mem_filter.2 ⟨mem_range.2 ?_, h1⟩
            have : (p : ℝ) < (2 : ℝ) ^ K := h2.trans_le hQK
            exact_mod_cast this
          · intro _ _ _; positivity
      _ ≤ 3 * n * (4 * (1 + Real.log K)) :=
          mul_le_mul_of_nonneg_left (sum_inv_primes_lt_two_pow K) (by positivity)
      _ = S1 := by rw [hS1]; ring
  have hSgm0 : 0 ≤ ∑ p ∈ P, g p := sum_nonneg hg0
  have hprod : Real.exp (-2 * S1) ≤ ∏ p ∈ P, (1 - g p) :=
    (Real.exp_le_exp.2 (by linarith)).trans (exp_neg_le_prod_one_sub P g hghalf)
  have htail : (∑ U ∈ P.powerset, if L < U.card then ∏ p ∈ U, g p else 0) ≤
      Real.exp (-2 * S1) / 2 :=
    (tail_le g P hg0 L).trans (tail_small _ S1 L P.card hSgm0 hSgm hS1ge hL1)
  have hUcard : ((P.powerset.filter (fun U => U.card ≤ L)).card : ℝ) ≤ B ^ L := by
    have h1 := card_powerset_card_le P L
    have h2 : (P.card : ℝ) + 1 ≤ B := by
      have hPc : P.card ≤ ⌈Q⌉₊ := by
        rw [hPdef]
        exact (card_filter_le _ _).trans ((card_filter_le _ _).trans (card_range _).le)
      have hc : (⌈Q⌉₊ : ℝ) < Q + 1 := Nat.ceil_lt_add_one (by linarith)
      have : (P.card : ℝ) ≤ ⌈Q⌉₊ := by exact_mod_cast hPc
      rw [hBdef]
      have : Q ≤ Real.exp t := hQ
      linarith
    calc ((P.powerset.filter (fun U => U.card ≤ L)).card : ℝ) ≤ ((P.card + 1) ^ L : ℕ) := by
          exact_mod_cast h1
      _ = ((P.card : ℝ) + 1) ^ L := by push_cast; ring
      _ ≤ B ^ L := pow_le_pow_left₀ (by linarith [(Nat.cast_nonneg P.card : (0 : ℝ) ≤ P.card)]) h2 _
  -- the main term
  have hX : (δ * N) ^ d / (Mb : ℝ) ^ d ≤ X := by
    rw [hXdef, hκ]
    have hMbpos : (0 : ℝ) < (Mb : ℝ) ^ d := by positivity
    have hr : (1 : ℝ) ≤ ((resBox (κ := ι ⊕ ι) Mb).filter (sBase b I 𝔪c c M0)).card := by
      exact_mod_cast hres0
    have hpr : (δ * N) ^ d ≤ ∏ i, ((c' i - a i : ℤ) : ℝ) := by
      calc (δ * N) ^ d = ∏ _i : ι ⊕ ι, (δ * N) := by rw [prod_const, card_univ, hκ]
        _ ≤ _ := prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => by linarith [(hlen i).1])
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hMbpos]
    have h0 : 0 ≤ ∏ i, ((c' i - a i : ℤ) : ℝ) := le_trans (by positivity) hpr
    calc (δ * N) ^ d ≤ ∏ i, ((c' i - a i : ℤ) : ℝ) := hpr
      _ = 1 * ∏ i, ((c' i - a i : ℤ) : ℝ) := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hr h0
  have hS1exp : Real.exp (-(24 * n : ℝ)) / ((3 : ℝ) ^ (24 * n) * t ^ (24 * n)) ≤
      Real.exp (-2 * S1) := by
    have hKpos : (0 : ℝ) < K := by exact_mod_cast hK1
    have hKp : Real.exp (((24 * n : ℕ) : ℝ) * Real.log K) = (K : ℝ) ^ (24 * n) := by
      rw [Real.exp_nat_mul, Real.exp_log hKpos]
    have e : Real.exp (-2 * S1) = Real.exp (-(24 * n : ℝ)) / (K : ℝ) ^ (24 * n) := by
      rw [← hKp, ← Real.exp_sub]
      congr 1
      rw [hS1]; push_cast; ring
    rw [e]
    refine div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hKt _
  -- assemble
  have hcountκ := hsieve
  rw [hκ] at hcountκ
  have hmainlow : c1 * N ^ d / t ^ (24 * n) ≤ X * (Real.exp (-2 * S1) / 2) := by
    have hX0 : 0 ≤ (δ * N) ^ d / (Mb : ℝ) ^ d := by positivity
    calc c1 * N ^ d / t ^ (24 * n) =
        (δ * N) ^ d / (Mb : ℝ) ^ d *
          (Real.exp (-(24 * n : ℝ)) / ((3 : ℝ) ^ (24 * n) * t ^ (24 * n)) / 2) := by
          rw [hc1]; field_simp; ring
      _ ≤ X * (Real.exp (-2 * S1) / 2) := by
          apply mul_le_mul hX _ (by positivity) (by linarith)
          linarith
  have herr : ((P.powerset.filter (fun U => U.card ≤ L)).card : ℝ) *
      ((d : ℕ) * Λ * (2 * (δ * N) + 1 + Λ) ^ (d - 1)) ≤
      d * s * ((2 * δ + 2) * N) ^ (d - 1) := by
    have hΛs : Λ * B ^ L ≤ s := by
      rw [hΛdef]
      calc (Mb : ℝ) * B ^ L * B ^ L = Mb * B ^ (2 * L) := by ring
        _ ≤ s := hE1
    have hΛN : Λ ≤ N := by
      have : Λ ≤ Λ * B ^ L := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hB1)
      linarith
    have hbr : 2 * (δ * N) + 1 + Λ ≤ (2 * δ + 2) * N := by nlinarith
    have hB0 : 0 < B := by linarith
    have hΛ0 : 0 ≤ Λ := by
      rw [hΛdef]; exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hB0.le _)
    have hδN0 : 0 ≤ δ * N := by linarith
    have hbr0 : 0 ≤ 2 * (δ * N) + 1 + Λ := by linarith
    calc ((P.powerset.filter (fun U => U.card ≤ L)).card : ℝ) *
          ((d : ℕ) * Λ * (2 * (δ * N) + 1 + Λ) ^ (d - 1))
        ≤ B ^ L * ((d : ℕ) * Λ * ((2 * δ + 2) * N) ^ (d - 1)) := by
          apply mul_le_mul hUcard _ (by positivity) (by positivity)
          gcongr
      _ = d * (Λ * B ^ L) * ((2 * δ + 2) * N) ^ (d - 1) := by push_cast; ring
      _ ≤ d * s * ((2 * δ + 2) * N) ^ (d - 1) := by gcongr
  have hE2 : d * (2 * δ + 2) ^ (d - 1) * t ^ (24 * n) ≤ c0 * s := by
    have hm := Real.pow_div_factorial_le_exp (t ^ 2 / 2)
      (show (0 : ℝ) ≤ t ^ 2 / 2 by positivity) (12 * n + 1)
    rw [← hs] at hm
    have htC : C3 ≤ t ^ 2 := by
      have h1 : Real.sqrt C3 ≤ t := ((le_max_right _ _).trans (le_max_right _ _)).trans htt0
      have := Real.sq_sqrt hC3pos
      calc C3 = Real.sqrt C3 ^ 2 := this.symm
        _ ≤ t ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    have hf : (0 : ℝ) < ((12 * n + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have e : (t ^ 2 / 2) ^ (12 * n + 1) = t ^ (24 * n) * t ^ 2 / 2 ^ (12 * n + 1) := by
      rw [div_pow, ← pow_mul, show 2 * (12 * n + 1) = 24 * n + 2 by ring, pow_add]
    rw [e] at hm
    have h2 : (0 : ℝ) < 2 ^ (12 * n + 1) := by positivity
    have ht24 : 0 ≤ t ^ (24 * n) := by positivity
    rw [hC3, div_le_iff₀ hc0pos] at htC
    rw [div_div, div_le_iff₀ (by positivity)] at hm
    have key : (d * (2 * δ + 2) ^ (d - 1) * t ^ (24 * n)) *
        (2 ^ (12 * n + 1) * ((12 * n + 1).factorial : ℝ)) ≤
        (c0 * s) * (2 ^ (12 * n + 1) * ((12 * n + 1).factorial : ℝ)) := by
      have h3 := mul_le_mul_of_nonneg_left htC ht24
      have h4 := mul_le_mul_of_nonneg_left hm hc0pos.le
      calc (d * (2 * δ + 2) ^ (d - 1) * t ^ (24 * n)) *
            (2 ^ (12 * n + 1) * ((12 * n + 1).factorial : ℝ)) =
            t ^ (24 * n) * (d * (2 * δ + 2) ^ (d - 1) * 2 ^ (12 * n + 1) *
              ((12 * n + 1).factorial : ℝ)) := by ring
        _ ≤ t ^ (24 * n) * (t ^ 2 * c0) := h3
        _ = c0 * (t ^ (24 * n) * t ^ 2) := by ring
        _ ≤ c0 * (s * (2 ^ (12 * n + 1) * ((12 * n + 1).factorial : ℝ))) := h4
        _ = (c0 * s) * (2 ^ (12 * n + 1) * ((12 * n + 1).factorial : ℝ)) := by ring
    exact le_of_mul_le_mul_right key (by positivity)
  -- the κ-count lower bound
  have hfinal : c0 * N ^ d / t ^ (24 * n) ≤
      (((Fintype.piFinset fun i => Finset.Ico (a i) (c' i)).filter
        (fun w => sBase b I 𝔪c c M0 w ∧ ∀ p ∈ P, ¬ sE b p w)).card : ℝ) := by
    refine le_trans ?_ hcountκ
    have hX0 : 0 ≤ X := le_trans (by positivity) hX
    have hmain : X * (Real.exp (-2 * S1) / 2) ≤
        X * ∏ p ∈ P, (1 - g p) - X * (∑ U ∈ P.powerset, if L < U.card then ∏ p ∈ U, g p else 0) := by
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (by linarith) hX0
    have hNd : N ^ d = s * s * N ^ (d - 1) := by
      rw [hss]
      have hd1 : 1 ≤ d := by rw [hd]; omega
      obtain ⟨d', hd'⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      rw [hd', Nat.add_sub_cancel, pow_succ]; ring
    have hgap : d * s * ((2 * δ + 2) * N) ^ (d - 1) ≤ c1 * N ^ d / t ^ (24 * n) -
        c0 * N ^ d / t ^ (24 * n) := by
      have htp : 0 < t ^ (24 * n) := by positivity
      have hc1c0 : c1 - c0 = c0 := by rw [hc0]; ring
      have eq1 : c1 * N ^ d / t ^ (24 * n) - c0 * N ^ d / t ^ (24 * n) =
          c0 * N ^ d / t ^ (24 * n) := by
        rw [← sub_div, ← sub_mul, hc1c0]
      rw [eq1, le_div_iff₀ htp, hNd, mul_pow]
      have hNd1 : 0 ≤ N ^ (d - 1) := pow_nonneg hNpos.le _
      have hs0 : (0 : ℝ) ≤ s := by linarith
      have := mul_le_mul_of_nonneg_left hE2 (mul_nonneg hs0 hNd1)
      calc (d : ℝ) * s * ((2 * δ + 2) ^ (d - 1) * N ^ (d - 1)) * t ^ (24 * n) =
            s * N ^ (d - 1) * (d * (2 * δ + 2) ^ (d - 1) * t ^ (24 * n)) := by ring
        _ ≤ s * N ^ (d - 1) * (c0 * s) := this
        _ = c0 * (s * s * N ^ (d - 1)) := by ring
    have h1 := hmainlow
    have h2 := hmain
    have h3 := herr
    have h4 := hgap
    linarith
  -- transfer to the pair count
  have hlogC : Real.log N ^ (-((12 * n : ℕ) : ℝ)) = (t ^ (24 * n))⁻¹ := by
    rw [Real.rpow_neg hlogN, Real.rpow_natCast, ← htsq, ← pow_mul]
    ring_nf
  rw [hlogC, ← div_eq_mul_inv]
  refine hfinal.trans ?_
  have hinj : ((Fintype.piFinset fun i => Finset.Ico (a i) (c' i)).filter
        (fun w => sBase b I 𝔪c c M0 w ∧ ∀ p ∈ P, ¬ sE b p w)).card ≤
      (((ibox (N • u) (δ * N)) ×ˢ (ibox (N • v) (δ * N))).filter
          fun p : (ι → ℤ) × (ι → ℤ) =>
          SieveAdm (I 0) (𝔪c 0) (c 0) Q (el b p.1) ∧
          SieveAdm (I 1) (𝔪c 1) (c 1) Q (el b p.2) ∧
          SieveAdm (I 2) (𝔪c 2) (c 2) Q (el b p.1 + 2 * el b p.2)).card := by
    refine card_le_card_of_injOn (fun w => (lft w, rgt w)) ?_ ?_
    · intro w hw
      rw [mem_coe, mem_filter] at hw
      obtain ⟨hwbox, hbase, hsift⟩ := hw
      obtain ⟨hcx, hcy, hgx', hgy', hgz'⟩ := hbase
      rw [mem_coe, mem_filter, mem_product]
      have hbox' := Fintype.mem_piFinset.1 hwbox
      have hunit : ∀ p : ℕ, p.Prime → (p : ℝ) < Q → ¬ p ∣ M0 → ¬ sE b p w := by
        intro p hp hpQ hpd
        refine hsift p ?_
        rw [hPdef, mem_filter, mem_filter, mem_range]
        exact ⟨⟨Nat.lt_ceil.2 hpQ, hp, hpQ⟩, hpd⟩
      have hz2 := hcls _ _ hcx hcy
      refine ⟨⟨?_, ?_⟩, ⟨hcx, ?_⟩, ⟨hcy, ?_⟩, ⟨hz2, ?_⟩⟩
      · rw [ibox, Fintype.mem_piFinset]
        intro i
        have := hbox' (Sum.inl i)
        simpa [ha, hc', lft] using this
      · rw [ibox, Fintype.mem_piFinset]
        intro i
        have := hbox' (Sum.inr i)
        simpa [ha, hc', rgt] using this
      · exact primorial_good (hI 0).1 hcx.1 hgx' fun p hp hpQ hpd => by
          have := hunit p hp hpQ hpd
          unfold sE at this
          push_neg at this
          exact this.1
      · exact primorial_good (hI 1).1 hcy.1 hgy' fun p hp hpQ hpd => by
          have := hunit p hp hpQ hpd
          unfold sE at this
          push_neg at this
          exact this.2.1
      · exact primorial_good (hI 2).1 hz2.1 hgz' fun p hp hpQ hpd => by
          have := hunit p hp hpQ hpd
          unfold sE at this
          push_neg at this
          exact this.2.2
    · intro w _ w' _ h
      simp only [Prod.mk.injEq, funext_iff, lft, rgt] at h
      funext j
      cases j with
      | inl i => exact h.1 i
      | inr i => exact h.2 i
  exact_mod_cast hinj

end ManinKP.PrimeAP3
