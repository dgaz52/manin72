module

public import Mathproof.Manin72Full.Kai.MinorIdeals

@[expose] public section

/-! # K3: the Möbius function of `𝓞_K` and `μ_K * 1 = δ`

Piece (a), second half. Unconditional.

* `sup_eq_top_of_isRelPrime`, `mul_sup_mul_sup`: CRT-style ideal arithmetic for coprime `x, y`.
* `sum_idealDivs_mul`: for coprime `x, y`, `Σ_{𝔣 | xy} F(𝔣) = Σ_{𝔡 | x} Σ_{𝔢 | y} F(𝔡𝔢)`.
* `mobiusK`: `μ_K(𝔠) = (−1)^{#prime factors}` on squarefree `𝔠 ≠ 0`, else `0`.
* `mobiusK_mul`: multiplicativity on coprime pairs; `abs_mobiusK_le`: `|μ_K| ≤ 1`.
* `sum_idealDivs_mobiusK`: `Σ_{𝔡 | 𝔠} μ_K(𝔡) = [𝔠 = 1]` for `𝔠 ≠ 0`.
-/

namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField Finset UniqueFactorizationMonoid

variable {K : Type*} [Field K] [NumberField K]

lemma sup_eq_top_of_isRelPrime {x y : Ideal (𝓞 K)} (h : IsRelPrime x y) : x ⊔ y = ⊤ :=
  Ideal.isUnit_iff.mp (h (Ideal.dvd_iff_le.mpr le_sup_left) (Ideal.dvd_iff_le.mpr le_sup_right))

/-- For `x ⊔ y = ⊤` and `xy ≤ f`: `f = (f ⊔ x)(f ⊔ y)`. -/
lemma mul_sup_mul_sup {x y f : Ideal (𝓞 K)} (hxy : x ⊔ y = ⊤) (hf : x * y ≤ f) :
    (f ⊔ x) * (f ⊔ y) = f := by
  apply le_antisymm
  · rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
    refine sup_le (sup_le Ideal.mul_le_left Ideal.mul_le_left) (sup_le Ideal.mul_le_right hf)
  · calc f = f * (x ⊔ y) := by rw [hxy, Ideal.mul_top]
      _ = f * x ⊔ f * y := Ideal.mul_sup _ _ _
      _ ≤ _ := by
        refine sup_le ?_ ?_
        · rw [mul_comm]; exact Ideal.mul_mono le_sup_right le_sup_left
        · exact Ideal.mul_mono le_sup_left le_sup_right

/-- Divisors of a coprime product split uniquely. -/
theorem sum_idealDivs_mul {x y : Ideal (𝓞 K)} (hxy : IsRelPrime x y) (hx : x ≠ ⊥) (hy : y ≠ ⊥)
    (F : Ideal (𝓞 K) → ℝ) :
    ∑ f ∈ idealDivs (x * y), F f = ∑ d ∈ idealDivs x, ∑ e ∈ idealDivs y, F (d * e) := by
  have hxy0 : x * y ≠ ⊥ := mul_ne_zero hx hy
  have htop := sup_eq_top_of_isRelPrime hxy
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun p => p.1 * p.2) (fun f => (f ⊔ x, f ⊔ y)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨d, e⟩ hp
    rw [mem_product, mem_idealDivs hx, mem_idealDivs hy] at hp
    rw [mem_idealDivs hxy0]; exact mul_dvd_mul hp.1 hp.2
  · intro f hf
    rw [mem_idealDivs hxy0] at hf
    rw [mem_product, mem_idealDivs hx, mem_idealDivs hy]
    exact ⟨Ideal.dvd_iff_le.mpr le_sup_right, Ideal.dvd_iff_le.mpr le_sup_right⟩
  · rintro ⟨d, e⟩ hp
    rw [mem_product, mem_idealDivs hx, mem_idealDivs hy] at hp
    have hdx : x ≤ d := Ideal.dvd_iff_le.mp hp.1
    have hey : y ≤ e := Ideal.dvd_iff_le.mp hp.2
    have h1 : e ⊔ x = ⊤ := by
      rw [eq_top_iff, ← htop]; exact sup_le le_sup_right (hey.trans le_sup_left)
    have h2 : d ⊔ y = ⊤ := by
      rw [eq_top_iff, ← htop]; exact sup_le (hdx.trans le_sup_left) le_sup_right
    simp only [Prod.mk.injEq]
    constructor
    · apply le_antisymm (sup_le Ideal.mul_le_left hdx)
      calc d = d * (e ⊔ x) := by rw [h1, Ideal.mul_top]
        _ = d * e ⊔ d * x := Ideal.mul_sup _ _ _
        _ ≤ d * e ⊔ x := sup_le_sup_left Ideal.mul_le_right _
    · apply le_antisymm (sup_le Ideal.mul_le_right hey)
      calc e = (d ⊔ y) * e := by rw [h2, Ideal.top_mul]
        _ = d * e ⊔ y * e := Ideal.sup_mul _ _ _
        _ ≤ d * e ⊔ y := sup_le_sup_left Ideal.mul_le_left _
  · intro f hf
    rw [mem_idealDivs hxy0] at hf
    exact mul_sup_mul_sup htop (Ideal.dvd_iff_le.mp hf)
  · intro _ _; rfl

open Classical in
/-- **The Möbius function of `𝓞_K`**: `(−1)^k` on a product of `k` distinct nonzero primes,
`0` otherwise (and `0` at the zero ideal). -/
noncomputable def mobiusK (c : Ideal (𝓞 K)) : ℝ :=
  if c ≠ ⊥ ∧ Squarefree c then (-1) ^ Multiset.card (normalizedFactors c) else 0

lemma abs_mobiusK_le (c : Ideal (𝓞 K)) : |mobiusK c| ≤ 1 := by
  unfold mobiusK; split_ifs <;> simp

lemma mobiusK_top : mobiusK (⊤ : Ideal (𝓞 K)) = 1 := by
  unfold mobiusK
  rw [if_pos ⟨by simp, by rw [← Ideal.one_eq_top]; exact squarefree_one⟩, ← Ideal.one_eq_top,
    normalizedFactors_one]
  simp

lemma mobiusK_prime {p : Ideal (𝓞 K)} (hp : Prime p) : mobiusK p = -1 := by
  unfold mobiusK
  rw [if_pos ⟨hp.ne_zero, hp.squarefree⟩, normalizedFactors_irreducible hp.irreducible]
  simp

lemma mobiusK_primePow {p : Ideal (𝓞 K)} (hp : Prime p) {j : ℕ} (hj : 2 ≤ j) :
    mobiusK (p ^ j) = 0 := by
  unfold mobiusK
  rw [if_neg]
  rintro ⟨_, hsq⟩
  have : p * p ∣ p ^ j := by
    rw [← pow_two]; exact pow_dvd_pow p hj
  exact hp.not_unit (hsq p this)

lemma mobiusK_mul {x y : Ideal (𝓞 K)} (hxy : IsRelPrime x y) :
    mobiusK (x * y) = mobiusK x * mobiusK y := by
  unfold mobiusK
  by_cases hx : x = ⊥
  · subst hx; simp
  by_cases hy : y = ⊥
  · subst hy; simp
  have hxy0 : x * y ≠ ⊥ := mul_ne_zero hx hy
  by_cases hsx : Squarefree x <;> by_cases hsy : Squarefree y
  · rw [if_pos ⟨hxy0, squarefree_mul_iff.mpr ⟨hxy, hsx, hsy⟩⟩, if_pos ⟨hx, hsx⟩,
      if_pos ⟨hy, hsy⟩, normalizedFactors_mul hx hy, Multiset.card_add, pow_add]
  all_goals
    rw [if_neg (fun h => by
      have := squarefree_mul_iff.mp h.2
      first | exact hsx this.2.1 | exact hsy this.2.2)]
    simp [hsx, hsy, hx, hy]

lemma isRelPrime_of_dvd {x y d e : Ideal (𝓞 K)} (hxy : IsRelPrime x y) (hd : d ∣ x)
    (he : e ∣ y) : IsRelPrime d e :=
  fun _ hzd hze => hxy (hzd.trans hd) (hze.trans he)

/-- **`μ_K * 1 = δ`**: `Σ_{𝔡 | 𝔠} μ_K(𝔡) = [𝔠 = 1]` for every nonzero ideal `𝔠`. -/
theorem sum_idealDivs_mobiusK (c : Ideal (𝓞 K)) (hc : c ≠ ⊥) :
    ∑ d ∈ idealDivs c, mobiusK d = if c = ⊤ then 1 else 0 := by
  classical
  induction c using UniqueFactorizationMonoid.induction_on_coprime with
  | h0 => exact absurd rfl hc
  | h1 hu =>
    rw [Ideal.isUnit_iff.mp hu, idealDivs_top, sum_singleton, mobiusK_top, if_pos rfl]
  | hpr i hp =>
    rename_i p
    have hp0 : p ≠ ⊥ := hp.ne_zero
    have hpP : p.IsPrime := Ideal.isPrime_of_prime hp
    have hN2 : 1 < Ideal.absNorm p := by
      have h0 := absNorm_pos hp0
      have h1 : Ideal.absNorm p ≠ 1 := by rw [Ne, Ideal.absNorm_eq_one_iff]; exact hpP.ne_top
      omega
    have hinj : Set.InjOn (fun j : ℕ => p ^ j) (range (i + 1) : Set ℕ) := by
      intro a _ b _ hab
      have := congrArg Ideal.absNorm hab
      simp only [map_pow] at this
      exact Nat.pow_right_injective hN2 this
    rw [idealDivs_primePow hp, sum_image hinj]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [mobiusK_top]
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    have hne : p ^ (k + 1) ≠ ⊤ := by
      intro h
      apply hpP.ne_top
      rw [eq_top_iff, ← h]; exact Ideal.pow_le_self (by omega)
    have hz : ∑ j ∈ range k, mobiusK (p ^ (j + 1 + 1)) = 0 :=
      Finset.sum_eq_zero fun j _ => mobiusK_primePow hp (by omega)
    rw [if_neg hne, Finset.sum_range_succ', Finset.sum_range_succ', hz, zero_add, pow_one,
      pow_zero, mobiusK_prime hp, Ideal.one_eq_top, mobiusK_top]
    norm_num
  | hcp hxy ihx ihy =>
    rename_i x y
    have hx0 : x ≠ ⊥ := by rintro rfl; exact hc (by simp)
    have hy0 : y ≠ ⊥ := by rintro rfl; exact hc (by simp)
    rw [sum_idealDivs_mul hxy hx0 hy0]
    have hm : ∀ d ∈ idealDivs x, ∑ e ∈ idealDivs y, mobiusK (d * e) =
        mobiusK d * ∑ e ∈ idealDivs y, mobiusK e := by
      intro d hd
      rw [Finset.mul_sum]
      refine sum_congr rfl fun e he => mobiusK_mul (isRelPrime_of_dvd hxy
        ((mem_idealDivs hx0).mp hd) ((mem_idealDivs hy0).mp he))
    rw [sum_congr rfl hm, ← Finset.sum_mul, ihx hx0, ihy hy0]
    have hiff : x * y = ⊤ ↔ x = ⊤ ∧ y = ⊤ := by
      constructor
      · intro h
        refine ⟨?_, ?_⟩
        · rw [eq_top_iff, ← h]; exact Ideal.mul_le_left
        · rw [eq_top_iff, ← h]; exact Ideal.mul_le_right
      · rintro ⟨rfl, rfl⟩; simp
    by_cases h1 : x = ⊤ <;> by_cases h2 : y = ⊤ <;> simp [h1, h2, hiff]

end ManinKP.Kai
