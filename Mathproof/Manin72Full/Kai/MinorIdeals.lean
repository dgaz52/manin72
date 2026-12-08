module

public import Mathproof.Manin72Full.DischargePrimeAP3Kai

@[expose] public section

/-! # K3: divisor sums over the ideals of `𝓞_K` and `Λ_K * 1 = log N`

Piece (a), first half. Unconditional.

* `idealDivs c`: the finite set of ideal divisors of a nonzero ideal `c` (`mem_idealDivs`).
* `vonMangoldtK_primePow`: `Λ_K(𝔭^j) = log N𝔭` for `j ≥ 1`; `vonMangoldtK_top`: `Λ_K(1) = 0`.
* `sum_idealDivs_vonMangoldtK`: `Σ_{𝔡 | 𝔠} Λ_K(𝔡) = log N𝔠` for `𝔠 ≠ 0` (Dedekind factorisation,
  by induction over coprime factorisations).
-/

namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField Finset

variable {K : Type*} [Field K] [NumberField K]

lemma finite_dvd_ideal {c : Ideal (𝓞 K)} (hc : c ≠ ⊥) : {d : Ideal (𝓞 K) | d ∣ c}.Finite :=
  (Ring.HasFiniteQuotients.finite_absNorm_le (Ideal.absNorm c)).subset fun d hd =>
    Nat.le_of_dvd (Nat.pos_of_ne_zero (by rwa [Ne, Ideal.absNorm_eq_zero_iff]))
      (map_dvd Ideal.absNorm hd)

/-- The ideal divisors of `c` (empty for `c = 0`). -/
noncomputable def idealDivs (c : Ideal (𝓞 K)) : Finset (Ideal (𝓞 K)) :=
  if hc : c = ⊥ then ∅ else (finite_dvd_ideal hc).toFinset

lemma mem_idealDivs {c d : Ideal (𝓞 K)} (hc : c ≠ ⊥) : d ∈ idealDivs c ↔ d ∣ c := by
  unfold idealDivs; rw [dif_neg hc, Set.Finite.mem_toFinset]; rfl

lemma ne_bot_of_dvd {c d : Ideal (𝓞 K)} (hc : c ≠ ⊥) (h : d ∣ c) : d ≠ ⊥ := by
  rintro rfl; exact hc (zero_dvd_iff.mp h)

lemma isMaximal_of_prime {p : Ideal (𝓞 K)} (hp : p.IsPrime) (hp0 : p ≠ ⊥) : p.IsMaximal :=
  hp.isMaximal hp0

lemma vonMangoldtK_primePow {p : Ideal (𝓞 K)} (hp : p.IsPrime) (hp0 : p ≠ ⊥) {j : ℕ}
    (hj : 1 ≤ j) : vonMangoldtK (p ^ j) = Real.log (Ideal.absNorm p) := by
  have h : ∃ q : Ideal (𝓞 K), q.IsPrime ∧ q ≠ ⊥ ∧ ∃ m : ℕ, 1 ≤ m ∧ p ^ j = q ^ m :=
    ⟨p, hp, hp0, j, hj, rfl⟩
  unfold vonMangoldtK
  rw [dif_pos h]
  obtain ⟨hq, hq0, m, hm, hpq⟩ := h.choose_spec
  have hle : p ≤ h.choose := by
    haveI := hq
    apply Ideal.IsPrime.le_of_pow_le (n := j)
    exact hpq.le.trans (Ideal.pow_le_self (by omega))
  exact congrArg (fun q : Ideal (𝓞 K) => Real.log (Ideal.absNorm q : ℝ)) ((isMaximal_of_prime hp hp0).eq_of_le hq.ne_top hle).symm

lemma vonMangoldtK_top : vonMangoldtK (⊤ : Ideal (𝓞 K)) = 0 := by
  unfold vonMangoldtK
  rw [dif_neg]
  rintro ⟨q, hq, _, m, hm, hqm⟩
  apply hq.ne_top
  rw [eq_top_iff, hqm]; exact Ideal.pow_le_self (by omega)

lemma vonMangoldtK_ne_zero {d : Ideal (𝓞 K)} (h : vonMangoldtK d ≠ 0) :
    ∃ q : Ideal (𝓞 K), q.IsPrime ∧ q ≠ ⊥ ∧ ∃ m : ℕ, 1 ≤ m ∧ d = q ^ m := by
  unfold vonMangoldtK at h
  by_contra hc; rw [dif_neg hc] at h; exact h rfl

lemma ne_top_of_vonMangoldtK_ne_zero {d : Ideal (𝓞 K)} (h : vonMangoldtK d ≠ 0) : d ≠ ⊤ := by
  rintro rfl; exact h vonMangoldtK_top

lemma absNorm_pos {c : Ideal (𝓞 K)} (hc : c ≠ ⊥) : 0 < Ideal.absNorm c :=
  Nat.pos_of_ne_zero (by rwa [Ne, Ideal.absNorm_eq_zero_iff])

/-- The ideal divisors of `p^i` are the `p^j`, `j ≤ i`. -/
lemma idealDivs_primePow {p : Ideal (𝓞 K)} (hp : Prime p) (i : ℕ) :
    idealDivs (p ^ i) = (range (i + 1)).image (p ^ ·) := by
  have hpi : p ^ i ≠ ⊥ := pow_ne_zero _ hp.ne_zero
  ext d
  rw [mem_idealDivs hpi, dvd_prime_pow hp, mem_image]
  simp only [mem_range, associated_iff_eq]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, by omega, rfl⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, by omega, rfl⟩

lemma idealDivs_top : idealDivs (⊤ : Ideal (𝓞 K)) = {⊤} := by
  ext d
  rw [mem_idealDivs (by simp), mem_singleton]
  constructor
  · intro h; exact Ideal.isUnit_iff.mp (isUnit_of_dvd_unit h (Ideal.isUnit_iff.mpr rfl))
  · rintro rfl; exact dvd_rfl

/-- **`Λ_K * 1 = log N`**: `Σ_{𝔡 | 𝔠} Λ_K(𝔡) = log N𝔠` for every nonzero ideal `𝔠`. -/
theorem sum_idealDivs_vonMangoldtK (c : Ideal (𝓞 K)) (hc : c ≠ ⊥) :
    ∑ d ∈ idealDivs c, vonMangoldtK d = Real.log (Ideal.absNorm c) := by
  classical
  induction c using UniqueFactorizationMonoid.induction_on_coprime with
  | h0 => exact absurd rfl hc
  | h1 hu =>
    rename_i x
    rw [Ideal.isUnit_iff.mp hu, idealDivs_top, sum_singleton, vonMangoldtK_top,
      Ideal.absNorm_top]; simp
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
    rw [idealDivs_primePow hp, sum_image hinj, map_pow, Nat.cast_pow, Real.log_pow,
      Finset.sum_range_succ']
    have : ∀ j ∈ range i, vonMangoldtK (p ^ (j + 1)) = Real.log (Ideal.absNorm p) :=
      fun j _ => vonMangoldtK_primePow hpP hp0 (by omega)
    rw [sum_congr rfl this, sum_const, card_range, pow_zero, Ideal.one_eq_top, vonMangoldtK_top, nsmul_eq_mul]
    ring
  | hcp hxy ihx ihy =>
    rename_i x y
    have hx0 : x ≠ ⊥ := by rintro rfl; exact hc (by simp)
    have hy0 : y ≠ ⊥ := by rintro rfl; exact hc (by simp)
    rw [map_mul, Nat.cast_mul, Real.log_mul (by exact_mod_cast (absNorm_pos hx0).ne')
      (by exact_mod_cast (absNorm_pos hy0).ne'), ← ihx hx0, ← ihy hy0]
    -- every prime-power divisor of `xy` divides exactly one of `x`, `y`
    have hsplit : ∀ d ∈ idealDivs (x * y), vonMangoldtK d =
        (if d ∣ x then vonMangoldtK d else 0) + (if d ∣ y then vonMangoldtK d else 0) := by
      intro d hd
      rw [mem_idealDivs hc] at hd
      by_cases hΛ : vonMangoldtK d = 0
      · simp [hΛ]
      have hnot : ¬ (d ∣ x ∧ d ∣ y) := by
        rintro ⟨h1, h2⟩
        exact ne_top_of_vonMangoldtK_ne_zero hΛ (Ideal.isUnit_iff.mp (hxy h1 h2))
      obtain ⟨q, hq, hq0, m, hm, rfl⟩ := vonMangoldtK_ne_zero hΛ
      have hqprime : Prime q := (Ideal.prime_iff_isPrime hq0).mpr hq
      have hqxy : q ∣ x * y := (dvd_pow_self q (by omega)).trans hd
      rcases hqprime.dvd_or_dvd hqxy with hqx | hqy
      · have hrel : IsRelPrime (q ^ m) y := by
          refine IsRelPrime.pow_left ?_
          intro z hzq hzy; exact hxy (hzq.trans hqx) hzy
        have hdx : q ^ m ∣ x := hrel.dvd_of_dvd_mul_right hd
        have hdy : ¬ q ^ m ∣ y := fun h => hnot ⟨hdx, h⟩
        simp [hdx, hdy]
      · have hrel : IsRelPrime (q ^ m) x := by
          refine IsRelPrime.pow_left ?_
          intro z hzq hzx; exact hxy hzx (hzq.trans hqy)
        have hdy : q ^ m ∣ y := hrel.dvd_of_dvd_mul_left hd
        have hdx : ¬ q ^ m ∣ x := fun h => hnot ⟨h, hdy⟩
        simp [hdx, hdy]
    rw [sum_congr rfl hsplit, sum_add_distrib, ← sum_filter, ← sum_filter]
    have hfx : (idealDivs (x * y)).filter (· ∣ x) = idealDivs x := by
      ext d; rw [mem_filter, mem_idealDivs hc, mem_idealDivs hx0]
      exact ⟨fun h => h.2, fun h => ⟨h.trans (dvd_mul_right x y), h⟩⟩
    have hfy : (idealDivs (x * y)).filter (· ∣ y) = idealDivs y := by
      ext d; rw [mem_filter, mem_idealDivs hc, mem_idealDivs hy0]
      exact ⟨fun h => h.2, fun h => ⟨h.trans (dvd_mul_left y x), h⟩⟩
    rw [hfx, hfy]

end ManinKP.Kai
