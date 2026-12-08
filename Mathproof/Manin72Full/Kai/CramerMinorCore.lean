module

public import Mathproof.Manin72Full.Kai.CramerMinor
public import Mathproof.Manin72Full.Kai.CramerPrimes
public import Mathproof.Manin72Full.Kai.MinorTypeICount
public import Mathproof.Manin72Full.Kai.CramerCosetCount

@[expose] public section

/-! # P4f-6: deterministic core of `CramerMinorArc`

`norm_sum_cram_eC_le`: for every truncation level `L` and every `X` with `Q^{dL} ≤ X`,
```
‖Σ_{v ∈ boxPts N S 1 0} Λ_Cramér(v) e(⟨θ,v⟩)‖
  ≤ cramW · ( Σ_{𝔡 ∈ idealsNormLe X} ‖Σ_{v ∈ boxPts, pt v ∈ 𝔡a} e(⟨θ,v⟩)‖
             + Σ_{U ⊆ sievePrimes, |U| = L+1} #{v ∈ boxPts : pt v ∈ 𝔭a ∀ 𝔭 ∈ U} ).
```
The first sum is exactly K3's `TypeICount` sum; the second is a lattice-point count.
No sorry, no new axioms.
-/

namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField Module Finset

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

open Classical in
theorem norm_sum_cram_eC_le (Q : ℝ) (hQ : 1 ≤ Q) {a : Ideal (𝓞 K)} (ha : a ≠ ⊥)
    (β : Basis ι ℤ a) (N : ℝ) (S : Set (ι → ℝ)) (θ : ι → ℝ) (L : ℕ) (X : ℝ)
    (hX : Q ^ (Module.finrank ℤ (𝓞 K) * L) ≤ X) :
    ‖∑ v ∈ boxPts N S 1 0, (cram Q β v : ℂ) * eC (dot θ v)‖ ≤
      cramW K Q * (∑ 𝔡 ∈ idealsNormLe K X,
          ‖∑ v ∈ (boxPts N S 1 0).filter (fun v => pt β v ∈ 𝔡 * a), eC (dot θ v)‖ +
        ∑ U ∈ (sievePrimes K Q).powerset, (if U.card = L + 1 then (1 : ℝ) else 0) *
          (((boxPts N S 1 0).filter (fun v => ∀ 𝔭 ∈ U, pt β v ∈ 𝔭 * a)).card : ℝ)) := by
  set B := boxPts N S 1 0
  set P := sievePrimes K Q
  set E : Ideal (𝓞 K) → (ι → ℤ) → Prop := fun 𝔭 v => pt β v ∈ 𝔭 * a
  set f : (ι → ℤ) → ℂ := fun v => eC (dot θ v)
  have hW := cramW_nonneg (K := K) Q
  -- the Cramér sum is `cramW` times the sifted exponential sum
  have h1 : ∑ v ∈ B, (cram Q β v : ℂ) * f v =
      (cramW K Q : ℂ) * ∑ v ∈ B.filter (fun v => ∀ 𝔭 ∈ P, ¬ E 𝔭 v), f v := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine sum_congr rfl fun v _ => ?_
    rw [cram_eq]
    have hs := sifted_iff Q ha β v
    by_cases h : Sifted Q a (pt β v)
    · have h2 : ∀ 𝔭 ∈ P, ¬ E 𝔭 v := hs.1 h
      rw [if_pos h, if_pos h2]
    · have h2 : ¬ ∀ 𝔭 ∈ P, ¬ E 𝔭 v := fun h' => h (hs.2 h')
      rw [if_neg h, if_neg h2]
      simp
  rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hW]
  refine mul_le_mul_of_nonneg_left ?_ hW
  set Main := ∑ U ∈ P.powerset, (if U.card ≤ L then (-1 : ℂ) ^ U.card else 0) *
    ∑ v ∈ B.filter (fun v => ∀ p ∈ U, E p v), f v
  have hrem := sieve_complex_remainder B f P E L
  have hnf : ∀ v, ‖f v‖ = 1 := fun v => norm_eC _
  simp only [hnf, Finset.sum_const, nsmul_eq_mul, mul_one] at hrem
  -- the main term is controlled by the Type I sum
  have hmain : ‖Main‖ ≤ ∑ 𝔡 ∈ idealsNormLe K X,
      ‖∑ v ∈ B.filter (fun v => pt β v ∈ 𝔡 * a), f v‖ := by
    have hT : ∀ U ∈ P.powerset, ∑ v ∈ B.filter (fun v => ∀ p ∈ U, E p v), f v =
        ∑ v ∈ B.filter (fun v => pt β v ∈ (∏ 𝔭 ∈ U, 𝔭) * a), f v := by
      intro U hU
      have hUm : ∀ 𝔭 ∈ U, 𝔭.IsMaximal := fun 𝔭 h =>
        ((mem_sievePrimes Q 𝔭).1 (Finset.mem_powerset.1 hU h)).1
      refine Finset.sum_congr (Finset.filter_congr fun v _ => ?_) fun _ _ => rfl
      rw [mem_prod_mul_iff U hUm a]
      exact ⟨fun h => ⟨pt_mem β v, h⟩, fun h => h.2⟩
    calc ‖Main‖ ≤ ∑ U ∈ P.powerset, ‖(if U.card ≤ L then (-1 : ℂ) ^ U.card else 0) *
          ∑ v ∈ B.filter (fun v => ∀ p ∈ U, E p v), f v‖ := norm_sum_le _ _
      _ ≤ ∑ U ∈ P.powerset.filter (fun U => U.card ≤ L),
          ‖∑ v ∈ B.filter (fun v => pt β v ∈ (∏ 𝔭 ∈ U, 𝔭) * a), f v‖ := by
          rw [Finset.sum_filter]
          refine Finset.sum_le_sum fun U hU => ?_
          rw [hT U hU, norm_mul]
          split_ifs
          · rw [norm_pow, norm_neg, norm_one, one_pow, one_mul]
          · rw [norm_zero, zero_mul]
      _ = ∑ 𝔡 ∈ (P.powerset.filter (fun U => U.card ≤ L)).image (fun U => ∏ 𝔭 ∈ U, 𝔭),
          ‖∑ v ∈ B.filter (fun v => pt β v ∈ 𝔡 * a), f v‖ := by
          rw [Finset.sum_image]
          intro U hU U' hU' he
          exact prod_injOn Q (Finset.mem_coe.2 (Finset.mem_filter.1 (Finset.mem_coe.1 hU)).1)
            (Finset.mem_coe.2 (Finset.mem_filter.1 (Finset.mem_coe.1 hU')).1) he
      _ ≤ ∑ 𝔡 ∈ idealsNormLe K X, ‖∑ v ∈ B.filter (fun v => pt β v ∈ 𝔡 * a), f v‖ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => norm_nonneg _
          intro 𝔡 h𝔡
          obtain ⟨U, hU, rfl⟩ := Finset.mem_image.1 h𝔡
          obtain ⟨hUP, hUL⟩ := Finset.mem_filter.1 hU
          have hsub := Finset.mem_powerset.1 hUP
          unfold idealsNormLe
          rw [Finset.mem_filter, Set.Finite.mem_toFinset]
          refine ⟨?_, prod_ne_bot Q hsub⟩
          show Ideal.absNorm (∏ 𝔭 ∈ U, 𝔭) ≤ ⌊X⌋₊
          apply Nat.le_floor
          calc (Ideal.absNorm (∏ 𝔭 ∈ U, 𝔭) : ℝ)
              ≤ Q ^ (Module.finrank ℤ (𝓞 K) * U.card) := absNorm_prod_le Q hsub
            _ ≤ Q ^ (Module.finrank ℤ (𝓞 K) * L) := by
                exact pow_le_pow_right₀ hQ (Nat.mul_le_mul_left _ hUL)
            _ ≤ X := hX
  calc ‖∑ v ∈ B.filter (fun v => ∀ 𝔭 ∈ P, ¬ E 𝔭 v), f v‖
      ≤ ‖∑ v ∈ B.filter (fun v => ∀ 𝔭 ∈ P, ¬ E 𝔭 v), f v - Main‖ + ‖Main‖ := by
        have := norm_add_le (∑ v ∈ B.filter (fun v => ∀ 𝔭 ∈ P, ¬ E 𝔭 v), f v - Main) Main
        rwa [sub_add_cancel] at this
    _ ≤ _ := by
        rw [add_comm]
        exact add_le_add hmain hrem


lemma volume_real_box (N : ℝ) (hN : 0 ≤ N) :
    MeasureTheory.volume.real {x : ι → ℝ | ∀ i, |x i| ≤ N} = (2 * N) ^ Fintype.card ι := by
  have hset : {x : ι → ℝ | ∀ i, |x i| ≤ N} = Set.Icc (fun _ => -N) (fun _ => N) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_Icc, Pi.le_def, abs_le]
    exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩, fun h i => ⟨h.1 i, h.2 i⟩⟩
  rw [hset, MeasureTheory.measureReal_def, Real.volume_Icc_pi, ENNReal.toReal_prod]
  simp only [ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ N - -N)]
  rw [Finset.prod_const, Finset.card_univ]
  ring_nf

open Classical in
/-- **Count of a sieve sublattice in a box.** -/
theorem card_boxPts_filter_mem_le {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a)
    {N : ℝ} (hN : 0 ≤ N) (S : Set (ι → ℝ)) (hS : S ⊆ {v | ∀ i, |v i| ≤ N})
    (𝔡 : Ideal (𝓞 K)) (h𝔡 : 𝔡 ≠ ⊥) :
    (((boxPts N S 1 0).filter (fun v => pt β v ∈ 𝔡 * a)).card : ℝ) ≤
      (2 * N) ^ Fintype.card ι / (Ideal.absNorm 𝔡 : ℝ) +
        ((Ideal.absNorm 𝔡 : ℝ) ^ Fintype.card ι / (Ideal.absNorm 𝔡 : ℝ)) *
        ((2 * Fintype.card ι * (2 * Fintype.card ι + 3) *
          (2 * ⌈(N + (Ideal.absNorm 𝔡 : ℕ)) / (Ideal.absNorm 𝔡 : ℕ)⌉₊ + 2) ^
            (Fintype.card ι - 1) : ℕ) : ℝ) := by
  set M : ℕ := Ideal.absNorm 𝔡 with hM
  have hM0 : 0 < M := Nat.pos_of_ne_zero (fun h => h𝔡 (Ideal.absNorm_eq_zero_iff.1 h))
  set Λ := siftLattice β 1 𝔡
  have hΛ : ∀ w : ι → ℤ, (M : ℤ) • w ∈ Λ := fun w => by
    have := absNorm_smul_mem_siftLattice β 1 𝔡 w
    rwa [one_mul] at this
  have hidx : Λ.index = M := by
    rw [siftLattice_index ha β 1 𝔡, one_pow, one_mul]
  set Bx : Set (ι → ℝ) := {x | ∀ i, |x i| ≤ N}
  have hconv : Convex ℝ Bx := by
    have : Bx = Set.Icc (fun _ => -N) (fun _ => N) := by
      ext x
      simp only [Bx, Set.mem_setOf_eq, Set.mem_Icc, Pi.le_def, abs_le]
      exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩, fun h i => ⟨h.1 i, h.2 i⟩⟩
    rw [this]
    exact convex_Icc _ _
  have hcnt := abs_card_coset_sublattice_sub_le Λ M hM0 hΛ 0 hconv (N := N) (fun x hx => hx)
  rw [hidx, volume_real_box N hN] at hcnt
  have hsub : (boxPts N S 1 0).filter (fun v => pt β v ∈ 𝔡 * a) ⊆
      (Fintype.piFinset fun _ : ι => Icc (-⌊N⌋) ⌊N⌋).filter
        (fun v => (fun i => (v i : ℝ)) ∈ Bx ∧ v - 0 ∈ Λ) := by
    intro v hv
    rw [Finset.mem_filter] at hv
    obtain ⟨hvB, hvd⟩ := hv
    unfold boxPts at hvB
    rw [Finset.mem_filter] at hvB ⊢
    refine ⟨hvB.1, hS hvB.2.1, ?_⟩
    rw [sub_zero, mem_siftLattice]
    have e : Ideal.span {((1 : ℕ) : 𝓞 K)} * 𝔡 * a = 𝔡 * a := by
      rw [Nat.cast_one, Ideal.span_singleton_one, Ideal.top_mul]
    rw [e]
    exact hvd
  have hle : (((boxPts N S 1 0).filter (fun v => pt β v ∈ 𝔡 * a)).card : ℝ) ≤
      (((Fintype.piFinset fun _ : ι => Icc (-⌊N⌋) ⌊N⌋).filter
        (fun v => (fun i => (v i : ℝ)) ∈ Bx ∧ v - 0 ∈ Λ)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have h3 := sub_le_iff_le_add'.1 (abs_le.1 hcnt).2
  refine hle.trans (le_trans (le_of_eq ?_) (h3.trans (le_of_eq ?_)))
  all_goals first | rfl | (congr 2; done) | (congr 1; done) | (congr 3; done) |
    (push_cast; ring) | simp


/-- `(M^n / M) · E(n, (N+M)/M) ≤ 2n(2n+3)(8N)^{n−1}` for `1 ≤ M ≤ N`. -/
lemma err_le (n M : ℕ) (N : ℝ) (hM : 1 ≤ M) (hMN : (M : ℝ) ≤ N) :
    ((M : ℝ) ^ n / (M : ℝ)) *
      ((2 * n * (2 * n + 3) * (2 * ⌈(N + (M : ℕ)) / (M : ℕ)⌉₊ + 2) ^ (n - 1) : ℕ) : ℝ) ≤
      (2 * n * (2 * n + 3) : ℝ) * (8 * N) ^ (n - 1) := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hpow : (M : ℝ) ^ n / (M : ℝ) = (M : ℝ) ^ (n - 1) := by
    rw [div_eq_iff hM0.ne', ← pow_succ, Nat.sub_add_cancel hn]
  rw [hpow]
  push_cast
  have hc : (⌈(N + (M : ℝ)) / (M : ℝ)⌉₊ : ℝ) ≤ (N + M) / M + 1 :=
    (Nat.ceil_lt_add_one (div_nonneg (by linarith) hM0.le)).le
  have hNM : (N + M) / M ≤ 2 * N / M := by
    rw [div_le_div_iff_of_pos_right hM0]; linarith
  have h4 : (4 : ℝ) ≤ 4 * N / M := by
    rw [le_div_iff₀ hM0]; linarith
  have hb : 2 * (⌈(N + (M : ℝ)) / (M : ℝ)⌉₊ : ℝ) + 2 ≤ 8 * N / M := by
    have : 2 * N / M + 2 * N / M = 4 * N / M := by ring
    have : 8 * N / M = 4 * N / M + 4 * N / M := by ring
    nlinarith
  have hb0 : (0 : ℝ) ≤ 2 * (⌈(N + (M : ℝ)) / (M : ℝ)⌉₊ : ℝ) + 2 := by positivity
  calc (M : ℝ) ^ (n - 1) * (2 * n * (2 * n + 3) *
        (2 * (⌈(N + (M : ℝ)) / (M : ℝ)⌉₊ : ℝ) + 2) ^ (n - 1))
      = (2 * n * (2 * n + 3) : ℝ) *
        ((M : ℝ) * (2 * (⌈(N + (M : ℝ)) / (M : ℝ)⌉₊ : ℝ) + 2)) ^ (n - 1) := by
        rw [mul_pow]; ring
    _ ≤ (2 * n * (2 * n + 3) : ℝ) * ((M : ℝ) * (8 * N / M)) ^ (n - 1) := by
        gcongr
    _ = (2 * n * (2 * n + 3) : ℝ) * (8 * N) ^ (n - 1) := by
        congr 2
        field_simp

open Classical in
/-- At most `d · #{p < Q}` sieving primes. -/
theorem card_sievePrimes_le (Q : ℝ) :
    (sievePrimes K Q).card ≤ Module.finrank ℤ (𝓞 K) * (primesBelow' Q).card := by
  have hsub : sievePrimes K Q ⊆ (primesBelow' Q).biUnion
      (fun p => (sievePrimes K Q).filter (fun 𝔭 => ((p : ℕ) : 𝓞 K) ∈ 𝔭)) := by
    intro 𝔭 h𝔭
    obtain ⟨p, hp, hmem⟩ := exists_prime_mem Q h𝔭
    exact Finset.mem_biUnion.2 ⟨p, hp, Finset.mem_filter.2 ⟨h𝔭, hmem⟩⟩
  calc (sievePrimes K Q).card ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ p ∈ primesBelow' Q, ((sievePrimes K Q).filter (fun 𝔭 => ((p : ℕ) : 𝓞 K) ∈ 𝔭)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ primesBelow' Q, Module.finrank ℤ (𝓞 K) := Finset.sum_le_sum fun p hp =>
        card_primes_over_le Q (Finset.mem_filter.1 hp).2.1
    _ = _ := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

lemma card_primesBelow'_le (Q : ℝ) (hQ : 1 ≤ Q) : ((primesBelow' Q).card : ℝ) ≤ 2 * Q := by
  have h1 : (primesBelow' Q).card ≤ ⌈Q⌉₊ := by
    unfold primesBelow'
    exact (Finset.card_filter_le _ _).trans (Finset.card_range _).le
  have h2 : (⌈Q⌉₊ : ℝ) ≤ Q + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have h3 : ((primesBelow' Q).card : ℝ) ≤ ⌈Q⌉₊ := by exact_mod_cast h1
  linarith


open Classical in
/-- **The sieve remainder** for the Cramér minor arc. With `G = 4d(1 + log K₀)`,
`Σ_{U ⊆ P, |U| = L+1} #{v : pt v ∈ 𝔭a ∀𝔭 ∈ U} ≤ (2N)^n e^{2G} / 2^{L+1} + (2dQ)^{L+1} · 2n(2n+3)(8N)^{n−1}`. -/
theorem sieve_remainder_le {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a)
    {N : ℝ} (hN : 0 ≤ N) (S : Set (ι → ℝ)) (hS : S ⊆ {v | ∀ i, |v i| ≤ N})
    (Q : ℝ) (hQ : 1 ≤ Q) (K₀ : ℕ) (hK₀ : Q ≤ 2 ^ K₀) (L : ℕ)
    (hMN : Q ^ (Module.finrank ℤ (𝓞 K) * (L + 1)) ≤ N) :
    ∑ U ∈ (sievePrimes K Q).powerset, (if U.card = L + 1 then (1 : ℝ) else 0) *
        (((boxPts N S 1 0).filter (fun v => ∀ 𝔭 ∈ U, pt β v ∈ 𝔭 * a)).card : ℝ) ≤
      (2 * N) ^ Fintype.card ι *
          (Real.exp (2 * (Module.finrank ℤ (𝓞 K) * (4 * (1 + Real.log K₀)))) / 2 ^ (L + 1)) +
        (2 * Module.finrank ℤ (𝓞 K) * Q) ^ (L + 1) *
          ((2 * Fintype.card ι * (2 * Fintype.card ι + 3) : ℝ) *
            (8 * N) ^ (Fintype.card ι - 1)) := by
  set P := sievePrimes K Q
  set d := Module.finrank ℤ (𝓞 K)
  set n := Fintype.card ι
  set c : ℝ := (2 * n * (2 * n + 3) : ℝ) * (8 * N) ^ (n - 1)
  set g : Ideal (𝓞 K) → ℝ := fun 𝔭 => 1 / (Ideal.absNorm 𝔭 : ℝ)
  set F := P.powerset.filter (fun U => U.card = L + 1)
  have hg0 : ∀ 𝔭 ∈ P, 0 ≤ g 𝔭 := fun 𝔭 _ => by positivity
  -- rewrite as a sum over `F`
  have hsumF : ∑ U ∈ P.powerset, (if U.card = L + 1 then (1 : ℝ) else 0) *
      (((boxPts N S 1 0).filter (fun v => ∀ 𝔭 ∈ U, pt β v ∈ 𝔭 * a)).card : ℝ) =
      ∑ U ∈ F, (((boxPts N S 1 0).filter (fun v => ∀ 𝔭 ∈ U, pt β v ∈ 𝔭 * a)).card : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun U _ => ?_
    split_ifs <;> simp
  rw [hsumF]
  -- each term
  have hterm : ∀ U ∈ F,
      (((boxPts N S 1 0).filter (fun v => ∀ 𝔭 ∈ U, pt β v ∈ 𝔭 * a)).card : ℝ) ≤
        (2 * N) ^ n * ∏ 𝔭 ∈ U, g 𝔭 + c := by
    intro U hU
    obtain ⟨hUP, hUc⟩ := Finset.mem_filter.1 hU
    have hsub := Finset.mem_powerset.1 hUP
    have hUm : ∀ 𝔭 ∈ U, 𝔭.IsMaximal := fun 𝔭 h => ((mem_sievePrimes Q 𝔭).1 (hsub h)).1
    have hfil : (boxPts N S 1 0).filter (fun v => ∀ 𝔭 ∈ U, pt β v ∈ 𝔭 * a) =
        (boxPts N S 1 0).filter (fun v => pt β v ∈ (∏ 𝔭 ∈ U, 𝔭) * a) := by
      refine Finset.filter_congr fun v _ => ?_
      rw [mem_prod_mul_iff U hUm a]
      exact ⟨fun h => ⟨pt_mem β v, h⟩, fun h => h.2⟩
    rw [hfil]
    have hb := card_boxPts_filter_mem_le ha β hN S hS (∏ 𝔭 ∈ U, 𝔭) (prod_ne_bot Q hsub)
    set M := Ideal.absNorm (∏ 𝔭 ∈ U, 𝔭) with hMdef
    have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.2 fun h =>
      prod_ne_bot Q hsub (Ideal.absNorm_eq_zero_iff.1 h)
    have hMN' : (M : ℝ) ≤ N := by
      have := absNorm_prod_le Q hsub
      rw [hUc] at this
      exact this.trans hMN
    have herr := err_le n M N hM1 hMN'
    have hprod : (2 * N) ^ n / (M : ℝ) = (2 * N) ^ n * ∏ 𝔭 ∈ U, g 𝔭 := by
      rw [hMdef, map_prod, Nat.cast_prod, div_eq_mul_inv, ← Finset.prod_inv_distrib]
      simp only [g, one_div]
    rw [hprod] at hb
    linarith
  have hesymm : ∑ U ∈ F, ∏ 𝔭 ∈ U, g 𝔭 = esymmP P g (L + 1) := by
    unfold esymmP
    rw [Finset.sum_filter]
  set G : ℝ := (d : ℝ) * (4 * (1 + Real.log K₀))
  have hG : ∑ 𝔭 ∈ P, g 𝔭 ≤ G := by
    refine (sum_inv_absNorm_le Q).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    refine le_trans ?_ (sum_inv_primes_lt_two_pow K₀)
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
    intro p hp
    obtain ⟨hpr, hpQ⟩ := (Finset.mem_filter.1 hp).2
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, hpr⟩
    have : (p : ℝ) < 2 ^ K₀ := lt_of_lt_of_le hpQ hK₀
    exact_mod_cast this
  have hG0 : 0 ≤ ∑ 𝔭 ∈ P, g 𝔭 := Finset.sum_nonneg hg0
  have hfac := factorial_mul_esymm_le g P hg0 (L + 1)
  have hexp := Real.pow_div_factorial_le_exp (x := 2 * G) (hx := by linarith) (n := L + 1)
  have hfpos : (0 : ℝ) < ((L + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hes : esymmP P g (L + 1) ≤ Real.exp (2 * G) / 2 ^ (L + 1) := by
    have h1 : esymmP P g (L + 1) ≤ G ^ (L + 1) / ((L + 1).factorial : ℝ) := by
      rw [le_div_iff₀ hfpos, mul_comm]
      exact hfac.trans (pow_le_pow_left₀ hG0 hG _)
    refine h1.trans ?_
    rw [le_div_iff₀ (by positivity)]
    calc G ^ (L + 1) / ((L + 1).factorial : ℝ) * 2 ^ (L + 1)
        = (2 * G) ^ (L + 1) / ((L + 1).factorial : ℝ) := (fun x : ℝ => by rw [mul_pow]; ring : ∀ x : ℝ, x ^ (L + 1) / ((L + 1).factorial : ℝ) * 2 ^ (L + 1) = (2 * x) ^ (L + 1) / ((L + 1).factorial : ℝ)) G
      _ ≤ Real.exp (2 * G) := hexp
  have hcardF : (F.card : ℝ) ≤ (2 * d * Q) ^ (L + 1) := by
    have h1 : F.card = P.card.choose (L + 1) := by
      rw [← Finset.card_powersetCard, Finset.powersetCard_eq_filter]
    have h2 : (P.card : ℝ) ≤ 2 * d * Q := by
      have := card_sievePrimes_le (K := K) Q
      have h3 : (P.card : ℝ) ≤ d * (primesBelow' Q).card := by exact_mod_cast this
      have h4 := card_primesBelow'_le Q hQ
      nlinarith [Nat.cast_nonneg (α := ℝ) d]
    rw [h1]
    calc ((P.card.choose (L + 1) : ℕ) : ℝ) ≤ ((P.card ^ (L + 1) : ℕ) : ℝ) := by
          exact_mod_cast Nat.choose_le_pow _ _
      _ = (P.card : ℝ) ^ (L + 1) := by push_cast; rfl
      _ ≤ (2 * d * Q) ^ (L + 1) := pow_le_pow_left₀ (Nat.cast_nonneg _) h2 _
  have hc0 : 0 ≤ c := by positivity
  calc ∑ U ∈ F, (((boxPts N S 1 0).filter (fun v => ∀ 𝔭 ∈ U, pt β v ∈ 𝔭 * a)).card : ℝ)
      ≤ ∑ U ∈ F, ((2 * N) ^ n * ∏ 𝔭 ∈ U, g 𝔭 + c) := Finset.sum_le_sum hterm
    _ = (2 * N) ^ n * esymmP P g (L + 1) + F.card * c := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hesymm, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * N) ^ n * (Real.exp (2 * G) / 2 ^ (L + 1)) + (2 * d * Q) ^ (L + 1) * c := by
        gcongr

end ManinKP.Kai
