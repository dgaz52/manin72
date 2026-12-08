module

public import Mathproof.Manin72Full.Kai.MinorVaughan
public import Mathproof.Manin72Full.Kai.MinorTypeICount
public import Mathlib.NumberTheory.NumberField.Ideal.Asymptotics
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

/-! # F2 (KaiCor92U2 campaign): second moments of Type II coefficients over ideals

`I_X = idealsNormLe K X` (K3): the nonzero ideals of `𝓞_K` of norm `≤ X`. Unconditional.

* `exists_card_idealsNormLe_le`: `#I_X ≤ C X` for all `X ≥ 0` (from Mathlib's ideal counting
  asymptotics).
* `exists_harm_le`: `Σ_{𝔞 ∈ I_X} 1/N𝔞 ≤ C (1 + log X)` (dyadic doubling).
* `sum_divisors_reindex`: `Σ_{𝔪 ∈ I_X} Σ_{𝔡 | 𝔪} G(𝔡, 𝔪) = Σ_{𝔡 ∈ I_X} Σ_{𝔥 ∈ I_{X/N𝔡}} G(𝔡, 𝔡𝔥)`.
* `tauK_mul_le`: the ideal divisor function `τ_K` is submultiplicative.
* `exists_sum_tauK_sq_le`: `Σ_{𝔪 ∈ I_X} τ_K(𝔪)² ≤ C X (1 + log X)³`.
* `exists_sum_sq_le_of_norm_le_tauK`: the same for any coefficients with `|A(𝔪)| ≤ τ_K(𝔪)`;
  `norm_divisorSum_truncGt_mobiusK_le`: Vaughan's `A(𝔪) = Σ_{𝔡 | 𝔪} μ_{>U}(𝔡)` is such.
* `exists_sum_vonMangoldtK_sq_le`: `Σ_{𝔢 ∈ I_X} Λ_K(𝔢)² ≤ C X (log X)²`.
* `conv3_eq_sum_pairs`: `conv3 𝔠 f g = Σ_{𝔪𝔢 = 𝔠} (Σ_{𝔡 | 𝔪} f(𝔡)) g(𝔢)`, the Type II shape of
  Vaughan's last term.
-/

set_option linter.unusedSectionVars false

namespace ManinKP.Kai.TypeII

open ManinKP.PrimeAP3 NumberField Finset Filter Topology

open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

/-! ## The sets `I_X` -/

lemma mem_idealsNormLe {X : ℝ} (hX : 0 ≤ X) {𝔞 : Ideal (𝓞 K)} :
    𝔞 ∈ idealsNormLe K X ↔ 𝔞 ≠ ⊥ ∧ (Ideal.absNorm 𝔞 : ℝ) ≤ X := by
  unfold idealsNormLe
  rw [mem_filter, Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : Ideal.absNorm 𝔞 ≤ ⌊X⌋₊ := h1
    exact ⟨h2, (Nat.le_floor_iff hX).mp h1'⟩
  · rintro ⟨h1, h2⟩
    have h2' : Ideal.absNorm 𝔞 ≤ ⌊X⌋₊ := (Nat.le_floor_iff hX).mpr h2
    exact ⟨h2', h1⟩

lemma idealsNormLe_mono {X Y : ℝ} (hX : 0 ≤ X) (hXY : X ≤ Y) :
    idealsNormLe K X ⊆ idealsNormLe K Y := by
  intro 𝔞 h
  rw [mem_idealsNormLe hX] at h
  rw [mem_idealsNormLe (hX.trans hXY)]
  exact ⟨h.1, h.2.trans hXY⟩

lemma one_le_absNorm {𝔞 : Ideal (𝓞 K)} (h : 𝔞 ≠ ⊥) : (1 : ℝ) ≤ Ideal.absNorm 𝔞 := by
  exact_mod_cast absNorm_pos h

lemma idealsNormLe_eq_empty {X : ℝ} (hX0 : 0 ≤ X) (hX : X < 1) : idealsNormLe K X = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun 𝔞 h => ?_
  rw [mem_idealsNormLe hX0] at h
  linarith [one_le_absNorm h.1]

lemma finite_absNorm_le_real (K : Type*) [Field K] [NumberField K] (s : ℝ) :
    Finite {I : Ideal (𝓞 K) // (Ideal.absNorm I : ℝ) ≤ s} := by
  have h := Ring.HasFiniteQuotients.finite_absNorm_le (S := 𝓞 K) ⌊s⌋₊
  refine Finite.of_injective
    (fun I => (⟨I.1, h.mem_toFinset.mpr (Nat.le_floor I.2)⟩ : h.toFinset)) ?_
  intro I J hIJ
  exact Subtype.ext (congrArg (fun x : h.toFinset => (x : Ideal (𝓞 K))) hIJ)

lemma card_le_natCard {α : Type*} (F : Finset α) (p : α → Prop) (hfin : Finite {x // p x})
    (h : ∀ x ∈ F, p x) : F.card ≤ Nat.card {x // p x} := by
  haveI := Fintype.ofFinite {x // p x}
  rw [Nat.card_eq_fintype_card, ← Fintype.card_coe F]
  exact Fintype.card_le_of_injective (fun x : F => (⟨x.1, h x.1 x.2⟩ : {x // p x}))
    (fun x y hxy => Subtype.ext (congrArg (fun z : {x // p x} => (z : α)) hxy))

/-- **Ideal count.** `#{𝔞 ≠ 0 : N𝔞 ≤ X} ≤ C X`. -/
theorem exists_card_idealsNormLe_le (K : Type*) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 0 ≤ X → ((idealsNormLe K X).card : ℝ) ≤ C * X := by
  obtain ⟨L, hL⟩ : ∃ L : ℝ, Tendsto (fun s : ℝ =>
      (Nat.card {I : Ideal (𝓞 K) // (Ideal.absNorm I : ℝ) ≤ s} : ℝ) / s) atTop (𝓝 L) :=
    ⟨_, NumberField.Ideal.tendsto_norm_le_div_atTop K⟩
  have hev := (tendsto_order.1 hL).2 (L + 1) (lt_add_one L)
  obtain ⟨s0, hs0⟩ := Filter.eventually_atTop.mp hev
  set s1 : ℝ := max s0 1 with hs1def
  have hs1pos : 0 < s1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  set D : ℝ := (Nat.card {I : Ideal (𝓞 K) // (Ideal.absNorm I : ℝ) ≤ s1} : ℝ) with hD
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  refine ⟨max D (|L| + 1) + 1, by positivity, fun X hX => ?_⟩
  have hCD : D ≤ max D (|L| + 1) + 1 := by linarith [le_max_left D (|L| + 1)]
  have hCL : L + 1 ≤ max D (|L| + 1) + 1 := by
    linarith [le_max_right D (|L| + 1), le_abs_self L]
  by_cases hX1 : X < 1
  · rw [idealsNormLe_eq_empty hX hX1, card_empty, Nat.cast_zero]
    positivity
  · push_neg at hX1
    have hcard : ((idealsNormLe K X).card : ℝ) ≤
        Nat.card {I : Ideal (𝓞 K) // (Ideal.absNorm I : ℝ) ≤ X} := by
      exact_mod_cast card_le_natCard _ _ (finite_absNorm_le_real K X)
        (fun I hI => ((mem_idealsNormLe hX).mp hI).2)
    by_cases hXs : X ≤ s1
    · haveI := finite_absNorm_le_real K s1
      have hmono : Nat.card {I : Ideal (𝓞 K) // (Ideal.absNorm I : ℝ) ≤ X} ≤
          Nat.card {I : Ideal (𝓞 K) // (Ideal.absNorm I : ℝ) ≤ s1} :=
        Nat.card_le_card_of_injective
          (fun I => (⟨I.1, I.2.trans hXs⟩ : {I : Ideal (𝓞 K) // (Ideal.absNorm I : ℝ) ≤ s1}))
          (fun I J h => Subtype.ext (congrArg
            (fun z : {I : Ideal (𝓞 K) // (Ideal.absNorm I : ℝ) ≤ s1} => (z : Ideal (𝓞 K))) h))
      have hmono' : (Nat.card {I : Ideal (𝓞 K) // (Ideal.absNorm I : ℝ) ≤ X} : ℝ) ≤ D := by
        rw [hD]; exact_mod_cast hmono
      calc ((idealsNormLe K X).card : ℝ) ≤ D := hcard.trans hmono'
        _ ≤ D * X := le_mul_of_one_le_right hD0 hX1
        _ ≤ (max D (|L| + 1) + 1) * X := mul_le_mul_of_nonneg_right hCD hX
    · push_neg at hXs
      have hXpos : 0 < X := by linarith
      have h1 := hs0 X ((le_max_left s0 1).trans hXs.le)
      rw [div_lt_iff₀ hXpos] at h1
      calc ((idealsNormLe K X).card : ℝ) ≤ (L + 1) * X := hcard.trans h1.le
        _ ≤ (max D (|L| + 1) + 1) * X := mul_le_mul_of_nonneg_right hCL hX

/-! ## The harmonic sum over ideals -/

/-- `Σ_{𝔞 ∈ I_X} 1/N𝔞`. -/
noncomputable def harm (K : Type*) [Field K] [NumberField K] (X : ℝ) : ℝ :=
  ∑ 𝔞 ∈ idealsNormLe K X, (1 : ℝ) / Ideal.absNorm 𝔞

lemma harm_nonneg (X : ℝ) : 0 ≤ harm K X := sum_nonneg fun _ _ => by positivity

lemma harm_mono {X Y : ℝ} (hX : 0 ≤ X) (hXY : X ≤ Y) : harm K X ≤ harm K Y :=
  sum_le_sum_of_subset_of_nonneg (idealsNormLe_mono hX hXY) (fun _ _ _ => by positivity)

lemma harm_double {C0 : ℝ}
    (hC0 : ∀ X : ℝ, 0 ≤ X → ((idealsNormLe K X).card : ℝ) ≤ C0 * X) {X : ℝ} (hX : 1 ≤ X) :
    harm K (2 * X) ≤ harm K X + 2 * C0 := by
  have hX0 : 0 ≤ X := by linarith
  have h2X0 : 0 ≤ 2 * X := by linarith
  have hsub := idealsNormLe_mono (K := K) hX0 (by linarith : X ≤ 2 * X)
  have hsd : ∑ 𝔞 ∈ idealsNormLe K (2 * X) \ idealsNormLe K X, (1 : ℝ) / Ideal.absNorm 𝔞 ≤
      2 * C0 := by
    calc ∑ 𝔞 ∈ idealsNormLe K (2 * X) \ idealsNormLe K X, (1 : ℝ) / Ideal.absNorm 𝔞
        ≤ ∑ 𝔞 ∈ idealsNormLe K (2 * X) \ idealsNormLe K X, 1 / X := by
          refine sum_le_sum fun 𝔞 h𝔞 => ?_
          rw [Finset.mem_sdiff, mem_idealsNormLe h2X0, mem_idealsNormLe hX0] at h𝔞
          have hgt : X < Ideal.absNorm 𝔞 := by
            by_contra hle
            push_neg at hle
            exact h𝔞.2 ⟨h𝔞.1.1, hle⟩
          exact one_div_le_one_div_of_le (by linarith) hgt.le
      _ = ((idealsNormLe K (2 * X) \ idealsNormLe K X).card : ℝ) * (1 / X) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ((idealsNormLe K (2 * X)).card : ℝ) * (1 / X) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast card_le_card sdiff_subset
      _ ≤ (C0 * (2 * X)) * (1 / X) :=
          mul_le_mul_of_nonneg_right (hC0 _ h2X0) (by positivity)
      _ = 2 * C0 := by field_simp
  calc harm K (2 * X)
      = ∑ 𝔞 ∈ idealsNormLe K (2 * X) \ idealsNormLe K X, (1 : ℝ) / Ideal.absNorm 𝔞 +
          ∑ 𝔞 ∈ idealsNormLe K X, (1 : ℝ) / Ideal.absNorm 𝔞 := (sum_sdiff hsub).symm
    _ ≤ 2 * C0 + harm K X := add_le_add hsd le_rfl
    _ = harm K X + 2 * C0 := add_comm _ _

lemma harm_pow {C0 : ℝ}
    (hC0 : ∀ X : ℝ, 0 ≤ X → ((idealsNormLe K X).card : ℝ) ≤ C0 * X) (k : ℕ) :
    harm K ((2 : ℝ) ^ k) ≤ C0 + 2 * C0 * k := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, mul_zero, add_zero]
    calc harm K 1 ≤ ∑ 𝔞 ∈ idealsNormLe K 1, (1 : ℝ) := by
          refine sum_le_sum fun 𝔞 h𝔞 => ?_
          have h := (mem_idealsNormLe (zero_le_one)).mp h𝔞
          rw [div_le_one (by linarith [one_le_absNorm h.1])]
          exact one_le_absNorm h.1
      _ = ((idealsNormLe K 1).card : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
      _ ≤ C0 * 1 := hC0 1 zero_le_one
      _ = C0 := mul_one _
  | succ k ih =>
    have h2 : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := by ring
    rw [h2]
    have := harm_double hC0 (one_le_pow₀ (one_le_two : (1 : ℝ) ≤ 2) : (1 : ℝ) ≤ 2 ^ k)
    push_cast
    linarith

/-- **Harmonic sum over ideals.** `Σ_{N𝔞 ≤ X} 1/N𝔞 ≤ C (1 + log X)`. -/
theorem exists_harm_le (K : Type*) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X → harm K X ≤ C * (1 + Real.log X) := by
  obtain ⟨C0, hC0pos, hC0⟩ := exists_card_idealsNormLe_le K
  refine ⟨4 * C0, by positivity, fun X hX => ?_⟩
  have hXpos : 0 < X := by linarith
  set k : ℕ := ⌈Real.logb 2 X⌉₊ with hk
  have hk1 : Real.logb 2 X ≤ k := Nat.le_ceil _
  have hk2 : (k : ℝ) < Real.logb 2 X + 1 :=
    Nat.ceil_lt_add_one (Real.logb_nonneg one_lt_two hX)
  have hXk : X ≤ (2 : ℝ) ^ k := by
    calc X = (2 : ℝ) ^ (Real.logb 2 X) :=
          (Real.rpow_logb two_pos (by norm_num) hXpos).symm
      _ ≤ (2 : ℝ) ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hk1
      _ = (2 : ℝ) ^ k := Real.rpow_natCast 2 k
  have hlx : 0 ≤ Real.log X := Real.log_nonneg hX
  have hlog : Real.logb 2 X ≤ 2 * Real.log X := by
    have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    unfold Real.logb
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hk3 : (k : ℝ) ≤ 2 * Real.log X + 1 := by linarith
  have h4 := mul_le_mul_of_nonneg_left hk3 (by positivity : (0 : ℝ) ≤ 2 * C0)
  calc harm K X ≤ harm K ((2 : ℝ) ^ k) := harm_mono hXpos.le hXk
    _ ≤ C0 + 2 * C0 * k := harm_pow hC0 k
    _ ≤ 4 * C0 * (1 + Real.log X) := by nlinarith

/-! ## Reindexing `(𝔪, 𝔡 | 𝔪) ↔ (𝔡, 𝔥)`, `𝔪 = 𝔡𝔥` -/

theorem sum_divisors_reindex {X : ℝ} (hX : 0 ≤ X) (G : Ideal (𝓞 K) → Ideal (𝓞 K) → ℝ) :
    ∑ 𝔪 ∈ idealsNormLe K X, ∑ d ∈ idealDivs 𝔪, G d 𝔪 =
      ∑ d ∈ idealsNormLe K X, ∑ h ∈ idealsNormLe K (X / Ideal.absNorm d), G d (d * h) := by
  have h1 : ∀ 𝔪 ∈ idealsNormLe K X, ∑ d ∈ idealDivs 𝔪, G d 𝔪 =
      ∑ d ∈ idealsNormLe K X, if d ∣ 𝔪 then G d 𝔪 else 0 := by
    intro 𝔪 h𝔪
    have hm := (mem_idealsNormLe hX).mp h𝔪
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext d
    rw [mem_idealDivs hm.1, mem_filter, mem_idealsNormLe hX]
    constructor
    · intro hd
      refine ⟨⟨ne_bot_of_dvd hm.1 hd, ?_⟩, hd⟩
      have hle : Ideal.absNorm d ≤ Ideal.absNorm 𝔪 :=
        Nat.le_of_dvd (absNorm_pos hm.1) (map_dvd Ideal.absNorm hd)
      have hle' : (Ideal.absNorm d : ℝ) ≤ Ideal.absNorm 𝔪 := by exact_mod_cast hle
      exact hle'.trans hm.2
    · exact fun h => h.2
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun d hd => ?_
  have hd' := (mem_idealsNormLe hX).mp hd
  have hNd : (0 : ℝ) < Ideal.absNorm d := by linarith [one_le_absNorm hd'.1]
  rw [← sum_filter]
  symm
  refine sum_nbij (fun h => d * h) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro h hh
    rw [mem_idealsNormLe (div_nonneg hX hNd.le)] at hh
    rw [mem_filter, mem_idealsNormLe hX]
    refine ⟨⟨mul_ne_zero hd'.1 hh.1, ?_⟩, dvd_mul_right d h⟩
    rw [map_mul, Nat.cast_mul]
    have h3 := (le_div_iff₀ hNd).mp hh.2
    linarith [mul_comm (Ideal.absNorm h : ℝ) (Ideal.absNorm d : ℝ)]
  · intro h _ h' _ e
    exact mul_left_cancel₀ (show d ≠ 0 from hd'.1) e
  · intro 𝔪 h𝔪
    rw [mem_coe, mem_filter, mem_idealsNormLe hX] at h𝔪
    obtain ⟨⟨hm0, hmX⟩, h, rfl⟩ := h𝔪
    have hh0 : h ≠ ⊥ := by
      rintro rfl
      exact hm0 (by simp)
    refine ⟨h, ?_, rfl⟩
    rw [mem_coe, mem_idealsNormLe (div_nonneg hX hNd.le)]
    refine ⟨hh0, ?_⟩
    rw [map_mul, Nat.cast_mul] at hmX
    rw [le_div_iff₀ hNd]
    linarith [mul_comm (Ideal.absNorm h : ℝ) (Ideal.absNorm d : ℝ)]

/-! ## The divisor function over ideals -/

/-- `τ_K(𝔪)`: the number of ideal divisors of `𝔪`. -/
noncomputable def tauK (𝔪 : Ideal (𝓞 K)) : ℝ := ((idealDivs 𝔪).card : ℝ)

lemma tauK_nonneg (𝔪 : Ideal (𝓞 K)) : 0 ≤ tauK 𝔪 := by unfold tauK; positivity

/-- `τ_K` is submultiplicative. -/
theorem tauK_mul_le {d h : Ideal (𝓞 K)} (hd : d ≠ ⊥) (hh : h ≠ ⊥) :
    tauK (d * h) ≤ tauK d * tauK h := by
  unfold tauK
  rw [← Nat.cast_mul, ← card_product]
  have hsurj : Set.SurjOn (fun p : Ideal (𝓞 K) × Ideal (𝓞 K) => p.1 * p.2)
      (↑(idealDivs d ×ˢ idealDivs h)) (↑(idealDivs (d * h))) := by
    intro t ht
    rw [mem_coe, mem_idealDivs (mul_ne_zero hd hh)] at ht
    have hut : t ⊔ d ∣ t := Ideal.dvd_iff_le.mpr le_sup_left
    have hud : t ⊔ d ∣ d := Ideal.dvd_iff_le.mpr le_sup_right
    obtain ⟨v, hv⟩ := hut
    obtain ⟨d', hd'⟩ := hud
    have hu0 : t ⊔ d ≠ 0 := ne_bot_of_dvd hd ⟨d', hd'⟩
    have hsup : v ⊔ d' = ⊤ := by
      have h1 : (t ⊔ d) * (v ⊔ d') = (t ⊔ d) * ⊤ := by
        rw [Ideal.mul_sup, ← hv, ← hd', Ideal.mul_top]
      exact mul_left_cancel₀ hu0 h1
    have hvdh : v ∣ d' * h := by
      have h1 : (t ⊔ d) * v ∣ (t ⊔ d) * (d' * h) := by
        rw [← hv, ← mul_assoc, ← hd']; exact ht
      exact (mul_dvd_mul_iff_left hu0).mp h1
    have hvh : v ∣ h := by
      rw [Ideal.dvd_iff_le]
      have h2 : h * d' ≤ v := by
        rw [mul_comm]; exact Ideal.dvd_iff_le.mp hvdh
      have h3 : h * v ≤ v := Ideal.mul_le_right
      calc h = h * (v ⊔ d') := by rw [hsup, Ideal.mul_top]
        _ = h * v ⊔ h * d' := Ideal.mul_sup _ _ _
        _ ≤ v := sup_le h3 h2
    refine ⟨(t ⊔ d, v), ?_, hv.symm⟩
    rw [mem_coe, mem_product, mem_idealDivs hd, mem_idealDivs hh]
    exact ⟨⟨d', hd'⟩, hvh⟩
  exact_mod_cast card_le_card_of_surjOn _ hsurj

lemma sum_tauK_le {C0 : ℝ}
    (hC0 : ∀ X : ℝ, 0 ≤ X → ((idealsNormLe K X).card : ℝ) ≤ C0 * X) {Y : ℝ} (hY : 0 ≤ Y) :
    ∑ 𝔪 ∈ idealsNormLe K Y, tauK 𝔪 ≤ C0 * Y * harm K Y := by
  have e : ∑ 𝔪 ∈ idealsNormLe K Y, tauK 𝔪 =
      ∑ 𝔪 ∈ idealsNormLe K Y, ∑ _d ∈ idealDivs 𝔪, (1 : ℝ) := by
    refine sum_congr rfl fun 𝔪 _ => ?_
    unfold tauK
    rw [sum_const, nsmul_eq_mul, mul_one]
  have hre := sum_divisors_reindex hY (fun (_ _ : Ideal (𝓞 K)) => (1 : ℝ))
  beta_reduce at hre
  rw [e, hre]
  unfold harm
  rw [mul_sum]
  refine sum_le_sum fun d hd => ?_
  have hd' := (mem_idealsNormLe hY).mp hd
  have hNd : (0 : ℝ) < Ideal.absNorm d := by linarith [one_le_absNorm hd'.1]
  rw [sum_const, nsmul_eq_mul, mul_one]
  calc ((idealsNormLe K (Y / Ideal.absNorm d)).card : ℝ)
      ≤ C0 * (Y / Ideal.absNorm d) := hC0 _ (div_nonneg hY hNd.le)
    _ = C0 * Y * (1 / Ideal.absNorm d) := by ring

/-- **Second moment of the ideal divisor function.** -/
theorem exists_sum_tauK_sq_le (K : Type*) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
      ∑ 𝔪 ∈ idealsNormLe K X, tauK 𝔪 ^ 2 ≤ C * X * (1 + Real.log X) ^ 3 := by
  obtain ⟨C0, hC0pos, hC0⟩ := exists_card_idealsNormLe_le K
  obtain ⟨Ch, hChpos, hCh⟩ := exists_harm_le K
  refine ⟨C0 * Ch ^ 3, by positivity, fun X hX => ?_⟩
  have hX0 : 0 ≤ X := by linarith
  have hC0nn : 0 ≤ C0 := hC0pos.le
  set Hh : ℝ := harm K X with hHh
  have hH : Hh ≤ Ch * (1 + Real.log X) := hCh X hX
  have hH0 : 0 ≤ Hh := harm_nonneg X
  -- step A
  have hA : ∑ 𝔪 ∈ idealsNormLe K X, tauK 𝔪 ^ 2 =
      ∑ d ∈ idealsNormLe K X, ∑ h ∈ idealsNormLe K (X / Ideal.absNorm d), tauK (d * h) := by
    have hre := sum_divisors_reindex hX0 (fun (_ 𝔪 : Ideal (𝓞 K)) => tauK 𝔪)
    beta_reduce at hre
    rw [← hre]
    refine sum_congr rfl fun 𝔪 _ => ?_
    rw [sum_const, nsmul_eq_mul, sq]
    rfl
  -- step B
  have hB : ∀ d ∈ idealsNormLe K X,
      ∑ h ∈ idealsNormLe K (X / Ideal.absNorm d), tauK (d * h) ≤
        tauK d * (C0 * (X / Ideal.absNorm d) * Hh) := by
    intro d hd
    have hd' := (mem_idealsNormLe hX0).mp hd
    have hNd1 : (1 : ℝ) ≤ Ideal.absNorm d := one_le_absNorm hd'.1
    have hNd : (0 : ℝ) < Ideal.absNorm d := by linarith
    have hq0 : 0 ≤ X / Ideal.absNorm d := div_nonneg hX0 hNd.le
    have hqX : X / Ideal.absNorm d ≤ X := div_le_self hX0 hNd1
    calc ∑ h ∈ idealsNormLe K (X / Ideal.absNorm d), tauK (d * h)
        ≤ ∑ h ∈ idealsNormLe K (X / Ideal.absNorm d), tauK d * tauK h :=
          sum_le_sum fun h hh => tauK_mul_le hd'.1 ((mem_idealsNormLe hq0).mp hh).1
      _ = tauK d * ∑ h ∈ idealsNormLe K (X / Ideal.absNorm d), tauK h := (mul_sum _ _ _).symm
      _ ≤ tauK d * (C0 * (X / Ideal.absNorm d) * harm K (X / Ideal.absNorm d)) :=
          mul_le_mul_of_nonneg_left (sum_tauK_le hC0 hq0) (tauK_nonneg d)
      _ ≤ tauK d * (C0 * (X / Ideal.absNorm d) * Hh) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (harm_mono hq0 hqX) (mul_nonneg hC0nn hq0))
            (tauK_nonneg d)
  -- step C
  have hC : ∑ d ∈ idealsNormLe K X, tauK d * (1 / (Ideal.absNorm d : ℝ)) ≤ Hh ^ 2 := by
    have e : ∑ d ∈ idealsNormLe K X, tauK d * (1 / (Ideal.absNorm d : ℝ)) =
        ∑ d ∈ idealsNormLe K X, ∑ _u ∈ idealDivs d, 1 / (Ideal.absNorm d : ℝ) := by
      refine sum_congr rfl fun d _ => ?_
      rw [sum_const, nsmul_eq_mul]
      rfl
    have hre := sum_divisors_reindex hX0
      (fun (_ d : Ideal (𝓞 K)) => 1 / (Ideal.absNorm d : ℝ))
    beta_reduce at hre
    rw [e, hre]
    calc ∑ u ∈ idealsNormLe K X, ∑ v ∈ idealsNormLe K (X / Ideal.absNorm u),
          1 / (Ideal.absNorm (u * v) : ℝ)
        ≤ ∑ u ∈ idealsNormLe K X, 1 / (Ideal.absNorm u : ℝ) * Hh := by
          refine sum_le_sum fun u hu => ?_
          have hu' := (mem_idealsNormLe hX0).mp hu
          have hNu1 : (1 : ℝ) ≤ Ideal.absNorm u := one_le_absNorm hu'.1
          have hNu : (0 : ℝ) < Ideal.absNorm u := by linarith
          have hq0 : 0 ≤ X / Ideal.absNorm u := div_nonneg hX0 hNu.le
          have hqX : X / Ideal.absNorm u ≤ X := div_le_self hX0 hNu1
          calc ∑ v ∈ idealsNormLe K (X / Ideal.absNorm u), 1 / (Ideal.absNorm (u * v) : ℝ)
              = ∑ v ∈ idealsNormLe K (X / Ideal.absNorm u),
                  1 / (Ideal.absNorm u : ℝ) * (1 / (Ideal.absNorm v : ℝ)) := by
                refine sum_congr rfl fun v _ => ?_
                rw [map_mul, Nat.cast_mul]
                ring
            _ = 1 / (Ideal.absNorm u : ℝ) * harm K (X / Ideal.absNorm u) :=
                (mul_sum _ _ _).symm
            _ ≤ 1 / (Ideal.absNorm u : ℝ) * Hh :=
                mul_le_mul_of_nonneg_left (harm_mono hq0 hqX) (by positivity)
      _ = Hh * Hh := by rw [← sum_mul]; rfl
      _ = Hh ^ 2 := (sq Hh).symm
  calc ∑ 𝔪 ∈ idealsNormLe K X, tauK 𝔪 ^ 2
      = ∑ d ∈ idealsNormLe K X, ∑ h ∈ idealsNormLe K (X / Ideal.absNorm d), tauK (d * h) := hA
    _ ≤ ∑ d ∈ idealsNormLe K X, tauK d * (C0 * (X / Ideal.absNorm d) * Hh) := sum_le_sum hB
    _ = C0 * X * Hh * ∑ d ∈ idealsNormLe K X, tauK d * (1 / (Ideal.absNorm d : ℝ)) := by
        rw [mul_sum]
        exact sum_congr rfl fun d _ => by ring
    _ ≤ C0 * X * Hh * Hh ^ 2 := mul_le_mul_of_nonneg_left hC (by positivity)
    _ = C0 * X * Hh ^ 3 := by ring
    _ ≤ C0 * X * (Ch * (1 + Real.log X)) ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hH0 hH 3) (by positivity)
    _ = C0 * Ch ^ 3 * X * (1 + Real.log X) ^ 3 := by ring

/-- **Second moment of divisor-bounded coefficients.** -/
theorem exists_sum_sq_le_of_norm_le_tauK (K : Type*) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X → ∀ A : Ideal (𝓞 K) → ℂ,
      (∀ 𝔪 ∈ idealsNormLe K X, ‖A 𝔪‖ ≤ tauK 𝔪) →
      ∑ 𝔪 ∈ idealsNormLe K X, ‖A 𝔪‖ ^ 2 ≤ C * X * (1 + Real.log X) ^ 3 := by
  obtain ⟨C, hC, h⟩ := exists_sum_tauK_sq_le K
  exact ⟨C, hC, fun X hX A hA => (sum_le_sum fun 𝔪 h𝔪 =>
    pow_le_pow_left₀ (norm_nonneg _) (hA 𝔪 h𝔪) 2).trans (h X hX)⟩

/-- Vaughan's Type II coefficient `A(𝔪) = Σ_{𝔡 | 𝔪} μ_{>U}(𝔡)` is bounded by `τ_K(𝔪)`. -/
lemma norm_divisorSum_truncGt_mobiusK_le (U : ℝ) (𝔪 : Ideal (𝓞 K)) :
    ‖((∑ d ∈ idealDivs 𝔪, truncGt U mobiusK d : ℝ) : ℂ)‖ ≤ tauK 𝔪 := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  unfold tauK
  rw [← nsmul_one, ← sum_const]
  refine sum_le_sum fun d _ => ?_
  unfold truncGt
  split_ifs
  · exact abs_mobiusK_le d
  · simp

/-! ## The von Mangoldt side -/

lemma vonMangoldtK_nonneg (c : Ideal (𝓞 K)) : 0 ≤ vonMangoldtK c := by
  unfold vonMangoldtK
  split_ifs
  · exact Real.log_natCast_nonneg _
  · exact le_rfl

lemma vonMangoldtK_le_log {c : Ideal (𝓞 K)} (hc : c ≠ ⊥) :
    vonMangoldtK c ≤ Real.log (Ideal.absNorm c) := by
  rw [← sum_idealDivs_vonMangoldtK c hc]
  exact single_le_sum (f := vonMangoldtK) (fun d _ => vonMangoldtK_nonneg d)
    ((mem_idealDivs hc).mpr dvd_rfl)

/-- **Second moment of `Λ_K`.** -/
theorem exists_sum_vonMangoldtK_sq_le (K : Type*) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
      ∑ 𝔢 ∈ idealsNormLe K X, vonMangoldtK 𝔢 ^ 2 ≤ C * X * Real.log X ^ 2 := by
  obtain ⟨C0, hC0pos, hC0⟩ := exists_card_idealsNormLe_le K
  refine ⟨C0, hC0pos, fun X hX => ?_⟩
  have hX0 : 0 ≤ X := by linarith
  calc ∑ 𝔢 ∈ idealsNormLe K X, vonMangoldtK 𝔢 ^ 2
      ≤ ∑ 𝔢 ∈ idealsNormLe K X, Real.log X ^ 2 := by
        refine sum_le_sum fun 𝔢 h𝔢 => ?_
        have h := (mem_idealsNormLe hX0).mp h𝔢
        have h1 : vonMangoldtK 𝔢 ≤ Real.log X :=
          (vonMangoldtK_le_log h.1).trans
            (Real.log_le_log (by linarith [one_le_absNorm h.1]) h.2)
        exact pow_le_pow_left₀ (vonMangoldtK_nonneg 𝔢) h1 2
    _ = ((idealsNormLe K X).card : ℝ) * Real.log X ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ C0 * X * Real.log X ^ 2 := mul_le_mul_of_nonneg_right (hC0 X hX0) (by positivity)

/-! ## The Type II shape of Vaughan's last term -/

/-- `Σ_{𝔡𝔢𝔣 = 𝔠} f(𝔡) g(𝔢) = Σ_{𝔪𝔢 = 𝔠} (Σ_{𝔡 | 𝔪} f(𝔡)) g(𝔢)`. -/
theorem conv3_eq_sum_pairs {c : Ideal (𝓞 K)} (hc : c ≠ ⊥) (f g : Ideal (𝓞 K) → ℝ) :
    conv3 c f g = ∑ 𝔪 ∈ idealDivs c, ∑ 𝔢 ∈ idealDivs c,
      if 𝔪 * 𝔢 = c then (∑ d ∈ idealDivs 𝔪, f d) * g 𝔢 else 0 := by
  unfold conv3
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun e he => ?_
  obtain ⟨m0, hm0⟩ := (mem_idealDivs hc).mp he
  have he0 : e ≠ ⊥ := ne_bot_of_dvd hc ((mem_idealDivs hc).mp he)
  have hm00 : m0 ≠ ⊥ := by
    rintro rfl
    exact hc (by rw [hm0]; simp)
  have hm0c : m0 ∈ idealDivs c := (mem_idealDivs hc).mpr ⟨e, by rw [hm0, mul_comm]⟩
  -- left side
  have hL : ∑ d ∈ idealDivs c, (if d * e ∣ c then f d * g e else 0) =
      (∑ d ∈ idealDivs m0, f d) * g e := by
    rw [← sum_filter, filter_mul_dvd_eq hc hm0, sum_mul]
  -- right side
  have hR : ∑ 𝔪 ∈ idealDivs c, (if 𝔪 * e = c then (∑ d ∈ idealDivs 𝔪, f d) * g e else 0) =
      (∑ d ∈ idealDivs m0, f d) * g e := by
    rw [sum_eq_single_of_mem m0 hm0c]
    · rw [if_pos (by rw [hm0, mul_comm])]
    · intro 𝔪 _ hne
      rw [if_neg]
      intro h
      apply hne
      have h2 : e * 𝔪 = e * m0 := by rw [mul_comm, h, hm0]
      exact mul_left_cancel₀ (show e ≠ 0 from he0) h2
  rw [hL, hR]

end ManinKP.Kai.TypeII
