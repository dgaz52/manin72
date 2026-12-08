module

public import Mathproof.Manin72Full.Kai.MinorTypeICount

@[expose] public section

/-! # K3: counting ideals of bounded norm

Unconditional. Uses Mathlib's `NumberField.Ideal.tendsto_norm_le_div_atTop`, which gives
`#{𝔡 : N𝔡 ≤ s} ~ c_K s`.

* `mem_idealsNormLe`.
* `exists_card_idealsNormLe_le`: `#{𝔡 ≠ 0 : N𝔡 ≤ s} ≤ C s` for `s ≥ 1`.
* `exists_harmonic_idealsNormLe_le`: `Σ_{N𝔡 ≤ U} 1/N𝔡 ≤ C (1 + log U)` for `U ≥ 1`.
* `sum_multiples_le`: `Σ_{N𝔡 ≤ U, 𝔮 | 𝔡} 1/N𝔡 ≤ (1/N𝔮) Σ_{N𝔢 ≤ U} 1/N𝔢`.
-/

namespace ManinKP.Kai

open NumberField Finset Filter Topology

variable {K : Type*} [Field K] [NumberField K]

lemma mem_idealsNormLe {U : ℝ} (hU : 0 ≤ U) {d : Ideal (𝓞 K)} :
    d ∈ idealsNormLe K U ↔ d ≠ ⊥ ∧ (Ideal.absNorm d : ℝ) ≤ U := by
  unfold idealsNormLe
  rw [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq, Nat.le_floor_iff hU]
  tauto

lemma card_idealsNormLe_le_natCard {s : ℝ} (hs : 0 ≤ s) :
    ((idealsNormLe K s).card : ℝ) ≤
      (Nat.card {I : Ideal (𝓞 K) // (Ideal.absNorm I : ℝ) ≤ s} : ℝ) := by
  have hfin : {I : Ideal (𝓞 K) | (Ideal.absNorm I : ℝ) ≤ s}.Finite := by
    refine (Ring.HasFiniteQuotients.finite_absNorm_le (S := 𝓞 K) ⌊s⌋₊).subset fun I hI => ?_
    simp only [Set.mem_setOf_eq] at hI ⊢
    exact Nat.le_floor hI
  have hsub : ((idealsNormLe K s : Finset (Ideal (𝓞 K))) : Set (Ideal (𝓞 K))) ⊆
      {I : Ideal (𝓞 K) | (Ideal.absNorm I : ℝ) ≤ s} := fun I hI =>
    ((mem_idealsNormLe hs).mp hI).2
  have h := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_coe_finset] at h
  rw [← Nat.card_coe_set_eq] at h
  exact_mod_cast h

theorem exists_card_idealsNormLe_le :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 1 ≤ s → ((idealsNormLe K s).card : ℝ) ≤ C * s := by
  obtain ⟨c, h⟩ : ∃ c : ℝ, Tendsto (fun s : ℝ ↦
      (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I ≤ s} : ℝ) / s) atTop (𝓝 c) :=
    ⟨_, NumberField.Ideal.tendsto_norm_le_div_atTop K⟩
  obtain ⟨X0, hX0⟩ := eventually_atTop.mp (h.eventually (gt_mem_nhds (lt_add_one c)))
  set X := max X0 1
  have hX1 : 1 ≤ X := le_max_right _ _
  have hbound : ∀ s, X ≤ s → ((idealsNormLe K s).card : ℝ) ≤ (|c| + 1) * s := by
    intro s hs
    have hs0 : 0 < s := lt_of_lt_of_le one_pos (hX1.trans hs)
    have h1 := hX0 s ((le_max_left _ _).trans hs)
    rw [div_lt_iff₀ hs0] at h1
    calc ((idealsNormLe K s).card : ℝ) ≤ _ := card_idealsNormLe_le_natCard hs0.le
      _ ≤ (c + 1) * s := h1.le
      _ ≤ (|c| + 1) * s := by gcongr; exact le_abs_self c
  refine ⟨(|c| + 1) * X, by positivity, fun s hs => ?_⟩
  rcases le_total X s with hXs | hsX
  · calc ((idealsNormLe K s).card : ℝ) ≤ (|c| + 1) * s := hbound s hXs
      _ ≤ (|c| + 1) * X * s := by
        rw [mul_right_comm]; exact le_mul_of_one_le_right (by positivity) hX1
  · have hmono : idealsNormLe K s ⊆ idealsNormLe K X := fun d hd => by
      rw [mem_idealsNormLe (by linarith)] at hd
      rw [mem_idealsNormLe (by linarith)]
      exact ⟨hd.1, hd.2.trans hsX⟩
    calc ((idealsNormLe K s).card : ℝ) ≤ (idealsNormLe K X).card := by
          exact_mod_cast card_le_card hmono
      _ ≤ (|c| + 1) * X := hbound X le_rfl
      _ ≤ (|c| + 1) * X * s := le_mul_of_one_le_right (by positivity) hs

lemma inv_le_two_mul_pow_clog (m : ℕ) (hm : 1 ≤ m) :
    ((m : ℝ))⁻¹ ≤ 2 * ((2 : ℝ) ^ Nat.clog 2 m)⁻¹ := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have key : (2 : ℝ) ^ Nat.clog 2 m ≤ 2 * m := by
    rcases Nat.lt_or_ge 1 m with h1 | h1
    · have h := Nat.pow_pred_clog_lt_self 2 h1
      have hpos : 0 < Nat.clog 2 m := Nat.clog_pos (by norm_num) h1
      obtain ⟨p, hp⟩ : ∃ p, Nat.clog 2 m = p + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
      rw [hp, Nat.pred_succ] at h
      rw [hp, pow_succ]
      have h' : ((2 ^ p : ℕ) : ℝ) < m := by exact_mod_cast h
      push_cast at h'
      linarith
    · have : m = 1 := le_antisymm h1 hm
      subst this; simp
  rw [inv_le_comm₀ hm0 (by positivity), mul_inv, inv_inv]
  calc (2 : ℝ)⁻¹ * 2 ^ Nat.clog 2 m ≤ 2⁻¹ * (2 * m) := by gcongr
    _ = m := by ring

theorem exists_harmonic_idealsNormLe_le :
    ∃ C : ℝ, 0 < C ∧ ∀ U : ℝ, 1 ≤ U →
      ∑ d ∈ idealsNormLe K U, ((Ideal.absNorm d : ℝ))⁻¹ ≤ C * (1 + Real.log U) := by
  obtain ⟨C, hC, hcard⟩ := exists_card_idealsNormLe_le (K := K)
  refine ⟨2 * C * (2 + (Real.log 2)⁻¹), by have := Real.log_pos one_lt_two; positivity, fun U hU => ?_⟩
  set J := Nat.clog 2 ⌊U⌋₊
  have hU0 : 0 ≤ U := zero_le_one.trans hU
  -- each term
  have hterm : ∀ d ∈ idealsNormLe K U, ((Ideal.absNorm d : ℝ))⁻¹ ≤
      2 * ∑ j ∈ range (J + 1),
        (if (Ideal.absNorm d : ℝ) ≤ 2 ^ j then ((2 : ℝ) ^ j)⁻¹ else 0) := by
    intro d hd
    rw [mem_idealsNormLe hU0] at hd
    have hN1 : 1 ≤ Ideal.absNorm d := by
      rw [Nat.one_le_iff_ne_zero, Ne, Ideal.absNorm_eq_zero_iff]; exact hd.1
    set j0 := Nat.clog 2 (Ideal.absNorm d)
    have hj0 : j0 ∈ range (J + 1) := by
      rw [mem_range, Nat.lt_succ_iff]
      exact Nat.clog_mono_right 2 (Nat.le_floor hd.2)
    have hle : (Ideal.absNorm d : ℝ) ≤ 2 ^ j0 := by
      exact_mod_cast Nat.le_pow_clog (by norm_num) _
    refine (inv_le_two_mul_pow_clog _ hN1).trans ?_
    gcongr
    refine le_trans ?_ (single_le_sum (f := fun j => if (Ideal.absNorm d : ℝ) ≤ 2 ^ j then
      ((2 : ℝ) ^ j)⁻¹ else 0) (fun j _ => by split_ifs <;> positivity) hj0)
    rw [if_pos hle]
  have hcount : ∀ j : ℕ, ((idealsNormLe K U).filter
      (fun d => (Ideal.absNorm d : ℝ) ≤ 2 ^ j)).card ≤ (idealsNormLe K (2 ^ j)).card := by
    intro j
    refine card_le_card fun d hd => ?_
    rw [mem_filter, mem_idealsNormLe hU0] at hd
    rw [mem_idealsNormLe (by positivity)]
    exact ⟨hd.1.1, hd.2⟩
  calc ∑ d ∈ idealsNormLe K U, ((Ideal.absNorm d : ℝ))⁻¹
      ≤ ∑ d ∈ idealsNormLe K U, 2 * ∑ j ∈ range (J + 1),
          (if (Ideal.absNorm d : ℝ) ≤ 2 ^ j then ((2 : ℝ) ^ j)⁻¹ else 0) := sum_le_sum hterm
    _ = 2 * ∑ j ∈ range (J + 1), ((2 : ℝ) ^ j)⁻¹ *
          (((idealsNormLe K U).filter (fun d => (Ideal.absNorm d : ℝ) ≤ 2 ^ j)).card : ℝ) := by
        rw [← mul_sum, sum_comm]
        congr 1
        refine sum_congr rfl fun j _ => ?_
        rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ 2 * ∑ j ∈ range (J + 1), ((2 : ℝ) ^ j)⁻¹ * (C * 2 ^ j) := by
        gcongr with j _
        exact (by exact_mod_cast hcount j : _ ≤ ((idealsNormLe K (2 ^ j)).card : ℝ)).trans
          (hcard _ (one_le_pow₀ (by norm_num)))
    _ = 2 * C * (J + 1) := by
        rw [mul_assoc]
        congr 1
        rw [show ∑ j ∈ range (J + 1), ((2 : ℝ) ^ j)⁻¹ * (C * 2 ^ j) =
            ∑ j ∈ range (J + 1), C from sum_congr rfl fun j _ => by field_simp]
        rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ 2 * C * (2 + (Real.log 2)⁻¹) * (1 + Real.log U) := by
        have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
        have hlog := Real.log_nonneg hU
        have hJ : (J : ℝ) ≤ 1 + Real.log U / Real.log 2 := by
          rcases Nat.lt_or_ge 1 ⌊U⌋₊ with h1 | h1
          · have h := Nat.pow_pred_clog_lt_self 2 h1
            have hpred : ((J.pred : ℕ) : ℝ) * Real.log 2 < Real.log U := by
              rw [← Real.log_pow]
              have h' : ((2 ^ J.pred : ℕ) : ℝ) < ⌊U⌋₊ := by exact_mod_cast h
              have h'' : ((2 : ℝ) ^ J.pred) < U :=
                (by exact_mod_cast h' : (2 : ℝ) ^ J.pred < ⌊U⌋₊).trans_le (Nat.floor_le hU0)
              exact Real.log_lt_log (by positivity) h''
            have hJp : (J : ℝ) ≤ J.pred + 1 := by
              have : J ≤ J.pred + 1 := by cases J <;> simp
              exact_mod_cast this
            have : ((J.pred : ℕ) : ℝ) ≤ Real.log U / Real.log 2 := by
              rw [le_div_iff₀ hl2]; exact hpred.le
            linarith
          · have : J = 0 := Nat.clog_of_right_le_one h1 2
            rw [this]; push_cast; have := div_nonneg hlog hl2.le; linarith
        have hinv : 0 < (Real.log 2)⁻¹ := inv_pos.mpr hl2
        have hdiv : Real.log U / Real.log 2 = (Real.log 2)⁻¹ * Real.log U := by
          rw [div_eq_inv_mul]
        rw [hdiv] at hJ
        have : (J : ℝ) + 1 ≤ (2 + (Real.log 2)⁻¹) * (1 + Real.log U) := by nlinarith
        calc 2 * C * ((J : ℝ) + 1) ≤ 2 * C * ((2 + (Real.log 2)⁻¹) * (1 + Real.log U)) := by
              gcongr
          _ = _ := by ring


open Classical in
/-- **Multiples of `𝔮`.** -/
theorem sum_multiples_le {q : Ideal (𝓞 K)} (hq : q ≠ ⊥) {U : ℝ} (hU : 0 ≤ U) :
    ∑ d ∈ (idealsNormLe K U).filter (fun d => d ≤ q), ((Ideal.absNorm d : ℝ))⁻¹ ≤
      ((Ideal.absNorm q : ℝ))⁻¹ * ∑ e ∈ idealsNormLe K U, ((Ideal.absNorm e : ℝ))⁻¹ := by
  classical
  have hsub : (idealsNormLe K U).filter (fun d => d ≤ q) ⊆
      ((idealsNormLe K U).image (q * ·)) := by
    intro d hd
    rw [mem_filter, mem_idealsNormLe hU] at hd
    obtain ⟨e, rfl⟩ := Ideal.dvd_iff_le.mpr hd.2
    have he : e ≠ ⊥ := fun h => hd.1.1 (by rw [h, Ideal.mul_bot])
    refine mem_image.mpr ⟨e, ?_, rfl⟩
    rw [mem_idealsNormLe hU]
    refine ⟨he, le_trans ?_ hd.1.2⟩
    rw [map_mul, Nat.cast_mul]
    have h1 : (1 : ℝ) ≤ Ideal.absNorm q := by
      have : Ideal.absNorm q ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) h1
  have hinj : Set.InjOn (q * ·) (idealsNormLe K U : Set (Ideal (𝓞 K))) :=
    fun x _ y _ h => mul_left_cancel₀ hq h
  calc ∑ d ∈ (idealsNormLe K U).filter (fun d => d ≤ q), ((Ideal.absNorm d : ℝ))⁻¹
      ≤ ∑ d ∈ (idealsNormLe K U).image (q * ·), ((Ideal.absNorm d : ℝ))⁻¹ :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = ∑ e ∈ idealsNormLe K U, ((Ideal.absNorm (q * e) : ℝ))⁻¹ := sum_image hinj
    _ = ((Ideal.absNorm q : ℝ))⁻¹ * ∑ e ∈ idealsNormLe K U, ((Ideal.absNorm e : ℝ))⁻¹ := by
        rw [mul_sum]
        refine sum_congr rfl fun e _ => ?_
        rw [map_mul, Nat.cast_mul, mul_inv]

end ManinKP.Kai
