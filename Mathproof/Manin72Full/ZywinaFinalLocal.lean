module

public import Mathproof.Manin72Full.ZywinaRegionsGood
public import Mathproof.Manin72Full.ZywinaLocalBridge

@[expose] public section

/-! # Zywina route, lane 17: local image bounds at `q₁ = (a)` and `q₂ = (a + b)`

Zywina Lemma 2.2(iii), (iv), (v) give `|Im δ_{d,q₁}| = 2`, `|Im δ_{1,q₂}| = 2` and
`|Im δ_{D,q₂}| = 4` (`D` not a square in `K_{q₂}`), by Tate's algorithm.  For the Cassels count
only LOWER bounds are needed (they give an UPPER bound for `Sel^φ̂`), and these are elementary:

* `two_le_finCard_of_odd`: if `α'² - 4β' = 8a(a+b)³d²` has odd valuation, the class of the
  `2`-torsion point is a nontrivial element of the image (`q₁`, `q₂`);
* `four_le_finCard_q₂`: at `q₂` with `d` a non-square unit, the explicit point with
  `x = 8a(a+b)d(1 + (a+b)(d-1)/(8a))` (Hensel) gives a second independent class.
-/

namespace ManinKP.ZywinaFinal

open IsDedekindDomain NumberField ManinKP.ZywinaPhiHat ManinKP.ZywinaRegions

section Group

variable {G : Type*} [Group G]

theorem four_le_card_subgroup (H : Subgroup G) [Finite H] {a b : G} (ha : a ∈ H) (hb : b ∈ H)
    (h2 : ∀ c : G, c * c = 1) (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hab : a * b ≠ 1) :
    4 ≤ Nat.card H := by
  classical
  have hne_ab : a ≠ b := by rintro rfl; exact hab (h2 a)
  have hne_b : b ≠ a * b := by
    intro e; apply ha1
    have : a * b = 1 * b := by rw [← e, one_mul]
    exact mul_right_cancel this
  have hne_a : a ≠ a * b := by
    intro e; apply hb1
    have : a * b = a * 1 := by rw [← e, mul_one]
    exact mul_left_cancel this
  let s : Finset G := {1, a, b, a * b}
  have hs : s.card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hne_b]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne_ab, hne_a⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨Ne.symm ha1, Ne.symm hb1, Ne.symm hab⟩
  have hsub : ∀ x ∈ s, x ∈ H := by
    intro x hx
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact one_mem _
    · exact ha
    · exact hb
    · exact mul_mem ha hb
  have := Nat.card_le_card_of_injective (fun x : s => (⟨x.1, hsub x.1 x.2⟩ : H))
    (fun x y hxy => Subtype.ext (by have := congrArg Subtype.val hxy; exact this))
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, hs] at this
  exact this

theorem two_le_card_subgroup (H : Subgroup G) [Finite H] {a : G} (ha : a ∈ H) (ha1 : a ≠ 1) :
    2 ≤ Nat.card H := by
  have : 1 < Nat.card H := by
    rw [Finite.one_lt_card_iff_nontrivial]
    exact ⟨⟨⟨a, ha⟩, 1, fun e => ha1 (congrArg Subtype.val e)⟩⟩
  omega

end Group

section Local

variable {K : Type*} [Field K] [NumberField K] (p : HeightOneSpectrum (𝓞 K))

theorem finite_sqCl_odd (hp2 : (2 : 𝓞 K) ∉ p.asIdeal) : Finite (SqCl (p.adicCompletion K)) :=
  Nat.finite_of_card_ne_zero (by rw [card_sqCl_odd p hp2]; norm_num)

theorem zywina_B' (a b d : K) : zA a b d ^ 2 - 4 * zB a b d = 8 * a * (a + b) ^ 3 * d ^ 2 := by
  simp only [zA, zB]; ring

theorem zywina_A' (a b d : K) : -2 * zA a b d = -8 * a * (a + b) * d := by
  simp only [zA]; ring

/-- **Lower bound `|Im δ_{d,p}| ≥ 2`** when `α'² - 4β'` has odd valuation (Zywina Lemma 2.2(iii)
at `q₁`, (iv) at `q₂`): the image of `(0,0) ∈ E'_d(K_p)` is a non-square class. -/
theorem two_le_finCard_of_odd (hp2 : (2 : 𝓞 K) ∉ p.asIdeal) {a b d : K} {m : ℤ} (hm : Odd m)
    (hB : p.valuation K (zA a b d ^ 2 - 4 * zB a b d) = WithZero.exp m) :
    2 ≤ finCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) p := by
  haveI := finite_sqCl_odd p hp2
  set B := algebraMap K (p.adicCompletion K) (zA a b d ^ 2 - 4 * zB a b d)
  have hvB : Valued.v B = WithZero.exp m := by rw [val_algebraMap, hB]
  have hB0 : B ≠ 0 := fun h => by rw [h, map_zero] at hvB; exact WithZero.zero_ne_coe hvB
  unfold finCard
  refine two_le_card_subgroup _ (Subgroup.subset_closure (Or.inl rfl)) ?_
  rw [Ne, sqClass_eq_one_iff hB0]
  exact not_isSquare_of_val_exp hm hvB

/-- At `q₁`: `v(a) = 1`, `a + b`, `d` units. -/
theorem two_le_finCard_q₁ (hp2 : (2 : 𝓞 K) ∉ p.asIdeal) {a b d : K}
    (ha : p.valuation K a = WithZero.exp (-1)) (hab : p.valuation K (a + b) = 1)
    (hd : p.valuation K d = 1) :
    2 ≤ finCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) p := by
  have h2 : p.valuation K (2 : K) = 1 := by
    rw [← val_algebraMap, map_ofNat]; exact TauHilbert.adicCompletion_val_two p hp2
  refine two_le_finCard_of_odd p hp2 (m := -1) ⟨-1, by norm_num⟩ ?_
  rw [zywina_B', show (8 : K) = 2 ^ 3 by norm_num]
  simp only [map_mul, map_pow, h2, ha, hab, hd, one_pow, one_mul, mul_one]

/-- At `q₂`: `a`, `d` units, `v(a + b) = 1`. -/
theorem two_le_finCard_q₂ (hp2 : (2 : 𝓞 K) ∉ p.asIdeal) {a b d : K}
    (ha : p.valuation K a = 1) (hab : p.valuation K (a + b) = WithZero.exp (-1))
    (hd : p.valuation K d = 1) :
    2 ≤ finCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) p := by
  have h2 : p.valuation K (2 : K) = 1 := by
    rw [← val_algebraMap, map_ofNat]; exact TauHilbert.adicCompletion_val_two p hp2
  refine two_le_finCard_of_odd p hp2 (m := -3) ⟨-2, by norm_num⟩ ?_
  rw [zywina_B', show (8 : K) = 2 ^ 3 by norm_num]
  simp only [map_mul, map_pow, h2, ha, hab, hd, one_pow, one_mul, mul_one, ← WithZero.exp_nsmul]
  norm_num

theorem isSquare_of_isSquare_mul_sq' {F : Type*} [Field F] {x y : F} (hy : y ≠ 0)
    (h : IsSquare (x * y ^ 2)) : IsSquare x := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c / y, by field_simp; linear_combination hc⟩

/-- **Lower bound `|Im δ_{d,q₂}| ≥ 4`** for `d` a non-square unit at `q₂` (Zywina Lemma 2.2(v)):
the classes of `(0,0)` (valuation `3`) and of the point with `x = 8a(a+b)d·t`,
`t = 1 + (a+b)(d-1)/(8a)` (valuation `1`, ratio `[d] ≠ 1`) are independent. -/
theorem four_le_finCard_q₂ (hp2 : (2 : 𝓞 K) ∉ p.asIdeal) {a b d : K}
    (ha : p.valuation K a = 1) (hab : p.valuation K (a + b) = WithZero.exp (-1))
    (hd : p.valuation K d = 1) (hdns : ¬ ZywinaSelmer.IsLocSq p d) :
    4 ≤ finCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) p := by
  haveI := finite_sqCl_odd p hp2
  set ι := algebraMap K (p.adicCompletion K)
  have h2 : Valued.v (2 : p.adicCompletion K) = 1 := TauHilbert.adicCompletion_val_two p hp2
  have h8 : Valued.v (8 : p.adicCompletion K) = 1 := by
    rw [show (8 : p.adicCompletion K) = 2 ^ 3 by norm_num, map_pow, h2, one_pow]
  have h80 : (8 : p.adicCompletion K) ≠ 0 := fun h => by rw [h, map_zero] at h8; exact zero_ne_one h8
  set α := ι a
  set σ := ι (a + b)
  set δ := ι d
  have va : Valued.v α = 1 := by rw [val_algebraMap, ha]
  have vs : Valued.v σ = WithZero.exp (-1) := by rw [val_algebraMap, hab]
  have vd : Valued.v δ = 1 := by rw [val_algebraMap, hd]
  have hα0 : α ≠ 0 := fun h => by rw [h, map_zero] at va; exact zero_ne_one va
  have hσ0 : σ ≠ 0 := fun h => by rw [h, map_zero] at vs; exact WithZero.zero_ne_coe vs
  have hδ0 : δ ≠ 0 := fun h => by rw [h, map_zero] at vd; exact zero_ne_one vd
  set A := ι (-2 * zA a b d)
  set B := ι (zA a b d ^ 2 - 4 * zB a b d)
  have hA : A = -8 * α * σ * δ := by
    simp only [A, α, σ, δ, ι, zA, map_mul, map_neg, map_ofNat, map_add]; ring
  have hB : B = 8 * α * σ ^ 3 * δ ^ 2 := by
    simp only [B, α, σ, δ, ι, zA, zB, map_mul, map_sub, map_pow, map_ofNat, map_add]; ring
  have vσ1 : Valued.v σ < 1 := by rw [vs]; exact WithZero.exp_lt_exp.mpr (by norm_num)
  set c := (δ - 1) / (8 * α)
  have vc : Valued.v c ≤ 1 := by
    have h1 : Valued.v (δ - 1) ≤ 1 := by
      refine le_trans (Valuation.map_sub _ _ _) ?_
      rw [vd, map_one, max_self]
    rw [map_div₀, map_mul, h8, va, one_mul, div_one]; exact h1
  have vsc : Valued.v (σ * c) < 1 := by
    rw [map_mul]
    calc Valued.v σ * Valued.v c ≤ Valued.v σ * 1 := mul_le_mul' le_rfl vc
      _ = Valued.v σ := mul_one _
      _ < 1 := vσ1
  set t := 1 + σ * c
  have ht1 : Valued.v (t - 1) < 1 := by simp only [t, add_sub_cancel_left]; exact vsc
  have vt : Valued.v t = 1 := Valuation.map_one_add_of_lt _ vsc
  have ht0 : t ≠ 0 := fun h => by rw [h, map_zero] at vt; exact zero_ne_one vt
  have htsq : IsSquare t := TauHilbert.adicCompletion_isSquare_of_val_sub_one_lt p hp2 t ht1
  set x := 8 * α * σ * δ * t
  have hx0 : x ≠ 0 := by simp only [x]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero h80 hα0) hσ0) hδ0) ht0
  have vx : Valued.v x = WithZero.exp (-1) := by
    simp only [x, map_mul, h8, va, vs, vd, vt, one_mul, mul_one]
  -- `x` is the abscissa of a point of `E'_d(K_p)`
  set s₀ := 8 * α * σ ^ 2 * δ ^ 2
  have hs0 : s₀ ≠ 0 := by
    simp only [s₀]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero h80 hα0) (pow_ne_zero 2 hσ0))
      (pow_ne_zero 2 hδ0)
  set W := 2 * δ - 1 + σ * c * (δ - 1)
  have vW : Valued.v W ≤ 1 := by
    have e1 : Valued.v (2 * δ - 1) ≤ 1 := by
      refine le_trans (Valuation.map_sub _ _ _) ?_
      rw [map_mul, h2, vd, one_mul, map_one, max_self]
    have e2 : Valued.v (σ * c * (δ - 1)) ≤ 1 := by
      rw [map_mul]
      have h1 : Valued.v (δ - 1) ≤ 1 := by
        refine le_trans (Valuation.map_sub _ _ _) ?_
        rw [vd, map_one, max_self]
      calc Valued.v (σ * c) * Valued.v (δ - 1) ≤ 1 * 1 := mul_le_mul' vsc.le h1
        _ = 1 := one_mul 1
    exact le_trans (Valuation.map_add _ _ _) (max_le e1 e2)
  set E := σ * c * W
  have vE : Valued.v E < 1 := by
    rw [map_mul]
    calc Valued.v (σ * c) * Valued.v W ≤ Valued.v (σ * c) * 1 := mul_le_mul' le_rfl vW
      _ = Valued.v (σ * c) := mul_one _
      _ < 1 := vsc
  have key : x ^ 3 + A * x ^ 2 + B * x - s₀ ^ 2 = 64 * α ^ 2 * σ ^ 4 * δ ^ 3 * E := by
    rw [hA, hB]; simp only [x, t, E, W, c, s₀]; field_simp; ring
  have vP : Valued.v (64 * α ^ 2 * σ ^ 4 * δ ^ 3) = Valued.v (s₀ ^ 2) := by
    have h64 : Valued.v (64 : p.adicCompletion K) = 1 := by
      rw [show (64 : p.adicCompletion K) = 2 ^ 6 by norm_num, map_pow, h2, one_pow]
    simp only [s₀, map_mul, map_pow, h64, h8, va, vd, one_pow, one_mul, mul_one]
    rw [← pow_mul]
  have hP0 : Valued.v (s₀ ^ 2) ≠ 0 := (Valuation.ne_zero_iff _).2 (pow_ne_zero 2 hs0)
  have hclose : Valued.v (x ^ 3 + A * x ^ 2 + B * x - s₀ ^ 2) < Valued.v (s₀ ^ 2) := by
    rw [key, map_mul, vP]
    calc Valued.v (s₀ ^ 2) * Valued.v E < Valued.v (s₀ ^ 2) * 1 :=
          mul_lt_mul_of_pos_left vE (zero_lt_iff.2 hP0)
      _ = Valued.v (s₀ ^ 2) := mul_one _
  obtain ⟨y, hy⟩ := isSquare_of_close p hp2 hs0 hclose
  have hmx : sqClass x ∈ kummerImage A B :=
    Subgroup.subset_closure (Or.inr ⟨x, y, hx0, by rw [hy, sq], rfl⟩)
  have hmB : sqClass B ∈ kummerImage A B := Subgroup.subset_closure (Or.inl rfl)
  have hB0 : B ≠ 0 := by
    rw [hB]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero h80 hα0) (pow_ne_zero 3 hσ0))
      (pow_ne_zero 2 hδ0)
  have vB : Valued.v B = WithZero.exp (-3) := by
    rw [hB]; simp only [map_mul, map_pow, h8, va, vs, vd, one_pow, one_mul, mul_one,
      ← WithZero.exp_nsmul]; norm_num
  unfold finCard
  change 4 ≤ Nat.card (kummerImage A B)
  refine four_le_card_subgroup _ hmB hmx sqClass_mul_self ?_ ?_ ?_
  · rw [Ne, sqClass_eq_one_iff hB0]; exact not_isSquare_of_val_exp ⟨-2, by norm_num⟩ vB
  · rw [Ne, sqClass_eq_one_iff hx0]; exact not_isSquare_of_val_exp ⟨-1, by norm_num⟩ vx
  · rw [← sqClass_mul hB0 hx0, Ne, sqClass_eq_one_iff (mul_ne_zero hB0 hx0)]
    intro hsq
    have h1 : IsSquare (δ * t) := by
      refine isSquare_of_isSquare_mul_sq' (y := 8 * α * σ ^ 2 * δ)
        (mul_ne_zero (mul_ne_zero (mul_ne_zero h80 hα0) (pow_ne_zero 2 hσ0)) hδ0) ?_
      convert hsq using 1; rw [hB]; simp only [x]; ring
    apply hdns
    obtain ⟨r, hr⟩ := h1
    obtain ⟨u, hu⟩ := htsq
    have hu0 : u ≠ 0 := by rintro rfl; exact ht0 (by rw [hu, mul_zero])
    exact ⟨r / u, by field_simp; rw [sq r, ← hr, hu]; ring⟩

end Local


end ManinKP.ZywinaFinal

