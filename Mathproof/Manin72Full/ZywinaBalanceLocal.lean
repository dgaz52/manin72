module

public import Mathproof.Manin72Full.ZywinaRegionsDyadicGlobal

@[expose] public section

/-! # Lane 20: Zywina Lemma 2.2(iv), (viii), (ix) (local image sizes used for the λ-balance)

Zywina, arXiv 2505.16960, Lemma 2.2. All at a prime `p ∤ 2`, for `E'_d : y² = x³ − 8a(a+b)d x² +
8a(a+b)³d² x`, in lane 10's `finCard` form.

* `finCard_eq_two_of_case010_one` : (iv), `(v(a), v(a+b)) = (0, 1)`, `d = 1`: `|Im| = 2`.
* `finCard_eq_four_of_case020_sq` : (viii), `(0, 2)`, `d = 1`, `−2a(a+b)` a square: `|Im| = 4`.
* `finCard_eq_two_of_case020_nonsq` : (ix), `(0, 2)`, `d` a unit nonsquare, `−2a(a+b)` a square:
  `|Im| = 2`.
No Tate's algorithm: upper bounds by dominant terms (the tie cases of (iv) are residue
congruences), lower bounds by explicit points lifted by Hensel.
-/

namespace ManinKP.ZywinaBalance

open ManinKP.ZywinaPhiHat ManinKP.ZywinaRegions ManinKP.ZywinaDyadic
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField

section Tools

variable {F : Type*} [Field F]

theorem sqClass_zero : sqClass (0 : F) = 1 := by unfold sqClass; simp

theorem sqClass_sq (y : F) : sqClass (y ^ 2) = 1 := by
  rcases eq_or_ne y 0 with rfl | hy
  · rw [zero_pow two_ne_zero]; exact sqClass_zero
  · exact (sqClass_eq_one_iff (pow_ne_zero 2 hy)).2 ⟨y, sq y⟩

theorem eq_of_mul_eq_one_sqCl {g h : SqCl F} (H : g * h = 1) : h = g := by
  calc h = g * g * h := by rw [sqClass_mul_self, one_mul]
    _ = g := by rw [mul_assoc, H, mul_one]

theorem card_closure_eq_two {g : SqCl F} (hg : g ≠ 1) :
    Nat.card (Subgroup.closure ({g} : Set (SqCl F))) = 2 := by
  rw [← Subgroup.zpowers_eq_closure, Nat.card_zpowers]
  exact orderOf_eq_prime (by rw [sq]; exact sqClass_mul_self g) hg

end Tools

macro "vexp" : tactic => `(tactic| (simp only [one_mul, mul_one, ← WithZero.exp_nsmul, ← WithZero.exp_add, WithZero.exp_lt_exp, WithZero.exp_le_exp, WithZero.exp_inj, nsmul_eq_mul] <;> (try push_cast) <;> omega))

section Odd

variable {K : Type} [Field K] [NumberField K] (p : HeightOneSpectrum (𝓞 K))

theorem val_four (hp2 : (2 : 𝓞 K) ∉ p.asIdeal) : Valued.v (4 : p.adicCompletion K) = 1 := by
  rw [show (4 : p.adicCompletion K) = 2 * 2 by norm_num, map_mul,
    ManinKP.TauHilbert.adicCompletion_val_two p hp2, one_mul]

/-- Dominant-term comparison at an odd place. -/
theorem dom (hp2 : (2 : 𝓞 K) ∉ p.asIdeal) {f M : p.adicCompletion K} (hM : M ≠ 0)
    (h : Valued.v (f - M) < Valued.v M) : sqClass f = sqClass M := by
  refine sqClass_eq_of_close (henselFour_adic p) hM ?_
  rw [val_four p hp2, one_mul]; exact h

theorem ne_zero_of_val_exp {z : p.adicCompletion K} {m : ℤ} (h : Valued.v z = WithZero.exp m) :
    z ≠ 0 := fun h0 => by rw [h0, map_zero] at h; exact WithZero.zero_ne_coe h

theorem exp_neg_lt_one {m : ℤ} (hm : 0 < m) : WithZero.exp (-m) < 1 := by
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega

/-- Valuation `1` of a difference whose terms both have valuation `≤ 1`, when not `< 1`. -/
theorem val_sub_eq_one {u s : p.adicCompletion K} (hu : Valued.v u = 1) (hs : Valued.v s = 1)
    (h : ¬ Valued.v (u - s) < 1) : Valued.v (u - s) = 1 :=
  le_antisymm ((Valuation.map_sub _ _ _).trans (max_le hu.le hs.le)) (not_lt.1 h)

/-- **Zywina Lemma 2.2(iv), inclusion** (`m = (0,1,0)`, `d = 1`): on
`y² = x³ − sϖ x² + sϖ³ x` with `v(ϖ) = 1`, `s` a unit, every `x ≠ 0` has class `1` or `[sϖ]`.
The tie cases `ord x = 1, 2` force `x/ϖ ≡ s` resp. `x/ϖ² ≡ 1` modulo `ϖ`. -/
theorem classes_case010 (hp2 : (2 : 𝓞 K) ∉ p.asIdeal) {ϖ s x y : p.adicCompletion K}
    (hϖ : Valued.v ϖ = WithZero.exp (-1)) (hs : Valued.v s = 1) (hx : x ≠ 0)
    (hxy : y ^ 2 = x ^ 3 + -(s * ϖ) * x ^ 2 + s * ϖ ^ 3 * x) :
    sqClass x = 1 ∨ sqClass x = sqClass (s * ϖ) := by
  have hϖ0 := ne_zero_of_val_exp p hϖ
  have hs0 : s ≠ 0 := fun h => by rw [h, map_zero] at hs; exact zero_ne_one hs
  set f := x ^ 3 + -(s * ϖ) * x ^ 2 + s * ϖ ^ 3 * x with hfdef
  have hf1 : sqClass f = 1 := by rw [← hxy]; exact sqClass_sq y
  have hfsq : IsSquare f := ⟨y, by rw [← hxy, sq]⟩
  have hvx : Valued.v x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  set m := WithZero.log (Valued.v x)
  have hm : Valued.v x = WithZero.exp m := (WithZero.exp_log hvx).symm
  have hsϖ0 : s * ϖ ≠ 0 := mul_ne_zero hs0 hϖ0
  rcases (show 0 ≤ m ∨ m = -1 ∨ m = -2 ∨ m ≤ -3 by omega) with h | h | h | h
  · -- `x³` dominates
    left
    have hc := dom p hp2 (pow_ne_zero 3 hx) (f := f) (by
      rw [hfdef, show x ^ 3 + -(s * ϖ) * x ^ 2 + s * ϖ ^ 3 * x - x ^ 3 =
        -(s * ϖ) * x ^ 2 + s * ϖ ^ 3 * x by ring]
      refine Valuation.map_add_lt _ ?_ ?_
      · rw [map_mul, Valuation.map_neg, map_mul, map_pow, map_pow, hs, hϖ, hm]; vexp
      · rw [map_mul, map_mul, map_pow, map_pow, hs, hϖ, hm]; vexp)
    rw [hf1, show x ^ 3 = x * x ^ 2 by ring, sqClass_mul_sq hx hx] at hc
    exact hc.symm
  · -- `ord x = 1`
    set u := x / ϖ with hu
    have hxu : x = ϖ * u := by rw [hu]; field_simp
    have hvu : Valued.v u = 1 := by
      rw [hu, map_div₀, hm, hϖ, h, div_self WithZero.exp_ne_zero]
    have hu0 : u ≠ 0 := fun h0 => by rw [h0, map_zero] at hvu; exact zero_ne_one hvu
    have hfe : f = ϖ ^ 3 * (u * (u * (u - s) + s * ϖ)) := by rw [hfdef, hxu]; ring
    by_cases hc : Valued.v (u - s) < 1
    · right
      have hus : sqClass u = sqClass s := dom p hp2 hs0 (by rw [hs]; exact hc)
      rw [hxu, sqClass_mul hϖ0 hu0, hus, sqClass_mul hs0 hϖ0, mul_comm]
    · exfalso
      have h1 := val_sub_eq_one p hvu hs hc
      have hsm : Valued.v (s * ϖ) < Valued.v (u * (u - s)) := by
        rw [map_mul, map_mul, hs, hϖ, hvu, h1, one_mul, one_mul]
        exact exp_neg_lt_one (by norm_num)
      have hv : Valued.v f = WithZero.exp (-3) := by
        rw [hfe, map_mul, map_mul, Valuation.map_add_eq_of_lt_left _ hsm, map_mul, map_pow, hϖ,
          hvu, h1]
        all_goals vexp
      exact not_isSquare_of_val_exp (by decide) hv hfsq
  · -- `ord x = 2`
    set u := x / ϖ ^ 2 with hu
    have hxu : x = ϖ ^ 2 * u := by rw [hu]; field_simp
    have hvu : Valued.v u = 1 := by
      rw [hu, map_div₀, map_pow, hm, hϖ, h, ← WithZero.exp_nsmul]
      norm_num
    have hu0 : u ≠ 0 := fun h0 => by rw [h0, map_zero] at hvu; exact zero_ne_one hvu
    have hfe : f = ϖ ^ 5 * (u * (ϖ * u ^ 2 + s * (1 - u))) := by rw [hfdef, hxu]; ring
    by_cases hc : Valued.v (u - 1) < 1
    · left
      have hus : sqClass u = sqClass (1 : p.adicCompletion K) :=
        dom p hp2 one_ne_zero (by rw [map_one]; exact hc)
      rw [hxu, mul_comm, sqClass_mul_sq hu0 hϖ0, hus, sqClass_one]
    · exfalso
      have h1 := val_sub_eq_one p hvu (map_one _) hc
      have h1' : Valued.v (1 - u) = 1 := by rw [← Valuation.map_neg, neg_sub]; exact h1
      have hsm : Valued.v (ϖ * u ^ 2) < Valued.v (s * (1 - u)) := by
        rw [map_mul, map_mul, map_pow, hs, hϖ, hvu, h1', one_pow, mul_one, mul_one]
        exact exp_neg_lt_one (by norm_num)
      have hv : Valued.v f = WithZero.exp (-5) := by
        rw [hfe, map_mul, map_mul, Valuation.map_add_eq_of_lt_right _ hsm, map_mul, map_pow, hϖ,
          hvu, hs, h1']
        all_goals vexp
      exact not_isSquare_of_val_exp (by decide) hv hfsq
  · -- `sϖ³x` dominates
    right
    have hM : s * ϖ ^ 3 * x ≠ 0 := mul_ne_zero (mul_ne_zero hs0 (pow_ne_zero 3 hϖ0)) hx
    have hc := dom p hp2 hM (f := f) (by
      rw [hfdef, show x ^ 3 + -(s * ϖ) * x ^ 2 + s * ϖ ^ 3 * x - s * ϖ ^ 3 * x =
        x ^ 3 + -(s * ϖ) * x ^ 2 by ring]
      refine Valuation.map_add_lt _ ?_ ?_
      · rw [map_pow, map_mul, map_mul, map_pow, hs, hϖ, hm]; vexp
      · rw [map_mul, Valuation.map_neg, map_mul, map_pow, map_mul, map_mul, map_pow, hs, hϖ, hm]
        vexp)
    rw [hf1, show s * ϖ ^ 3 * x = s * ϖ * x * ϖ ^ 2 by ring,
      sqClass_mul_sq (mul_ne_zero hsϖ0 hx) hϖ0, sqClass_mul hsϖ0 hx] at hc
    exact eq_of_mul_eq_one_sqCl hc.symm

theorem val_eight (hp2 : (2 : 𝓞 K) ∉ p.asIdeal) : Valued.v (8 : p.adicCompletion K) = 1 := by
  rw [show (8 : p.adicCompletion K) = 2 ^ 3 by norm_num, map_pow,
    ManinKP.TauHilbert.adicCompletion_val_two p hp2, one_pow]

/-- **Zywina Lemma 2.2(iv)** for `d = 1`: at `p ∤ 2` with `(v(a), v(a+b)) = (0, 1)`, the local image
of `δ_{1,p}` on `E'_1` has order `2` (it is `⟨[2a(a+b)]⟩`). -/
theorem finCard_eq_two_of_case010_one (hp2 : (2 : 𝓞 K) ∉ p.asIdeal) {a b : K}
    (ha : p.valuation K a = 1) (hab : p.valuation K (a + b) = WithZero.exp (-1)) :
    finCard (-2 * zA a b 1) (zA a b 1 ^ 2 - 4 * zB a b 1) p = 2 := by
  set ι := algebraMap K (p.adicCompletion K)
  set s := 8 * ι a with hsdef
  set ϖ := ι (a + b) with hϖdef
  have hs : Valued.v s = 1 := by rw [hsdef, map_mul, val_eight p hp2, val_algebraMap, ha, one_mul]
  have hϖ : Valued.v ϖ = WithZero.exp (-1) := by rw [hϖdef, val_algebraMap, hab]
  have hA : ι (-2 * zA a b 1) = -(s * ϖ) := by
    simp only [hsdef, hϖdef, zA, map_mul, map_neg, map_ofNat, map_add, map_one]; ring
  have hB : ι (zA a b 1 ^ 2 - 4 * zB a b 1) = s * ϖ ^ 3 := by
    simp only [hsdef, hϖdef, zA, zB, map_mul, map_sub, map_pow, map_ofNat, map_add, map_one]; ring
  unfold finCard
  rw [hA, hB]
  have hϖ0 := ne_zero_of_val_exp p hϖ
  have hs0 : s ≠ 0 := fun h => by rw [h, map_zero] at hs; exact zero_ne_one hs
  have hsϖ0 : s * ϖ ≠ 0 := mul_ne_zero hs0 hϖ0
  have hg : sqClass (s * ϖ) ≠ 1 := fun h =>
    not_isSquare_of_val_exp (m := -1) (by decide) (by rw [map_mul, hs, hϖ, one_mul])
      ((sqClass_eq_one_iff hsϖ0).1 h)
  have hBc : sqClass (s * ϖ ^ 3) = sqClass (s * ϖ) := by
    rw [show s * ϖ ^ 3 = s * ϖ * ϖ ^ 2 by ring]; exact sqClass_mul_sq hsϖ0 hϖ0
  have heq : kummerImage (-(s * ϖ)) (s * ϖ ^ 3) = Subgroup.closure {sqClass (s * ϖ)} := by
    refine le_antisymm ((Subgroup.closure_le _).2 ?_) ((Subgroup.closure_le _).2
      (Set.singleton_subset_iff.2 (Subgroup.subset_closure (Or.inl hBc.symm))))
    rintro _ (rfl | ⟨x, y, hx, hxy, rfl⟩)
    · rw [hBc]; exact Subgroup.subset_closure rfl
    · rcases classes_case010 p hp2 hϖ hs hx hxy with h | h
      · rw [h]; exact Subgroup.one_mem _
      · rw [h]; exact Subgroup.subset_closure rfl
  rw [heq]; exact card_closure_eq_two hg

theorem isSquare_of_sqClass_eq_one {z : p.adicCompletion K} (h : sqClass z = 1) : IsSquare z := by
  rcases eq_or_ne z 0 with rfl | hz
  · exact ⟨0, by ring⟩
  · exact (sqClass_eq_one_iff hz).1 h

/-- A fixed uniformizer coming from `K`. -/
theorem exists_unif : ∃ π : p.adicCompletion K, Valued.v π = WithZero.exp (-1) := by
  obtain ⟨π₀, hπ₀⟩ := p.valuation_exists_uniformizer K
  exact ⟨algebraMap K _ π₀, by rw [val_algebraMap, hπ₀]⟩

/-- **Zywina Lemma 2.2(viii)** for `d = 1`: at `p ∤ 2` with `(v(a), v(a+b)) = (0, 2)` and
`−2a(a+b)` a square in `K_p`, the local image of `δ_{1,p}` is everything (`|Im| = 4`). Every `x`
of valuation `3` is the abscissa of a point (the `x²` term dominates and has square coefficient). -/
theorem finCard_eq_four_of_case020_sq (hp2 : (2 : 𝓞 K) ∉ p.asIdeal) {a b : K}
    (ha : p.valuation K a = 1) (hab : p.valuation K (a + b) = WithZero.exp (-2))
    (hsq : IsSquare (algebraMap K (p.adicCompletion K) (-2 * a * (a + b)))) :
    finCard (-2 * zA a b 1) (zA a b 1 ^ 2 - 4 * zB a b 1) p = 4 := by
  set ι := algebraMap K (p.adicCompletion K)
  set s := 8 * ι a with hsdef
  set w := ι (a + b) with hwdef
  have hs : Valued.v s = 1 := by rw [hsdef, map_mul, val_eight p hp2, val_algebraMap, ha, one_mul]
  have hw : Valued.v w = WithZero.exp (-2) := by rw [hwdef, val_algebraMap, hab]
  have hA : ι (-2 * zA a b 1) = -(s * w) := by
    simp only [hsdef, hwdef, zA, map_mul, map_neg, map_ofNat, map_add, map_one]; ring
  have hB : ι (zA a b 1 ^ 2 - 4 * zB a b 1) = s * w ^ 3 := by
    simp only [hsdef, hwdef, zA, zB, map_mul, map_sub, map_pow, map_ofNat, map_add, map_one]; ring
  unfold finCard
  rw [hA, hB]
  have hs0 : s ≠ 0 := fun h => by rw [h, map_zero] at hs; exact zero_ne_one hs
  have hw0 := ne_zero_of_val_exp p hw
  obtain ⟨r, hr⟩ := hsq
  have hAsq : sqClass (-(s * w)) = 1 := by
    rw [show -(s * w) = (2 * r) ^ 2 by
      rw [show (2 * r) ^ 2 = 4 * (r * r) by ring, ← hr, hsdef, hwdef]
      simp only [map_mul, map_neg, map_ofNat, map_add]; ring]
    exact sqClass_sq _
  obtain ⟨π, hπ⟩ := exists_unif p
  have hπ0 := ne_zero_of_val_exp p hπ
  -- every `x = π³ t`, `t` a unit, is an abscissa
  have hpt : ∀ t : p.adicCompletion K, Valued.v t = 1 →
      sqClass (π ^ 3 * t) ∈ kummerImage (-(s * w)) (s * w ^ 3) := by
    intro t ht
    have ht0 : t ≠ 0 := fun h => by rw [h, map_zero] at ht; exact zero_ne_one ht
    set x := π ^ 3 * t with hxdef
    have hx0 : x ≠ 0 := mul_ne_zero (pow_ne_zero 3 hπ0) ht0
    have hvx : Valued.v x = WithZero.exp (-3) := by
      rw [hxdef, map_mul, map_pow, hπ, ht, mul_one, ← WithZero.exp_nsmul]; norm_num
    have hM0 : -(s * w) * x ^ 2 ≠ 0 := mul_ne_zero (neg_ne_zero.2 (mul_ne_zero hs0 hw0))
      (pow_ne_zero 2 hx0)
    have hc := dom p hp2 hM0 (f := x ^ 3 + -(s * w) * x ^ 2 + s * w ^ 3 * x) (by
      rw [show x ^ 3 + -(s * w) * x ^ 2 + s * w ^ 3 * x - -(s * w) * x ^ 2 =
        x ^ 3 + s * w ^ 3 * x by ring]
      refine Valuation.map_add_lt _ ?_ ?_
      · simp only [map_mul, Valuation.map_neg, map_pow, hs, hw, hvx]; vexp
      · simp only [map_mul, Valuation.map_neg, map_pow, hs, hw, hvx]
        vexp)
    rw [sqClass_mul_sq (neg_ne_zero.2 (mul_ne_zero hs0 hw0)) hx0, hAsq] at hc
    obtain ⟨y, hy⟩ := isSquare_of_sqClass_eq_one p hc
    exact Subgroup.subset_closure (Or.inr ⟨x, y, hx0, by rw [sq, ← hy], rfl⟩)
  obtain ⟨u, hu, hnsq⟩ := exists_nonsquare_unit p hp2
  set n := algebraMap (𝓞 K) (p.adicCompletion K) u
  have hvn : Valued.v n = 1 := (val_eq_one_iff_not_mem p u).2 hu
  have hn0 : n ≠ 0 := fun h => by rw [h, map_zero] at hvn; exact zero_ne_one hvn
  have hnns := not_isSquare_of_nonsquare p u hu hnsq
  have h1 := hpt 1 (map_one _)
  have h2 := hpt n hvn
  rw [mul_one] at h1
  have hπ3 : Valued.v (π ^ 3) = WithZero.exp (-3) := by
    rw [map_pow, hπ, ← WithZero.exp_nsmul]; norm_num
  have hπ3n : Valued.v (π ^ 3 * n) = WithZero.exp (-3) := by rw [map_mul, hπ3, hvn, mul_one]
  have hπ30 : π ^ 3 ≠ 0 := pow_ne_zero 3 hπ0
  have hg1 : sqClass (π ^ 3) ≠ 1 := fun h =>
    not_isSquare_of_val_exp (by decide) hπ3 ((sqClass_eq_one_iff hπ30).1 h)
  have hg2 : sqClass (π ^ 3 * n) ≠ 1 := fun h =>
    not_isSquare_of_val_exp (by decide) hπ3n ((sqClass_eq_one_iff (mul_ne_zero hπ30 hn0)).1 h)
  have hprod : sqClass (π ^ 3) * sqClass (π ^ 3 * n) = sqClass n := by
    rw [← sqClass_mul hπ30 (mul_ne_zero hπ30 hn0),
      show π ^ 3 * (π ^ 3 * n) = n * (π ^ 3) ^ 2 by ring, sqClass_mul_sq hn0 hπ30]
  have hgn : sqClass n ≠ 1 := fun h => hnns ((sqClass_eq_one_iff hn0).1 h)
  haveI := finite_sqCl p
  refine card_eq_four_of_two_gens (card_sqCl_odd p hp2) _ h1 h2 hg1 hg2 ?_ (by rw [hprod]; exact hgn)
    ?_ ?_
  · intro h; apply hgn; rw [← hprod, ← h, sqClass_mul_self]
  · intro h; exact hg2 (mul_eq_left.1 h)
  · intro h; exact hg1 (mul_eq_right.1 h)

/-- An even-valuation class at `p ∤ 2` is `1` or the nonsquare unit class `[u]`. -/
theorem evenclass (hp2 : (2 : 𝓞 K) ∉ p.asIdeal) {u : 𝓞 K} (hu : u ∉ p.asIdeal)
    (hnsq : ¬ IsSquare (Ideal.Quotient.mk p.asIdeal u)) {z : p.adicCompletion K} (hz : z ≠ 0)
    {j : ℤ} (hj : Valued.v z = WithZero.exp (2 * j)) :
    sqClass z = 1 ∨ sqClass z = sqClass (algebraMap (𝓞 K) (p.adicCompletion K) u) := by
  obtain ⟨t, ht1, -, htz⟩ := exists_unit_of_even p hz hj
  rw [← htz]; exact unit_sqClass p hp2 hu hnsq ht1

/-- **Zywina Lemma 2.2(ix)**: at `p ∤ 2` with `(v(a), v(a+b)) = (0, 2)`, `d` a unit that is NOT a
square in `K_p` and `−2a(a+b)` a square (so `−2a(a+b)d` is not), the local image of `δ_{d,p}` has
order `2`. Upper bound: every abscissa has even valuation or class `[β]` (valuation `3` would need
`−2a(a+b)d` square). Lower bound: the point with abscissa `(a+b)²(d + (a+b)(d−1)/(8a))`, class `[d]`. -/
theorem finCard_eq_two_of_case020_nonsq (hp2 : (2 : 𝓞 K) ∉ p.asIdeal) {a b d : K}
    (ha : p.valuation K a = 1) (hab : p.valuation K (a + b) = WithZero.exp (-2))
    (hd : p.valuation K d = 1)
    (hsq : IsSquare (algebraMap K (p.adicCompletion K) (-2 * a * (a + b))))
    (hnsq : ¬ IsSquare (algebraMap K (p.adicCompletion K) d)) :
    finCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) p = 2 := by
  set ι := algebraMap K (p.adicCompletion K)
  set A := ι (-2 * zA a b d)
  set B := ι (zA a b d ^ 2 - 4 * zB a b d)
  set w := ι (a + b) with hwdef
  have v8 := val_eight p hp2
  have v4 := val_four p hp2
  have hA : A = -8 * ι a * w * ι d := by
    simp only [A, hwdef, zA, map_mul, map_neg, map_ofNat, map_add]; ring
  have hB : B = 8 * ι a * w ^ 3 * ι d ^ 2 := by
    simp only [B, hwdef, zA, zB, map_mul, map_sub, map_pow, map_ofNat, map_add]; ring
  have va : Valued.v (ι a) = 1 := by rw [val_algebraMap, ha]
  have vw : Valued.v w = WithZero.exp (-2) := by rw [hwdef, val_algebraMap, hab]
  have vd : Valued.v (ι d) = 1 := by rw [val_algebraMap, hd]
  have ha0 : ι a ≠ 0 := fun h => by rw [h, map_zero] at va; exact zero_ne_one va
  have hd0 : ι d ≠ 0 := fun h => by rw [h, map_zero] at vd; exact zero_ne_one vd
  have hw0 := ne_zero_of_val_exp p vw
  have hw1 : Valued.v w ≤ 1 := by rw [vw, ← WithZero.exp_zero, WithZero.exp_le_exp]; norm_num
  have h80 : (8 : p.adicCompletion K) ≠ 0 := fun h => by rw [h, map_zero] at v8; exact zero_ne_one v8
  have vA : Valued.v A = WithZero.exp (-2) := by
    rw [hA, map_mul, map_mul, map_mul, Valuation.map_neg, v8, va, vw, vd]; simp
  have vB : Valued.v B = WithZero.exp (-6) := by
    rw [hB, map_mul, map_mul, map_mul, map_pow, map_pow, v8, va, vw, vd, one_pow, mul_one, one_mul,
      one_mul, ← WithZero.exp_nsmul]; norm_num
  have hA0 := ne_zero_of_val_exp p vA
  have hB0 := ne_zero_of_val_exp p vB
  obtain ⟨u, hu, hnsqu⟩ := exists_nonsquare_unit p hp2
  set e2 := sqClass (algebraMap (𝓞 K) (p.adicCompletion K) u)
  have hBcl : sqClass B = 1 ∨ sqClass B = e2 :=
    evenclass p hp2 hu hnsqu hB0 (j := -3) (by rw [vB]; norm_num)
  -- the `x²` coefficient is `d` times a square
  obtain ⟨r, hr⟩ := hsq
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [mul_zero, map_eq_zero_iff _ ι.injective] at hr
    have ha' : a ≠ 0 := fun h => by rw [h, map_zero] at ha; exact zero_ne_one ha
    have hab' : a + b ≠ 0 := fun h => by rw [h, map_zero] at hab; exact WithZero.zero_ne_coe hab
    exact mul_ne_zero (mul_ne_zero (by norm_num) ha') hab' hr
  have hAcl : sqClass A = sqClass (ι d) := by
    rw [show A = ι d * (2 * r) ^ 2 by
      rw [hA, show (2 * r) ^ 2 = 4 * (r * r) by ring, ← hr]
      simp only [map_mul, map_neg, map_ofNat, map_add, hwdef]; ring]
    have h2ne : (2 : p.adicCompletion K) ≠ 0 := fun h => by
      have := ManinKP.TauHilbert.adicCompletion_val_two p hp2
      rw [h, map_zero] at this; exact zero_ne_one this
    exact sqClass_mul_sq hd0 (mul_ne_zero h2ne hr0)
  have hdns : sqClass (ι d) ≠ 1 := fun h => hnsq ((sqClass_eq_one_iff hd0).1 h)
  -- every generator is `1` or `e2`
  have hgen : ∀ c ∈ kummerSet A B, c = 1 ∨ c = e2 := by
    rintro c (rfl | ⟨x, y, hx, hxy, rfl⟩)
    · exact hBcl
    · have hf1 : sqClass (x ^ 3 + A * x ^ 2 + B * x) = 1 := by rw [← hxy]; exact sqClass_sq y
      have hvx : Valued.v x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
      set m := WithZero.log (Valued.v x)
      have hm : Valued.v x = WithZero.exp m := (WithZero.exp_log hvx).symm
      obtain ⟨j, hj | hj⟩ := Int.even_or_odd' m
      · exact evenclass p hp2 hu hnsqu hx (by rw [hm, hj])
      rcases (show -1 ≤ m ∨ m = -3 ∨ m ≤ -5 by omega) with h | h | h
      · left
        have hc := dom p hp2 (pow_ne_zero 3 hx) (f := x ^ 3 + A * x ^ 2 + B * x) (by
          rw [show x ^ 3 + A * x ^ 2 + B * x - x ^ 3 = A * x ^ 2 + B * x by ring]
          refine Valuation.map_add_lt _ ?_ ?_
          · rw [map_mul, map_pow, map_pow, vA, hm]; vexp
          · rw [map_mul, map_pow, vB, hm]; vexp)
        rw [hf1, show x ^ 3 = x * x ^ 2 by ring, sqClass_mul_sq hx hx] at hc
        exact hc.symm
      · exfalso
        have hc := dom p hp2 (mul_ne_zero hA0 (pow_ne_zero 2 hx))
          (f := x ^ 3 + A * x ^ 2 + B * x) (by
          rw [show x ^ 3 + A * x ^ 2 + B * x - A * x ^ 2 = x ^ 3 + B * x by ring]
          refine Valuation.map_add_lt _ ?_ ?_
          · rw [map_pow, map_mul, map_pow, vA, hm, h]; vexp
          · rw [map_mul, map_mul, map_pow, vA, vB, hm, h]; vexp)
        rw [hf1, sqClass_mul_sq hA0 hx, hAcl] at hc
        exact hdns hc.symm
      · have hc := dom p hp2 (mul_ne_zero hB0 hx) (f := x ^ 3 + A * x ^ 2 + B * x) (by
          rw [show x ^ 3 + A * x ^ 2 + B * x - B * x = x ^ 3 + A * x ^ 2 by ring]
          refine Valuation.map_add_lt _ ?_ ?_
          · rw [map_pow, map_mul, vB, hm]; vexp
          · rw [map_mul, map_mul, map_pow, vA, vB, hm]; vexp)
        rw [hf1, sqClass_mul hB0 hx] at hc
        rw [eq_of_mul_eq_one_sqCl hc.symm]; exact hBcl
  -- the point with class `[d]`
  obtain ⟨e, he⟩ : ∃ e : p.adicCompletion K, e = (ι d - 1) / (8 * ι a) := ⟨_, rfl⟩
  have he8 : 8 * ι a * e = ι d - 1 := by rw [he]; field_simp
  have ve : Valued.v e ≤ 1 := by
    rw [he, map_div₀, map_mul, v8, va, mul_one, div_one]
    exact (Valuation.map_sub _ _ _).trans (max_le vd.le (by simp))
  have vwe : Valued.v (w * e) < 1 := by
    rw [map_mul, vw]
    calc WithZero.exp (-2) * Valued.v e ≤ WithZero.exp (-2) * 1 := lmul_le ve _
      _ < 1 := by rw [mul_one]; exact exp_neg_lt_one (by norm_num)
  have hcl : Valued.v ((ι d + w * e) - ι d) < Valued.v (4 : p.adicCompletion K) * Valued.v (ι d) := by
    rw [v4, vd, one_mul, add_sub_cancel_left]; exact vwe
  have hc0 : ι d + w * e ≠ 0 := ne_zero_of_close hd0 hcl
  have hcd : sqClass (ι d + w * e) = sqClass (ι d) := sqClass_eq_of_close (henselFour_adic p) hd0 hcl
  set x := w ^ 2 * (ι d + w * e)
  have hx0 : x ≠ 0 := mul_ne_zero (pow_ne_zero 2 hw0) hc0
  set R := 2 * ι d ^ 2 * e + ι d * e + 3 * ι d * e ^ 2 * w + e ^ 3 * w ^ 2
  have hkey : x ^ 3 + A * x ^ 2 + B * x - (w ^ 3 * ι d) ^ 2 = w ^ 7 * R := by
    simp only [x, R]; rw [hA, hB]
    linear_combination (-(w ^ 6) * (ι d + w * e) * ι d) * he8
  have v3 : Valued.v (3 : p.adicCompletion K) ≤ 1 := by
    rw [show (3 : p.adicCompletion K) = 1 + 2 by norm_num]
    exact val_le_one_add (by simp) (ManinKP.TauHilbert.adicCompletion_val_two p hp2).le
  have vR : Valued.v R ≤ 1 := by
    simp only [R]
    refine val_le_one_add (val_le_one_add (val_le_one_add ?_ ?_) ?_) ?_
    · exact val_le_one_mul (val_le_one_mul
        (ManinKP.TauHilbert.adicCompletion_val_two p hp2).le (by rw [map_pow, vd, one_pow])) ve
    · exact val_le_one_mul vd.le ve
    · exact val_le_one_mul (val_le_one_mul (val_le_one_mul v3 vd.le)
        (by rw [map_pow]; exact pow_le_one₀ zero_le' ve)) hw1
    · exact val_le_one_mul (by rw [map_pow]; exact pow_le_one₀ zero_le' ve)
        (by rw [map_pow]; exact pow_le_one₀ zero_le' hw1)
  have hs0 : w ^ 3 * ι d ≠ 0 := mul_ne_zero (pow_ne_zero 3 hw0) hd0
  have hsqr : IsSquare (x ^ 3 + A * x ^ 2 + B * x) := by
    refine isSquare_of_close p hp2 hs0 ?_
    rw [hkey, map_mul, map_pow, map_pow, map_mul, map_pow, vw, vd, mul_one]
    calc WithZero.exp (-2) ^ 7 * Valued.v R ≤ WithZero.exp (-2) ^ 7 * 1 := lmul_le vR _
      _ < (WithZero.exp (-2) ^ 3) ^ 2 := by
        rw [mul_one, ← pow_mul, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul, WithZero.exp_lt_exp]
        norm_num
  obtain ⟨y, hy⟩ := hsqr
  have hdmem : sqClass (ι d) ∈ kummerImage A B := by
    have hxm : sqClass x ∈ kummerImage A B :=
      Subgroup.subset_closure (Or.inr ⟨x, y, hx0, by rw [hy]; ring, rfl⟩)
    rwa [show x = (ι d + w * e) * w ^ 2 by simp only [x]; ring, sqClass_mul_sq hc0 hw0, hcd] at hxm
  have hde2 : sqClass (ι d) = e2 := by
    rcases unit_sqClass p hp2 hu hnsqu vd with h | h
    · exact absurd h hdns
    · exact h
  have heq : kummerImage A B = Subgroup.closure {e2} := by
    refine le_antisymm ((Subgroup.closure_le _).2 fun c hc => ?_) ((Subgroup.closure_le _).2
      (Set.singleton_subset_iff.2 (hde2 ▸ hdmem)))
    rcases hgen c hc with h | h
    · rw [h]; exact Subgroup.one_mem _
    · rw [h]; exact Subgroup.subset_closure rfl
  unfold finCard
  change Nat.card (kummerImage A B) = 2
  rw [heq]; exact card_closure_eq_two (hde2 ▸ hdns)

end Odd

end ManinKP.ZywinaBalance

