module

public import Mathproof.Manin72Full.ZywinaRegionsLocal
public import Mathproof.Manin72Full.ZywinaLocalImages

@[expose] public section

/-! # Zywina's regions (lane 13): good places, `V_d`, Lemma 3.3 glue

* `finCard_eq_two_of_good` : Zywina Lemma 2.2(i) as an equality (lane 10's `hout`): at `p ∤ 2`
  with `a, a+b, a−b, d` units, `finCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) p = 2`.
  Lower bound by a character-sum argument over `𝓞 K / p` (`exists_nonsquare_kummer`, using
  `Σ_x χ(x² + Ax + B) = -1`), lifted by Hensel (three cases: `[B]`, a non-torsion point, a
  2-torsion point).
* `Vd`, `hSelV_of_regions` (lane 14's `hSelV`), `Lemma33Count`, `h33_of_lemma33` (lane 10's `h33`),
  `DyadicSquareClassCount` (named classical hypothesis, flagged; not used by any theorem here).
-/


namespace ManinKP.ZywinaRegions

section FF

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem sum_quadraticChar_sq_sub (hF : ringChar F ≠ 2) {c : F} (hc : c ≠ 0) :
    ∑ x : F, quadraticChar F (x ^ 2 - c) = -1 := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  -- solutions of `y² = x² - c` ↔ `u ≠ 0` via `u = x - y`
  set S : Finset (F × F) := Finset.univ.filter fun z => z.2 ^ 2 = z.1 ^ 2 - c
  have hS : S.card = Fintype.card F - 1 := by
    have : S = (Finset.univ.filter fun u : F => u ≠ 0).image
        (fun u => ((u + c / u) / 2, (c / u - u) / 2)) := by
      ext ⟨x, y⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
      constructor
      · intro h
        have hxy : x - y ≠ 0 := by
          intro h0
          have : y = x := by linear_combination -h0
          subst this
          exact hc (by linear_combination h)
        refine ⟨x - y, hxy, ?_, ?_⟩
        · field_simp; linear_combination h
        · field_simp; linear_combination h
      · rintro ⟨u, hu, rfl, rfl⟩
        field_simp; ring
    rw [this, Finset.card_image_of_injOn, Finset.filter_ne' , Finset.card_erase_of_mem
      (Finset.mem_univ _), Finset.card_univ]
    intro u hu w hw h
    simp only [Prod.mk.injEq] at h
    have hu0 : u ≠ 0 := by simpa using hu
    have hw0 : w ≠ 0 := by simpa using hw
    have ku : u = (u + c / u) / 2 - (c / u - u) / 2 := by field_simp; ring
    have kw : w = (w + c / w) / 2 - (c / w - w) / 2 := by field_simp; ring
    rw [ku, kw, h.1, h.2]
  have hfib : ∀ x : F, ((Finset.univ.filter fun y : F => y ^ 2 = x ^ 2 - c).card : ℤ) =
      quadraticChar F (x ^ 2 - c) + 1 := by
    intro x
    rw [← quadraticChar_card_sqrts hF]
    congr 2; ext y; simp
  have hcount : (S.card : ℤ) = ∑ x : F, (quadraticChar F (x ^ 2 - c) + 1) := by
    rw [← Finset.sum_congr rfl fun x _ => hfib x]
    norm_cast
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.card_filter]
  rw [Finset.sum_add_distrib, hS] at hcount
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcount
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  push_cast [hq] at hcount
  linarith

theorem sum_quadraticChar_quad (hF : ringChar F ≠ 2) {A B : F} (hD : A ^ 2 - 4 * B ≠ 0) :
    ∑ x : F, quadraticChar F (x ^ 2 + A * x + B) = -1 := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (4 : F) ≠ 0 := by
    rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  rw [← sum_quadraticChar_sq_sub hF (c := (A ^ 2 - 4 * B) / 4) (div_ne_zero hD h4)]
  refine Fintype.sum_equiv (Equiv.addRight (A / 2)) _ _ fun x => ?_
  congr 1; simp only [Equiv.coe_addRight]; field_simp; ring

/-- **The finite-field core of Zywina Lemma 2.2(i), `⊇`.** For `Q = x² + Ax + B` over a finite
field of odd characteristic with `B ≠ 0` and `A² − 4B ≠ 0`, the connecting map of
`y² = x(x² + Ax + B)` hits a nonsquare: `B` is a nonsquare, or some nonsquare `x` has `Q(x)` a
nonsquare (so `x Q(x)` is a nonzero square), or `Q` has a nonsquare root. -/
theorem exists_nonsquare_kummer (hF : ringChar F ≠ 2) {A B : F} (hB : B ≠ 0)
    (hD : A ^ 2 - 4 * B ≠ 0) :
    ¬ IsSquare B ∨ (∃ x : F, ¬ IsSquare x ∧ ¬ IsSquare (x ^ 2 + A * x + B)) ∨
      ∃ x : F, ¬ IsSquare x ∧ x ^ 2 + A * x + B = 0 := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨hBsq, hns, hroot⟩ := hcon
  have hle : ∀ x : F, -quadraticChar F x + (if x = 0 then 1 else 0) ≤
      quadraticChar F (x ^ 2 + A * x + B) := by
    intro x
    by_cases hx : x = 0
    · subst hx
      simp [(quadraticChar_one_iff_isSquare hB).2 hBsq]
    · rw [if_neg hx, add_zero]
      by_cases hsq : IsSquare x
      · rw [(quadraticChar_one_iff_isSquare hx).2 hsq]
        rcases eq_or_ne (x ^ 2 + A * x + B) 0 with h0 | h0
        · rw [h0, quadraticChar_zero]; norm_num
        · rcases quadraticChar_dichotomy h0 with h | h <;> rw [h] <;> norm_num
      · rw [quadraticChar_neg_one_iff_not_isSquare.2 hsq,
          (quadraticChar_one_iff_isSquare (hroot x hsq)).2 (hns x hsq)]
        norm_num
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hle x
  rw [sum_quadraticChar_quad hF hD, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    quadraticChar_sum_zero hF, Finset.sum_ite_eq' Finset.univ (0 : F)] at hsum
  simp at hsum

end FF

end ManinKP.ZywinaRegions

namespace ManinKP.ZywinaRegions

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField ManinKP.ZywinaPhiHat

section Good

variable {K : Type*} [Field K] [NumberField K] (p : HeightOneSpectrum (𝓞 K))

theorem isSquare_of_close_int (hp2 : (2 : 𝓞 K) ∉ p.asIdeal) {z : p.adicCompletion K} {c : 𝓞 K}
    (hz : Valued.v (z - algebraMap (𝓞 K) _ c) < 1) (hsq : IsSquare (Ideal.Quotient.mk p.asIdeal c))
    (hc0 : Ideal.Quotient.mk p.asIdeal c ≠ 0) : IsSquare z := by
  obtain ⟨t, ht⟩ := hsq
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective t
  set ι := algebraMap (𝓞 K) (p.adicCompletion K)
  have hcs : Ideal.Quotient.mk p.asIdeal c = Ideal.Quotient.mk p.asIdeal (s * s) := by
    rw [ht, map_mul]
  have hsP : s ∉ p.asIdeal := by
    intro hs; apply hc0; rw [ht, Ideal.Quotient.eq_zero_iff_mem.2 hs, zero_mul]
  have hvs : Valued.v (ι s) = 1 := (val_eq_one_iff_not_mem p s).2 hsP
  have hs0 : ι s ≠ 0 := fun h => by rw [h, map_zero] at hvs; exact zero_ne_one hvs
  refine isSquare_of_close p hp2 hs0 ?_
  rw [map_pow, hvs, one_pow]
  have e : z - ι s ^ 2 = (z - ι c) + (ι c - ι (s * s)) := by rw [map_mul]; ring
  rw [e]
  exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hz (val_sub_lt_one_of_mk_eq p hcs))

theorem not_isSquare_of_close_nonsquare (hp2 : (2 : 𝓞 K) ∉ p.asIdeal) {z : p.adicCompletion K}
    {u : 𝓞 K} (hu : u ∉ p.asIdeal) (hnsq : ¬ IsSquare (Ideal.Quotient.mk p.asIdeal u))
    (hz : Valued.v (z - algebraMap (𝓞 K) _ u) < 1) : ¬ IsSquare z := by
  set ι := algebraMap (𝓞 K) (p.adicCompletion K)
  have hvu : Valued.v (ι u) = 1 := (val_eq_one_iff_not_mem p u).2 hu
  have hvz : Valued.v z = 1 := by
    have e : z = ι u + (z - ι u) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [hvu]; exact hz), hvu]
  have hz0 : z ≠ 0 := fun h => by rw [h, map_zero] at hvz; exact zero_ne_one hvz
  rintro ⟨w, hw⟩
  apply not_isSquare_of_nonsquare p u hu hnsq
  have hc : IsSquare (ι u / z) := by
    refine isSquare_of_close p hp2 one_ne_zero ?_
    rw [one_pow, map_one, show ι u / z - 1 = -(z - ι u) / z by field_simp; ring, map_div₀,
      Valuation.map_neg, hvz, div_one]
    exact hz
  obtain ⟨r, hr⟩ := hc
  exact ⟨r * w, by rw [show r * w * (r * w) = (r * r) * (w * w) by ring, ← hr, ← hw]; field_simp; rfl⟩

theorem unit_sqClass (hp2 : (2 : 𝓞 K) ∉ p.asIdeal) {u : 𝓞 K} (hu : u ∉ p.asIdeal)
    (hnsq : ¬ IsSquare (Ideal.Quotient.mk p.asIdeal u)) {w : p.adicCompletion K}
    (hw : Valued.v w = 1) :
    sqClass w = 1 ∨ sqClass w = sqClass (algebraMap (𝓞 K) (p.adicCompletion K) u) := by
  set ι := algebraMap (𝓞 K) (p.adicCompletion K)
  have hvu : Valued.v (ι u) = 1 := (val_eq_one_iff_not_mem p u).2 hu
  have hu0 : ι u ≠ 0 := fun h => by rw [h, map_zero] at hvu; exact zero_ne_one hvu
  have hw0 : w ≠ 0 := fun h => by rw [h, map_zero] at hw; exact zero_ne_one hw
  rcases unit_isSquare_or p hp2 hu hnsq hw with h | h
  · exact Or.inl ((sqClass_eq_one_iff hw0).2 h)
  · right
    rw [sqClass_eq_iff hw0 hu0, mul_comm]; exact h

/-- **Zywina Lemma 2.2(i)** (lane 10's `hout`): at `p ∤ 2` where `a, a + b, a − b, d` are
units, the local image of `δ_{d,p}` on `E'_d` is `O_p^×/O_p^×²`, of order `2`.
Upper bound: even valuations (lane 8's `evenVal_x_of_good`); lower bound: the character-sum
argument `exists_nonsquare_kummer` over `𝓞 K / p`, lifted by Hensel. -/
theorem finCard_eq_two_of_good (hp2 : (2 : 𝓞 K) ∉ p.asIdeal) {a b d : K}
    (ha : p.valuation K a = 1) (hab : p.valuation K (a + b) = 1)
    (hamb : p.valuation K (a - b) = 1) (hd : p.valuation K d = 1) :
    finCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) p = 2 := by
  classical
  set ι := algebraMap K (p.adicCompletion K)
  set ιO := algebraMap (𝓞 K) (p.adicCompletion K)
  have h2 : Valued.v (2 : p.adicCompletion K) = 1 := ManinKP.TauHilbert.adicCompletion_val_two p hp2
  set A := ι (-2 * zA a b d)
  set B := ι (zA a b d ^ 2 - 4 * zB a b d)
  have va : Valued.v (ι a) = 1 := by rw [val_algebraMap, ha]
  have vab : Valued.v (ι (a + b)) = 1 := by rw [val_algebraMap, hab]
  have vamb : Valued.v (ι (a - b)) = 1 := by rw [val_algebraMap, hamb]
  have vd : Valued.v (ι d) = 1 := by rw [val_algebraMap, hd]
  have vpow2 : ∀ n : ℕ, Valued.v ((2 : p.adicCompletion K) ^ n) = 1 := fun n => by
    rw [map_pow, h2, one_pow]
  have vA : Valued.v A = 1 := by
    have : A = -(2 ^ 3 * ι a * ι (a + b) * ι d) := by
      simp only [A, zA, map_mul, map_neg, map_ofNat, map_add]; ring
    rw [this, Valuation.map_neg]; simp only [map_mul, vpow2, va, vab, vd, mul_one]
  have vB : Valued.v B = 1 := by
    have : B = 2 ^ 3 * ι a * ι (a + b) ^ 3 * ι d ^ 2 := by
      simp only [B, zA, zB, map_mul, map_sub, map_pow, map_ofNat, map_add]; ring
    rw [this]; simp only [map_mul, map_pow, vpow2, va, vab, vd, one_pow, mul_one]
  have vΔ : Valued.v (A ^ 2 - 4 * B) = 1 := by
    have : A ^ 2 - 4 * B = 2 ^ 5 * ι a * ι (a + b) ^ 2 * ι (a - b) * ι d ^ 2 := by
      simp only [A, B, zA, zB, map_mul, map_sub, map_pow, map_ofNat, map_add, map_neg]; ring
    rw [this]; simp only [map_mul, map_pow, vpow2, va, vab, vamb, vd, one_pow, mul_one]
  have hB0 : B ≠ 0 := fun h => by rw [h, map_zero] at vB; exact zero_ne_one vB
  obtain ⟨u, hu, hnsq⟩ := exists_nonsquare_unit p hp2
  set e2 := sqClass (ιO u)
  have hvu : Valued.v (ιO u) = 1 := (val_eq_one_iff_not_mem p u).2 hu
  have hu0 : ιO u ≠ 0 := fun h => by rw [h, map_zero] at hvu; exact zero_ne_one hvu
  have he2 : e2 ≠ 1 := by
    rw [Ne, sqClass_eq_one_iff hu0]; exact not_isSquare_of_nonsquare p u hu hnsq
  -- every generator is `1` or `e2`
  have hgen : ∀ c ∈ kummerSet A B, c = 1 ∨ c = e2 := by
    rintro c (rfl | ⟨x, y, hx0, hxy, rfl⟩)
    · exact unit_sqClass p hp2 hu hnsq vB
    · obtain ⟨s, hs⟩ := ManinKP.ZywinaLocal.evenVal_x_of_good Valued.v vA.le vB
        (x := x) (y := y) (by rw [hxy]; ring) hx0
      have hs0 : s ≠ 0 := by
        rintro rfl; rw [map_zero, zero_pow two_ne_zero] at hs
        exact hx0 ((Valuation.zero_iff _).1 hs)
      have hw : Valued.v (x / s ^ 2) = 1 := by
        rw [map_div₀, map_pow, hs, div_self (pow_ne_zero 2 ((Valuation.ne_zero_iff _).2 hs0))]
      have e : sqClass x = sqClass (x / s ^ 2) := by
        rw [← sqClass_mul_sq (div_ne_zero hx0 (pow_ne_zero 2 hs0)) hs0]
        congr 1; field_simp
      rw [e]; exact unit_sqClass p hp2 hu hnsq hw
  -- some nontrivial class lies in the image
  have hnontriv : ∃ c ∈ kummerImage A B, c ≠ 1 := by
    obtain ⟨A₀, hA₀⟩ := exists_int_close p A vA.le
    obtain ⟨B₀, hB₀⟩ := exists_int_close p B vB.le
    set mk := Ideal.Quotient.mk p.asIdeal
    have hF := ringChar_res_ne_two p hp2
    have hclose_v : ∀ (z : p.adicCompletion K) (c : 𝓞 K), Valued.v (z - ιO c) < 1 →
        Valued.v z = 1 → mk c ≠ 0 := by
      intro z c hzc hz hc
      have hcP := Ideal.Quotient.eq_zero_iff_mem.1 hc
      have := (val_lt_one_iff_mem p c).2 hcP
      have e : z = (z - ιO c) + ιO c := by ring
      rw [e] at hz
      exact absurd hz (ne_of_lt (lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hzc this)))
    have hB0' : mk B₀ ≠ 0 := hclose_v B B₀ hB₀ vB
    have hD0' : mk A₀ ^ 2 - 4 * mk B₀ ≠ 0 := by
      have := hclose_v (A ^ 2 - 4 * B) (A₀ ^ 2 - 4 * B₀) ?_ vΔ
      · simpa [map_sub, map_pow, map_mul, map_ofNat] using this
      have e : A ^ 2 - 4 * B - ιO (A₀ ^ 2 - 4 * B₀) =
          (A - ιO A₀) * (A + ιO A₀) - 4 * (B - ιO B₀) := by
        simp only [map_sub, map_pow, map_mul, map_ofNat]; ring
      rw [e]
      have hA1 : Valued.v (A + ιO A₀) ≤ 1 :=
        (Valuation.map_add _ _ _).trans (max_le vA.le (by
          rw [val_algebraMap_int]; exact intValuation_le_one p A₀))
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
      · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hA1) hA₀
      · rw [map_mul, show (4 : p.adicCompletion K) = 2 ^ 2 by norm_num, vpow2, one_mul]; exact hB₀
    -- closeness of the cubic at a lifted point
    have hQclose : ∀ x₀ : 𝓞 K, Valued.v ((ιO x₀) ^ 2 + A * ιO x₀ + B -
        ιO (x₀ ^ 2 + A₀ * x₀ + B₀)) < 1 := by
      intro x₀
      have e : (ιO x₀) ^ 2 + A * ιO x₀ + B - ιO (x₀ ^ 2 + A₀ * x₀ + B₀) =
          (A - ιO A₀) * ιO x₀ + (B - ιO B₀) := by
        simp only [map_add, map_pow, map_mul]; ring
      rw [e]
      have hx1 : Valued.v (ιO x₀) ≤ 1 := by rw [val_algebraMap_int]; exact intValuation_le_one p x₀
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ hB₀)
      rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hx1) hA₀
    rcases exists_nonsquare_kummer hF hB0' hD0' with h1 | ⟨xb, hxb, hQb⟩ | ⟨xb, hxb, hroot⟩
    · -- `[B]` is a nonsquare
      refine ⟨sqClass B, Subgroup.subset_closure (Or.inl rfl), ?_⟩
      rw [Ne, sqClass_eq_one_iff hB0]
      exact not_isSquare_of_close_nonsquare p hp2
        (fun h => hB0' (Ideal.Quotient.eq_zero_iff_mem.2 h)) h1 hB₀
    · -- a nonsquare `x` with `Q(x)` a nonsquare
      obtain ⟨x₀, rfl⟩ := Ideal.Quotient.mk_surjective xb
      have hx0P : x₀ ∉ p.asIdeal := fun h => hxb (by
        rw [Ideal.Quotient.eq_zero_iff_mem.2 h]; exact ⟨0, by ring⟩)
      have hvx : Valued.v (ιO x₀) = 1 := (val_eq_one_iff_not_mem p x₀).2 hx0P
      have hx00 : ιO x₀ ≠ 0 := fun h => by rw [h, map_zero] at hvx; exact zero_ne_one hvx
      have hmkx : mk x₀ ≠ 0 := fun h => hx0P (Ideal.Quotient.eq_zero_iff_mem.1 h)
      have hQ0 : mk (x₀ ^ 2 + A₀ * x₀ + B₀) ≠ 0 := by
        intro h; apply hQb; simp only [map_add, map_pow, map_mul] at h; rw [h]; exact ⟨0, by ring⟩
      have hprod : IsSquare (mk (x₀ * (x₀ ^ 2 + A₀ * x₀ + B₀))) := by
        rw [map_mul, ← quadraticChar_one_iff_isSquare (mul_ne_zero hmkx hQ0), map_mul,
          quadraticChar_neg_one_iff_not_isSquare.2 hxb]
        rw [quadraticChar_neg_one_iff_not_isSquare.2 (by
          simpa only [map_add, map_pow, map_mul] using hQb)]
        norm_num
      have hcub : IsSquare (ιO x₀ ^ 3 + A * ιO x₀ ^ 2 + B * ιO x₀) := by
        refine isSquare_of_close_int p hp2 (c := x₀ * (x₀ ^ 2 + A₀ * x₀ + B₀)) ?_ hprod
          (by rw [map_mul]; exact mul_ne_zero hmkx hQ0)
        have e : ιO x₀ ^ 3 + A * ιO x₀ ^ 2 + B * ιO x₀ - ιO (x₀ * (x₀ ^ 2 + A₀ * x₀ + B₀)) =
            ιO x₀ * ((ιO x₀) ^ 2 + A * ιO x₀ + B - ιO (x₀ ^ 2 + A₀ * x₀ + B₀)) := by
          rw [map_mul]; ring
        rw [e, map_mul, hvx, one_mul]; exact hQclose x₀
      obtain ⟨y, hy⟩ := hcub
      refine ⟨sqClass (ιO x₀), Subgroup.subset_closure (Or.inr ⟨ιO x₀, y, hx00, by rw [hy]; ring,
        rfl⟩), ?_⟩
      rw [Ne, sqClass_eq_one_iff hx00]; exact not_isSquare_of_nonsquare p x₀ hx0P hxb
    · -- a nonsquare root of `Q`: lift it by Hensel
      obtain ⟨x₀, rfl⟩ := Ideal.Quotient.mk_surjective xb
      have hx0P : x₀ ∉ p.asIdeal := fun h => hxb (by
        rw [Ideal.Quotient.eq_zero_iff_mem.2 h]; exact ⟨0, by ring⟩)
      set x := ιO x₀
      have hvx : Valued.v x = 1 := (val_eq_one_iff_not_mem p x₀).2 hx0P
      have hQx : Valued.v (x ^ 2 + A * x + B) < 1 := by
        have h0 : Valued.v (ιO (x₀ ^ 2 + A₀ * x₀ + B₀)) < 1 := by
          rw [val_lt_one_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem]
          simpa only [map_add, map_pow, map_mul] using hroot
        have e : x ^ 2 + A * x + B = (x ^ 2 + A * x + B - ιO (x₀ ^ 2 + A₀ * x₀ + B₀)) +
            ιO (x₀ ^ 2 + A₀ * x₀ + B₀) := by ring
        rw [e]; exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (hQclose x₀) h0)
      set g := 2 * x + A
      have hΔg : A ^ 2 - 4 * B - g ^ 2 = -(4 * (x ^ 2 + A * x + B)) := by simp only [g]; ring
      have vΔg : Valued.v (A ^ 2 - 4 * B - g ^ 2) < 1 := by
        rw [hΔg, Valuation.map_neg, map_mul, show (4 : p.adicCompletion K) = 2 ^ 2 by norm_num,
          vpow2, one_mul]; exact hQx
      have vg2 : Valued.v (g ^ 2) = 1 := by
        have e : g ^ 2 = (A ^ 2 - 4 * B) - (A ^ 2 - 4 * B - g ^ 2) := by ring
        rw [e, Valuation.map_sub_eq_of_lt_left _ (by rw [vΔ]; exact vΔg), vΔ]
      have hg0 : g ≠ 0 := by rintro h; rw [h] at vg2; simp at vg2
      obtain ⟨r, hr⟩ := isSquare_of_close p hp2 hg0 (by rw [vg2]; exact vΔg)
      have vg : Valued.v g = 1 := by
        rcases lt_trichotomy (Valued.v g) 1 with h | h | h
        · exfalso; rw [map_pow] at vg2
          have : Valued.v g ^ 2 < 1 := pow_lt_one₀ zero_le' h two_ne_zero
          rw [vg2] at this; exact lt_irrefl _ this
        · exact h
        · exfalso; rw [map_pow] at vg2
          have : 1 < Valued.v g ^ 2 := one_lt_pow₀ h two_ne_zero
          rw [vg2] at this; exact lt_irrefl _ this
      have vr : Valued.v r = 1 := by
        rcases lt_trichotomy (Valued.v r) 1 with h | h | h
        · exfalso
          have : Valued.v (r * r) < 1 := by
            rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' h.le) h
          rw [← hr, vΔ] at this; exact lt_irrefl _ this
        · exact h
        · exfalso
          have : 1 < Valued.v (r * r) := by
            rw [map_mul]; exact lt_of_lt_of_le h (le_mul_of_one_le_right' h.le)
          rw [← hr, vΔ] at this; exact lt_irrefl _ this
      obtain ⟨r', hr', hr'g⟩ : ∃ r' : p.adicCompletion K, r' * r' = A ^ 2 - 4 * B ∧
          Valued.v (r' - g) < 1 := by
        have hprod : Valued.v ((r - g) * (r + g)) < 1 := by
          rw [show (r - g) * (r + g) = A ^ 2 - 4 * B - g ^ 2 by rw [hr]; ring]; exact vΔg
        by_cases h1 : Valued.v (r - g) < 1
        · exact ⟨r, hr.symm, h1⟩
        · refine ⟨-r, by rw [hr]; ring, ?_⟩
          rw [show -r - g = -(r + g) by ring, Valuation.map_neg]
          by_contra h2
          have hle1 : Valued.v (r - g) ≤ 1 :=
            (Valuation.map_sub _ _ _).trans (max_le vr.le vg.le)
          have hle2 : Valued.v (r + g) ≤ 1 :=
            (Valuation.map_add _ _ _).trans (max_le vr.le vg.le)
          have e1 : Valued.v (r - g) = 1 := le_antisymm hle1 (not_lt.1 h1)
          have e2' : Valued.v (r + g) = 1 := le_antisymm hle2 (not_lt.1 h2)
          rw [map_mul, e1, e2', one_mul] at hprod; exact lt_irrefl _ hprod
      have h20 : (2 : p.adicCompletion K) ≠ 0 := fun h => by rw [h, map_zero] at h2; exact zero_ne_one h2
      set e := (r' - A) / 2
      have hex : Valued.v (e - x) < 1 := by
        rw [show e - x = (r' - g) / 2 by simp only [e, g]; field_simp; ring, map_div₀, h2, div_one]
        exact hr'g
      have h40 : (4 : p.adicCompletion K) ≠ 0 := by
        rw [show (4 : p.adicCompletion K) = 2 * 2 by norm_num]; exact mul_ne_zero h20 h20
      have hQe : e ^ 3 + A * e ^ 2 + B * e = 0 := by
        have : e ^ 2 + A * e + B = 0 := by
          have : e ^ 2 + A * e + B = (r' * r' - (A ^ 2 - 4 * B)) / 4 := by
            simp only [e]; field_simp; ring
          rw [this, hr', sub_self, zero_div]
        linear_combination e * this
      have hvx' : Valued.v (e - ιO x₀) < 1 := hex
      have he0 : e ≠ 0 := by
        rintro h; rw [h, zero_sub, Valuation.map_neg, hvx] at hvx'; exact lt_irrefl _ hvx'
      refine ⟨sqClass e, Subgroup.subset_closure (Or.inr ⟨e, 0, he0, by rw [hQe]; ring, rfl⟩), ?_⟩
      rw [Ne, sqClass_eq_one_iff he0]
      exact not_isSquare_of_close_nonsquare p hp2 hx0P hxb hvx'
  -- conclude: the image is `{1, e2}`
  have hle : kummerImage A B ≤ Subgroup.zpowers e2 := by
    refine (Subgroup.closure_le _).2 fun c hc => ?_
    rcases hgen c hc with rfl | rfl
    · exact (Subgroup.zpowers e2).one_mem
    · exact Subgroup.mem_zpowers e2
  have heq : kummerImage A B = Subgroup.zpowers e2 := by
    refine le_antisymm hle ?_
    obtain ⟨c, hc, hc1⟩ := hnontriv
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hle hc)
    have hce : c = e2 := by
      rw [← hk]
      obtain ⟨j, hj | hj⟩ := Int.even_or_odd' k
      · exfalso; apply hc1
        rw [← hk, hj, zpow_mul, show e2 ^ (2 : ℤ) = 1 by
          rw [zpow_two, sqClass_mul_self], one_zpow]
      · rw [hj, zpow_add, zpow_mul, show e2 ^ (2 : ℤ) = 1 by
          rw [zpow_two, sqClass_mul_self], one_zpow, one_mul, zpow_one]
    rw [Subgroup.zpowers_le, ← hce]; exact hc
  unfold finCard
  change Nat.card (kummerImage A B) = 2
  rw [heq, Nat.card_zpowers]
  exact orderOf_eq_prime (by rw [sq, sqClass_mul_self]) he2

end Good

end ManinKP.ZywinaRegions

namespace ManinKP.ZywinaRegions

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField ManinKP.ZywinaPhiHat

section Vd

variable {K : Type} [Field K] [NumberField K]

/-- **Zywina's `V_d`** (§3.2, after Lemma 3.2), as a subgroup of `K^×/K^×²`: classes in
`K(T,2)` (`T = S₀ ∪ S₁ ∪ S₂`) whose restriction lies in `Φ_{d,v}` for `v ∈ A = S₀ ∪ S₁` and is
trivial at every infinite place (`Φ_{d,v} = 1` there). `Φ` is fixed before `(a,b)` is chosen. -/
noncomputable def Vd (T A : Finset (HeightOneSpectrum (𝓞 K)))
    (Φ : ∀ v : HeightOneSpectrum (𝓞 K), Subgroup (SqCl (v.adicCompletion K))) :
    Subgroup (SqCl K) :=
  selmerGroup (R := 𝓞 K) (K := K) (S := (T : Set _)) (n := 2) ⊓
    ((⨅ v ∈ A, (Φ v).comap (resSq (v.adicCompletion K))) ⊓
      ⨅ w : InfinitePlace K, (⊥ : Subgroup (SqCl w.Completion)).comap (resSq w.Completion))

/-- **`hSelV`** of lane 14's `card_selPhi_eq_two_zywina`: `Sel^{φ_d} ∩ K(T,2) ⊆ V_d`, given
Lemma 3.1(a) on `A` (`Im δ_{d,v} ⊆ Φ_{d,v}`) and `0 < a < b`-type signs at the real places
(`zB a b d < 0`, Lemma 2.1(iii)). -/
theorem hSelV_of_regions (a b d : K) (T A : Finset (HeightOneSpectrum (𝓞 K)))
    (Φ : ∀ v : HeightOneSpectrum (𝓞 K), Subgroup (SqCl (v.adicCompletion K)))
    (hΦ : ∀ v ∈ A, kummerImage (algebraMap K (v.adicCompletion K) (-2 * zA a b d))
      (algebraMap K (v.adicCompletion K) (zA a b d ^ 2 - 4 * zB a b d)) ≤ Φ v)
    (hneg : ∀ (w : InfinitePlace K) (hw : w.IsReal),
      InfinitePlace.embedding_of_isReal hw (zB a b d) < 0) :
    ∀ τ ∈ selmerGroup (R := 𝓞 K) (K := K) (S := (T : Set _)) (n := 2),
      τ ∈ selPhi (zA a b d) (zB a b d) → τ ∈ Vd T A Φ := by
  intro τ hτT hτ
  have hτ' := Subgroup.mem_inf.1 hτ
  refine Subgroup.mem_inf.2 ⟨hτT, Subgroup.mem_inf.2 ⟨?_, ?_⟩⟩
  · refine Subgroup.mem_iInf.2 fun v => Subgroup.mem_iInf.2 fun hv => ?_
    exact hΦ v hv (Subgroup.mem_iInf.1 hτ'.1 v)
  · refine Subgroup.mem_iInf.2 fun w => ?_
    have h := Subgroup.mem_iInf.1 hτ'.2 w
    rw [Subgroup.mem_comap] at h ⊢
    rcases w.isReal_or_isComplex with hw | hw
    · rwa [kummerImage_eq_bot_of_isReal w hw (hneg w hw)] at h
    · rwa [kummerImage_eq_bot_of_isComplex w hw] at h

/-- **Zywina Lemma 3.3(i)** in counting form (the identity (3.12) combined with the S-unit
theorem and the local square-class indices): `|V_d| · 2^{|A| + #S∞} = 2^{|S₂|} · ∏_{v ∈ A} |Φ_{d,v}|`
(using `Φ_{d,w} = 1` at the infinite places). -/
def Lemma33Count (A S2 : Finset (HeightOneSpectrum (𝓞 K))) (V : Subgroup (SqCl K))
    (Φ : ∀ v : HeightOneSpectrum (𝓞 K), Subgroup (SqCl (v.adicCompletion K))) : Prop :=
  Nat.card V * 2 ^ (A.card + Fintype.card (InfinitePlace K)) =
    2 ^ S2.card * ∏ v ∈ A, Nat.card (Φ v)

/-- **Lane 10's `h33`** from Lemma 3.3(i), `|V_d| = 2^{n+1}`, Lemma 3.1(a) on `A`
(`Im δ_{d,v} = Φ_{d,v}`) and the real-place signs. -/
theorem h33_of_lemma33 (a b d : K) (A S2 : Finset (HeightOneSpectrum (𝓞 K)))
    (V : Subgroup (SqCl K)) (Φ : ∀ v : HeightOneSpectrum (𝓞 K), Subgroup (SqCl (v.adicCompletion K)))
    (n : ℕ) (h33 : Lemma33Count A S2 V Φ) (hV : Nat.card V = 2 ^ (n + 1))
    (hΦ : ∀ v ∈ A, kummerImage (algebraMap K (v.adicCompletion K) (-2 * zA a b d))
      (algebraMap K (v.adicCompletion K) (zA a b d ^ 2 - 4 * zB a b d)) = Φ v)
    (hneg : ∀ (w : InfinitePlace K) (hw : w.IsReal),
      InfinitePlace.embedding_of_isReal hw (zB a b d) < 0) :
    (∏ v ∈ A, finCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) v) *
        (∏ w, infCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) w) * 2 ^ S2.card =
      2 ^ (A.card + Fintype.card (InfinitePlace K)) * 2 ^ (n + 1) := by
  rw [prod_infCard_eq_one hneg, mul_one]
  have hp : ∏ v ∈ A, finCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) v =
      ∏ v ∈ A, Nat.card (Φ v) :=
    Finset.prod_congr rfl fun v hv => by unfold finCard; rw [hΦ v hv]
  unfold Lemma33Count at h33
  rw [hp, ← hV, mul_comm _ (2 ^ S2.card), ← h33, mul_comm]

open Classical in
/-- The dyadic square-class index (Neukirch II.5.7 plus `Σ_{v|2} [K_v : ℚ₂] = [K : ℚ]`), the one
local count of Lemma 3.3 not proved in tree: the product over the dyadic places of
`|K_v^×/K_v^×²|` is `4^{#dyadic} · 2^{[K:ℚ]}`. NAMED CLASSICAL HYPOTHESIS (not used as an axiom). -/
def DyadicSquareClassCount : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (A : Finset (HeightOneSpectrum (𝓞 K))),
    (∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ A) →
    ∏ v ∈ A.filter (fun v => (2 : 𝓞 K) ∈ v.asIdeal), Nat.card (SqCl (v.adicCompletion K)) =
      4 ^ (A.filter (fun v => (2 : 𝓞 K) ∈ v.asIdeal)).card * 2 ^ Module.finrank ℚ K

end Vd

end ManinKP.ZywinaRegions

