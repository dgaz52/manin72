module

public import Mathproof.Manin72Full.ZywinaRegionsDyadicHensel

@[expose] public section

/-! # Lane 15: local constancy of the Kummer image (Zywina Lemma 3.1, key topological observation)

Generic valued field `L` with `HenselFour L` (`1 + 4𝔪 ⊆ □`), `4 ≠ 0`, a nontrivial archimedean
valuation and finitely many square classes (all true for `v.adicCompletion K`, every finite `v`).

* `exists_lower_bound'` : for `[x]` outside a subgroup `H ⊇ kummerSet α₀ β₀`, `x² + α₀x + β₀` is
  bounded below (case split on whether the discriminant is a square; no compactness needed).
* `kummerSet_eventually_subset` : upper semicontinuity.
* `exists_nontors_of_root`, `kummerSet_eventually_mem` : lower semicontinuity (2-torsion values are
  moved to nearby non-torsion points).
* `kummerImage_eventually_eq` : `∀ᶠ (α,β) in 𝓝 (α₀,β₀), kummerImage α β = kummerImage α₀ β₀`.
-/

namespace ManinKP.ZywinaDyadic

open Filter Topology ManinKP.ZywinaPhiHat ManinKP.ZywinaRegions

section Const

variable {L : Type*} [Field L] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
  [hv : Valued L Γ₀]

lemma lmul_le {a b : Γ₀} (h : a ≤ b) (c : Γ₀) : c * a ≤ c * b := by
  rw [mul_comm c a, mul_comm c b]; exact mul_le_mul_left h c

/-- A nonzero `x` with `x (x² + αx + β)` a square gives `[x] ∈ kummerSet α β`. -/
lemma mem_kummerSet_of_isSquare {α β x : L} (hx : x ≠ 0)
    (h : IsSquare (x * (x ^ 2 + α * x + β))) : sqClass x ∈ kummerSet α β := by
  obtain ⟨y, hy⟩ := h
  exact Or.inr ⟨x, y, hx, by rw [sq y, ← hy]; ring, rfl⟩

lemma isSquare_of_isSquare_mul {a b : L} (hb : b ≠ 0) (hab : IsSquare (a * b))
    (hb' : IsSquare b) : IsSquare a := by
  obtain ⟨s, hs⟩ := hab
  obtain ⟨t, ht⟩ := hb'
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht; exact hb ht
  exact ⟨s / t, by rw [show a = a * b / b by field_simp, hs, ht]; field_simp⟩

/-- **Lower bound away from the bad classes.** If `[x]` avoids a subgroup `H ⊇ kummerSet α₀ β₀`,
then `x² + α₀ x + β₀` is bounded away from `0` (uniformly in `x`). -/
lemma exists_lower_bound (hsq : HenselFour L) (h4 : (4 : L) ≠ 0) {α₀ β₀ : L} (hβ₀ : β₀ ≠ 0)
    (hΔ₀ : α₀ ^ 2 - 4 * β₀ ≠ 0) (H : Subgroup (SqCl L)) (hH : kummerSet α₀ β₀ ⊆ H) :
    ∃ c : L, c ≠ 0 ∧ ∀ x : L, x ≠ 0 → sqClass x ∉ H → Valued.v c ≤ Valued.v (x ^ 2 + α₀ * x + β₀) := by
  have h2 : (2 : L) ≠ 0 := by
    intro h; apply h4; rw [show (4 : L) = 2 * 2 by norm_num, h, zero_mul]
  have hv4 : 0 < Valued.v (4 : L) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 h4)
  by_cases hsqΔ : IsSquare (α₀ ^ 2 - 4 * β₀)
  · obtain ⟨δ, hδ⟩ := hsqΔ
    set r₁ := (-α₀ + δ) / 2
    set r₂ := (-α₀ - δ) / 2
    have hq : ∀ x : L, x ^ 2 + α₀ * x + β₀ = (x - r₁) * (x - r₂) := by
      intro x
      have : β₀ = (α₀ ^ 2 - δ * δ) / 4 := by rw [← hδ]; field_simp; ring
      rw [this]; simp only [r₁, r₂]; field_simp; ring
    have hprod : r₁ * r₂ = β₀ := by
      have := hq 0; simp at this; linear_combination -this
    have hr₁ : r₁ ≠ 0 := by rintro h; rw [h, zero_mul] at hprod; exact hβ₀ hprod.symm
    have hr₂ : r₂ ≠ 0 := by rintro h; rw [h, mul_zero] at hprod; exact hβ₀ hprod.symm
    have hroot : ∀ r : L, r ≠ 0 → r ^ 2 + α₀ * r + β₀ = 0 → sqClass r ∈ H := by
      intro r hr h0
      exact hH (mem_kummerSet_of_isSquare hr ⟨0, by rw [h0]; ring⟩)
    have hr₁H := hroot r₁ hr₁ (by rw [hq]; ring)
    have hr₂H := hroot r₂ hr₂ (by rw [hq]; ring)
    refine ⟨4 * r₁ * (4 * r₂), mul_ne_zero (mul_ne_zero h4 hr₁) (mul_ne_zero h4 hr₂), ?_⟩
    intro x hx hxH
    have hfar : ∀ r : L, r ≠ 0 → sqClass r ∈ H → Valued.v (4 * r) ≤ Valued.v (x - r) := by
      intro r hr hrH
      by_contra hlt
      push_neg at hlt
      rw [map_mul] at hlt
      have := sqClass_eq_of_close hsq hr hlt
      exact hxH (this ▸ hrH)
    rw [hq, map_mul, map_mul _ (x - r₁)]
    exact mul_le_mul' (hfar r₁ hr₁ hr₁H) (hfar r₂ hr₂ hr₂H)
  · refine ⟨α₀ ^ 2 - 4 * β₀, hΔ₀, fun x _ _ => ?_⟩
    by_contra hlt
    push_neg at hlt
    set z := (2 * x + α₀) ^ 2
    have hz : z - (α₀ ^ 2 - 4 * β₀) = 4 * (x ^ 2 + α₀ * x + β₀) := by simp only [z]; ring
    have hclose : Valued.v (z - (α₀ ^ 2 - 4 * β₀)) <
        Valued.v (4 : L) * Valued.v (α₀ ^ 2 - 4 * β₀) := by
      rw [hz, map_mul]; exact mul_lt_mul_of_pos_left hlt hv4
    have hz0 := ne_zero_of_close hΔ₀ hclose
    have hzsq := isSquare_mul_of_close hsq hΔ₀ hclose
    rw [mul_comm] at hzsq
    exact hsqΔ (isSquare_of_isSquare_mul hz0 hzsq ⟨2 * x + α₀, sq _⟩)

/-- The lower bound normalised: `v c ≤ v q₀(x)` and `v c · v(x)² ≤ v q₀(x)`. -/
lemma exists_lower_bound' (hsq : HenselFour L) (h4 : (4 : L) ≠ 0) {α₀ β₀ : L} (hβ₀ : β₀ ≠ 0)
    (hΔ₀ : α₀ ^ 2 - 4 * β₀ ≠ 0) (H : Subgroup (SqCl L)) (hH : kummerSet α₀ β₀ ⊆ H) :
    ∃ c : L, c ≠ 0 ∧ ∀ x : L, x ≠ 0 → sqClass x ∉ H →
      Valued.v c ≤ Valued.v (x ^ 2 + α₀ * x + β₀) ∧
        Valued.v c * Valued.v x ^ 2 ≤ Valued.v (x ^ 2 + α₀ * x + β₀) := by
  obtain ⟨c₁, hc₁, hb⟩ := exists_lower_bound hsq h4 hβ₀ hΔ₀ H hH
  -- `c₂` : the bound capped at `1`
  obtain ⟨c₂, hc₂0, hc₂1, hc₂b⟩ : ∃ c₂ : L, c₂ ≠ 0 ∧ Valued.v c₂ ≤ 1 ∧ Valued.v c₂ ≤ Valued.v c₁ := by
    by_cases h : Valued.v c₁ ≤ 1
    · exact ⟨c₁, hc₁, h, le_rfl⟩
    · push_neg at h; exact ⟨1, one_ne_zero, by simp, by simpa using h.le⟩
  -- `w` : an element of valuation `max 1 (v α₀) (v β₀)`
  obtain ⟨w, hw0, hw1, hwα, hwβ⟩ : ∃ w : L, w ≠ 0 ∧ 1 ≤ Valued.v w ∧ Valued.v α₀ ≤ Valued.v w ∧
      Valued.v β₀ ≤ Valued.v w := by
    obtain ⟨w₁, hw₁0, hw₁1, hw₁α⟩ : ∃ w₁ : L, w₁ ≠ 0 ∧ 1 ≤ Valued.v w₁ ∧ Valued.v α₀ ≤ Valued.v w₁ := by
      by_cases h : Valued.v α₀ ≤ 1
      · exact ⟨1, one_ne_zero, by simp, by simpa using h⟩
      · push_neg at h
        exact ⟨α₀, fun h0 => by rw [h0, map_zero] at h; exact absurd h (not_lt_zero'), h.le, le_rfl⟩
    by_cases h : Valued.v β₀ ≤ Valued.v w₁
    · exact ⟨w₁, hw₁0, hw₁1, hw₁α, h⟩
    · push_neg at h
      exact ⟨β₀, hβ₀, hw₁1.trans h.le, hw₁α.trans h.le, le_rfl⟩
  have hvw0 : Valued.v w ≠ 0 := (Valuation.ne_zero_iff _).2 hw0
  refine ⟨c₂ / w ^ 2, div_ne_zero hc₂0 (pow_ne_zero 2 hw0), fun x hx hxH => ?_⟩
  have hbx := hb x hx hxH
  have hcw : Valued.v (c₂ / w ^ 2) * Valued.v w ^ 2 = Valued.v c₂ := by
    rw [map_div₀, map_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hvw0)]
  have hw2 : 1 ≤ Valued.v w ^ 2 := one_le_pow₀ hw1
  have hcle : Valued.v (c₂ / w ^ 2) ≤ Valued.v c₂ := by
    rw [← hcw]; exact le_mul_of_one_le_right' hw2
  refine ⟨hcle.trans (hc₂b.trans hbx), ?_⟩
  by_cases hxw : Valued.v x ≤ Valued.v w
  · calc Valued.v (c₂ / w ^ 2) * Valued.v x ^ 2 ≤ Valued.v (c₂ / w ^ 2) * Valued.v w ^ 2 :=
          lmul_le (pow_le_pow_left₀ zero_le' hxw 2) _
      _ = Valued.v c₂ := hcw
      _ ≤ _ := hc₂b.trans hbx
  · push_neg at hxw
    have hx1 : 1 < Valued.v x := lt_of_le_of_lt hw1 hxw
    have hvx0 : 0 < Valued.v x := lt_trans zero_lt_one hx1
    have hlt : Valued.v (α₀ * x + β₀) < Valued.v (x ^ 2) := by
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
      · rw [map_mul, map_pow, sq]
        exact mul_lt_mul_of_pos_right (lt_of_le_of_lt hwα hxw) hvx0
      · rw [map_pow, sq]
        calc Valued.v β₀ ≤ Valued.v w := hwβ
          _ < Valued.v x := hxw
          _ = 1 * Valued.v x := (one_mul _).symm
          _ ≤ Valued.v x * Valued.v x := mul_le_mul_left hx1.le _
    have heq : Valued.v (x ^ 2 + α₀ * x + β₀) = Valued.v x ^ 2 := by
      rw [add_assoc, Valuation.map_add_eq_of_lt_left _ hlt, map_pow]
    rw [heq]
    calc Valued.v (c₂ / w ^ 2) * Valued.v x ^ 2 ≤ 1 * Valued.v x ^ 2 :=
          mul_le_mul_left (hcle.trans hc₂1) _
      _ = _ := one_mul _

end Const

end ManinKP.ZywinaDyadic

namespace ManinKP.ZywinaDyadic

open Filter Topology ManinKP.ZywinaPhiHat ManinKP.ZywinaRegions

section Const2

variable {L : Type*} [Field L] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
  [hv : Valued L Γ₀]

lemma eventually_fst_close (p₀ : L × L) {c : L} (hc : c ≠ 0) :
    ∀ᶠ p : L × L in 𝓝 p₀, Valued.v (p.1 - p₀.1) < Valued.v c :=
  (continuous_fst.tendsto p₀).eventually (ball_mem_nhds p₀.1 c hc)

lemma eventually_snd_close (p₀ : L × L) {c : L} (hc : c ≠ 0) :
    ∀ᶠ p : L × L in 𝓝 p₀, Valued.v (p.2 - p₀.2) < Valued.v c :=
  (continuous_snd.tendsto p₀).eventually (ball_mem_nhds p₀.2 c hc)

/-- Perturbing the quadratic factor: if `x q₀(x)` is a square, `q₀(x) ≠ 0` and `q(x)` is
`4`-adically close to `q₀(x)`, then `x q(x)` is a square, and conversely. -/
lemma isSquare_of_close_quad (hsq : HenselFour L) {x q q₀ : L} (hq₀ : q₀ ≠ 0)
    (hclose : Valued.v (q - q₀) < Valued.v (4 : L) * Valued.v q₀) (h : IsSquare (x * q₀)) :
    IsSquare (x * q) := by
  have hq := ne_zero_of_close hq₀ hclose
  obtain ⟨s, hs⟩ := isSquare_mul_of_close hsq hq₀ hclose
  obtain ⟨y, hy⟩ := h
  exact ⟨y * s / q₀, by
    rw [show x * q = (x * q₀) * (q * q₀) / q₀ ^ 2 by field_simp, hy, hs]; field_simp⟩

/-- **Upper semicontinuity of the Kummer image.** Near a nondegenerate `(α₀, β₀)`, every value
of the connecting map lies in any subgroup `H` containing the values at `(α₀, β₀)`. -/
theorem kummerSet_eventually_subset (hsq : HenselFour L) (h4 : (4 : L) ≠ 0) {α₀ β₀ : L}
    (hβ₀ : β₀ ≠ 0) (hΔ₀ : α₀ ^ 2 - 4 * β₀ ≠ 0) (H : Subgroup (SqCl L))
    (hH : kummerSet α₀ β₀ ⊆ H) :
    ∀ᶠ p : L × L in 𝓝 (α₀, β₀), kummerSet p.1 p.2 ⊆ H := by
  obtain ⟨c, hc0, hb⟩ := exists_lower_bound' hsq h4 hβ₀ hΔ₀ H hH
  have hv4 : 0 < Valued.v (4 : L) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 h4)
  filter_upwards [eventually_fst_close (α₀, β₀) (mul_ne_zero h4 hc0),
    eventually_snd_close (α₀, β₀) (mul_ne_zero h4 hc0),
    eventually_snd_close (α₀, β₀) (mul_ne_zero h4 hβ₀)] with p h1 h2 h3
  obtain ⟨α, β⟩ := p
  simp only at h1 h2 h3 ⊢
  rw [map_mul] at h1 h2 h3
  rintro _ (rfl | ⟨x, y, hx, hxy, rfl⟩)
  · rw [sqClass_eq_of_close hsq hβ₀ h3]; exact hH (Or.inl rfl)
  · by_contra hxH
    obtain ⟨hb1, hb2⟩ := hb x hx hxH
    have hq₀ : x ^ 2 + α₀ * x + β₀ ≠ 0 := by
      intro h0; rw [h0, map_zero] at hb1
      exact hc0 ((Valuation.zero_iff _).1 (le_antisymm hb1 zero_le'))
    have hE : Valued.v ((x ^ 2 + α * x + β) - (x ^ 2 + α₀ * x + β₀)) <
        Valued.v (4 : L) * Valued.v (x ^ 2 + α₀ * x + β₀) := by
      rw [show (x ^ 2 + α * x + β) - (x ^ 2 + α₀ * x + β₀) = (α - α₀) * x + (β - β₀) by ring]
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
      · rw [map_mul]
        by_cases hx1 : Valued.v x ≤ 1
        · calc Valued.v (α - α₀) * Valued.v x ≤ Valued.v (α - α₀) * 1 := lmul_le hx1 _
            _ = Valued.v (α - α₀) := mul_one _
            _ < Valued.v (4 : L) * Valued.v c := h1
            _ ≤ _ := lmul_le hb1 _
        · push_neg at hx1
          have hvx : 0 < Valued.v x ^ 2 := pow_pos (lt_trans zero_lt_one hx1) 2
          calc Valued.v (α - α₀) * Valued.v x ≤ Valued.v (α - α₀) * Valued.v x ^ 2 := by
                refine lmul_le ?_ _
                rw [sq]; exact le_mul_of_one_le_left' hx1.le
            _ < Valued.v (4 : L) * Valued.v c * Valued.v x ^ 2 := mul_lt_mul_of_pos_right h1 hvx
            _ ≤ _ := by rw [mul_assoc]; exact lmul_le hb2 _
      · exact lt_of_lt_of_le h2 (lmul_le hb1 _)
    have hsq₁ : IsSquare (x * (x ^ 2 + α * x + β)) := ⟨y, by rw [← sq, hxy]; ring⟩
    -- transport the square back to `(α₀, β₀)`
    have hE' : Valued.v ((x ^ 2 + α₀ * x + β₀) - (x ^ 2 + α * x + β)) <
        Valued.v (4 : L) * Valued.v (x ^ 2 + α * x + β) := by
      have hq := ne_zero_of_close hq₀ hE
      have hval : Valued.v (x ^ 2 + α * x + β) = Valued.v (x ^ 2 + α₀ * x + β₀) := by
        have : x ^ 2 + α * x + β = (x ^ 2 + α₀ * x + β₀) +
            ((x ^ 2 + α * x + β) - (x ^ 2 + α₀ * x + β₀)) := by ring
        rw [this, Valuation.map_add_eq_of_lt_left]
        exact lt_of_lt_of_le hE (by
          calc Valued.v (4 : L) * Valued.v (x ^ 2 + α₀ * x + β₀)
              ≤ 1 * Valued.v (x ^ 2 + α₀ * x + β₀) := mul_le_mul_left val_four_le_one _
            _ = _ := one_mul _)
      rw [hval, ← Valuation.map_neg, neg_sub]; exact hE
    have hq := ne_zero_of_close hq₀ hE
    exact hxH (hH (mem_kummerSet_of_isSquare hx (isSquare_of_close_quad hsq hq hE' hsq₁)))

end Const2

end ManinKP.ZywinaDyadic

namespace ManinKP.ZywinaDyadic

open Filter Topology ManinKP.ZywinaPhiHat ManinKP.ZywinaRegions

section Const3

variable {L : Type*} [Field L] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
  [hv : Valued L Γ₀]

/-- A non-2-torsion value `[x]` of the connecting map persists under perturbation. -/
lemma kummerSet_nontors_eventually (hsq : HenselFour L) (h4 : (4 : L) ≠ 0) {α₀ β₀ x : L}
    (hx : x ≠ 0) (hq₀ : x ^ 2 + α₀ * x + β₀ ≠ 0) (h : IsSquare (x * (x ^ 2 + α₀ * x + β₀))) :
    ∀ᶠ p : L × L in 𝓝 (α₀, β₀), sqClass x ∈ kummerSet p.1 p.2 := by
  have hc : 4 * (x ^ 2 + α₀ * x + β₀) ≠ 0 := mul_ne_zero h4 hq₀
  filter_upwards [eventually_fst_close (α₀, β₀) (div_ne_zero hc hx),
    eventually_snd_close (α₀, β₀) hc] with p h1 h2
  obtain ⟨α, β⟩ := p
  simp only at h1 h2 ⊢
  have hvx : 0 < Valued.v x := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx)
  have hE : Valued.v ((x ^ 2 + α * x + β) - (x ^ 2 + α₀ * x + β₀)) <
      Valued.v (4 : L) * Valued.v (x ^ 2 + α₀ * x + β₀) := by
    rw [show (x ^ 2 + α * x + β) - (x ^ 2 + α₀ * x + β₀) = (α - α₀) * x + (β - β₀) by ring,
      ← map_mul]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ h2)
    rw [map_mul]
    calc Valued.v (α - α₀) * Valued.v x < Valued.v (4 * (x ^ 2 + α₀ * x + β₀) / x) * Valued.v x :=
          mul_lt_mul_of_pos_right h1 hvx
      _ = _ := by rw [map_div₀, div_mul_cancel₀ _ hvx.ne']
  exact mem_kummerSet_of_isSquare hx (isSquare_of_close_quad hsq hq₀ hE h)

/-- A 2-torsion value `[x]` (`x` a root of `x² + α₀x + β₀`) is also the value at a nearby
non-torsion point. -/
lemma exists_nontors_of_root [MulArchimedean Γ₀] (hsq : HenselFour L) (h4 : (4 : L) ≠ 0)
    (hϖ : ∃ ϖ : L, ϖ ≠ 0 ∧ Valued.v ϖ < 1) {α₀ β₀ x : L} (hx : x ≠ 0)
    (hroot : x ^ 2 + α₀ * x + β₀ = 0) (hΔ₀ : α₀ ^ 2 - 4 * β₀ ≠ 0) :
    ∃ x₁ : L, x₁ ≠ 0 ∧ x₁ ^ 2 + α₀ * x₁ + β₀ ≠ 0 ∧ IsSquare (x₁ * (x₁ ^ 2 + α₀ * x₁ + β₀)) ∧
      sqClass x₁ = sqClass x := by
  obtain ⟨ϖ, hϖ0, hϖ1⟩ := hϖ
  set A := 2 * x + α₀
  have hA : A ≠ 0 := by
    intro h0; apply hΔ₀
    have : A ^ 2 = 4 * (x ^ 2 + α₀ * x + β₀) + (α₀ ^ 2 - 4 * β₀) := by simp only [A]; ring
    rw [h0, hroot] at this; linear_combination -this
  have hz : Tendsto (fun n : ℕ => ϖ ^ n) atTop (𝓝 0) := Valued.tendsto_zero_pow_of_v_lt_one hϖ1
  have hz2 := hz.pow 2
  rw [zero_pow two_ne_zero] at hz2
  have hε : Tendsto (fun n : ℕ => A * (ϖ ^ n) ^ 2) atTop (𝓝 0) := by
    simpa using hz2.const_mul A
  have hG : Tendsto (fun n : ℕ => (1 + A * (ϖ ^ n) ^ 2) * (1 + x * (ϖ ^ n) ^ 2) - 1) atTop
      (𝓝 0) := by
    have := (((hz2.const_mul A).const_add 1).mul ((hz2.const_mul x).const_add 1)).sub_const 1
    simpa using this
  have hball := ball_mem_nhds (0 : L) 4 h4
  obtain ⟨n, hn1, hn2⟩ := ((hε.eventually hball).and (hG.eventually hball)).exists
  simp only [Set.mem_setOf_eq, sub_zero] at hn1 hn2
  set z := ϖ ^ n
  have hz0 : z ≠ 0 := pow_ne_zero _ hϖ0
  have h1v : Valued.v (1 : L) = 1 := map_one _
  -- `1 + ε` is a nonzero square
  have hcl1 : Valued.v ((1 + A * z ^ 2) - 1) < Valued.v (4 : L) * Valued.v (1 : L) := by
    rw [h1v, mul_one, add_sub_cancel_left]; exact hn1
  have hε0 := ne_zero_of_close one_ne_zero hcl1
  have hεsq : IsSquare (1 + A * z ^ 2) := by
    have := isSquare_mul_of_close hsq one_ne_zero hcl1; rwa [mul_one] at this
  have hcl2 : Valued.v ((1 + A * z ^ 2) * (1 + x * z ^ 2) - 1) <
      Valued.v (4 : L) * Valued.v (1 : L) := by rw [h1v, mul_one]; exact hn2
  have hG0 := ne_zero_of_close one_ne_zero hcl2
  have hGsq : IsSquare ((1 + A * z ^ 2) * (1 + x * z ^ 2)) := by
    have := isSquare_mul_of_close hsq one_ne_zero hcl2; rwa [mul_one] at this
  have hxz0 : 1 + x * z ^ 2 ≠ 0 := fun h0 => hG0 (by rw [h0, mul_zero])
  refine ⟨x * (1 + A * z ^ 2), mul_ne_zero hx hε0, ?_, ?_, ?_⟩
  · have e : (x * (1 + A * z ^ 2)) ^ 2 + α₀ * (x * (1 + A * z ^ 2)) + β₀ =
        x * A ^ 2 * z ^ 2 * (1 + x * z ^ 2) := by
      simp only [A]; linear_combination (1 + (2 * x + α₀) * z ^ 2) ^ 2 * 0 + hroot
    rw [e]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hx (pow_ne_zero 2 hA)) (pow_ne_zero 2 hz0)) hxz0
  · have e : x * (1 + A * z ^ 2) * ((x * (1 + A * z ^ 2)) ^ 2 + α₀ * (x * (1 + A * z ^ 2)) + β₀) =
        (x * A * z) ^ 2 * ((1 + A * z ^ 2) * (1 + x * z ^ 2)) := by
      simp only [A]; linear_combination x * (1 + (2 * x + α₀) * z ^ 2) * hroot
    rw [e]
    obtain ⟨s, hs⟩ := hGsq
    exact ⟨x * A * z * s, by rw [hs]; ring⟩
  · rw [sqClass_mul hx hε0, (sqClass_eq_one_iff hε0).2 hεsq, mul_one]

/-- **Lower semicontinuity of the Kummer image** (generator by generator). -/
lemma kummerSet_eventually_mem [MulArchimedean Γ₀] (hsq : HenselFour L) (h4 : (4 : L) ≠ 0)
    (hϖ : ∃ ϖ : L, ϖ ≠ 0 ∧ Valued.v ϖ < 1) {α₀ β₀ : L} (hβ₀ : β₀ ≠ 0)
    (hΔ₀ : α₀ ^ 2 - 4 * β₀ ≠ 0) {c : SqCl L} (hc : c ∈ kummerSet α₀ β₀) :
    ∀ᶠ p : L × L in 𝓝 (α₀, β₀), c ∈ kummerSet p.1 p.2 := by
  rcases hc with rfl | ⟨x, y, hx, hxy, rfl⟩
  · filter_upwards [eventually_snd_close (α₀, β₀) (mul_ne_zero h4 hβ₀)] with p hp
    rw [map_mul] at hp
    exact Or.inl (sqClass_eq_of_close hsq hβ₀ hp).symm
  · by_cases hq₀ : x ^ 2 + α₀ * x + β₀ = 0
    · obtain ⟨x₁, hx₁, hq₁, hsq₁, hcl⟩ := exists_nontors_of_root hsq h4 hϖ hx hq₀ hΔ₀
      rw [← hcl]
      exact kummerSet_nontors_eventually hsq h4 hx₁ hq₁ hsq₁
    · exact kummerSet_nontors_eventually hsq h4 hx hq₀ ⟨y, by rw [← sq, hxy]; ring⟩

/-- **The key topological observation of Zywina's Lemma 3.1.** Over a valued field with
`1 + 4𝔪 ⊆ □`, a nontrivial (archimedean) valuation and finitely many square classes, the image
of the connecting map of `y² = x³ + αx² + βx` is locally constant in `(α, β)` near any
nondegenerate `(α₀, β₀)`. -/
theorem kummerImage_eventually_eq [MulArchimedean Γ₀] [Finite (SqCl L)] (hsq : HenselFour L)
    (h4 : (4 : L) ≠ 0) (hϖ : ∃ ϖ : L, ϖ ≠ 0 ∧ Valued.v ϖ < 1) {α₀ β₀ : L} (hβ₀ : β₀ ≠ 0)
    (hΔ₀ : α₀ ^ 2 - 4 * β₀ ≠ 0) :
    ∀ᶠ p : L × L in 𝓝 (α₀, β₀), kummerImage p.1 p.2 = kummerImage α₀ β₀ := by
  have hU := kummerSet_eventually_subset hsq h4 hβ₀ hΔ₀ (kummerImage α₀ β₀) Subgroup.subset_closure
  have hL : ∀ᶠ p : L × L in 𝓝 (α₀, β₀), ∀ c ∈ kummerSet α₀ β₀, c ∈ kummerSet p.1 p.2 :=
    (eventually_all_finite (Set.toFinite _)).2 fun c hc =>
      kummerSet_eventually_mem hsq h4 hϖ hβ₀ hΔ₀ hc
  filter_upwards [hU, hL] with p h1 h2
  exact le_antisymm ((Subgroup.closure_le _).2 h1) (Subgroup.closure_mono h2)

end Const3

end ManinKP.ZywinaDyadic

