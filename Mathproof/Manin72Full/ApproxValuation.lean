module

public import Mathproof.Manin72Full.ApproxAlgebra
public import Mathlib.RingTheory.Valuation.Basic

@[expose] public section

/-!
# Lane 3, part 2: the formal group filtration for a valuation

For a valuation `v` on a field with `v a₄ ≤ 1`, `v a₆ ≤ 1`, the affine points
with `1 < v y` (together with `0`) are closed under addition, and on them the
parameter `t = x / y` is additive up to an error of size `max(v t₁, v t₂)⁴ · v t₂`.
Consequently `t(k • R) ≡ k · t(R)` modulo `v(t R)⁵` for every `k`.
-/

namespace ManinKP.Approx

open WeierstrassCurve WeierstrassCurve.Affine

variable {F : Type*} [Field F] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
variable (v : Valuation F Γ₀)

theorem v_natCast_le_one (n : ℕ) : v (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ]; exact v.map_add_le ih (by simp)

theorem v_intCast_le_one (n : ℤ) : v (n : F) ≤ 1 := by
  cases n with
  | ofNat n => simpa using v_natCast_le_one v n
  | negSucc n =>
    rw [Int.cast_negSucc, Valuation.map_neg]
    exact_mod_cast v_natCast_le_one v (n + 1)

theorem v_mul_le_of_le_one_left {x y : F} {g : Γ₀} (hx : v x ≤ 1) (hy : v y ≤ g) :
    v (x * y) ≤ g := by
  rw [map_mul]; exact (mul_le_of_le_one_left' hx).trans hy

/-- Points of the formal group in `(t, s)` coordinates. -/
theorem formal_val {a b t s : F} (ha : v a ≤ 1) (hb : v b ≤ 1) (hs0 : s ≠ 0) (hs : v s < 1)
    (heq : s = t ^ 3 + a * t * s ^ 2 + b * s ^ 3) : v t < 1 ∧ v s = v t ^ 3 := by
  have hvs0 : 0 < v s := (Valuation.pos_iff v).mpr hs0
  have ht3 : t ^ 3 = s - (a * t * s ^ 2 + b * s ^ 3) := by linear_combination -heq
  have hlt : v t < 1 := by
    by_contra h
    push_neg at h
    have h3 : 1 ≤ v t ^ 3 := one_le_pow₀ h
    have hvt0 : 0 < v t := lt_of_lt_of_le zero_lt_one h
    have hA : v (a * t * s ^ 2) < v t ^ 3 := by
      calc v (a * t * s ^ 2) = v a * v t * v s ^ 2 := by simp [map_mul, map_pow]
        _ ≤ 1 * v t * v s ^ 2 := by gcongr
        _ = v t * v s ^ 2 := by rw [one_mul]
        _ < v t := mul_lt_of_lt_one_right hvt0 (pow_lt_one₀ zero_le' hs two_ne_zero)
        _ ≤ v t ^ 3 := le_self_pow₀ h (by norm_num)
    have hB : v (b * s ^ 3) < v t ^ 3 := by
      calc v (b * s ^ 3) = v b * v s ^ 3 := by simp [map_mul, map_pow]
        _ ≤ 1 * v s ^ 3 := by gcongr
        _ < 1 := by rw [one_mul]; exact pow_lt_one₀ zero_le' hs (by norm_num)
        _ ≤ v t ^ 3 := h3
    have hC : v s < v t ^ 3 := lt_of_lt_of_le hs h3
    have : v (t ^ 3) < v t ^ 3 := by
      rw [ht3]
      calc v (s - (a * t * s ^ 2 + b * s ^ 3))
          ≤ max (v s) (v (a * t * s ^ 2 + b * s ^ 3)) := Valuation.map_sub _ _ _
        _ < v t ^ 3 := max_lt hC (lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hA hB))
    rw [map_pow] at this
    exact lt_irrefl _ this
  refine ⟨hlt, ?_⟩
  have hts : v t * v s < 1 := lt_of_le_of_lt (mul_le_of_le_one_left' hlt.le) hs
  have hA : v (a * t * s ^ 2) < v s := by
    calc v (a * t * s ^ 2) = v a * v t * v s ^ 2 := by simp [map_mul, map_pow]
      _ ≤ 1 * v t * v s ^ 2 := by gcongr
      _ = v s * (v t * v s) := by rw [one_mul, sq, mul_left_comm]
      _ < v s := mul_lt_of_lt_one_right hvs0 hts
  have hB : v (b * s ^ 3) < v s := by
    calc v (b * s ^ 3) = v b * v s ^ 3 := by simp [map_mul, map_pow]
      _ ≤ 1 * v s ^ 3 := by gcongr
      _ = v s * v s ^ 2 := by rw [one_mul]; exact pow_succ' (v s) 2
      _ < v s := mul_lt_of_lt_one_right hvs0 (pow_lt_one₀ zero_le' hs two_ne_zero)
  have hX : v (a * t * s ^ 2 + b * s ^ 3) < v s :=
    lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hA hB)
  have := Valuation.map_sub_eq_of_lt_left v hX
  rw [← ht3, map_pow] at this
  exact this.symm

variable {W : WeierstrassCurve.Affine F}

/-- Membership in the first filtration step of the formal group. -/
def InE1 : W.Point → Prop
  | .zero => True
  | .some _ y _ => 1 < v y

@[simp] theorem inE1_zero : InE1 v (0 : W.Point) := trivial

@[simp] theorem inE1_some {x y : F} (h : W.Nonsingular x y) :
    InE1 v (Point.some x y h) ↔ 1 < v y := Iff.rfl

theorem ts_equation (hW : IsShort W) {x y : F} (h : W.Equation x y) (hy : y ≠ 0) :
    y⁻¹ = (x / y) ^ 3 + W.a₄ * (x / y) * y⁻¹ ^ 2 + W.a₆ * y⁻¹ ^ 3 := by
  have hc := equation_short hW h
  have key : (x / y) ^ 3 + W.a₄ * (x / y) * y⁻¹ ^ 2 + W.a₆ * y⁻¹ ^ 3 =
      (x ^ 3 + W.a₄ * x + W.a₆) / y ^ 3 := by
    field_simp
  rw [key, ← hc]
  field_simp

theorem E1_some_facts (hW : IsShort W) (ha : v W.a₄ ≤ 1) (hb : v W.a₆ ≤ 1) {x y : F}
    (h : W.Nonsingular x y) (hv : 1 < v y) :
    y ≠ 0 ∧ v (x / y) < 1 ∧ v y⁻¹ = v (x / y) ^ 3 ∧ x / y ≠ 0 := by
  have hy : y ≠ 0 := by
    rintro rfl
    simp at hv
  have hs : v y⁻¹ < 1 := (Valuation.one_lt_val_iff v hy).mp hv
  have hs0 : y⁻¹ ≠ 0 := inv_ne_zero hy
  obtain ⟨ht, hst⟩ := formal_val v ha hb hs0 hs (ts_equation hW h.1 hy)
  refine ⟨hy, ht, hst, ?_⟩
  intro h0
  rw [h0, map_zero, zero_pow (by norm_num)] at hst
  exact hs0 ((Valuation.zero_iff v).mp hst)

theorem v_two_le_one : v (2 : F) ≤ 1 := by
  have := v_natCast_le_one v 2; simpa using this

theorem v_three_le_one : v (3 : F) ≤ 1 := by
  have := v_natCast_le_one v 3; simpa using this

/-- Tangent-case identity for the line coefficients. -/
theorem tangent_identity {a b x y s ℓ : F} (hcurve : y ^ 2 = x ^ 3 + a * x + b)
    (hℓ2 : ℓ * (2 * y) = 3 * x ^ 2 + a) (hs : s * y = 1) :
    (y - ℓ * x) * ((x * s) ^ 2 + (x * s) * (x * s) + (x * s) ^ 2 + a * s ^ 2) +
      ℓ * (1 - a * (x * s) * (s + s) - b * (s ^ 2 + s * s + s ^ 2)) = 0 := by
  linear_combination 3 * ℓ * s ^ 2 * hcurve - s ^ 2 * y * hℓ2 - ℓ * (1 + s * y) * hs

/-- Product identity for the three intersection points of a line. -/
theorem prod_identity (a b ℓ μ x₁ x₂ x₃ : F) (he1 : x₃ = ℓ ^ 2 - x₁ - x₂)
    (he2 : x₁ * x₂ + x₁ * x₃ + x₂ * x₃ = a - 2 * ℓ * μ) (he3 : x₁ * x₂ * x₃ = μ ^ 2 - b) :
    (ℓ * x₁ + μ) * (ℓ * x₂ + μ) * (ℓ * x₃ + μ) = μ ^ 3 + a * ℓ ^ 2 * μ - b * ℓ ^ 3 := by
  linear_combination ℓ ^ 3 * he3 + ℓ ^ 2 * μ * he2 + ℓ * μ ^ 2 * he1

/-- **The formal additivity estimate.** -/
theorem val_add [DecidableEq F] (hW : IsShort W) (ha : v W.a₄ ≤ 1) (hb : v W.a₆ ≤ 1)
    {x₁ y₁ x₂ y₂ : F} (h₁ : W.Nonsingular x₁ y₁) (h₂ : W.Nonsingular x₂ y₂)
    (hv₁ : 1 < v y₁) (hv₂ : 1 < v y₂) :
    InE1 v (Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂) ∧
    v (tCoord (Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂) - x₁ / y₁ - x₂ / y₂) ≤
      max (v (x₁ / y₁)) (v (x₂ / y₂)) ^ 4 * v (x₂ / y₂) := by
  obtain ⟨hy₁, ht₁, hst₁, -⟩ := E1_some_facts v hW ha hb h₁ hv₁
  obtain ⟨hy₂, ht₂, hst₂, -⟩ := E1_some_facts v hW ha hb h₂ hv₂
  by_cases hxy : x₁ = x₂ ∧ y₁ = W.negY x₂ y₂
  · rw [Point.add_of_Y_eq hxy.1 hxy.2]
    refine ⟨trivial, ?_⟩
    obtain ⟨rfl, hy⟩ := hxy
    rw [negY_short hW] at hy
    have : tCoord (0 : W.Point) - x₁ / y₁ - x₁ / y₂ = 0 := by
      rw [hy, tCoord_zero, div_neg]; ring
    rw [this, map_zero]
    exact zero_le'
  rw [Point.add_some hxy]
  obtain ⟨hl2, hx3, he2, he3, hy3⟩ := add_line_facts hW h₁.1 h₂.1 hxy
  have hc₁ := equation_short hW h₁.1
  have hc₂ := equation_short hW h₂.1
  have e₁ := ts_equation hW h₁.1 hy₁
  have e₂ := ts_equation hW h₂.1 hy₂
  simp only [tCoord_some, inE1_some]
  -- generalize all the quantities
  generalize hℓ : W.slope x₁ x₂ y₁ y₂ = ℓ at hl2 hx3 he2 he3 hy3 ⊢
  generalize hx₃ : W.addX x₁ x₂ ℓ = x₃ at hl2 hx3 he2 he3 hy3 ⊢
  rw [hy3]
  generalize ha4 : W.a₄ = a at ha he2 hc₁ hc₂ e₁ e₂ ⊢
  generalize ha6 : W.a₆ = b at hb he3 hc₁ hc₂ e₁ e₂ ⊢
  generalize hμ : y₁ - ℓ * x₁ = μ at hl2 he2 he3 ⊢
  generalize ht₁d : x₁ / y₁ = t₁ at ht₁ hst₁ e₁ ⊢
  generalize ht₂d : x₂ / y₂ = t₂ at ht₂ hst₂ e₂ ⊢
  generalize hs₁d : y₁⁻¹ = s₁ at hst₁ e₁
  generalize hs₂d : y₂⁻¹ = s₂ at hst₂ e₂
  set M := max (v t₁) (v t₂) with hMdef
  have hM1 : M < 1 := max_lt ht₁ ht₂
  have h1M : v t₁ ≤ M := le_max_left _ _
  have h2M : v t₂ ≤ M := le_max_right _ _
  have hM0 : 0 ≤ M := zero_le'
  -- line relations
  have hA₁ : μ * s₁ + ℓ * t₁ = 1 := by
    rw [← hμ, ← hs₁d, ← ht₁d]
    calc (y₁ - ℓ * x₁) * y₁⁻¹ + ℓ * (x₁ / y₁) = (y₁ - ℓ * x₁ + ℓ * x₁) / y₁ := by ring
      _ = 1 := by rw [sub_add_cancel, div_self hy₁]
  have hA₂ : μ * s₂ + ℓ * t₂ = 1 := by
    rw [← hs₂d, ← ht₂d]
    have : μ + ℓ * x₂ = y₂ := by rw [hl2]; ring
    calc μ * y₂⁻¹ + ℓ * (x₂ / y₂) = (μ + ℓ * x₂) / y₂ := by ring
      _ = 1 := by rw [this, div_self hy₂]
  -- U and V
  generalize hU : 1 - a * t₂ * (s₁ + s₂) - b * (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2) = U
  generalize hV : t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2 + a * s₁ ^ 2 = V
  have hs₁1 : v s₁ < 1 := by rw [hst₁]; exact pow_lt_one₀ zero_le' ht₁ (by norm_num)
  have hs₂1 : v s₂ < 1 := by rw [hst₂]; exact pow_lt_one₀ zero_le' ht₂ (by norm_num)
  have hvU : v U = 1 := by
    rw [← hU, sub_sub, sub_eq_add_neg]
    apply Valuation.map_one_add_of_lt
    rw [Valuation.map_neg]
    apply lt_of_le_of_lt (Valuation.map_add _ _ _)
    apply max_lt
    · rw [mul_assoc]
      apply lt_of_le_of_lt (v_mul_le_of_le_one_left v ha le_rfl)
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (le_trans (Valuation.map_add _ _ _)
        (max_le hs₁1.le hs₂1.le))) ht₂
    · apply lt_of_le_of_lt (v_mul_le_of_le_one_left v hb le_rfl)
      apply lt_of_le_of_lt (Valuation.map_add _ _ _)
      refine max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)) ?_
      · rw [map_pow]; exact pow_lt_one₀ zero_le' hs₁1 (by norm_num)
      · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hs₂1.le) hs₁1
      · rw [map_pow]; exact pow_lt_one₀ zero_le' hs₂1 (by norm_num)
  have hU0 : U ≠ 0 := by
    intro h; rw [h, map_zero] at hvU; exact zero_ne_one hvU
  have hsec : (s₂ - s₁) * U = (t₂ - t₁) * V := by
    rw [← hU, ← hV]; linear_combination e₂ - e₁
  -- the key relation μ V + ℓ U = 0
  have hC : μ * V + ℓ * U = 0 := by
    by_cases htt : t₁ = t₂
    · have hss : s₁ = s₂ := by
        have : (s₂ - s₁) * U = 0 := by rw [hsec, htt, sub_self, zero_mul]
        rcases mul_eq_zero.mp this with h | h
        · exact (sub_eq_zero.mp h).symm
        · exact absurd h hU0
      have hyy : y₁ = y₂ := by
        rw [← hs₁d, ← hs₂d] at hss; exact inv_injective hss
      have hxx : x₁ = x₂ := by
        have : x₁ / y₁ = x₂ / y₂ := by rw [ht₁d, ht₂d, htt]
        rw [← hyy] at this
        exact (div_left_inj' hy₁).mp this
      have hyne : y₁ ≠ W.negY x₂ y₂ := fun h => hxy ⟨hxx, h⟩
      have hsl := slope_of_Y_ne hxx hyne
      rw [hℓ] at hsl
      obtain ⟨ha1, ha2, ha3⟩ := hW
      have hyne' : y₁ - W.negY x₁ y₁ ≠ 0 := by
        rw [negY_short ⟨ha1, ha2, ha3⟩]
        rw [negY_short ⟨ha1, ha2, ha3⟩, ← hyy] at hyne
        intro h; apply hyne; linear_combination h
      have hℓ2 : ℓ * (2 * y₁) = 3 * x₁ ^ 2 + a := by
        rw [hsl]
        rw [negY_short ⟨ha1, ha2, ha3⟩] at hyne' ⊢
        rw [ha1, ha2, ha4]
        rw [show (2:F) * y₁ = y₁ - -y₁ by ring, div_mul_cancel₀ _ hyne']
        ring
      have hs : s₁ * y₁ = 1 := by rw [← hs₁d]; exact inv_mul_cancel₀ hy₁
      have hts : t₁ = x₁ * s₁ := by rw [← ht₁d, ← hs₁d, div_eq_mul_inv]
      rw [← hU, ← hV, ← htt, ← hss, ← hμ, hts]
      linear_combination tangent_identity hc₁ hℓ2 hs
    · have h0 : (t₂ - t₁) * (μ * V + ℓ * U) = 0 := by
        linear_combination (-μ) * hsec + U * hA₂ - U * hA₁
      exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr (Ne.symm htt))
  have hμ0 : μ ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_add] at hC
    have hℓ0 : ℓ = 0 := (mul_eq_zero.mp hC).resolve_right hU0
    rw [h0, hℓ0] at hA₁
    simp at hA₁
  obtain ⟨lam, hlam⟩ : ∃ l, l = -ℓ / μ := ⟨_, rfl⟩
  obtain ⟨nu, hnu⟩ : ∃ n, n = 1 / μ := ⟨_, rfl⟩
  have hℓl : ℓ = -(lam * μ) := by rw [hlam]; field_simp
  have r1 : lam * U = V := by
    calc lam * U = (-(ℓ * U)) / μ := by rw [hlam]; ring
      _ = (μ * V) / μ := by congr 1; linear_combination -hC
      _ = V := mul_div_cancel_left₀ V hμ0
  have r2 : ∀ {s t : F}, μ * s + ℓ * t = 1 → s = lam * t + nu := by
    intro s t h
    calc s = (μ * s) / μ := (mul_div_cancel_left₀ s hμ0).symm
      _ = (1 - ℓ * t) / μ := by congr 1; linear_combination h
      _ = lam * t + nu := by rw [hlam, hnu]; ring
  have r2₂ := r2 hA₂
  -- bounds on lam
  have hVv : v V ≤ M ^ 2 := by
    rw [← hV]
    refine v.map_add_le (v.map_add_le (v.map_add_le ?_ ?_) ?_) ?_
    · rw [map_pow]; exact pow_le_pow_left₀ zero_le' h1M 2
    · rw [map_mul, sq]; exact mul_le_mul' h1M h2M
    · rw [map_pow]; exact pow_le_pow_left₀ zero_le' h2M 2
    · apply v_mul_le_of_le_one_left v ha
      rw [map_pow, hst₁, ← pow_mul]
      exact (pow_le_pow_of_le_one zero_le' ht₁.le (by norm_num : 2 ≤ 3 * 2)).trans
        (pow_le_pow_left₀ zero_le' h1M 2)
  have hlamv : v lam ≤ M ^ 2 := by
    have := congrArg v r1
    rw [map_mul, hvU, mul_one] at this
    rw [this]; exact hVv
  have hM2 : M ^ 2 < 1 := pow_lt_one₀ zero_le' hM1 two_ne_zero
  have hlam1 : v lam < 1 := lt_of_le_of_lt hlamv hM2
  obtain ⟨Dn, hDn⟩ : ∃ d, d = 1 + a * lam ^ 2 + b * lam ^ 3 := ⟨_, rfl⟩
  have hvDn : v Dn = 1 := by
    rw [hDn, add_assoc]
    apply Valuation.map_one_add_of_lt
    apply lt_of_le_of_lt (Valuation.map_add _ _ _)
    apply max_lt
    · apply lt_of_le_of_lt (v_mul_le_of_le_one_left v ha le_rfl)
      rw [map_pow]; exact pow_lt_one₀ zero_le' hlam1 two_ne_zero
    · apply lt_of_le_of_lt (v_mul_le_of_le_one_left v hb le_rfl)
      rw [map_pow]; exact pow_lt_one₀ zero_le' hlam1 (by norm_num)
  have hDn0 : Dn ≠ 0 := by
    intro h; rw [h, map_zero] at hvDn; exact zero_ne_one hvDn
  have hnuv : v nu ≤ M ^ 2 * v t₂ := by
    have : nu = s₂ - lam * t₂ := by rw [r2₂]; ring
    rw [this]
    apply le_trans (Valuation.map_sub _ _ _)
    apply max_le
    · rw [hst₂, show v t₂ ^ 3 = v t₂ ^ 2 * v t₂ from pow_succ (v t₂) 2]
      exact mul_le_mul_left (pow_le_pow_left₀ zero_le' h2M 2) _
    · rw [map_mul]; exact mul_le_mul_left hlamv _
  -- the correction term
  obtain ⟨C0, hC0⟩ : ∃ c, c = (2 * a * ℓ * μ - 3 * b * ℓ ^ 2) / (μ ^ 3 + a * ℓ ^ 2 * μ - b * ℓ ^ 3) :=
    ⟨_, rfl⟩
  have r3 : μ ^ 3 + a * ℓ ^ 2 * μ - b * ℓ ^ 3 = μ ^ 3 * Dn := by rw [hDn, hℓl]; ring
  have r4 : 2 * a * ℓ * μ - 3 * b * ℓ ^ 2 = -(μ ^ 2) * (2 * a * lam + 3 * b * lam ^ 2) := by
    rw [hℓl]; ring
  have hC0' : C0 = -(nu * (2 * a * lam + 3 * b * lam ^ 2) / Dn) := by
    rw [hC0, r3, r4, hnu]; field_simp
  have hXv : v (2 * a * lam + 3 * b * lam ^ 2) ≤ v lam := by
    apply v.map_add_le
    · rw [mul_assoc]
      apply v_mul_le_of_le_one_left v (v_two_le_one v)
      exact v_mul_le_of_le_one_left v ha le_rfl
    · rw [mul_assoc]
      apply v_mul_le_of_le_one_left v (v_three_le_one v)
      apply v_mul_le_of_le_one_left v hb
      rw [map_pow]; exact pow_le_of_le_one zero_le' hlam1.le two_ne_zero
  have hC0v : v C0 ≤ M ^ 4 * v t₂ := by
    rw [hC0', Valuation.map_neg, map_div₀, hvDn, div_one, map_mul]
    calc v nu * v (2 * a * lam + 3 * b * lam ^ 2) ≤ (M ^ 2 * v t₂) * M ^ 2 :=
          mul_le_mul' hnuv (hXv.trans hlamv)
      _ = M ^ 4 * v t₂ := by
          rw [mul_right_comm, ← pow_add]
  -- the third point
  have hy₁e : ℓ * x₁ + μ = y₁ := by linear_combination -hμ
  have hy₂e : ℓ * x₂ + μ = y₂ := by linear_combination -hl2
  have hprod := prod_identity a b ℓ μ x₁ x₂ x₃ hx3 he2 he3
  rw [hy₁e, hy₂e, r3] at hprod
  have hy₃0 : ℓ * x₃ + μ ≠ 0 := by
    intro h
    rw [h, mul_zero] at hprod
    exact mul_ne_zero (pow_ne_zero 3 hμ0) hDn0 hprod.symm
  obtain ⟨-, hsum⟩ := tsum_identity a b ℓ μ x₁ x₂ x₃ hx3 he2 he3
    (by rw [hy₁e]; exact hy₁) (by rw [hy₂e]; exact hy₂) hy₃0
  rw [hy₁e, hy₂e, ht₁d, ht₂d, ← hC0] at hsum
  generalize hy₃d : ℓ * x₃ + μ = y₃ at hy₃0 hsum ⊢
  have hM4 : M ^ 4 * v t₂ ≤ M := by
    calc M ^ 4 * v t₂ ≤ 1 * M :=
          mul_le_mul' (pow_le_one₀ zero_le' hM1.le) h2M
      _ = M := one_mul M
  have ht₃v : v (x₃ / y₃) ≤ M := by
    have : x₃ / y₃ = C0 - t₁ - t₂ := by rw [← hsum]; ring
    rw [this]
    apply le_trans (Valuation.map_sub _ _ _) (max_le ?_ h2M)
    apply le_trans (Valuation.map_sub _ _ _) (max_le (hC0v.trans hM4) h1M)
  have hA₃ : μ * y₃⁻¹ + ℓ * (x₃ / y₃) = 1 := by
    calc μ * y₃⁻¹ + ℓ * (x₃ / y₃) = (ℓ * x₃ + μ) / y₃ := by ring
      _ = 1 := by rw [hy₃d, div_self hy₃0]
  have r2₃ := r2 hA₃
  refine ⟨?_, ?_⟩
  · rw [Valuation.map_neg, Valuation.one_lt_val_iff v hy₃0, r2₃]
    apply lt_of_le_of_lt (Valuation.map_add _ _ _)
    have hM3 : M ^ 2 * M < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right' hM1.le) hM2
    apply max_lt
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_mul' hlamv ht₃v) hM3
    · exact lt_of_le_of_lt (hnuv.trans (mul_le_mul_right h2M _)) hM3
  · have : x₃ / -y₃ - t₁ - t₂ = -C0 := by
      rw [div_neg, ← hsum]; ring
    rw [this, Valuation.map_neg]
    exact hC0v

theorem tCoord_val_lt_one (hW : IsShort W) (ha : v W.a₄ ≤ 1) (hb : v W.a₆ ≤ 1)
    {P : W.Point} (hP : InE1 v P) : v (tCoord P) < 1 := by
  cases P with
  | zero => show v (tCoord (0 : W.Point)) < 1; simp
  | some x y h => exact (E1_some_facts v hW ha hb h hP).2.1

theorem tCoord_ne_zero_of_inE1 (hW : IsShort W) (ha : v W.a₄ ≤ 1) (hb : v W.a₆ ≤ 1)
    {P : W.Point} (hP : InE1 v P) (hP0 : P ≠ 0) : tCoord P ≠ 0 := by
  cases P with
  | zero => exact absurd rfl hP0
  | some x y h => exact (E1_some_facts v hW ha hb h hP).2.2.2

/-- One step of the congruence `t(k • R) ≡ k t(R)`. -/
theorem congr_step [DecidableEq F] (hW : IsShort W) (ha : v W.a₄ ≤ 1) (hb : v W.a₆ ≤ 1)
    {R : W.Point} (hR : InE1 v R) (hR0 : R ≠ 0) (k : ℕ) (P : W.Point) (hP0 : P ≠ 0)
    (hP : InE1 v P) (hPk : v (tCoord P - k * tCoord R) ≤ v (tCoord R) ^ 5) :
    InE1 v (P + R) ∧ v (tCoord (P + R) - (k + 1 : ℕ) * tCoord R) ≤ v (tCoord R) ^ 5 := by
  cases R with
  | zero => exact absurd rfl hR0
  | some x₂ y₂ h₂ =>
  cases P with
  | zero => exact absurd rfl hP0
  | some x₁ y₁ h₁ =>
  obtain ⟨hadd1, hadd2⟩ := val_add v hW ha hb h₁ h₂ hP hR
  refine ⟨hadd1, ?_⟩
  simp only [tCoord_some] at hPk ⊢
  have hτ1 : v (x₂ / y₂) ≤ 1 := (E1_some_facts v hW ha hb h₂ hR).2.1.le
  have hτ5 : v (x₂ / y₂) ^ 5 ≤ v (x₂ / y₂) := pow_le_of_le_one zero_le' hτ1 (by norm_num)
  have ht₁ : v (x₁ / y₁) ≤ v (x₂ / y₂) := by
    have : x₁ / y₁ = (x₁ / y₁ - k * (x₂ / y₂)) + k * (x₂ / y₂) := by ring
    rw [this]
    exact v.map_add_le (hPk.trans hτ5) (v_mul_le_of_le_one_left v (v_natCast_le_one v k) le_rfl)
  rw [max_eq_right ht₁, ← pow_succ] at hadd2
  have : tCoord (Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂) - ((k + 1 : ℕ) : F) * (x₂ / y₂) =
      (tCoord (Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂) - x₁ / y₁ - x₂ / y₂) +
        (x₁ / y₁ - k * (x₂ / y₂)) := by push_cast; ring
  rw [this]
  exact v.map_add_le hadd2 hPk

/-- **Formal-group congruence.**  For `R` in `E1` of infinite order,
`k • R ∈ E1` and `v(t(k • R) - k t(R)) ≤ v(t R)⁵` for every `k`. -/
theorem nsmul_congr [DecidableEq F] (hW : IsShort W) (ha : v W.a₄ ≤ 1) (hb : v W.a₆ ≤ 1)
    {R : W.Point} (hR : InE1 v R) (hnt : ∀ k : ℕ, 0 < k → k • R ≠ 0) (k : ℕ) :
    InE1 v (k • R) ∧ v (tCoord (k • R) - k * tCoord R) ≤ v (tCoord R) ^ 5 := by
  have hR0 : R ≠ 0 := by simpa using hnt 1 one_pos
  induction k with
  | zero => simp
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [hR]
    · rw [succ_nsmul]
      exact congr_step v hW ha hb hR hR0 k (k • R) (hnt k hk) ih.1 ih.2

theorem nsmul_val_le [DecidableEq F] (hW : IsShort W) (ha : v W.a₄ ≤ 1) (hb : v W.a₆ ≤ 1)
    {R : W.Point} (hR : InE1 v R) (hnt : ∀ k : ℕ, 0 < k → k • R ≠ 0) (k : ℕ) :
    v (tCoord (k • R)) ≤ v (tCoord R) := by
  have hτ1 : v (tCoord R) ≤ 1 := (tCoord_val_lt_one v hW ha hb hR).le
  have h := (nsmul_congr v hW ha hb hR hnt k).2
  have : tCoord (k • R) = (tCoord (k • R) - k * tCoord R) + k * tCoord R := by ring
  rw [this]
  exact v.map_add_le (h.trans (pow_le_of_le_one zero_le' hτ1 (by norm_num)))
    (v_mul_le_of_le_one_left v (v_natCast_le_one v k) le_rfl)

end ManinKP.Approx
