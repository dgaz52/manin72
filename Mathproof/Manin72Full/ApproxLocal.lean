module

public import Mathproof.Manin72Full.ApproxValuation
public import Mathlib.RingTheory.DedekindDomain.AdicValuation
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients
public import Mathlib.NumberTheory.NumberField.Basic

@[expose] public section

/-!
# Lane 3, part 3: reaching the formal group at one prime

For a prime `𝔭` of `𝓞 L` and a point `Q` of infinite order on an integral short
Weierstrass curve, some positive multiple of `Q` lies in `E1(𝔭)` (pigeonhole on
residues plus the discriminant identity), and a further multiple has
parameter as small as we like (formal-group congruence).
-/

namespace ManinKP.Approx

open WeierstrassCurve WeierstrassCurve.Affine IsDedekindDomain
open scoped NumberField WithZero

section General

variable {F : Type*} [Field F] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
variable (v : Valuation F Γ₀)

theorem disc_identity (a b x y : F) (hc : y ^ 2 = x ^ 3 + a * x + b) :
    4 * (4 * a ^ 3 + 27 * b ^ 2) =
      -9 * (2 * a * x - 3 * b) * (2 * y) ^ 2 + 4 * (6 * a * x ^ 2 - 9 * b * x + 4 * a ^ 2) *
        (3 * x ^ 2 + a) := by
  linear_combination 36 * (2 * a * x - 3 * b) * hc

theorem vle1_add {x y : F} (hx : v x ≤ 1) (hy : v y ≤ 1) : v (x + y) ≤ 1 := v.map_add_le hx hy

theorem vle1_sub {x y : F} (hx : v x ≤ 1) (hy : v y ≤ 1) : v (x - y) ≤ 1 :=
  (Valuation.map_sub _ _ _).trans (max_le hx hy)

theorem vle1_mul {x y : F} (hx : v x ≤ 1) (hy : v y ≤ 1) : v (x * y) ≤ 1 := by
  rw [map_mul]; exact mul_le_one' hx hy

theorem vle1_pow {x : F} (hx : v x ≤ 1) (n : ℕ) : v (x ^ n) ≤ 1 := by
  rw [map_pow]; exact pow_le_one₀ zero_le' hx

theorem vle1_nat (n : ℕ) : v (n : F) ≤ 1 := v_natCast_le_one v n

theorem vle1_ofNat (n : ℕ) [n.AtLeastTwo] : v (OfNat.ofNat n : F) ≤ 1 := by
  rw [← Nat.cast_ofNat]; exact v_natCast_le_one v _

theorem disc_bound {a b x y : F} {ε : Γ₀} (ha : v a ≤ 1) (hb : v b ≤ 1) (hx : v x ≤ 1)
    (hc : y ^ 2 = x ^ 3 + a * x + b) (hε1 : ε ≤ 1) (h2y : v (2 * y) ≤ ε)
    (h3 : v (3 * x ^ 2 + a) ≤ ε) : v (4 * (4 * a ^ 3 + 27 * b ^ 2)) ≤ ε := by
  rw [disc_identity a b x y hc]
  apply v.map_add_le
  · apply v_mul_le_of_le_one_left v
    · refine vle1_mul v ?_ ?_
      · rw [Valuation.map_neg]; exact vle1_ofNat v 9
      · exact vle1_sub v (vle1_mul v (vle1_mul v (vle1_ofNat v 2) ha) hx)
          (vle1_mul v (vle1_ofNat v 3) hb)
    · rw [map_pow]
      exact (pow_le_pow_left₀ zero_le' h2y 2).trans (pow_le_of_le_one zero_le' hε1 two_ne_zero)
  · apply v_mul_le_of_le_one_left v _ h3
    refine vle1_mul v (vle1_ofNat v 4) ?_
    refine vle1_add v (vle1_sub v ?_ ?_) ?_
    · exact vle1_mul v (vle1_mul v (vle1_ofNat v 6) ha) (vle1_pow v hx 2)
    · exact vle1_mul v (vle1_mul v (vle1_ofNat v 9) hb) hx
    · exact vle1_mul v (vle1_ofNat v 4) (vle1_pow v ha 2)

theorem one_lt_vy_of_one_lt_vx {a b x y : F} (ha : v a ≤ 1) (hb : v b ≤ 1)
    (hc : y ^ 2 = x ^ 3 + a * x + b) (hx : 1 < v x) : 1 < v y := by
  by_contra hy
  push_neg at hy
  have hx0 : 0 < v x := lt_trans zero_lt_one hx
  have h1 : v (a * x + b) < v (x ^ 3) := by
    rw [map_pow]
    apply lt_of_le_of_lt (v.map_add_le (v_mul_le_of_le_one_left v ha le_rfl) (hb.trans hx.le))
    calc v x = v x ^ 1 := (pow_one _).symm
      _ < v x ^ 3 := pow_lt_pow_right₀ hx (by norm_num)
  have h2 : v (y ^ 2) = v (x ^ 3) := by
    rw [hc, add_assoc]; exact Valuation.map_add_eq_of_lt_left v h1
  rw [map_pow, map_pow] at h2
  have : v y ^ 2 ≤ 1 := pow_le_one₀ zero_le' hy
  have : 1 < v x ^ 3 := one_lt_pow₀ hx (by norm_num)
  exact absurd h2 (ne_of_lt (by order))

variable {W : WeierstrassCurve.Affine F}

/-- Two integral points that are `ε`-close, with `ε` below the valuation of
the discriminant, differ by a point of `E1`. -/
theorem diff_inE1_of_close [DecidableEq F] (hW : IsShort W) (ha : v W.a₄ ≤ 1)
    (hb : v W.a₆ ≤ 1) {x₁ y₁ x₂ y₂ : F} (h₁ : W.Nonsingular x₁ y₁) (h₂ : W.Nonsingular x₂ y₂)
    (hx₁ : v x₁ ≤ 1) (hx₂ : v x₂ ≤ 1) {ε : Γ₀} (hε1 : ε ≤ 1)
    (hdx : v (x₂ - x₁) ≤ ε) (hdy : v (y₂ - y₁) ≤ ε)
    (hD : ε < v (4 * (4 * W.a₄ ^ 3 + 27 * W.a₆ ^ 2))) :
    InE1 v (Point.some x₂ y₂ h₂ - Point.some x₁ y₁ h₁) := by
  have hc₁ := equation_short hW h₁.1
  have hc₂ := equation_short hW h₂.1
  rw [sub_eq_add_neg, Point.neg_some]
  have hneg : W.negY x₁ y₁ = -y₁ := negY_short hW x₁ y₁
  by_cases hxy : x₂ = x₁ ∧ y₂ = W.negY x₁ (W.negY x₁ y₁)
  · rw [Point.add_of_Y_eq hxy.1 hxy.2]; trivial
  rw [Point.add_some hxy]
  simp only [inE1_some]
  obtain ⟨-, hx3, -, -, -⟩ := add_line_facts hW h₂.1 ((nonsingular_neg ..).mpr h₁).1 hxy
  set ℓ := W.slope x₂ x₁ y₂ (W.negY x₁ y₁) with hℓ
  -- the slope is large
  have hℓv : 1 < v ℓ := by
    by_contra hℓ1
    push_neg at hℓ1
    have hfin : ∃ x y : F, y ^ 2 = x ^ 3 + W.a₄ * x + W.a₆ ∧ v x ≤ 1 ∧ v (2 * y) ≤ ε ∧
        v (3 * x ^ 2 + W.a₄) ≤ ε := by
      by_cases hx : x₂ = x₁
      · have hy : y₂ ≠ W.negY x₁ (W.negY x₁ y₁) := fun h => hxy ⟨hx, h⟩
        rw [negY_negY] at hy
        have hyy : y₂ = -y₁ := by
          have : (y₂ - y₁) * (y₂ + y₁) = 0 := by
            rw [← hx] at hc₁; linear_combination hc₂ - hc₁
          rcases mul_eq_zero.mp this with h | h
          · exact absurd (sub_eq_zero.mp h) hy
          · linear_combination h
        have hy2 : y₂ ≠ W.negY x₁ (W.negY x₁ y₁) := by rw [negY_negY]; exact hy
        have hsl := slope_of_Y_ne hx hy2
        rw [← hℓ] at hsl
        obtain ⟨ha1, ha2, ha3⟩ := hW
        have hden : y₂ - W.negY x₂ y₂ ≠ 0 := by
          rw [negY_short ⟨ha1, ha2, ha3⟩]
          intro h; apply hy; linear_combination h - hyy
        have hℓ2 : ℓ * (2 * y₂) = 3 * x₂ ^ 2 + W.a₄ := by
          rw [hsl, negY_short ⟨ha1, ha2, ha3⟩, ha1, ha2]
          rw [negY_short ⟨ha1, ha2, ha3⟩] at hden
          rw [show (2:F) * y₂ = y₂ - -y₂ by ring, div_mul_cancel₀ _ hden]
          ring
        refine ⟨x₂, y₂, hc₂, hx₂, ?_, ?_⟩
        · have : 2 * y₂ = y₂ - y₁ := by rw [hyy]; ring
          rw [this]; exact hdy
        · rw [← hℓ2, map_mul]
          refine (mul_le_of_le_one_left' hℓ1).trans ?_
          have : 2 * y₂ = y₂ - y₁ := by rw [hyy]; ring
          rw [this]; exact hdy
      · have hsl : ℓ = (y₂ - W.negY x₁ y₁) / (x₂ - x₁) := slope_of_X_ne hx
        rw [hneg] at hsl
        have hne : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr hx
        have hl1 : ℓ * (x₂ - x₁) = y₂ + y₁ := by rw [hsl]; field_simp; ring
        have hl2 : ℓ * (y₂ - y₁) = x₂ ^ 2 + x₁ * x₂ + x₁ ^ 2 + W.a₄ := by
          have : (x₂ - x₁) * (ℓ * (y₂ - y₁) - (x₂ ^ 2 + x₁ * x₂ + x₁ ^ 2 + W.a₄)) = 0 := by
            linear_combination (y₂ - y₁) * hl1 + hc₂ - hc₁
          linear_combination (mul_eq_zero.mp this).resolve_left hne
        refine ⟨x₁, y₁, hc₁, hx₁, ?_, ?_⟩
        · have : 2 * y₁ = ℓ * (x₂ - x₁) - (y₂ - y₁) := by rw [hl1]; ring
          rw [this]
          refine (Valuation.map_sub _ _ _).trans (max_le ?_ hdy)
          rw [map_mul]; exact (mul_le_of_le_one_left' hℓ1).trans hdx
        · have : 3 * x₁ ^ 2 + W.a₄ = ℓ * (y₂ - y₁) - (x₂ - x₁) * (x₂ + 2 * x₁) := by
            rw [hl2]; ring
          rw [this]
          refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
          · rw [map_mul]; exact (mul_le_of_le_one_left' hℓ1).trans hdy
          · rw [map_mul]
            refine (mul_le_of_le_one_right' ?_).trans hdx
            exact vle1_add v hx₂ (vle1_mul v (vle1_ofNat v 2) hx₁)
    obtain ⟨x, y, hc, hx, h2y, h3⟩ := hfin
    exact absurd (disc_bound v ha hb hx hc hε1 h2y h3) (not_le.mpr hD)
  -- hence the new `x` is large, hence the new `y` is large
  have hx3v : 1 < v (W.addX x₂ x₁ ℓ) := by
    rw [hx3]
    have hsmall : v (x₂ + x₁) < v (ℓ ^ 2) := by
      rw [map_pow]
      exact lt_of_le_of_lt (vle1_add v hx₂ hx₁) (one_lt_pow₀ hℓv two_ne_zero)
    have : ℓ ^ 2 - x₂ - x₁ = ℓ ^ 2 - (x₂ + x₁) := by ring
    rw [this, Valuation.map_sub_eq_of_lt_left v hsmall, map_pow]
    exact one_lt_pow₀ hℓv two_ne_zero
  have hns := nonsingular_add h₂ ((nonsingular_neg ..).mpr h₁) hxy
  exact one_lt_vy_of_one_lt_vx v ha hb (equation_short hW hns.1) hx3v

end General

/-- Discreteness of `ℤᵐ⁰`. -/
theorem exists_pow_le_of_lt_one {ρ ε : ℤᵐ⁰} (hρ : ρ < 1) (hε : ε ≠ 0) :
    ∃ n : ℕ, ρ ^ n ≤ ε := by
  obtain ⟨k, hk⟩ := WithZero.exists_exp_neg_natCast_lt hε
  have hρ' : ρ ≤ WithZero.exp (-1 : ℤ) := by
    rw [← WithZero.lt_mul_exp_iff_le WithZero.exp_ne_zero, ← WithZero.exp_add]
    simpa using hρ
  refine ⟨k, ?_⟩
  calc ρ ^ k ≤ (WithZero.exp (-1 : ℤ)) ^ k := pow_le_pow_left₀ zero_le' hρ' k
    _ = WithZero.exp (-(k : ℤ)) := by rw [← WithZero.exp_nsmul]; simp
    _ ≤ ε := hk.le

section Upgrade

variable {F : Type*} [Field F] [DecidableEq F] (v : Valuation F ℤᵐ⁰)
variable {W : WeierstrassCurve.Affine F}

/-- From `E1` to an arbitrarily deep filtration step: if `R ∈ E1` has infinite
order and `0 < v c < 1` for the image of a positive integer `q`, some `q^j • R`
has `v t ≤ ε`. -/
theorem exists_deep_multiple (hW : IsShort W) (ha : v W.a₄ ≤ 1) (hb : v W.a₆ ≤ 1)
    {R : W.Point} (hR : InE1 v R) (hnt : ∀ k : ℕ, 0 < k → k • R ≠ 0) {q : ℕ}
    (hq0 : q ≠ 0) (hq : v (q : F) < 1) {ε : ℤᵐ⁰} (hε : ε ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ InE1 v (n • R) ∧ v (tCoord (n • R)) ≤ ε := by
  have hτ1 : v (tCoord R) < 1 := tCoord_val_lt_one v hW ha hb hR
  set ρ := max (v (q : F)) (v (tCoord R) ^ 4) with hρ
  have hρ1 : ρ < 1 := max_lt hq (pow_lt_one₀ zero_le' hτ1 (by norm_num))
  have hnt' : ∀ j : ℕ, ∀ k : ℕ, 0 < k → k • (q ^ j • R) ≠ 0 := by
    intro j k hk
    rw [smul_smul]
    exact hnt _ (Nat.mul_pos hk (pow_pos (Nat.pos_of_ne_zero hq0) j))
  have key : ∀ j : ℕ, InE1 v (q ^ j • R) ∧ v (tCoord (q ^ j • R)) ≤ ρ ^ j * v (tCoord R) := by
    intro j
    induction j with
    | zero => simp [hR]
    | succ j ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have hc := nsmul_congr v hW ha hb ih1 (hnt' j) q
      have hle := nsmul_val_le v hW ha hb hR hnt (q ^ j)
      have hj : q ^ (j + 1) • R = q • (q ^ j • R) := by rw [smul_smul, pow_succ, mul_comm]
      rw [hj]
      refine ⟨hc.1, ?_⟩
      set τ := tCoord (q ^ j • R)
      have h1 : v (tCoord (q • (q ^ j • R))) ≤ v τ * ρ := by
        have : tCoord (q • (q ^ j • R)) = (tCoord (q • (q ^ j • R)) - q * τ) + q * τ := by ring
        rw [this]
        apply v.map_add_le
        · refine hc.2.trans ?_
          rw [show v τ ^ 5 = v τ * v τ ^ 4 from pow_succ' (v τ) 4]
          exact mul_le_mul_right ((pow_le_pow_left₀ zero_le' hle 4).trans (le_max_right _ _)) _
        · rw [map_mul, mul_comm]
          exact mul_le_mul_right (le_max_left _ _) _
      calc v (tCoord (q • (q ^ j • R))) ≤ v τ * ρ := h1
        _ ≤ ρ ^ j * v (tCoord R) * ρ := mul_le_mul_left ih2 _
        _ = ρ ^ (j + 1) * v (tCoord R) := by rw [mul_right_comm, ← pow_succ]
  obtain ⟨j, hj⟩ := exists_pow_le_of_lt_one hρ1 hε
  refine ⟨q ^ j, pow_pos (Nat.pos_of_ne_zero hq0) j, (key j).1, ?_⟩
  calc v (tCoord (q ^ j • R)) ≤ ρ ^ j * v (tCoord R) := (key j).2
    _ ≤ ρ ^ j * 1 := mul_le_mul_right hτ1.le _
    _ = ρ ^ j := mul_one _
    _ ≤ ε := hj

end Upgrade

end ManinKP.Approx
