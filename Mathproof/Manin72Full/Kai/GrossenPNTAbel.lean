module

public import Mathproof.Manin72Full.Kai.GrossenPNTTwist
public import Mathproof.Manin72Full.Kai.GrossenPNTNum

@[expose] public section

/-!
# F14 (neutral layer): transfer of a PNT bound through the twist `n^{it}`

`twist_pnt` : if `ψ_w(j) = m j + O(C₁ j (log X / 2)^{-(A+B)})` for `√X ≤ j ≤ X` and
`ψ_w(j) = m j + O(Ct j (1 + log j))` for all `j`, then for `|t| ≤ (log X)^B`
`∑_{N𝔭^k ≤ X} log N𝔭 · w(𝔭)^k (N𝔭^k)^{it} = m X^{1+it}/(1+it) + O(X (log X)^{-A})`.
-/

open Complex
open TauCeti TauCeti.LFunctions IsDedekindDomain
open scoped NumberField

namespace ManinKP.Kai

theorem exists_rpow_le_exp_half (k : ℝ) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → L ^ k ≤ Real.exp (L / 2) := by
  have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero k (1 / 2) (by norm_num)
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds one_pos))
  refine ⟨max a 1, le_max_right _ _, fun L hL => ?_⟩
  have h := ha L ((le_max_left _ _).trans hL)
  have he : Real.exp (-(1 / 2) * L) = (Real.exp (L / 2))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [he, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)] at h
  exact h.le

theorem sqrt_eq_exp_half {X : ℝ} (hX : 0 < X) :
    Real.sqrt X = Real.exp (Real.log X / 2) := by
  have h : X = Real.exp (Real.log X / 2) ^ 2 := by
    rw [sq, ← Real.exp_add, add_halves, Real.exp_log hX]
  conv_lhs => rw [h]
  exact Real.sqrt_sq (Real.exp_pos _).le

variable {K : Type*} [Field K] [NumberField K]

/-- Non-asymptotic form of the transfer. -/
theorem twist_abel (w : UnitaryIdealWeight K) (m : ℂ) (t : ℝ) {X : ℝ} (hX : 4 ≤ X)
    {Ct C₁ δ : ℝ} (hCt : 0 ≤ Ct) (hC₁ : 0 ≤ C₁) (hδ : 0 ≤ δ)
    (htriv : ∀ j : ℕ, 1 ≤ j →
      ‖ppSum w.1 j - m * (j : ℂ)‖ ≤ Ct * (j : ℝ) * (1 + Real.log (j : ℝ)))
    (hgood : ∀ j : ℕ, Real.sqrt X ≤ (j : ℝ) → j ≤ ⌊X⌋₊ →
      ‖ppSum w.1 j - m * (j : ℂ)‖ ≤ C₁ * (j : ℝ) * δ) :
    ‖(∑ pe ∈ ppS K ⌊X⌋₊, ppC w.1 pe * twF t (ppN pe)) -
        m * ∑ j ∈ Finset.Icc 1 ⌊X⌋₊, twF t j‖ ≤
      C₁ * X * δ + ((Real.sqrt X + 1) * (|t| * Ct * (1 + Real.log X)) +
        X * (|t| * C₁ * δ)) := by
  have hX0 : 0 ≤ X := by linarith
  set N : ℕ := ⌊X⌋₊ with hN
  set R : ℝ := Real.sqrt X with hRdef
  have hR0 : 0 ≤ R := Real.sqrt_nonneg X
  have hRR : R * R = X := Real.mul_self_sqrt hX0
  have hR2 : 2 ≤ R := by
    by_contra h
    push Not at h
    nlinarith
  have hNX : (N : ℝ) ≤ X := Nat.floor_le hX0
  have hXN : X < (N : ℝ) + 1 := Nat.lt_floor_add_one X
  have hRN : R ≤ (N : ℝ) := by nlinarith
  have hN1 : 1 ≤ N := Nat.floor_pos.mpr (by linarith)
  have ht0 : 0 ≤ |t| := abs_nonneg t
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  set Rb : ℕ → ℝ := fun j =>
    if R ≤ (j : ℝ) then C₁ * (j : ℝ) * δ else Ct * (j : ℝ) * (1 + Real.log (j : ℝ)) with hRb
  have hRbnd : ∀ j : ℕ, 1 ≤ j → j ≤ N →
      ‖(∑ pe ∈ ppS K j, ppC w.1 pe) - m * (j : ℂ)‖ ≤ Rb j := by
    intro j hj1 hjN
    show ‖ppSum w.1 j - m * (j : ℂ)‖ ≤ Rb j
    by_cases h : R ≤ (j : ℝ)
    · simp only [hRb, h, ↓reduceIte]
      exact hgood j h hjN
    · simp only [hRb, h, ↓reduceIte]
      exact htriv j hj1
  have hA := norm_twisted_sub_le (ppC w.1) m t hN1 Rb hRbnd
  refine hA.trans (add_le_add ?_ ?_)
  · simp only [hRb, hRN, ↓reduceIte]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNX hC₁) hδ
  · set M : ℕ := ⌈R⌉₊ with hM
    have hMN : M ≤ N := Nat.ceil_le.mpr hRN
    rw [← Finset.sum_range_add_sum_Ico _ hMN]
    refine add_le_add ?_ ?_
    · have hterm : ∀ j ∈ Finset.range M,
          (if j = 0 then 0 else |t| / (j : ℝ) * Rb j) ≤ |t| * Ct * (1 + Real.log X) := by
        intro j hj
        have hjR : (j : ℝ) < R := Nat.lt_ceil.mp (Finset.mem_range.mp hj)
        by_cases hj0 : j = 0
        · simp only [hj0, ↓reduceIte]
          positivity
        · simp only [hj0, ↓reduceIte]
          have hjpos : (0 : ℝ) < (j : ℝ) := by
            exact_mod_cast Nat.pos_of_ne_zero hj0
          have hnot : ¬ R ≤ (j : ℝ) := not_le.mpr hjR
          simp only [hRb, hnot, ↓reduceIte]
          have hlog : Real.log (j : ℝ) ≤ Real.log X :=
            Real.log_le_log hjpos (by linarith)
          have he : |t| / (j : ℝ) * (Ct * (j : ℝ) * (1 + Real.log (j : ℝ))) =
              |t| * Ct * (1 + Real.log (j : ℝ)) := by
            field_simp
          rw [he]
          exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg ht0 hCt)
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one hR0).le
        (mul_nonneg (mul_nonneg ht0 hCt) (by linarith))
    · have hterm : ∀ j ∈ Finset.Ico M N,
          (if j = 0 then 0 else |t| / (j : ℝ) * Rb j) ≤ |t| * C₁ * δ := by
        intro j hj
        have hMj : M ≤ j := (Finset.mem_Ico.mp hj).1
        have hRj : R ≤ (j : ℝ) := (Nat.le_ceil R).trans (by exact_mod_cast hMj)
        have hjpos : (0 : ℝ) < (j : ℝ) := by linarith
        have hj0 : j ≠ 0 := by
          rintro rfl
          simp at hjpos
        simp only [hj0, ↓reduceIte, hRb, hRj]
        apply le_of_eq
        field_simp
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      have hc : ((N - M : ℕ) : ℝ) ≤ X :=
        (Nat.cast_le.mpr (Nat.sub_le N M)).trans hNX
      exact mul_le_mul_of_nonneg_right hc (mul_nonneg (mul_nonneg ht0 hC₁) hδ)

/-- **Transfer through the twist `n^{it}`**, asymptotic form. -/
theorem twist_pnt (A B Ct C₁ : ℝ) (hA : 0 < A) (hB : 0 < B) (hCt : 0 ≤ Ct) (hC₁ : 0 ≤ C₁) :
    ∃ C X₁ : ℝ, 0 ≤ C ∧ 4 ≤ X₁ ∧ ∀ X : ℝ, X₁ ≤ X → ∀ (w : UnitaryIdealWeight K) (m : ℂ) (t : ℝ),
      |t| ≤ Real.log X ^ B → ‖m‖ ≤ 1 →
      (∀ j : ℕ, 1 ≤ j →
        ‖ppSum w.1 j - m * (j : ℂ)‖ ≤ Ct * (j : ℝ) * (1 + Real.log (j : ℝ))) →
      (∀ j : ℕ, Real.sqrt X ≤ (j : ℝ) → j ≤ ⌊X⌋₊ →
        ‖ppSum w.1 j - m * (j : ℂ)‖ ≤ C₁ * (j : ℝ) * (Real.log X / 2) ^ (-(A + B))) →
      ‖(∑ pe ∈ ppS K ⌊X⌋₊, ppC w.1 pe * twF t (ppN pe)) - m * twG t X‖ ≤
        C * X * Real.log X ^ (-A) := by
  obtain ⟨L₀, hL₀1, hL₀⟩ := exists_rpow_le_exp_half (A + B + 1)
  have h2pos : (0 : ℝ) < 2 ^ (-(A + B)) := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨(4 * Ct + 5) + 2 * C₁ / 2 ^ (-(A + B)), max (Real.exp L₀) 4, by positivity,
    le_max_right _ _, ?_⟩
  intro X hX w m t ht hm htriv hgood
  have hX4 : 4 ≤ X := (le_max_right _ _).trans hX
  have hX0 : 0 < X := by linarith
  set L : ℝ := Real.log X with hL
  have hLL₀ : L₀ ≤ L := (Real.le_log_iff_exp_le hX0).mpr ((le_max_left _ _).trans hX)
  have hL1 : 1 ≤ L := hL₀1.trans hLL₀
  have hL0 : 0 < L := by linarith
  set R : ℝ := Real.sqrt X with hRdef
  have hRe : R = Real.exp (L / 2) := sqrt_eq_exp_half hX0
  have hRR : R * R = X := Real.mul_self_sqrt hX0.le
  have hR0 : 0 ≤ R := Real.sqrt_nonneg X
  have hR1 : 1 ≤ R := by
    by_contra h
    push Not at h
    nlinarith
  have hk : L ^ (A + B + 1) ≤ R := hRe ▸ hL₀ L hLL₀
  set P : ℝ := L ^ B with hP
  have hP1 : 1 ≤ P := Real.one_le_rpow hL1 hB.le
  have hLA : 0 < L ^ (-A) := Real.rpow_pos_of_pos hL0 _
  have ht0 : 0 ≤ |t| := abs_nonneg t
  set δ : ℝ := (L / 2) ^ (-(A + B)) with hδ
  have hδ0 : 0 ≤ δ := Real.rpow_nonneg (by linarith) _
  -- `P δ = L^{-A} / 2^{-(A+B)}`
  have hPδ : P * δ = L ^ (-A) / 2 ^ (-(A + B)) := by
    rw [hδ, Real.div_rpow hL0.le (by norm_num), hP, ← mul_div_assoc, ← Real.rpow_add hL0]
    congr 2
    ring
  -- `P L R ≤ X L^{-A}`
  have hPLR : P * L * R ≤ X * L ^ (-A) := by
    have h1 : P * L = L ^ (B + 1) := by rw [hP, Real.rpow_add_one hL0.ne']
    have h2 : L ^ (B + 1) = L ^ (A + B + 1) * L ^ (-A) := by
      rw [← Real.rpow_add hL0]
      congr 1
      ring
    rw [h1, h2]
    calc L ^ (A + B + 1) * L ^ (-A) * R ≤ R * L ^ (-A) * R :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk hLA.le) hR0
      _ = X * L ^ (-A) := by rw [← hRR]; ring
  have hPLR0 : 0 ≤ P * L * R := by positivity
  have h1 := twist_abel w m t hX4 hCt hC₁ hδ0 htriv hgood
  have h2 := norm_sum_twF_sub_le t (show 1 ≤ X by linarith)
  have hsplit : (∑ pe ∈ ppS K ⌊X⌋₊, ppC w.1 pe * twF t (ppN pe)) - m * twG t X =
      ((∑ pe ∈ ppS K ⌊X⌋₊, ppC w.1 pe * twF t (ppN pe)) -
          m * ∑ j ∈ Finset.Icc 1 ⌊X⌋₊, twF t j) +
        m * ((∑ j ∈ Finset.Icc 1 ⌊X⌋₊, twF t j) - twG t X) := by ring
  have h3 : ‖m * ((∑ j ∈ Finset.Icc 1 ⌊X⌋₊, twF t j) - twG t X)‖ ≤
      3 + 2 * |t| * R := by
    rw [norm_mul]
    calc ‖m‖ * ‖(∑ j ∈ Finset.Icc 1 ⌊X⌋₊, twF t j) - twG t X‖
        ≤ 1 * ‖(∑ j ∈ Finset.Icc 1 ⌊X⌋₊, twF t j) - twG t X‖ :=
          mul_le_mul_of_nonneg_right hm (norm_nonneg _)
      _ ≤ 3 + 2 * |t| * R := by rw [one_mul]; exact h2
  rw [hsplit]
  refine (norm_add_le _ _).trans ((add_le_add h1 h3).trans ?_)
  -- (a) the main error
  have ha : C₁ * X * δ + X * (|t| * C₁ * δ) ≤
      2 * C₁ / 2 ^ (-(A + B)) * X * L ^ (-A) := by
    have hδP : δ ≤ P * δ := le_mul_of_one_le_left hδ0 hP1
    have htδ : |t| * δ ≤ P * δ := mul_le_mul_of_nonneg_right ht hδ0
    have hCX : 0 ≤ C₁ * X := mul_nonneg hC₁ hX0.le
    calc C₁ * X * δ + X * (|t| * C₁ * δ) = C₁ * X * (δ + |t| * δ) := by ring
      _ ≤ C₁ * X * (P * δ + P * δ) := mul_le_mul_of_nonneg_left (add_le_add hδP htδ) hCX
      _ = 2 * C₁ / 2 ^ (-(A + B)) * X * L ^ (-A) := by rw [hPδ]; ring
  -- (b) the small terms
  have hb : (R + 1) * (|t| * Ct * (1 + L)) + (3 + 2 * |t| * R) ≤
      (4 * Ct + 5) * (X * L ^ (-A)) := by
    have e1 : (R + 1) * (|t| * Ct * (1 + L)) ≤ 4 * Ct * (P * L * R) := by
      have hR2 : R + 1 ≤ 2 * R := by linarith
      have hL2 : 1 + L ≤ 2 * L := by linarith
      have hx : |t| * Ct * (1 + L) ≤ P * Ct * (2 * L) :=
        mul_le_mul (mul_le_mul_of_nonneg_right ht hCt) hL2 (by linarith)
          (mul_nonneg (by linarith) hCt)
      calc (R + 1) * (|t| * Ct * (1 + L)) ≤ (2 * R) * (P * Ct * (2 * L)) :=
            mul_le_mul hR2 hx (mul_nonneg (mul_nonneg ht0 hCt) (by linarith)) (by linarith)
        _ = 4 * Ct * (P * L * R) := by ring
    have hPL1 : 1 ≤ P * L := one_le_mul_of_one_le_of_one_le hP1 hL1
    have e2 : (1 : ℝ) ≤ P * L * R := one_le_mul_of_one_le_of_one_le hPL1 hR1
    have e3 : |t| * R ≤ P * L * R := by
      have h31 : |t| * R ≤ P * R := mul_le_mul_of_nonneg_right ht hR0
      have h32 : P * R ≤ P * L * R := by
        have : P * 1 ≤ P * L := mul_le_mul_of_nonneg_left hL1 (by linarith)
        rw [mul_one] at this
        exact mul_le_mul_of_nonneg_right this hR0
      exact h31.trans h32
    have e4 : (4 * Ct + 5) * (P * L * R) ≤ (4 * Ct + 5) * (X * L ^ (-A)) :=
      mul_le_mul_of_nonneg_left hPLR (by linarith)
    linarith
  have hfin : C₁ * X * δ + ((R + 1) * (|t| * Ct * (1 + L)) + X * (|t| * C₁ * δ)) +
      (3 + 2 * |t| * R) ≤ ((4 * Ct + 5) + 2 * C₁ / 2 ^ (-(A + B))) * X * L ^ (-A) := by
    have : ((4 * Ct + 5) + 2 * C₁ / 2 ^ (-(A + B))) * X * L ^ (-A) =
        (4 * Ct + 5) * (X * L ^ (-A)) + 2 * C₁ / 2 ^ (-(A + B)) * X * L ^ (-A) := by ring
    rw [this]
    linarith
  exact hfin

end ManinKP.Kai
