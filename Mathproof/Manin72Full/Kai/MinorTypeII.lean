module

public import Mathproof.Manin72Full.Kai.MinorTypeI

@[expose] public section

/-! # K3 (KaiCor92U2 campaign): the Type II Cauchy–Schwarz step

Piece (c) of the Mitsui minor-arc bound. Unconditional.

* `norm_bilinear_sq_le`: for any kernel `g`,
  `|Σ_x a_x Σ_y b_y g(x,y)|² ≤ (Σ_x |a_x|²) · Σ_{y,y'} |b_y||b_{y'}| |Σ_x g(x,y) ḡ(x,y')|`.
* `norm_bilinear_eK_sq_le`: the case `g(x,y) = 1_T(x,y) e(Φ(x,y))`, where the inner sum becomes
  `Σ_{x : T(x,y), T(x,y')} e(Φ(x,y) − Φ(x,y'))`. With `x, y ∈ 𝓞_K`, `Φ(x,y) = ⟨θ, xy⟩` and
  `T(x,y) = [xy ∈ Ω]`, `Φ(x,y) − Φ(x,y') = ⟨θ, x(y − y')⟩` is linear in `x` and the constraint set
  `{x : xy ∈ Ω, xy' ∈ Ω}` is convex in coordinates, so the inner sum is a Type I sum
  (`norm_sum_convex_eK_le`, with the dual phase `ph_mulVec` of multiplication by `y − y'`).
-/

namespace ManinKP.Kai

open Complex Finset

/-- **Cauchy–Schwarz for bilinear forms.** -/
theorem norm_bilinear_sq_le {α β : Type*} (X : Finset α) (Y : Finset β) (a : α → ℂ)
    (b : β → ℂ) (g : α → β → ℂ) :
    ‖∑ x ∈ X, a x * ∑ y ∈ Y, b y * g x y‖ ^ 2 ≤
      (∑ x ∈ X, ‖a x‖ ^ 2) *
        ∑ y ∈ Y, ∑ y' ∈ Y, ‖b y‖ * ‖b y'‖ *
          ‖∑ x ∈ X, g x y * (starRingEnd ℂ) (g x y')‖ := by
  set B : α → ℂ := fun x => ∑ y ∈ Y, b y * g x y with hB
  have h1 : ‖∑ x ∈ X, a x * B x‖ ≤ ∑ x ∈ X, ‖a x‖ * ‖B x‖ :=
    (norm_sum_le _ _).trans (le_of_eq (by simp [norm_mul]))
  have h2 : (∑ x ∈ X, ‖a x‖ * ‖B x‖) ^ 2 ≤ (∑ x ∈ X, ‖a x‖ ^ 2) * ∑ x ∈ X, ‖B x‖ ^ 2 :=
    sum_mul_sq_le_sq_mul_sq _ _ _
  have h3 : ∑ x ∈ X, ‖B x‖ ^ 2 ≤
      ∑ y ∈ Y, ∑ y' ∈ Y, ‖b y‖ * ‖b y'‖ * ‖∑ x ∈ X, g x y * (starRingEnd ℂ) (g x y')‖ := by
    have hexp : ((∑ x ∈ X, ‖B x‖ ^ 2 : ℝ) : ℂ) =
        ∑ y ∈ Y, ∑ y' ∈ Y, b y * (starRingEnd ℂ) (b y') *
          ∑ x ∈ X, g x y * (starRingEnd ℂ) (g x y') := by
      push_cast
      simp_rw [← Complex.mul_conj']
      simp only [hB, map_sum, map_mul, Finset.sum_mul_sum]
      simp_rw [Finset.mul_sum]
      conv_lhs => rw [Finset.sum_comm]
      refine sum_congr rfl fun y _ => ?_
      conv_lhs => rw [Finset.sum_comm]
      exact sum_congr rfl fun y' _ => sum_congr rfl fun x _ => by ring
    have hnn : 0 ≤ ∑ x ∈ X, ‖B x‖ ^ 2 := by positivity
    calc ∑ x ∈ X, ‖B x‖ ^ 2 = ‖((∑ x ∈ X, ‖B x‖ ^ 2 : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg hnn]
      _ = ‖∑ y ∈ Y, ∑ y' ∈ Y, b y * (starRingEnd ℂ) (b y') *
          ∑ x ∈ X, g x y * (starRingEnd ℂ) (g x y')‖ := by rw [hexp]
      _ ≤ _ := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun y _ => (norm_sum_le _ _).trans
          (sum_le_sum fun y' _ => le_of_eq ?_))
        rw [norm_mul, norm_mul, Complex.norm_conj]
  calc ‖∑ x ∈ X, a x * B x‖ ^ 2 ≤ (∑ x ∈ X, ‖a x‖ * ‖B x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

/-- **Type II → Type I.** For a bilinear sum with phase `Φ` restricted to a relation `T`,
`|Σ_x Σ_y a_x b_y 1_T(x,y) e(Φ(x,y))|² ≤
(Σ_x |a_x|²) · Σ_{y,y'} |b_y||b_{y'}| · |Σ_{x : T(x,y) ∧ T(x,y')} e(Φ(x,y) − Φ(x,y'))|`. -/
theorem norm_bilinear_eK_sq_le {α β : Type*} (X : Finset α) (Y : Finset β) (a : α → ℂ)
    (b : β → ℂ) (T : α → β → Prop) [∀ x y, Decidable (T x y)] (Φ : α → β → ℝ) :
    ‖∑ x ∈ X, a x * ∑ y ∈ Y, b y * (if T x y then eK (Φ x y) else 0)‖ ^ 2 ≤
      (∑ x ∈ X, ‖a x‖ ^ 2) *
        ∑ y ∈ Y, ∑ y' ∈ Y, ‖b y‖ * ‖b y'‖ *
          ‖∑ x ∈ X with T x y ∧ T x y', eK (Φ x y - Φ x y')‖ := by
  refine (norm_bilinear_sq_le X Y a b _).trans (le_of_eq ?_)
  congr 1
  refine sum_congr rfl fun y _ => sum_congr rfl fun y' _ => ?_
  congr 2
  rw [Finset.sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases h1 : T x y <;> by_cases h2 : T x y' <;> simp [h1, h2, conj_eK, ← eK_add, sub_eq_add_neg]

end ManinKP.Kai
