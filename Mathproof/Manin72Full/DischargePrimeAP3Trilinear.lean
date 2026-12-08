module

public import Mathproof.Manin72Full.DischargePrimeAP3Fourier

@[expose] public section

/-! # Lane P4f, step (T2): the transference inequality for `x + 2y = z`

ROUTE CHANGE (P4f, documented in the LEDGER): Kai's Corollary 9.2 controls `Λ^a − Λ^a_{Cramér}`
in `U²` uniformly over ALL linear phases (`DischargePrimeAP3Kai`, `kai_phase_class`), not only on
minor arcs. So the circle method is not needed: the count of `x + 2y = z` weighted by
`Λ^{I₀}, Λ^{I₁}, Λ^{I₂}` is compared directly with the count weighted by the three Cramér
models, with error `sup |(Λ − Λ_Cramér)^| · ‖·‖₂ ‖·‖₂` per slot. This replaces steps (D1), (1),
(2), (3), (4) of P4c/P4d/P4e by one Cramér-model count (a sieve lower bound), and makes
`MitsuiBoxPNT` unnecessary.

* `norm_tcount_le_slot1/2/3`: `|tcount f₁ f₂ f₃| ≤ η ‖f_a‖₂ ‖f_b‖₂` when the Fourier transform of
  the remaining slot is `≤ η` on the whole grid.
* `tcount_sub₁/₂/₃`: `tcount` is additive in each slot.
* `tcount_transfer`: `|tcount(f) − tcount(g)| ≤ η₀ ‖f₁‖‖f₂‖ + η₁ ‖g₀‖‖f₂‖ + η₂ ‖g₀‖‖g₁‖`.
-/

namespace ManinKP.PrimeAP3

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `‖f‖₂ = √(Σ f²)` on a finite support. -/
noncomputable def l2 (A : Finset (ι → ℤ)) (f : (ι → ℤ) → ℝ) : ℝ := Real.sqrt (∑ x ∈ A, f x ^ 2)

lemma l2_nonneg (A : Finset (ι → ℤ)) (f : (ι → ℤ) → ℝ) : 0 ≤ l2 A f := Real.sqrt_nonneg _

lemma tcount_norm_le_aux (M : ℕ) (hM : 0 < M) (A₁ A₂ A₃ : Finset (ι → ℤ))
    (f₁ f₂ f₃ : (ι → ℤ) → ℝ) (hsep : Separated M A₁ A₂ A₃) (B : ℝ)
    (hB : ‖∑ ξ ∈ grid ι M, FT M A₁ f₁ 1 ξ * FT M A₂ f₂ 2 ξ * FT M A₃ f₃ (-1) ξ‖ ≤
      (M : ℝ) ^ Fintype.card ι * B) :
    |tcount A₁ A₂ A₃ f₁ f₂ f₃| ≤ B := by
  rw [ternary_identity M hM A₁ A₂ A₃ f₁ f₂ f₃ hsep, norm_mul, norm_pow, Complex.norm_natCast,
    Complex.norm_real, Real.norm_eq_abs] at hB
  have hMn : (0 : ℝ) < (M : ℝ) ^ Fintype.card ι := by positivity
  exact le_of_mul_le_mul_left hB hMn

/-- Slot 1 small. -/
theorem norm_tcount_le_slot1 (M : ℕ) (hM : 0 < M) (A₁ A₂ A₃ : Finset (ι → ℤ))
    (f₁ f₂ f₃ : (ι → ℤ) → ℝ) (hsep : Separated M A₁ A₂ A₃) (h2 : SepMul M 2 A₂)
    (h3 : SepMul M (-1) A₃) (η : ℝ) (hη0 : 0 ≤ η)
    (hη : ∀ ξ ∈ grid ι M, ‖FT M A₁ f₁ 1 ξ‖ ≤ η) :
    |tcount A₁ A₂ A₃ f₁ f₂ f₃| ≤ η * (l2 A₂ f₂ * l2 A₃ f₃) := by
  apply tcount_norm_le_aux M hM A₁ A₂ A₃ f₁ f₂ f₃ hsep
  have hb := restricted_trilinear_bound (grid ι M) (grid ι M) (subset_refl _)
    (FT M A₁ f₁ 1) (FT M A₂ f₂ 2) (FT M A₃ f₃ (-1)) η hη0 hη
  rw [parseval M hM A₂ f₂ 2 h2, parseval M hM A₃ f₃ (-1) h3,
    Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)] at hb
  have hMs : Real.sqrt ((M : ℝ) ^ Fintype.card ι) * Real.sqrt ((M : ℝ) ^ Fintype.card ι) =
      (M : ℝ) ^ Fintype.card ι := Real.mul_self_sqrt (by positivity)
  unfold l2
  calc _ ≤ _ := hb
    _ = _ := by
      linear_combination (η * Real.sqrt (∑ y ∈ A₂, f₂ y ^ 2) *
        Real.sqrt (∑ z ∈ A₃, f₃ z ^ 2)) * hMs

/-- Slot 2 small. -/
theorem norm_tcount_le_slot2 (M : ℕ) (hM : 0 < M) (A₁ A₂ A₃ : Finset (ι → ℤ))
    (f₁ f₂ f₃ : (ι → ℤ) → ℝ) (hsep : Separated M A₁ A₂ A₃) (h1 : SepMul M 1 A₁)
    (h3 : SepMul M (-1) A₃) (η : ℝ) (hη0 : 0 ≤ η)
    (hη : ∀ ξ ∈ grid ι M, ‖FT M A₂ f₂ 2 ξ‖ ≤ η) :
    |tcount A₁ A₂ A₃ f₁ f₂ f₃| ≤ η * (l2 A₁ f₁ * l2 A₃ f₃) := by
  apply tcount_norm_le_aux M hM A₁ A₂ A₃ f₁ f₂ f₃ hsep
  have hb := restricted_trilinear_bound (grid ι M) (grid ι M) (subset_refl _)
    (FT M A₂ f₂ 2) (FT M A₁ f₁ 1) (FT M A₃ f₃ (-1)) η hη0 hη
  rw [parseval M hM A₁ f₁ 1 h1, parseval M hM A₃ f₃ (-1) h3,
    Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)] at hb
  have hMs : Real.sqrt ((M : ℝ) ^ Fintype.card ι) * Real.sqrt ((M : ℝ) ^ Fintype.card ι) =
      (M : ℝ) ^ Fintype.card ι := Real.mul_self_sqrt (by positivity)
  have hperm : ∑ ξ ∈ grid ι M, FT M A₁ f₁ 1 ξ * FT M A₂ f₂ 2 ξ * FT M A₃ f₃ (-1) ξ =
      ∑ ξ ∈ grid ι M, FT M A₂ f₂ 2 ξ * FT M A₁ f₁ 1 ξ * FT M A₃ f₃ (-1) ξ :=
    Finset.sum_congr rfl fun ξ _ => by ring
  rw [hperm]
  unfold l2
  calc _ ≤ _ := hb
    _ = _ := by
      linear_combination (η * Real.sqrt (∑ y ∈ A₁, f₁ y ^ 2) *
        Real.sqrt (∑ z ∈ A₃, f₃ z ^ 2)) * hMs

/-- Slot 3 small. -/
theorem norm_tcount_le_slot3 (M : ℕ) (hM : 0 < M) (A₁ A₂ A₃ : Finset (ι → ℤ))
    (f₁ f₂ f₃ : (ι → ℤ) → ℝ) (hsep : Separated M A₁ A₂ A₃) (h1 : SepMul M 1 A₁)
    (h2 : SepMul M 2 A₂) (η : ℝ) (hη0 : 0 ≤ η)
    (hη : ∀ ξ ∈ grid ι M, ‖FT M A₃ f₃ (-1) ξ‖ ≤ η) :
    |tcount A₁ A₂ A₃ f₁ f₂ f₃| ≤ η * (l2 A₁ f₁ * l2 A₂ f₂) := by
  apply tcount_norm_le_aux M hM A₁ A₂ A₃ f₁ f₂ f₃ hsep
  have hb := restricted_trilinear_bound (grid ι M) (grid ι M) (subset_refl _)
    (FT M A₃ f₃ (-1)) (FT M A₁ f₁ 1) (FT M A₂ f₂ 2) η hη0 hη
  rw [parseval M hM A₁ f₁ 1 h1, parseval M hM A₂ f₂ 2 h2,
    Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)] at hb
  have hMs : Real.sqrt ((M : ℝ) ^ Fintype.card ι) * Real.sqrt ((M : ℝ) ^ Fintype.card ι) =
      (M : ℝ) ^ Fintype.card ι := Real.mul_self_sqrt (by positivity)
  have hperm : ∑ ξ ∈ grid ι M, FT M A₁ f₁ 1 ξ * FT M A₂ f₂ 2 ξ * FT M A₃ f₃ (-1) ξ =
      ∑ ξ ∈ grid ι M, FT M A₃ f₃ (-1) ξ * FT M A₁ f₁ 1 ξ * FT M A₂ f₂ 2 ξ :=
    Finset.sum_congr rfl fun ξ _ => by ring
  rw [hperm]
  unfold l2
  calc _ ≤ _ := hb
    _ = _ := by
      linear_combination (η * Real.sqrt (∑ y ∈ A₁, f₁ y ^ 2) *
        Real.sqrt (∑ z ∈ A₂, f₂ z ^ 2)) * hMs

lemma tcount_sub₁ (A₁ A₂ A₃ : Finset (ι → ℤ)) (f g f₂ f₃ : (ι → ℤ) → ℝ) :
    tcount A₁ A₂ A₃ (fun x => f x - g x) f₂ f₃ =
      tcount A₁ A₂ A₃ f f₂ f₃ - tcount A₁ A₂ A₃ g f₂ f₃ := by
  unfold tcount
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun z _ => ?_
  split_ifs <;> ring

lemma tcount_sub₂ (A₁ A₂ A₃ : Finset (ι → ℤ)) (f₁ f g f₃ : (ι → ℤ) → ℝ) :
    tcount A₁ A₂ A₃ f₁ (fun x => f x - g x) f₃ =
      tcount A₁ A₂ A₃ f₁ f f₃ - tcount A₁ A₂ A₃ f₁ g f₃ := by
  unfold tcount
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun z _ => ?_
  split_ifs <;> ring

lemma tcount_sub₃ (A₁ A₂ A₃ : Finset (ι → ℤ)) (f₁ f₂ f g : (ι → ℤ) → ℝ) :
    tcount A₁ A₂ A₃ f₁ f₂ (fun x => f x - g x) =
      tcount A₁ A₂ A₃ f₁ f₂ f - tcount A₁ A₂ A₃ f₁ f₂ g := by
  unfold tcount
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun z _ => ?_
  split_ifs <;> ring

/-- **(T2) Transference.** If the differences `f_j − g_j` have small Fourier transforms on the
whole grid (in their slots), the two weighted counts of `x + 2y = z` are close. -/
theorem tcount_transfer (M : ℕ) (hM : 0 < M) (A₁ A₂ A₃ : Finset (ι → ℤ))
    (f₁ f₂ f₃ g₁ g₂ g₃ : (ι → ℤ) → ℝ) (hsep : Separated M A₁ A₂ A₃) (h1 : SepMul M 1 A₁)
    (h2 : SepMul M 2 A₂) (h3 : SepMul M (-1) A₃) (η₁ η₂ η₃ : ℝ) (hη₁0 : 0 ≤ η₁) (hη₂0 : 0 ≤ η₂)
    (hη₃0 : 0 ≤ η₃)
    (hη₁ : ∀ ξ ∈ grid ι M, ‖FT M A₁ (fun x => f₁ x - g₁ x) 1 ξ‖ ≤ η₁)
    (hη₂ : ∀ ξ ∈ grid ι M, ‖FT M A₂ (fun x => f₂ x - g₂ x) 2 ξ‖ ≤ η₂)
    (hη₃ : ∀ ξ ∈ grid ι M, ‖FT M A₃ (fun x => f₃ x - g₃ x) (-1) ξ‖ ≤ η₃) :
    |tcount A₁ A₂ A₃ f₁ f₂ f₃ - tcount A₁ A₂ A₃ g₁ g₂ g₃| ≤
      η₁ * (l2 A₂ f₂ * l2 A₃ f₃) + η₂ * (l2 A₁ g₁ * l2 A₃ f₃) +
        η₃ * (l2 A₁ g₁ * l2 A₂ g₂) := by
  have e : tcount A₁ A₂ A₃ f₁ f₂ f₃ - tcount A₁ A₂ A₃ g₁ g₂ g₃ =
      tcount A₁ A₂ A₃ (fun x => f₁ x - g₁ x) f₂ f₃ +
        tcount A₁ A₂ A₃ g₁ (fun x => f₂ x - g₂ x) f₃ +
          tcount A₁ A₂ A₃ g₁ g₂ (fun x => f₃ x - g₃ x) := by
    rw [tcount_sub₁, tcount_sub₂, tcount_sub₃]; ring
  rw [e]
  have b1 := norm_tcount_le_slot1 M hM A₁ A₂ A₃ _ f₂ f₃ hsep h2 h3 η₁ hη₁0 hη₁
  have b2 := norm_tcount_le_slot2 M hM A₁ A₂ A₃ g₁ _ f₃ hsep h1 h3 η₂ hη₂0 hη₂
  have b3 := norm_tcount_le_slot3 M hM A₁ A₂ A₃ g₁ g₂ _ hsep h1 h2 η₃ hη₃0 hη₃
  calc _ ≤ |tcount A₁ A₂ A₃ (fun x => f₁ x - g₁ x) f₂ f₃ +
          tcount A₁ A₂ A₃ g₁ (fun x => f₂ x - g₂ x) f₃| +
        |tcount A₁ A₂ A₃ g₁ g₂ (fun x => f₃ x - g₃ x)| := abs_add_le _ _
    _ ≤ |tcount A₁ A₂ A₃ (fun x => f₁ x - g₁ x) f₂ f₃| +
          |tcount A₁ A₂ A₃ g₁ (fun x => f₂ x - g₂ x) f₃| +
        |tcount A₁ A₂ A₃ g₁ g₂ (fun x => f₃ x - g₃ x)| := by
        gcongr; exact abs_add_le _ _
    _ ≤ _ := by linarith

end ManinKP.PrimeAP3
