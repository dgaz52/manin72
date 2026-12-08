module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

/-! # Lane P4c: finite Fourier analysis on `ℤ^ι` modulo `M` (circle-method skeleton)

The ternary pattern `p₁ + 2 p₂ = p₃` over `𝓞 K ≅ ℤ^n` (coordinates in a ℤ-basis) is counted by
discrete Fourier analysis on the grid `{0,…,M-1}^ι`, `M` larger than the supports:

* `eC t = exp(2πit)`, `orth1`, `orthN` (orthogonality);
* `ternary_identity`: `Σ_ξ F₁(ξ) F₂(2ξ) F₃(-ξ) = M^n · #{x + 2y = z}` (weighted);
* `parseval`: `Σ_ξ ‖F(kξ)‖² = M^n Σ f²` when `k`-multiples separate the support;
* `restricted_trilinear_bound`: the minor-arc estimate `‖Σ_{ξ∈E} F₁F₂F₃‖ ≤ η · M^n ‖f₂‖ ‖f₃‖`.

Everything here is elementary and self-contained (Mathlib only).
-/

namespace ManinKP.PrimeAP3

open Complex Finset

/-- `e(t) = exp(2πit)`. -/
noncomputable def eC (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

lemma eC_add (s t : ℝ) : eC (s + t) = eC s * eC t := by
  unfold eC; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma eC_zero : eC 0 = 1 := by simp [eC]

lemma eC_nat_mul (j : ℕ) (t : ℝ) : eC (j * t) = eC t ^ j := by
  unfold eC; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

lemma eC_int (k : ℤ) : eC k = 1 := by
  unfold eC
  rw [Complex.exp_eq_one_iff]
  exact ⟨k, by push_cast; ring⟩

lemma eC_eq_one_iff (t : ℝ) : eC t = 1 ↔ ∃ k : ℤ, t = k := by
  constructor
  · intro h
    unfold eC at h
    rw [Complex.exp_eq_one_iff] at h
    obtain ⟨k, hk⟩ := h
    refine ⟨k, ?_⟩
    have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have : ((t : ℂ)) = (k : ℂ) := by
      apply mul_left_cancel₀ h2
      rw [hk]; ring
    exact_mod_cast this
  · rintro ⟨k, rfl⟩; exact eC_int k

lemma norm_eC (t : ℝ) : ‖eC t‖ = 1 := by
  unfold eC
  rw [Complex.norm_exp]
  simp

lemma conj_eC (t : ℝ) : (starRingEnd ℂ) (eC t) = eC (-t) := by
  unfold eC
  rw [← Complex.exp_conj]
  congr 1
  rw [map_mul, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I,
    map_ofNat]
  push_cast; ring

lemma eC_sum {α : Type*} (s : Finset α) (g : α → ℝ) : eC (∑ a ∈ s, g a) = ∏ a ∈ s, eC (g a) := by
  unfold eC
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum]

/-- One-dimensional orthogonality. -/
theorem orth1 (M : ℕ) (hM : 0 < M) (k : ℤ) :
    ∑ j ∈ range M, eC ((j : ℝ) * k / M) = if (M : ℤ) ∣ k then (M : ℂ) else 0 := by
  have hj : ∀ j : ℕ, eC ((j : ℝ) * k / M) = eC ((k : ℝ) / M) ^ j := by
    intro j; rw [← eC_nat_mul]; ring_nf
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  split_ifs with hd
  · obtain ⟨m, rfl⟩ := hd
    have h1 : ∀ j : ℕ, eC ((j : ℝ) * (((M : ℤ) * m : ℤ) : ℝ) / M) = 1 := by
      intro j
      have : (j : ℝ) * (((M : ℤ) * m : ℤ) : ℝ) / M = ((j * m : ℤ) : ℝ) := by
        push_cast; field_simp
      rw [this]; exact eC_int _
    rw [Finset.sum_congr rfl (fun j _ => h1 j)]; simp
  simp_rw [hj]
  · have hne : eC ((k : ℝ) / M) ≠ 1 := by
      intro h1
      obtain ⟨m, hm⟩ := (eC_eq_one_iff _).1 h1
      apply hd
      refine ⟨m, ?_⟩
      have : (k : ℝ) = M * m := by rw [← hm]; field_simp
      exact_mod_cast this
    rw [geom_sum_eq hne]
    have : eC ((k : ℝ) / M) ^ M = 1 := by
      rw [← eC_nat_mul, mul_div_cancel₀ _ hMr]; exact eC_int k
    rw [this, sub_self, zero_div]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Fourier grid `{0,…,M-1}^ι`. -/
def grid (ι : Type*) [Fintype ι] [DecidableEq ι] (M : ℕ) : Finset (ι → ℕ) :=
  Fintype.piFinset fun _ : ι => range M

/-- The phase `⟨ξ, x⟩ / M`. -/
noncomputable def ph (M : ℕ) (ξ : ι → ℕ) (x : ι → ℤ) : ℝ :=
  (∑ i, (ξ i : ℝ) * (x i : ℝ)) / M

lemma ph_add (M : ℕ) (ξ : ι → ℕ) (x y : ι → ℤ) : ph M ξ (x + y) = ph M ξ x + ph M ξ y := by
  unfold ph; rw [← add_div, ← Finset.sum_add_distrib]; congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply]; push_cast; ring

lemma ph_zsmul (M : ℕ) (ξ : ι → ℕ) (k : ℤ) (x : ι → ℤ) : ph M ξ (k • x) = k * ph M ξ x := by
  unfold ph; rw [mul_div_assoc', Finset.mul_sum]; congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring

lemma ph_sub (M : ℕ) (ξ : ι → ℕ) (x y : ι → ℤ) : ph M ξ (x - y) = ph M ξ x - ph M ξ y := by
  have := ph_add M ξ (x - y) y
  rw [sub_add_cancel] at this
  linarith

/-- `ι`-dimensional orthogonality. -/
theorem orthN (M : ℕ) (hM : 0 < M) (x : ι → ℤ) :
    ∑ ξ ∈ grid ι M, eC (ph M ξ x) =
      if ∀ i, (M : ℤ) ∣ x i then (M : ℂ) ^ Fintype.card ι else 0 := by
  have h1 : ∀ ξ : ι → ℕ, eC (ph M ξ x) = ∏ i, eC ((ξ i : ℝ) * (x i : ℝ) / M) := by
    intro ξ; unfold ph; rw [← eC_sum]; congr 1
    simp only [div_eq_mul_inv, Finset.sum_mul]
  simp_rw [h1]
  unfold grid
  rw [← Finset.prod_univ_sum (t := fun _ => range M)
    (f := fun i j => eC ((j : ℝ) * (x i : ℝ) / M))]
  simp_rw [orth1 M hM]
  split_ifs with h
  · rw [Finset.prod_congr rfl fun i _ => if_pos (h i)]
    simp
  · push_neg at h
    obtain ⟨i, hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- Discrete Fourier transform with multiplier `k`: `F(kξ) = Σ_{x∈A} f(x) e(k⟨ξ,x⟩/M)`. -/
noncomputable def FT (M : ℕ) (A : Finset (ι → ℤ)) (f : (ι → ℤ) → ℝ) (k : ℤ) (ξ : ι → ℕ) : ℂ :=
  ∑ x ∈ A, (f x : ℂ) * eC (k * ph M ξ x)

/-- Weighted count of `x + 2y = z`. -/
noncomputable def tcount (A₁ A₂ A₃ : Finset (ι → ℤ)) (f₁ f₂ f₃ : (ι → ℤ) → ℝ) : ℝ :=
  ∑ x ∈ A₁, ∑ y ∈ A₂, ∑ z ∈ A₃, if x + (2 : ℤ) • y = z then f₁ x * f₂ y * f₃ z else 0

/-- `M` separates the pattern on the supports. -/
def Separated (M : ℕ) (A₁ A₂ A₃ : Finset (ι → ℤ)) : Prop :=
  ∀ x ∈ A₁, ∀ y ∈ A₂, ∀ z ∈ A₃, (∀ i, (M : ℤ) ∣ (x + (2 : ℤ) • y - z) i) → x + (2 : ℤ) • y = z

/-- **Ternary identity.** -/
theorem ternary_identity (M : ℕ) (hM : 0 < M) (A₁ A₂ A₃ : Finset (ι → ℤ))
    (f₁ f₂ f₃ : (ι → ℤ) → ℝ) (hsep : Separated M A₁ A₂ A₃) :
    ∑ ξ ∈ grid ι M, FT M A₁ f₁ 1 ξ * FT M A₂ f₂ 2 ξ * FT M A₃ f₃ (-1) ξ =
      (M : ℂ) ^ Fintype.card ι * (tcount A₁ A₂ A₃ f₁ f₂ f₃ : ℂ) := by
  unfold FT tcount
  have hexp : ∀ ξ : ι → ℕ,
      (∑ x ∈ A₁, (f₁ x : ℂ) * eC ((1 : ℤ) * ph M ξ x)) *
        (∑ y ∈ A₂, (f₂ y : ℂ) * eC ((2 : ℤ) * ph M ξ y)) *
          (∑ z ∈ A₃, (f₃ z : ℂ) * eC ((-1 : ℤ) * ph M ξ z)) =
      ∑ x ∈ A₁, ∑ y ∈ A₂, ∑ z ∈ A₃,
        ((f₁ x : ℂ) * f₂ y * f₃ z) * eC (ph M ξ (x + (2 : ℤ) • y - z)) := by
    intro ξ
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [ph_sub, ph_add, ph_zsmul]
    have : ph M ξ x + (2 : ℤ) * ph M ξ y - ph M ξ z =
        (1 : ℤ) * ph M ξ x + (2 : ℤ) * ph M ξ y + (-1 : ℤ) * ph M ξ z := by push_cast; ring
    rw [this, eC_add, eC_add]
    ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [← Finset.mul_sum, orthN M hM]
  by_cases he : x + (2 : ℤ) • y = z
  · have hd : ∀ i, (M : ℤ) ∣ (x + (2 : ℤ) • y - z) i := by
      intro i; rw [he, sub_self]; exact dvd_zero _
    rw [if_pos hd, if_pos he]; push_cast; ring
  · have hd : ¬ ∀ i, (M : ℤ) ∣ (x + (2 : ℤ) • y - z) i := fun hd => he (hsep x hx y hy z hz hd)
    rw [if_neg hd, if_neg he]; simp

/-- `k`-multiples separate `A` modulo `M`. -/
def SepMul (M : ℕ) (k : ℤ) (A : Finset (ι → ℤ)) : Prop :=
  ∀ x ∈ A, ∀ x' ∈ A, (∀ i, (M : ℤ) ∣ (k • (x - x')) i) → x = x'

/-- **Parseval** on the grid. -/
theorem parseval (M : ℕ) (hM : 0 < M) (A : Finset (ι → ℤ)) (f : (ι → ℤ) → ℝ) (k : ℤ)
    (hsep : SepMul M k A) :
    ∑ ξ ∈ grid ι M, ‖FT M A f k ξ‖ ^ 2 = (M : ℝ) ^ Fintype.card ι * ∑ x ∈ A, f x ^ 2 := by
  have key : ∀ ξ : ι → ℕ, ((‖FT M A f k ξ‖ ^ 2 : ℝ) : ℂ) =
      ∑ x ∈ A, ∑ x' ∈ A, ((f x : ℂ) * f x') * eC (ph M ξ (k • (x - x'))) := by
    intro ξ
    rw [Complex.ofReal_pow, ← Complex.mul_conj', FT, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
    rw [map_mul, conj_eC, Complex.conj_ofReal, ph_zsmul, ph_sub]
    have : (k : ℝ) * (ph M ξ x - ph M ξ x') = k * ph M ξ x + -(k * ph M ξ x') := by ring
    rw [this, eC_add]; ring
  have hC : ((∑ ξ ∈ grid ι M, ‖FT M A f k ξ‖ ^ 2 : ℝ) : ℂ) =
      (((M : ℝ) ^ Fintype.card ι * ∑ x ∈ A, f x ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp_rw [key]
    rw [Finset.sum_comm]; push_cast; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single x]
    · rw [← Finset.mul_sum, orthN M hM, if_pos]
      · ring
      · intro i; rw [sub_self, smul_zero]; exact dvd_zero _
    · intro x' hx' hne
      rw [← Finset.mul_sum, orthN M hM, if_neg, mul_zero]
      intro hd
      exact hne (hsep x hx x' hx' hd).symm
    · intro h; exact absurd hx h
  exact_mod_cast hC

/-- Generic Cauchy–Schwarz step. -/
theorem sum_norm_mul_le {α : Type*} (s : Finset α) (b c : α → ℂ) :
    ∑ a ∈ s, ‖b a‖ * ‖c a‖ ≤
      Real.sqrt (∑ a ∈ s, ‖b a‖ ^ 2) * Real.sqrt (∑ a ∈ s, ‖c a‖ ^ 2) := by
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun a _ => sq_nonneg _)]
  apply Real.le_sqrt_of_sq_le
  exact Finset.sum_mul_sq_le_sq_mul_sq s (fun a => ‖b a‖) fun a => ‖c a‖

/-- **Restricted trilinear (minor-arc) bound.** If `‖a‖ ≤ η` on `E ⊆ G`, then
`‖Σ_{E} a b c‖ ≤ η √(Σ_G ‖b‖²) √(Σ_G ‖c‖²)`. -/
theorem restricted_trilinear_bound {α : Type*} (G E : Finset α) (hE : E ⊆ G) (a b c : α → ℂ)
    (η : ℝ) (hη0 : 0 ≤ η) (ha : ∀ ξ ∈ E, ‖a ξ‖ ≤ η) :
    ‖∑ ξ ∈ E, a ξ * b ξ * c ξ‖ ≤
      η * (Real.sqrt (∑ ξ ∈ G, ‖b ξ‖ ^ 2) * Real.sqrt (∑ ξ ∈ G, ‖c ξ‖ ^ 2)) := by
  have hη : ∀ ξ ∈ E, ‖a ξ * b ξ * c ξ‖ ≤ η * (‖b ξ‖ * ‖c ξ‖) := by
    intro ξ hξ
    rw [norm_mul, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right (ha ξ hξ) (by positivity)
  calc ‖∑ ξ ∈ E, a ξ * b ξ * c ξ‖ ≤ ∑ ξ ∈ E, ‖a ξ * b ξ * c ξ‖ := norm_sum_le _ _
    _ ≤ ∑ ξ ∈ E, η * (‖b ξ‖ * ‖c ξ‖) := Finset.sum_le_sum hη
    _ = η * ∑ ξ ∈ E, ‖b ξ‖ * ‖c ξ‖ := by rw [Finset.mul_sum]
    _ ≤ η * ∑ ξ ∈ G, ‖b ξ‖ * ‖c ξ‖ :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hE fun _ _ _ => by positivity) hη0
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_norm_mul_le G b c) hη0

/-- **Major/minor split of the ternary count.** If `‖F₁‖ ≤ η` off the major set `E`, then
`M^n · tcount` equals the major-arc sum up to `η M^n ‖f₂‖₂ ‖f₃‖₂`. -/
theorem tcount_major_minor (M : ℕ) (hM : 0 < M) (A₁ A₂ A₃ : Finset (ι → ℤ))
    (f₁ f₂ f₃ : (ι → ℤ) → ℝ) (hsep : Separated M A₁ A₂ A₃) (h2 : SepMul M 2 A₂)
    (h3 : SepMul M (-1) A₃) (E : Finset (ι → ℕ)) (hE : E ⊆ grid ι M) (η : ℝ) (hη0 : 0 ≤ η)
    (hη : ∀ ξ ∈ grid ι M \ E, ‖FT M A₁ f₁ 1 ξ‖ ≤ η) :
    ‖(M : ℂ) ^ Fintype.card ι * (tcount A₁ A₂ A₃ f₁ f₂ f₃ : ℂ) -
        ∑ ξ ∈ E, FT M A₁ f₁ 1 ξ * FT M A₂ f₂ 2 ξ * FT M A₃ f₃ (-1) ξ‖ ≤
      η * ((M : ℝ) ^ Fintype.card ι *
        (Real.sqrt (∑ y ∈ A₂, f₂ y ^ 2) * Real.sqrt (∑ z ∈ A₃, f₃ z ^ 2))) := by
  rw [← ternary_identity M hM A₁ A₂ A₃ f₁ f₂ f₃ hsep, ← Finset.sum_sdiff hE, add_sub_cancel_right]
  have hb := restricted_trilinear_bound (grid ι M) (grid ι M \ E) Finset.sdiff_subset
    (FT M A₁ f₁ 1) (FT M A₂ f₂ 2) (FT M A₃ f₃ (-1)) η hη0 hη
  rw [parseval M hM A₂ f₂ 2 h2, parseval M hM A₃ f₃ (-1) h3,
    Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)] at hb
  have hMs : Real.sqrt ((M : ℝ) ^ Fintype.card ι) * Real.sqrt ((M : ℝ) ^ Fintype.card ι) =
      (M : ℝ) ^ Fintype.card ι := Real.mul_self_sqrt (by positivity)
  calc _ ≤ _ := hb
    _ = _ := by
      linear_combination (η * Real.sqrt (∑ y ∈ A₂, f₂ y ^ 2) * Real.sqrt (∑ z ∈ A₃, f₃ z ^ 2)) * hMs

end ManinKP.PrimeAP3
