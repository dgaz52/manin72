module

public import Mathproof.Manin72Full.Kai.TypeIIIdealGen

@[expose] public section

/-! # F2 (KaiCor92U2 campaign): Type II with an arbitrary Type I input

The theorems of `TypeIIIdeal.lean` / `TypeIIIdealGen.lean` bound the inner (Type I) sums by the
cap of one coordinate of the dual phase. Here the inner bound is a hypothesis: any `Gw` with

`|Σ_{y ∈ ℤ^κ ∩ [−R,R]^κ ∩ C} e(⟨θ, m(y, w)⟩)| ≤ Gw(w)` for every convex `C ⊆ ℝ^κ`.

With `m(y, w) = y w / g` and `(w) = c 𝔣`, `y ↦ y w / g` is a bijection `b → 𝔣 a`, so the left
side is a Type I sum over the sublattice `𝔣 a ⊆ a` and a convex set: `Gw(w)` may be taken to be
`sup_{S convex} |Σ_{x ∈ 𝔣a ∩ S} e(⟨θ, x⟩)|`, the quantity K3's `TypeICount` controls (in its
sup-over-convex-sets form).

* `typeII_coord_sq_le_gen`, `typeII_coord_sq_le_box_gen`: coordinates.
* `typeII_ideal_sq_le_gen`: ideals.
-/

set_option linter.unusedSectionVars false

namespace ManinKP.Kai.TypeII

open ManinKP.PrimeAP3 NumberField Module Finset

open scoped Classical

variable {K : Type*} [Field K] [NumberField K]
variable {κ μ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
  [Fintype ι] [DecidableEq ι]

/-- **Type II estimate in coordinates, arbitrary Type I input.** -/
theorem typeII_coord_sq_le_gen (m : (κ → ℤ) →ₗ[ℤ] (μ → ℤ) →ₗ[ℤ] (ι → ℤ)) {S : Set (ι → ℝ)}
    (hS : Convex ℝ S) (R : ℤ) (Z : Finset (μ → ℤ)) (a : (κ → ℤ) → ℂ)
    (b : (μ → ℤ) → ℂ) (θ : ι → ℝ) (Gw : (μ → ℤ) → ℝ)
    (hin : ∀ w, ∀ C : Set (κ → ℝ), Convex ℝ C →
      ‖∑ y ∈ latticeIn C R, eK (ph θ (m y w))‖ ≤ Gw w) (E : ℝ)
    (hE1 : ∀ z ∈ Z, ∑ z' ∈ Z, Gw (z - z') ≤ E) (hE2 : ∀ z' ∈ Z, ∑ z ∈ Z, Gw (z - z') ≤ E) :
    ‖∑ y ∈ boxZ R, a y * ∑ z ∈ Z, b z *
        (if (fun i => ((m y z i : ℤ) : ℝ)) ∈ S then eK (ph θ (m y z)) else 0)‖ ^ 2 ≤
      (∑ y ∈ boxZ R, ‖a y‖ ^ 2) * (∑ z ∈ Z, ‖b z‖ ^ 2) * E := by
  have hgnn : ∀ w, 0 ≤ Gw w := fun w => (norm_nonneg _).trans (hin w Set.univ convex_univ)
  have h0 := norm_bilinear_eK_sq_le (boxZ R) Z a b
    (fun y z => (fun i => ((m y z i : ℤ) : ℝ)) ∈ S) (fun y z => ph θ (m y z))
  refine h0.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun _ _ => by positivity)
  have hin' : ∀ z z' : μ → ℤ,
      ‖∑ y ∈ boxZ R with ((fun i => ((m y z i : ℤ) : ℝ)) ∈ S ∧
          (fun i => ((m y z' i : ℤ) : ℝ)) ∈ S), eK (ph θ (m y z) - ph θ (m y z'))‖ ≤
        Gw (z - z') := by
    intro z z'
    have hset : (boxZ R).filter (fun y => (fun i => ((m y z i : ℤ) : ℝ)) ∈ S ∧
          (fun i => ((m y z' i : ℤ) : ℝ)) ∈ S) = latticeIn (preS m S z ∩ preS m S z') R := by
      ext y
      rw [mem_filter, mem_latticeIn, mem_boxZ, Set.mem_inter_iff, mem_preS_cast, mem_preS_cast]
    rw [hset]
    have hph : ∀ y : κ → ℤ, ph θ (m y z) - ph θ (m y z') = ph θ (m y (z - z')) := by
      intro y
      rw [map_sub, ph_sub]
    simp_rw [hph]
    exact hin _ _ ((convex_preS m hS z).inter (convex_preS m hS z'))
  set B : ℝ := ∑ z ∈ Z, ‖b z‖ ^ 2 with hB
  calc ∑ z ∈ Z, ∑ z' ∈ Z, ‖b z‖ * ‖b z'‖ *
        ‖∑ y ∈ boxZ R with ((fun i => ((m y z i : ℤ) : ℝ)) ∈ S ∧
          (fun i => ((m y z' i : ℤ) : ℝ)) ∈ S), eK (ph θ (m y z) - ph θ (m y z'))‖
      ≤ ∑ z ∈ Z, ∑ z' ∈ Z, (‖b z‖ ^ 2 / 2 + ‖b z'‖ ^ 2 / 2) * Gw (z - z') := by
        refine sum_le_sum fun z _ => sum_le_sum fun z' _ => ?_
        refine mul_le_mul ?_ (hin' z z') (norm_nonneg _) (by positivity)
        nlinarith [sq_nonneg (‖b z‖ - ‖b z'‖)]
    _ = 1 / 2 * (∑ z ∈ Z, ‖b z‖ ^ 2 * ∑ z' ∈ Z, Gw (z - z')) +
          1 / 2 * (∑ z' ∈ Z, ‖b z'‖ ^ 2 * ∑ z ∈ Z, Gw (z - z')) := by
        simp_rw [add_mul, sum_add_distrib]
        congr 1
        · rw [mul_sum]
          refine sum_congr rfl fun z _ => ?_
          rw [mul_sum, mul_sum]
          exact sum_congr rfl fun z' _ => by ring
        · rw [sum_comm, mul_sum]
          refine sum_congr rfl fun z' _ => ?_
          rw [mul_sum, mul_sum]
          exact sum_congr rfl fun z _ => by ring
    _ ≤ 1 / 2 * (B * E) + 1 / 2 * (B * E) := by
        have h1 : ∑ z ∈ Z, ‖b z‖ ^ 2 * ∑ z' ∈ Z, Gw (z - z') ≤ B * E := by
          rw [hB, sum_mul]
          exact sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (hE1 z hz) (by positivity)
        have h2 : ∑ z' ∈ Z, ‖b z'‖ ^ 2 * ∑ z ∈ Z, Gw (z - z') ≤ B * E := by
          rw [hB, sum_mul]
          exact sum_le_sum fun z' hz' => mul_le_mul_of_nonneg_left (hE2 z' hz') (by positivity)
        linarith
    _ = B * E := by ring

/-- **Type II estimate in coordinates, arbitrary Type I input, box form.** -/
theorem typeII_coord_sq_le_box_gen (m : (κ → ℤ) →ₗ[ℤ] (μ → ℤ) →ₗ[ℤ] (ι → ℤ))
    {S : Set (ι → ℝ)} (hS : Convex ℝ S) (R R₂ : ℤ) (Z : Finset (μ → ℤ)) (hZ : Z ⊆ boxZ R₂)
    (a : (κ → ℤ) → ℂ) (b : (μ → ℤ) → ℂ) (θ : ι → ℝ) (Gw : (μ → ℤ) → ℝ)
    (hin : ∀ w, ∀ C : Set (κ → ℝ), Convex ℝ C →
      ‖∑ y ∈ latticeIn C R, eK (ph θ (m y w))‖ ≤ Gw w) :
    ‖∑ y ∈ boxZ R, a y * ∑ z ∈ Z, b z *
        (if (fun i => ((m y z i : ℤ) : ℝ)) ∈ S then eK (ph θ (m y z)) else 0)‖ ^ 2 ≤
      (∑ y ∈ boxZ R, ‖a y‖ ^ 2) * (∑ z ∈ Z, ‖b z‖ ^ 2) * ∑ w ∈ boxZ (2 * R₂), Gw w := by
  have hgnn : ∀ w, 0 ≤ Gw w := fun w => (norm_nonneg _).trans (hin w Set.univ convex_univ)
  have hdiff : ∀ z ∈ Z, ∀ z' ∈ Z, z - z' ∈ (boxZ (2 * R₂) : Finset (μ → ℤ)) := by
    intro z hz z' hz'
    have h1 := mem_boxZ.mp (hZ hz)
    have h2 := mem_boxZ.mp (hZ hz')
    rw [mem_boxZ]
    intro j
    have h1j := abs_le.mp (h1 j)
    have h2j := abs_le.mp (h2 j)
    rw [Pi.sub_apply, abs_le]
    constructor <;> linarith
  refine typeII_coord_sq_le_gen m hS R Z a b θ Gw hin _ (fun z hz => ?_) (fun z' hz' => ?_)
  · rw [← sum_image (f := Gw) (g := fun z' => z - z') (fun x _ y _ h => sub_right_injective h)]
    exact sum_le_sum_of_subset_of_nonneg
      (fun w hw => by
        obtain ⟨z', hz', rfl⟩ := mem_image.mp hw
        exact hdiff z hz z' hz')
      (fun w _ _ => hgnn w)
  · rw [← sum_image (f := Gw) (g := fun z => z - z') (fun x _ y _ h => sub_left_injective h)]
    exact sum_le_sum_of_subset_of_nonneg
      (fun w hw => by
        obtain ⟨z, hz, rfl⟩ := mem_image.mp hw
        exact hdiff z hz z' hz')
      (fun w _ _ => hgnn w)

/-- **Type II estimate over the ideals of `𝓞_K`, arbitrary Type I input.** -/
theorem typeII_ideal_sq_le_gen {a b c : Ideal (𝓞 K)} {g : 𝓞 K} (hg0 : g ≠ 0)
    (hbc : b * c = Ideal.span {g} * a) (hb : b ≠ ⊥) (hc : c ≠ ⊥)
    (γ : Basis κ ℤ b) (δ : Basis μ ℤ c) (β : Basis ι ℤ a)
    (m : (κ → ℤ) →ₗ[ℤ] (μ → ℤ) →ₗ[ℤ] (ι → ℤ))
    (hm : ∀ y z, g * pt β (m y z) = pt γ y * pt δ z)
    (M E : Finset (Ideal (𝓞 K))) (hM0 : ∀ 𝔪 ∈ M, 𝔪 ≠ ⊥) (G : Ideal (𝓞 K) → κ → ℤ)
    (hG : ∀ 𝔪 ∈ M, Ideal.span {pt γ (G 𝔪)} = 𝔪 * b)
    (A B : Ideal (𝓞 K) → ℂ) {S : Set (ι → ℝ)} (hS : Convex ℝ S) (R R₁ R₂ : ℤ)
    (hGbox : ∀ 𝔪 ∈ M, G 𝔪 ∈ (boxZ R₁ : Finset (κ → ℤ)))
    (hzbox : ∀ 𝔪 ∈ M, ∀ z : μ → ℤ, m (G 𝔪) z ∈ (boxZ R : Finset (ι → ℤ)) →
      z ∈ (boxZ R₂ : Finset (μ → ℤ)))
    (W : ℝ) (hW : ∀ 𝔢 ∈ E,
      (((boxZ R₂).filter fun z : μ → ℤ => Ideal.span {pt δ z} = c * 𝔢).card : ℝ) ≤ W)
    (θ : ι → ℝ) (Gw : (μ → ℤ) → ℝ)
    (hin : ∀ w, ∀ C : Set (κ → ℝ), Convex ℝ C →
      ‖∑ y ∈ latticeIn C R₁, eK (ph θ (m y w))‖ ≤ Gw w) :
    ‖∑ 𝔪 ∈ M, ∑ 𝔢 ∈ E, A 𝔪 * B 𝔢 *
        ∑ v ∈ (latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢),
          eK (ph θ v)‖ ^ 2 ≤
      (∑ 𝔪 ∈ M, ‖A 𝔪‖ ^ 2) * (W * ∑ 𝔢 ∈ E, ‖B 𝔢‖ ^ 2) * ∑ w ∈ boxZ (2 * R₂), Gw w := by
  have hgnn : ∀ w, 0 ≤ Gw w := fun w => (norm_nonneg _).trans (hin w Set.univ convex_univ)
  set PM : (κ → ℤ) → Ideal (𝓞 K) → Prop := fun y 𝔪 => G 𝔪 = y with hPM
  set PE : (μ → ℤ) → Ideal (𝓞 K) → Prop := fun z 𝔢 => Ideal.span {pt δ z} = c * 𝔢 with hPE
  have hT : ∑ 𝔪 ∈ M, ∑ 𝔢 ∈ E, A 𝔪 * B 𝔢 *
        ∑ v ∈ (latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢), eK (ph θ v) =
      ∑ y ∈ boxZ R₁, relSum M PM A y * ∑ z ∈ boxZ R₂, relSum E PE B z * kern m S R θ y z := by
    rw [← relSum_swap M (boxZ R₁) PM A
      (fun y => ∑ z ∈ boxZ R₂, relSum E PE B z * kern m S R θ y z)]
    refine sum_congr rfl fun 𝔪 h𝔪 => ?_
    have hy0 : pt γ (G 𝔪) ≠ 0 := by
      intro h0
      have h1 := hG 𝔪 h𝔪
      rw [h0, Ideal.span_singleton_eq_bot.mpr rfl] at h1
      exact mul_ne_zero (hM0 𝔪 h𝔪) hb h1.symm
    rw [sum_filter_eq_single (boxZ R₁) (G 𝔪) (hGbox 𝔪 h𝔪)
      (fun y => ∑ z ∈ boxZ R₂, relSum E PE B z * kern m S R θ y z)]
    rw [← relSum_swap E (boxZ R₂) PE B (fun z => kern m S R θ (G 𝔪) z), mul_sum]
    refine sum_congr rfl fun 𝔢 _ => ?_
    rw [sum_generators_eq hg0 hbc γ δ β m hm (hG 𝔪 h𝔪) hy0 S R R₂ (hzbox 𝔪 h𝔪) θ, mul_assoc]
    rfl
  rw [hT]
  have hcore := typeII_coord_sq_le_box_gen m (convex_Sbox hS R) R₁ R₂ (boxZ R₂) (Subset.refl _)
    (relSum M PM A) (relSum E PE B) θ Gw hin
  refine le_trans hcore ?_
  have hA : ∑ y ∈ boxZ R₁, ‖relSum M PM A y‖ ^ 2 ≤ ∑ 𝔪 ∈ M, ‖A 𝔪‖ ^ 2 := by
    refine (norm_sq_relSum_le M (boxZ R₁) PM A ?_).trans ?_
    · intro y _ 𝔪 h𝔪 𝔪' h𝔪' h1 h2
      have h1' : G 𝔪 = y := h1
      have h2' : G 𝔪' = y := h2
      have e : 𝔪 * b = 𝔪' * b := by rw [← hG 𝔪 h𝔪, ← hG 𝔪' h𝔪', h1', h2']
      exact mul_right_cancel₀ (show b ≠ 0 from hb) e
    · refine sum_le_sum fun 𝔪 _ => ?_
      refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans (le_of_eq (mul_one _))
      exact card_filter_le_one (boxZ R₁) (G 𝔪) _ _ (fun y hy => hy)
  have hB : ∑ z ∈ boxZ R₂, ‖relSum E PE B z‖ ^ 2 ≤ W * ∑ 𝔢 ∈ E, ‖B 𝔢‖ ^ 2 := by
    refine (norm_sq_relSum_le E (boxZ R₂) PE B ?_).trans ?_
    · intro z _ 𝔢 _ 𝔢' _ h1 h2
      have h1' : Ideal.span {pt δ z} = c * 𝔢 := h1
      have h2' : Ideal.span {pt δ z} = c * 𝔢' := h2
      exact mul_left_cancel₀ (show c ≠ 0 from hc) (h1'.symm.trans h2')
    · rw [mul_sum]
      refine sum_le_sum fun 𝔢 h𝔢 => ?_
      rw [mul_comm W]
      exact mul_le_mul_of_nonneg_left (hW 𝔢 h𝔢) (by positivity)
  have hBnn : 0 ≤ ∑ z ∈ boxZ R₂, ‖relSum E PE B z‖ ^ 2 := sum_nonneg fun _ _ => by positivity
  have hAnn : 0 ≤ ∑ 𝔪 ∈ M, ‖A 𝔪‖ ^ 2 := sum_nonneg fun _ _ => by positivity
  have hFnn : 0 ≤ ∑ w ∈ boxZ (2 * R₂), Gw w := sum_nonneg fun w _ => hgnn w
  exact mul_le_mul (mul_le_mul hA hB hBnn hAnn) le_rfl hFnn
    (mul_nonneg hAnn (hBnn.trans hB))

end ManinKP.Kai.TypeII
