module

public import Mathproof.Manin72Full.Kai.MinorTypeII

@[expose] public section

/-! # F2 (KaiCor92U2 campaign): the Type II (bilinear) estimate in coordinates

Unconditional and deterministic. `m` is any `ℤ`-bilinear map `ℤ^κ × ℤ^μ → ℤ^ι`; in the application
`m (y, z)` is the coordinate vector of `y z / g` in a basis of the ideal `a`, where `y` runs over an
ideal `𝔟`, `z` over an ideal `𝔠`, and `𝔟 𝔠 ⊆ g a` (file `TypeIIIdealMul.lean`).

* `dualPhase m θ w`: the phase `y ↦ ⟨θ, m(y, w)⟩` is linear in `y`, equal to `⟨dualPhase m θ w, y⟩`
  (`ph_bilin`).
* `typeII_coord_sq_le`: for `S` convex, `a` supported anywhere in the box `[−R, R]^κ`, `b` on a
  finite set `Z`,
  `|Σ_y Σ_z a_y b_z 1[m(y,z) ∈ S] e(⟨θ, m(y,z)⟩)|²
     ≤ (Σ|a|²)(Σ|b|²) (2R+1)^{#κ−1} · sup_z Σ_{z'} g(z − z')`,
  for any `g` with `g(w) ≥ cap(2R+1, (dualPhase m θ w)_k)` for some `k = k(w)`.
* `typeII_coord_sq_le_box`: when `Z ⊆ [−R₂, R₂]^μ` the last factor is at most
  `Σ_{w ∈ [−2R₂, 2R₂]^μ} g(w)`: the Type I count of `w` whose dual phase is near `ℤ^κ`.
-/

set_option linter.unusedSectionVars false

namespace ManinKP.Kai.TypeII

open Complex Finset

open scoped Classical

variable {κ μ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
  [Fintype ι] [DecidableEq ι]

lemma ph_add (θ : ι → ℝ) (v w : ι → ℤ) : ph θ (v + w) = ph θ v + ph θ w := by
  unfold ph
  simp only [Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]

lemma ph_sub (θ : ι → ℝ) (v w : ι → ℤ) : ph θ (v - w) = ph θ v - ph θ w := by
  unfold ph
  simp only [Pi.sub_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]

lemma ph_zsmul (θ : ι → ℝ) (c : ℤ) (v : ι → ℤ) : ph θ (c • v) = c * ph θ v := by
  unfold ph
  simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, Finset.mul_sum]
  exact sum_congr rfl fun j _ => by ring

lemma ph_sum {α : Type*} (θ : ι → ℝ) (s : Finset α) (f : α → ι → ℤ) :
    ph θ (∑ x ∈ s, f x) = ∑ x ∈ s, ph θ (f x) := by
  induction s using Finset.induction_on with
  | empty => simp [ph]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, ph_add, ih]

lemma cap_nonneg {L : ℝ} (hL : 0 ≤ L) (α : ℝ) : 0 ≤ cap L α := by
  unfold cap; split_ifs
  · exact le_min hL (by positivity)
  · exact hL

/-- The box `[−R, R]^κ`. -/
def boxZ (R : ℤ) : Finset (κ → ℤ) := Fintype.piFinset fun _ : κ => Finset.Icc (-R) R

lemma mem_boxZ {R : ℤ} {v : κ → ℤ} : v ∈ boxZ R ↔ ∀ j, |v j| ≤ R := by
  unfold boxZ
  rw [Fintype.mem_piFinset]
  simp only [Finset.mem_Icc, abs_le]

/-- The dual phase: `(dualPhase m θ w)_k = ⟨θ, m(e_k, w)⟩`. -/
noncomputable def dualPhase (m : (κ → ℤ) →ₗ[ℤ] (μ → ℤ) →ₗ[ℤ] (ι → ℤ)) (θ : ι → ℝ)
    (w : μ → ℤ) : κ → ℝ :=
  fun k => ph θ (m (Pi.single k 1) w)

lemma pi_eq_sum_single (y : κ → ℤ) : y = ∑ k, y k • (Pi.single k (1 : ℤ) : κ → ℤ) := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

lemma bilin_expand (m : (κ → ℤ) →ₗ[ℤ] (μ → ℤ) →ₗ[ℤ] (ι → ℤ)) (y : κ → ℤ) (w : μ → ℤ) :
    m y w = ∑ k, y k • m (Pi.single k 1) w := by
  conv_lhs => rw [pi_eq_sum_single y]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]

/-- `⟨θ, m(y, w)⟩ = ⟨dualPhase m θ w, y⟩`. -/
lemma ph_bilin (m : (κ → ℤ) →ₗ[ℤ] (μ → ℤ) →ₗ[ℤ] (ι → ℤ)) (θ : ι → ℝ) (y : κ → ℤ)
    (w : μ → ℤ) : ph θ (m y w) = ph (dualPhase m θ w) y := by
  rw [bilin_expand, ph_sum]
  simp_rw [ph_zsmul]
  show _ = ∑ k, ph θ (m (Pi.single k 1) w) * (y k : ℝ)
  exact sum_congr rfl fun k _ => mul_comm _ _

/-- The dual phase is odd in `w`, so its caps are even. -/
lemma dualPhase_neg (m : (κ → ℤ) →ₗ[ℤ] (μ → ℤ) →ₗ[ℤ] (ι → ℤ)) (θ : ι → ℝ) (w : μ → ℤ)
    (k : κ) : dualPhase m θ (-w) k = -dualPhase m θ w k := by
  unfold dualPhase
  rw [map_neg, show (-(m (Pi.single k 1) w) : ι → ℤ) = (-1 : ℤ) • m (Pi.single k 1) w by simp,
    ph_zsmul]
  push_cast; ring

/-- The real points `u` whose image under the real extension of `m(·, z)` lies in `S`. -/
def preS (m : (κ → ℤ) →ₗ[ℤ] (μ → ℤ) →ₗ[ℤ] (ι → ℤ)) (S : Set (ι → ℝ)) (z : μ → ℤ) :
    Set (κ → ℝ) :=
  {u | (fun i => ∑ k, u k * (m (Pi.single k 1) z i : ℝ)) ∈ S}

lemma convex_preS (m : (κ → ℤ) →ₗ[ℤ] (μ → ℤ) →ₗ[ℤ] (ι → ℤ)) {S : Set (ι → ℝ)}
    (hS : Convex ℝ S) (z : μ → ℤ) : Convex ℝ (preS m S z) := by
  intro u hu v hv a b ha hb hab
  have h := hS hu hv ha hb hab
  show (fun i => ∑ k, (a • u + b • v) k * (m (Pi.single k 1) z i : ℝ)) ∈ S
  convert h using 1
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
    Finset.mul_sum, mul_assoc]

lemma mem_preS_cast (m : (κ → ℤ) →ₗ[ℤ] (μ → ℤ) →ₗ[ℤ] (ι → ℤ)) (S : Set (ι → ℝ))
    (z : μ → ℤ) (y : κ → ℤ) :
    (fun k => (y k : ℝ)) ∈ preS m S z ↔ (fun i => ((m y z i : ℤ) : ℝ)) ∈ S := by
  have h : (fun i => ∑ k, (y k : ℝ) * (m (Pi.single k 1) z i : ℝ)) =
      fun i => ((m y z i : ℤ) : ℝ) := by
    funext i
    rw [bilin_expand m y z]
    simp [Finset.sum_apply]
  show (fun i => ∑ k, (y k : ℝ) * (m (Pi.single k 1) z i : ℝ)) ∈ S ↔ _
  rw [h]

/-- **Type II estimate in coordinates.** -/
theorem typeII_coord_sq_le (m : (κ → ℤ) →ₗ[ℤ] (μ → ℤ) →ₗ[ℤ] (ι → ℤ)) {S : Set (ι → ℝ)}
    (hS : Convex ℝ S) (R : ℤ) (hR : 0 ≤ R) (Z : Finset (μ → ℤ)) (a : (κ → ℤ) → ℂ)
    (b : (μ → ℤ) → ℂ) (θ : ι → ℝ) (g : (μ → ℤ) → ℝ)
    (hg : ∀ w, ∃ k, cap (2 * R + 1) (dualPhase m θ w k) ≤ g w) (E : ℝ)
    (hE1 : ∀ z ∈ Z, ∑ z' ∈ Z, g (z - z') ≤ E) (hE2 : ∀ z' ∈ Z, ∑ z ∈ Z, g (z - z') ≤ E) :
    ‖∑ y ∈ boxZ R, a y * ∑ z ∈ Z, b z *
        (if (fun i => ((m y z i : ℤ) : ℝ)) ∈ S then eK (ph θ (m y z)) else 0)‖ ^ 2 ≤
      (∑ y ∈ boxZ R, ‖a y‖ ^ 2) * (∑ z ∈ Z, ‖b z‖ ^ 2) *
        ((2 * R + 1) ^ (Fintype.card κ - 1) * E) := by
  have hRr : (0 : ℝ) ≤ R := by exact_mod_cast hR
  have hL : (0 : ℝ) ≤ 2 * R + 1 := by linarith
  set P : ℝ := (2 * R + 1) ^ (Fintype.card κ - 1) with hP
  have hPnn : 0 ≤ P := pow_nonneg hL _
  have hgnn : ∀ w, 0 ≤ g w := fun w => by
    obtain ⟨k, hk⟩ := hg w
    exact (cap_nonneg hL _).trans hk
  have h0 := norm_bilinear_eK_sq_le (boxZ R) Z a b
    (fun y z => (fun i => ((m y z i : ℤ) : ℝ)) ∈ S) (fun y z => ph θ (m y z))
  refine h0.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun _ _ => by positivity)
  have hin : ∀ z z' : μ → ℤ,
      ‖∑ y ∈ boxZ R with ((fun i => ((m y z i : ℤ) : ℝ)) ∈ S ∧
          (fun i => ((m y z' i : ℤ) : ℝ)) ∈ S), eK (ph θ (m y z) - ph θ (m y z'))‖ ≤
        P * g (z - z') := by
    intro z z'
    obtain ⟨k, hk⟩ := hg (z - z')
    have hset : (boxZ R).filter (fun y => (fun i => ((m y z i : ℤ) : ℝ)) ∈ S ∧
          (fun i => ((m y z' i : ℤ) : ℝ)) ∈ S) = latticeIn (preS m S z ∩ preS m S z') R := by
      ext y
      rw [mem_filter, mem_latticeIn, mem_boxZ, Set.mem_inter_iff, mem_preS_cast, mem_preS_cast]
    rw [hset]
    have hph : ∀ y : κ → ℤ, ph θ (m y z) - ph θ (m y z') = ph (dualPhase m θ (z - z')) y := by
      intro y
      rw [← ph_bilin, map_sub, ← ph_sub]
    simp_rw [hph]
    refine (norm_sum_convex_eK_le ((convex_preS m hS z).inter (convex_preS m hS z')) R hR
      _ k).trans ?_
    exact mul_le_mul_of_nonneg_left hk hPnn
  set B : ℝ := ∑ z ∈ Z, ‖b z‖ ^ 2 with hB
  calc ∑ z ∈ Z, ∑ z' ∈ Z, ‖b z‖ * ‖b z'‖ *
        ‖∑ y ∈ boxZ R with ((fun i => ((m y z i : ℤ) : ℝ)) ∈ S ∧
          (fun i => ((m y z' i : ℤ) : ℝ)) ∈ S), eK (ph θ (m y z) - ph θ (m y z'))‖
      ≤ ∑ z ∈ Z, ∑ z' ∈ Z, (‖b z‖ ^ 2 / 2 + ‖b z'‖ ^ 2 / 2) * (P * g (z - z')) := by
        refine sum_le_sum fun z _ => sum_le_sum fun z' _ => ?_
        refine mul_le_mul ?_ (hin z z') (norm_nonneg _) (by positivity)
        nlinarith [sq_nonneg (‖b z‖ - ‖b z'‖)]
    _ = P / 2 * (∑ z ∈ Z, ‖b z‖ ^ 2 * ∑ z' ∈ Z, g (z - z')) +
          P / 2 * (∑ z' ∈ Z, ‖b z'‖ ^ 2 * ∑ z ∈ Z, g (z - z')) := by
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
    _ ≤ P / 2 * (B * E) + P / 2 * (B * E) := by
        have h1 : ∑ z ∈ Z, ‖b z‖ ^ 2 * ∑ z' ∈ Z, g (z - z') ≤ B * E := by
          rw [hB, sum_mul]
          exact sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (hE1 z hz) (by positivity)
        have h2 : ∑ z' ∈ Z, ‖b z'‖ ^ 2 * ∑ z ∈ Z, g (z - z') ≤ B * E := by
          rw [hB, sum_mul]
          exact sum_le_sum fun z' hz' => mul_le_mul_of_nonneg_left (hE2 z' hz') (by positivity)
        have hP2 : 0 ≤ P / 2 := by positivity
        exact add_le_add (mul_le_mul_of_nonneg_left h1 hP2) (mul_le_mul_of_nonneg_left h2 hP2)
    _ = B * (P * E) := by ring

/-- **Type II estimate in coordinates, box form.** With `Z ⊆ [−R₂, R₂]^μ`, the bilinear sum is
controlled by the Type I count `Σ_{w ∈ [−2R₂, 2R₂]^μ} g(w)`, `g(w) ≥ min_k cap(2R+1, ⟨θ, m(e_k, w)⟩)`. -/
theorem typeII_coord_sq_le_box (m : (κ → ℤ) →ₗ[ℤ] (μ → ℤ) →ₗ[ℤ] (ι → ℤ)) {S : Set (ι → ℝ)}
    (hS : Convex ℝ S) (R : ℤ) (hR : 0 ≤ R) (R₂ : ℤ) (Z : Finset (μ → ℤ)) (hZ : Z ⊆ boxZ R₂)
    (a : (κ → ℤ) → ℂ) (b : (μ → ℤ) → ℂ) (θ : ι → ℝ) (g : (μ → ℤ) → ℝ)
    (hg : ∀ w, ∃ k, cap (2 * R + 1) (dualPhase m θ w k) ≤ g w) :
    ‖∑ y ∈ boxZ R, a y * ∑ z ∈ Z, b z *
        (if (fun i => ((m y z i : ℤ) : ℝ)) ∈ S then eK (ph θ (m y z)) else 0)‖ ^ 2 ≤
      (∑ y ∈ boxZ R, ‖a y‖ ^ 2) * (∑ z ∈ Z, ‖b z‖ ^ 2) *
        ((2 * R + 1) ^ (Fintype.card κ - 1) * ∑ w ∈ boxZ (2 * R₂), g w) := by
  have hRr : (0 : ℝ) ≤ R := by exact_mod_cast hR
  have hL : (0 : ℝ) ≤ 2 * R + 1 := by linarith
  have hgnn : ∀ w, 0 ≤ g w := fun w => by
    obtain ⟨k, hk⟩ := hg w
    exact (cap_nonneg hL _).trans hk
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
  refine typeII_coord_sq_le m hS R hR Z a b θ g hg _ (fun z hz => ?_) (fun z' hz' => ?_)
  · rw [← sum_image (f := g) (g := fun z' => z - z') (fun x _ y _ h => sub_right_injective h)]
    exact sum_le_sum_of_subset_of_nonneg
      (fun w hw => by
        obtain ⟨z', hz', rfl⟩ := mem_image.mp hw
        exact hdiff z hz z' hz')
      (fun w _ _ => hgnn w)
  · rw [← sum_image (f := g) (g := fun z => z - z') (fun x _ y _ h => sub_left_injective h)]
    exact sum_le_sum_of_subset_of_nonneg
      (fun w hw => by
        obtain ⟨z, hz, rfl⟩ := mem_image.mp hw
        exact hdiff z hz z' hz')
      (fun w _ _ => hgnn w)

end ManinKP.Kai.TypeII
