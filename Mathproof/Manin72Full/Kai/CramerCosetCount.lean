module

public import Mathproof.Manin72Full.Kai.LatticeCount
public import Mathproof.Manin72Full.Kai.CramerDensityLattice

@[expose] public section

/-! # P4f-6: lattice points of a sublattice coset in a convex set

Combines the shared count (`Kai.LatticeCount`, `abs_card_periodic_sub_volume_le`) with F4's
`card_grid_coset`: for a sublattice `Λ ⊇ M ℤ^ι` of index `I`, a coset `v₀ + Λ` and convex
`S ⊆ [-N, N]^ι`,
`|#{v ∈ S ∩ ℤ^ι : v − v₀ ∈ Λ} − vol S / I| ≤ (M^n / I) · 2n (2n+3) (2⌈(N+M)/M⌉ + 2)^(n-1)`.
No sorry, no new axioms.
-/

namespace ManinKP.Kai

open ManinKP.PrimeAP3 Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The period grid `{0,…,M−1}^ι` in `ℕ`-coordinates and in `ℤ`-coordinates have the same
number of points satisfying any predicate. -/
lemma card_grid_filter_eq (M : ℕ) (A : (ι → ℤ) → Prop) [DecidablePred A] :
    ((grid ι M).filter (fun u => A (fun i => (u i : ℤ)))).card =
      ((Fintype.piFinset fun _ : ι => Ico (0 : ℤ) M).filter A).card := by
  refine Finset.card_bij (fun u _ => fun i => (u i : ℤ)) ?_ ?_ ?_
  · intro u hu
    rw [Finset.mem_filter] at hu ⊢
    refine ⟨?_, hu.2⟩
    have h1 := hu.1
    rw [grid, Fintype.mem_piFinset] at h1
    rw [Fintype.mem_piFinset]
    intro i
    have := Finset.mem_range.1 (h1 i)
    exact Finset.mem_Ico.2 ⟨by positivity, by exact_mod_cast this⟩
  · intro u _ u' _ h
    funext i
    have := congrFun h i
    exact_mod_cast this
  · intro v hv
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hv
    refine ⟨fun i => (v i).toNat, ?_, ?_⟩
    · rw [Finset.mem_filter, grid, Fintype.mem_piFinset]
      have he : (fun i => (((v i).toNat : ℕ) : ℤ)) = v := by
        funext i
        exact Int.toNat_of_nonneg (Finset.mem_Ico.1 (hv.1 i)).1
      refine ⟨fun i => ?_, by rw [he]; exact hv.2⟩
      have := Finset.mem_Ico.1 (hv.1 i)
      rw [Finset.mem_range]
      omega
    · funext i
      exact Int.toNat_of_nonneg (Finset.mem_Ico.1 (hv.1 i)).1

open Classical in
/-- **Sublattice coset count.** -/
theorem abs_card_coset_sublattice_sub_le (Λ : AddSubgroup (ι → ℤ)) (M : ℕ) (hM : 0 < M)
    (hΛ : ∀ w : ι → ℤ, (M : ℤ) • w ∈ Λ) (v₀ : ι → ℤ) {S : Set (ι → ℝ)} (hS : Convex ℝ S)
    {N : ℝ} (hN : ∀ x ∈ S, ∀ i, |x i| ≤ N) :
    |((((Fintype.piFinset fun _ : ι => Icc (-⌊N⌋) ⌊N⌋).filter
          fun v => (fun i => (v i : ℝ)) ∈ S ∧ v - v₀ ∈ Λ).card : ℕ) : ℝ) -
        MeasureTheory.volume.real S / (Λ.index : ℝ)| ≤
      ((M : ℝ) ^ Fintype.card ι / (Λ.index : ℝ)) *
      ((2 * Fintype.card ι * (2 * Fintype.card ι + 3) *
        (2 * ⌈(N + M) / M⌉₊ + 2) ^ (Fintype.card ι - 1) : ℕ) : ℝ) := by
  have hA : ∀ x y : ι → ℤ, (∀ i, x i ≡ y i [ZMOD M]) → (x - v₀ ∈ Λ ↔ y - v₀ ∈ Λ) := by
    intro x y hxy
    have hd : ∀ i, (M : ℤ) ∣ x i - y i := fun i => Int.ModEq.dvd (hxy i).symm
    choose w hw using hd
    have hmem : x - y ∈ Λ := by
      have : x - y = (M : ℤ) • w := by
        funext i
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        exact hw i
      rw [this]
      exact hΛ w
    constructor
    · intro h
      have := Λ.sub_mem h hmem
      rwa [show x - v₀ - (x - y) = y - v₀ by abel] at this
    · intro h
      have := Λ.add_mem h hmem
      rwa [show y - v₀ + (x - y) = x - v₀ by abel] at this
  have hP := abs_card_periodic_sub_volume_le hS hN M hM (fun v => v - v₀ ∈ Λ) hA
  have hρ0 := card_grid_coset Λ M hM hΛ v₀
  have hρ : ((Fintype.piFinset fun _ : ι => Ico (0 : ℤ) M).filter
      (fun v => v - v₀ ∈ Λ)).card * Λ.index = M ^ Fintype.card ι := by
    rw [← card_grid_filter_eq M (fun v => v - v₀ ∈ Λ)]
    convert hρ0 using 3
  set ρ := ((Fintype.piFinset fun _ : ι => Ico (0 : ℤ) M).filter
    (fun v => v - v₀ ∈ Λ)).card
  have hρr : (ρ : ℝ) * (Λ.index : ℝ) = (M : ℝ) ^ Fintype.card ι := by exact_mod_cast hρ
  have hI : (Λ.index : ℝ) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hρr
    have : (0 : ℝ) < (M : ℝ) ^ Fintype.card ι := pow_pos (by exact_mod_cast hM) _
    linarith
  have hMn : (M : ℝ) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ (by exact_mod_cast hM.ne')
  have e1 : (ρ : ℝ) = (M : ℝ) ^ Fintype.card ι / (Λ.index : ℝ) := by
    field_simp
    linarith
  have e2 : (ρ : ℝ) * (MeasureTheory.volume.real S / (M : ℝ) ^ Fintype.card ι) =
      MeasureTheory.volume.real S / (Λ.index : ℝ) := by
    rw [e1]
    field_simp
  rw [e2, e1] at hP
  convert hP using 4

end ManinKP.Kai
