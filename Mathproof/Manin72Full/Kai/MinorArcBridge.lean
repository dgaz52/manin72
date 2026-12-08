module

public import Mathproof.Manin72Full.Kai.Interface
public import Mathproof.Manin72Full.Kai.MinorTypeII

@[expose] public section

/-! # K3 (KaiCor92U2 campaign): Diophantine input and the bridge to K4's interface

Unconditional.

* `exists_simultaneous_dirichlet`: simultaneous Dirichlet approximation in `n` dimensions:
  for `Q ≥ 1` there is `1 ≤ q ≤ Q^n` with `‖qθ_i‖ < 1/Q` for every `i`.
* `minorArc_dirichlet`: off K4's `MajorArc L N` (Interface.lean), that `q` satisfies `q > L` or
  `‖qθ_i‖/q > L/N` for some `i`. This is the Diophantine input the Type I/II bounds consume.
* `eK_eq_eC`, `ph_eq_dot`, `boxPts_one_zero`: K3's objects are K4's (`eC`, `dot`, `boxPts N S 1 0`).
* `norm_sum_boxPts_eC_le`: the Type I bound over `Ω = S ∩ [±N]^n` in K4's notation.
-/

namespace ManinKP.Kai

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma eK_eq_eC (t : ℝ) : eK t = ManinKP.PrimeAP3.eC t := by
  unfold eK ManinKP.PrimeAP3.eC; congr 1; ring

lemma ph_eq_dot (θ : ι → ℝ) (v : ι → ℤ) : ph θ v = dot θ v := rfl

lemma boxPts_one_zero (N : ℝ) (S : Set (ι → ℝ)) : boxPts N S 1 0 = latticeIn S ⌊N⌋ := by
  classical
  ext v
  unfold boxPts latticeIn
  simp only [Finset.mem_filter, Nat.cast_one, one_dvd, implies_true, and_true]
  try (constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by convert h2⟩)

/-- **Type I bound on K4's box sums**: for convex `S` and `N ≥ 0`, any direction `i`,
`|Σ_{v ∈ S ∩ [±N]^n} e(⟨θ, v⟩)| ≤ (2⌊N⌋+1)^{n−1} · min(2⌊N⌋+1, 1/(2‖θ_i‖))`. -/
theorem norm_sum_boxPts_eC_le {S : Set (ι → ℝ)} (hS : Convex ℝ S) (N : ℝ) (hN : 0 ≤ N)
    (θ : ι → ℝ) (i : ι) :
    ‖∑ v ∈ boxPts N S 1 0, ManinKP.PrimeAP3.eC (dot θ v)‖ ≤
      (2 * ⌊N⌋ + 1) ^ (Fintype.card ι - 1) * cap (2 * ⌊N⌋ + 1) (θ i) := by
  rw [boxPts_one_zero]
  simp_rw [← eK_eq_eC, ← ph_eq_dot]
  have := norm_sum_convex_eK_le hS ⌊N⌋ (Int.floor_nonneg.mpr hN) θ i
  simpa using this

/-- **Simultaneous Dirichlet approximation.** -/
theorem exists_simultaneous_dirichlet (θ : ι → ℝ) (Q : ℕ) (hQ : 0 < Q) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ Q ^ Fintype.card ι ∧ ∀ i, distZ (q * θ i) < 1 / Q := by
  classical
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  let cell : ℕ → (ι → ℕ) := fun k i => ⌊Int.fract ((k : ℝ) * θ i) * Q⌋₊
  have hmaps : ∀ k ∈ range (Q ^ Fintype.card ι + 1),
      cell k ∈ Fintype.piFinset (fun _ : ι => range Q) := by
    intro k _
    rw [Fintype.mem_piFinset]; intro i; rw [mem_range]
    refine (Nat.floor_lt (by have := Int.fract_nonneg ((k : ℝ) * θ i); positivity)).mpr ?_
    have := Int.fract_lt_one ((k : ℝ) * θ i)
    nlinarith
  have hcard : (Fintype.piFinset (fun _ : ι => range Q)).card <
      (range (Q ^ Fintype.card ι + 1)).card := by
    simp [Fintype.card_piFinset]
  obtain ⟨k1, hk1, k2, hk2, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have key : ∀ a b : ℕ, a < b → b ≤ Q ^ Fintype.card ι → cell a = cell b →
      ∃ q : ℕ, 1 ≤ q ∧ q ≤ Q ^ Fintype.card ι ∧ ∀ i, distZ (q * θ i) < 1 / Q := by
    intro a b hab hb hcell
    refine ⟨b - a, by omega, by omega, fun i => ?_⟩
    set x1 := (a : ℝ) * θ i
    set x2 := (b : ℝ) * θ i
    have hc : ⌊Int.fract x1 * Q⌋₊ = ⌊Int.fract x2 * Q⌋₊ := congrFun hcell i
    have f1 := Int.fract_nonneg x1
    have f2 := Int.fract_nonneg x2
    have h1 := Nat.floor_le (show 0 ≤ Int.fract x1 * Q by positivity)
    have h1' := Nat.lt_floor_add_one (Int.fract x1 * Q)
    have h2 := Nat.floor_le (show 0 ≤ Int.fract x2 * Q by positivity)
    have h2' := Nat.lt_floor_add_one (Int.fract x2 * Q)
    rw [hc] at h1 h1'
    have hdiff : |Int.fract x2 - Int.fract x1| * Q < 1 := by
      rw [← abs_of_pos hQ', ← abs_mul, sub_mul, abs_sub_lt_iff]
      constructor <;> linarith
    have hq : (((b - a : ℕ) : ℝ)) * θ i = x2 - x1 := by
      rw [Nat.cast_sub hab.le]; simp only [x1, x2]; ring
    unfold distZ
    rw [hq]
    refine lt_of_le_of_lt (round_le _ (⌊x2⌋ - ⌊x1⌋)) ?_
    have : x2 - x1 - ((⌊x2⌋ - ⌊x1⌋ : ℤ) : ℝ) = Int.fract x2 - Int.fract x1 := by
      push_cast; rw [Int.fract, Int.fract]; ring
    rw [this, lt_div_iff₀ hQ']
    exact hdiff
  rw [mem_range] at hk1 hk2
  rcases lt_or_gt_of_ne hne with h | h
  · exact key k1 k2 h (by omega) heq
  · exact key k2 k1 h (by omega) heq.symm

/-- **Minor arcs, Diophantine form.** Off K4's major arcs `MajorArc L N` (Interface.lean),
for every `Q ≥ 1` there is `1 ≤ q ≤ Q^n` with `‖qθ_i‖ < 1/Q` for all `i`, and either `q > L` or
`‖qθ_i‖ / q > L / N` for some `i`. -/
theorem minorArc_dirichlet (L N : ℝ) (θ : ι → ℝ) (hmin : ¬ MajorArc L N θ) (Q : ℕ)
    (hQ : 0 < Q) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ Q ^ Fintype.card ι ∧ (∀ i, distZ (q * θ i) < 1 / Q) ∧
      (L < q ∨ ∃ i, L / N < distZ (q * θ i) / q) := by
  obtain ⟨q, hq1, hqQ, hd⟩ := exists_simultaneous_dirichlet θ Q hQ
  refine ⟨q, hq1, hqQ, hd, ?_⟩
  by_contra hcon
  push_neg at hcon
  obtain ⟨hqL, hfar⟩ := hcon
  apply hmin
  refine ⟨q, hq1, hqL, fun i => round ((q : ℝ) * θ i), fun i => ?_⟩
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq1
  have : θ i - (round ((q : ℝ) * θ i) : ℝ) / q = ((q : ℝ) * θ i - round ((q : ℝ) * θ i)) / q := by
    field_simp
  rw [this, abs_div, abs_of_pos hqpos]
  exact hfar i

end ManinKP.Kai
