module

public import Mathproof.Manin72Full.Kai.Interface
public import Mathproof.Manin72Full.Kai.LatticeCount

@[expose] public section

/-! # KaiCor92U2 campaign, lane F6 (box PNT step 1): sharp box versus smoothed weight

Everything is in `β`-coordinates and uses only P4f's `LatticeCount` (no sieve, no primes).

* `card_filter_class_eq_one`: the class `v ≡ c (mod q)` has exactly one residue in `[0,q)^ι`.
* `abs_card_boxPts_sub_volume_le`: `|#boxPts N S q c − vol(S)/q^n| ≤ E(n, (N+q)/q)`.
* `card_boxPts_sub_le`: for convex `S' ⊆ S ⊆ [−N,N]^n`,
  `#boxPts(S) − #boxPts(S') ≤ (vol S − vol S')/q^n + 2E`.
* `abs_sum_sub_weighted_le` (**sharp to smooth**): if `0 ≤ w ≤ 1` and `w = 1` on `boxPts(S')`,
  then `|Σ_{boxPts S} f − Σ_{boxPts S} w f| ≤ M ((vol S − vol S')/q^n + 2E)` for `|f| ≤ M`.
* `shrink`, `shrink_subset`, `convex_shrink`, `volume_real_shrink`, `volume_sub_shrink_le`:
  the homothetic inner body `η x₀ + (1−η) S` is convex, lies in `S`, and
  `vol S − vol(shrink) = (1 − (1−η)^n) vol S ≤ n η vol S`.
* `abs_sum_sub_weighted_shrink_le`: the two combined: error `≤ M (n η vol(S)/q^n + 2E)`.
-/

namespace ManinKP.Kai

open ManinKP.PrimeAP3 Finset MeasureTheory
open scoped Pointwise

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The error term of `LatticeCount`: `2n(2n+3)(2⌈N'⌉+2)^(n-1)`. -/
noncomputable def latErr (ι : Type*) [Fintype ι] (N' : ℝ) : ℝ :=
  ((2 * Fintype.card ι * (2 * Fintype.card ι + 3) *
    (2 * ⌈N'⌉₊ + 2) ^ (Fintype.card ι - 1) : ℕ) : ℝ)

lemma latErr_nonneg (N' : ℝ) : 0 ≤ latErr ι N' := Nat.cast_nonneg _

/-- The class `v ≡ c (mod q)` has exactly one residue in `[0,q)^ι`. -/
lemma card_filter_class_eq_one (q : ℕ) (hq : 0 < q) (c : ι → ℤ) :
    ((Fintype.piFinset fun _ : ι => Finset.Ico (0 : ℤ) q).filter
      fun v => ∀ i, (q : ℤ) ∣ v i - c i).card = 1 := by
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  rw [Finset.card_eq_one]
  refine ⟨fun i => c i % q, ?_⟩
  ext v
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Ico, Finset.mem_singleton]
  constructor
  · rintro ⟨hb, hd⟩
    funext i
    have h1 : v i % q = c i % q :=
      Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd (hd i))
    rw [← h1, Int.emod_eq_of_lt (hb i).1 (hb i).2]
  · rintro rfl
    refine ⟨fun i => ⟨Int.emod_nonneg _ hq'.ne', Int.emod_lt_of_pos _ hq'⟩, fun i => ?_⟩
    exact (Int.mod_modEq (c i) q).symm.dvd

open Classical in
/-- **Class count in a convex set**, in K4's `boxPts` shape, with the class residue count
evaluated: `|#boxPts N S q c − vol(S)/q^n| ≤ E(n, (N+q)/q)`. -/
theorem abs_card_boxPts_sub_volume_le {S : Set (ι → ℝ)} (hS : Convex ℝ S) {N : ℝ}
    (hN : ∀ x ∈ S, ∀ i, |x i| ≤ N) (q : ℕ) (hq : 0 < q) (c : ι → ℤ) :
    |((boxPts N S q c).card : ℝ) - volume.real S / (q : ℝ) ^ Fintype.card ι| ≤
      latErr ι ((N + q) / q) := by
  have hA : ∀ x y : ι → ℤ, (∀ i, x i ≡ y i [ZMOD q]) →
      ((∀ i, (q : ℤ) ∣ x i - c i) ↔ (∀ i, (q : ℤ) ∣ y i - c i)) := by
    intro x y hxy
    constructor
    · intro h i
      have h1 : (q : ℤ) ∣ y i - x i := (hxy i).dvd
      have h2 := dvd_add h1 (h i)
      rwa [sub_add_sub_cancel] at h2
    · intro h i
      have h1 : (q : ℤ) ∣ x i - y i := (hxy i).symm.dvd
      have h2 := dvd_add h1 (h i)
      rwa [sub_add_sub_cancel] at h2
  have key := abs_card_periodic_sub_volume_le hS hN q hq (fun v => ∀ i, (q : ℤ) ∣ v i - c i) hA
  have hρ : (@Finset.filter _ (fun v : ι → ℤ => ∀ i, (q : ℤ) ∣ v i - c i)
      (fun _ => Classical.propDecidable _)
      (Fintype.piFinset fun _ : ι => Finset.Ico (0 : ℤ) q)).card = 1 := by
    convert card_filter_class_eq_one q hq c
  rw [hρ] at key
  simp only [Nat.cast_one, one_mul] at key
  unfold boxPts latErr
  convert key

open Classical in
lemma boxPts_subset {S S' : Set (ι → ℝ)} (hSS : S' ⊆ S) (N : ℝ) (q : ℕ) (c : ι → ℤ) :
    boxPts N S' q c ⊆ boxPts N S q c := by
  intro v hv
  unfold boxPts at hv ⊢
  rw [Finset.mem_filter] at hv ⊢
  exact ⟨hv.1, hSS hv.2.1, hv.2.2⟩

/-- **Lattice points between two nested convex sets**: for convex `S' ⊆ S ⊆ [−N,N]^n`,
`#boxPts(S) − #boxPts(S') ≤ (vol S − vol S')/q^n + 2 E(n,(N+q)/q)`. -/
theorem card_boxPts_sub_le {S S' : Set (ι → ℝ)} (hS : Convex ℝ S) (hS' : Convex ℝ S')
    (hSS : S' ⊆ S) {N : ℝ} (hN : ∀ x ∈ S, ∀ i, |x i| ≤ N) (q : ℕ) (hq : 0 < q) (c : ι → ℤ) :
    ((boxPts N S q c).card : ℝ) - ((boxPts N S' q c).card : ℝ) ≤
      (volume.real S - volume.real S') / (q : ℝ) ^ Fintype.card ι +
        2 * latErr ι ((N + q) / q) := by
  have h1 := abs_card_boxPts_sub_volume_le hS hN q hq c
  have h2 := abs_card_boxPts_sub_volume_le hS' (fun x hx => hN x (hSS hx)) q hq c
  rw [abs_le] at h1 h2
  rw [sub_div]
  linarith [h1.2, h2.1]

/-- **Sharp to smooth.** Let `S' ⊆ S ⊆ [−N,N]^n` be convex and `w` a weight with `0 ≤ w ≤ 1`
on `boxPts(S)` and `w = 1` on `boxPts(S')`. Then for `|f| ≤ M` on `boxPts(S)`, `M ≥ 0`,
`|Σ_{boxPts S} f − Σ_{boxPts S} w f| ≤ M ((vol S − vol S')/q^n + 2E)`. -/
theorem abs_sum_sub_weighted_le {S S' : Set (ι → ℝ)} (hS : Convex ℝ S) (hS' : Convex ℝ S')
    (hSS : S' ⊆ S) {N : ℝ} (hN : ∀ x ∈ S, ∀ i, |x i| ≤ N) (q : ℕ) (hq : 0 < q) (c : ι → ℤ)
    (w f : (ι → ℤ) → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hw0 : ∀ v ∈ boxPts N S q c, 0 ≤ w v) (hw1 : ∀ v ∈ boxPts N S q c, w v ≤ 1)
    (hw : ∀ v ∈ boxPts N S' q c, w v = 1) (hf : ∀ v ∈ boxPts N S q c, |f v| ≤ M) :
    |∑ v ∈ boxPts N S q c, f v - ∑ v ∈ boxPts N S q c, w v * f v| ≤
      M * ((volume.real S - volume.real S') / (q : ℝ) ^ Fintype.card ι +
        2 * latErr ι ((N + q) / q)) := by
  classical
  have hsub := boxPts_subset hSS N q c
  have hcard := card_boxPts_sub_le hS hS' hSS hN q hq c
  by_cases hne : (boxPts N S q c).Nonempty
  · rw [← Finset.sum_sub_distrib]
    calc |∑ v ∈ boxPts N S q c, (f v - w v * f v)|
        ≤ ∑ v ∈ boxPts N S q c, |f v - w v * f v| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ v ∈ boxPts N S q c, (if v ∈ boxPts N S' q c then 0 else M) := by
          refine Finset.sum_le_sum fun v hv => ?_
          split_ifs with h
          · rw [hw v h, one_mul, sub_self, abs_zero]
          · have e : f v - w v * f v = (1 - w v) * f v := by ring
            rw [e, abs_mul, abs_of_nonneg (sub_nonneg.2 (hw1 v hv))]
            calc (1 - w v) * |f v| ≤ 1 * M :=
                  mul_le_mul (by linarith [hw0 v hv]) (hf v hv) (abs_nonneg _) zero_le_one
              _ = M := one_mul M
      _ = ((boxPts N S q c).card - (boxPts N S' q c).card : ℝ) * M := by
          rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
            Finset.filter_notMem_eq_sdiff, Finset.card_sdiff_of_subset hsub,
            Nat.cast_sub (Finset.card_le_card hsub)]
      _ ≤ M * ((volume.real S - volume.real S') / (q : ℝ) ^ Fintype.card ι +
            2 * latErr ι ((N + q) / q)) := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left hcard hM
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hS'e : boxPts N S' q c = ∅ := Finset.subset_empty.1 (hne ▸ hsub)
    rw [hne, hS'e] at hcard
    simp only [Finset.card_empty, Nat.cast_zero, sub_zero] at hcard
    rw [hne]
    simp only [Finset.sum_empty, sub_zero, abs_zero]
    exact mul_nonneg hM hcard

/-- The homothetic inner body `η x₀ + (1−η) S`. -/
def shrink (S : Set (ι → ℝ)) (x₀ : ι → ℝ) (η : ℝ) : Set (ι → ℝ) :=
  (fun x => η • x₀ + (1 - η) • x) '' S

lemma shrink_subset {S : Set (ι → ℝ)} (hS : Convex ℝ S) {x₀ : ι → ℝ} (hx₀ : x₀ ∈ S) {η : ℝ}
    (h0 : 0 ≤ η) (h1 : η ≤ 1) : shrink S x₀ η ⊆ S := by
  rintro _ ⟨x, hx, rfl⟩
  exact hS hx₀ hx h0 (sub_nonneg.2 h1) (by ring)

lemma shrink_eq (S : Set (ι → ℝ)) (x₀ : ι → ℝ) (η : ℝ) :
    shrink S x₀ η = (η • x₀) +ᵥ ((1 - η) • S) := by
  ext y
  simp only [shrink, Set.mem_image, Set.mem_vadd_set, Set.mem_smul_set, vadd_eq_add]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(1 - η) • x, ⟨x, hx, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, rfl⟩

lemma convex_shrink {S : Set (ι → ℝ)} (hS : Convex ℝ S) (x₀ : ι → ℝ) (η : ℝ) :
    Convex ℝ (shrink S x₀ η) := by
  rw [shrink_eq]
  exact (hS.smul (1 - η)).vadd (η • x₀)

/-- `vol(η x₀ + (1−η) S) = (1−η)^n vol(S)` for `η ≤ 1`. -/
lemma volume_real_shrink (S : Set (ι → ℝ)) (x₀ : ι → ℝ) {η : ℝ} (h1 : η ≤ 1) :
    volume.real (shrink S x₀ η) = (1 - η) ^ Fintype.card ι * volume.real S := by
  rw [shrink_eq, measureReal_def, measureReal_def, measure_vadd, Measure.addHaar_smul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), Module.finrank_fintype_fun_eq_card,
    abs_of_nonneg (pow_nonneg (sub_nonneg.2 h1) _)]

/-- `vol S − vol(η x₀ + (1−η) S) ≤ n η vol S` for `0 ≤ η ≤ 1`. -/
lemma volume_sub_shrink_le (S : Set (ι → ℝ)) (x₀ : ι → ℝ) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    volume.real S - volume.real (shrink S x₀ η) ≤ Fintype.card ι * η * volume.real S := by
  rw [volume_real_shrink S x₀ h1]
  have hb : 1 + (Fintype.card ι : ℝ) * (-η) ≤ (1 + (-η)) ^ Fintype.card ι :=
    one_add_mul_le_pow (by linarith) _
  have hv : 0 ≤ volume.real S := measureReal_nonneg
  have e : (1 : ℝ) + -η = 1 - η := by ring
  rw [e] at hb
  nlinarith [mul_le_mul_of_nonneg_right hb hv]

/-- **Sharp to smooth with the homothetic inner body.** For convex `S ⊆ [−N,N]^n`, `x₀ ∈ S`,
`0 ≤ η ≤ 1`, and a weight `0 ≤ w ≤ 1` equal to `1` on the lattice points of
`η x₀ + (1−η) S`: `|Σ_{boxPts S} f − Σ_{boxPts S} w f| ≤ M (n η vol(S)/q^n + 2E)`. -/
theorem abs_sum_sub_weighted_shrink_le {S : Set (ι → ℝ)} (hS : Convex ℝ S) {x₀ : ι → ℝ}
    (hx₀ : x₀ ∈ S) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) {N : ℝ} (hN : ∀ x ∈ S, ∀ i, |x i| ≤ N)
    (q : ℕ) (hq : 0 < q) (c : ι → ℤ) (w f : (ι → ℤ) → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hw0 : ∀ v ∈ boxPts N S q c, 0 ≤ w v) (hw1 : ∀ v ∈ boxPts N S q c, w v ≤ 1)
    (hw : ∀ v ∈ boxPts N (shrink S x₀ η) q c, w v = 1)
    (hf : ∀ v ∈ boxPts N S q c, |f v| ≤ M) :
    |∑ v ∈ boxPts N S q c, f v - ∑ v ∈ boxPts N S q c, w v * f v| ≤
      M * (Fintype.card ι * η * volume.real S / (q : ℝ) ^ Fintype.card ι +
        2 * latErr ι ((N + q) / q)) := by
  have key := abs_sum_sub_weighted_le hS (convex_shrink hS x₀ η) (shrink_subset hS hx₀ h0 h1) hN
    q hq c w f hM hw0 hw1 hw hf
  refine key.trans (mul_le_mul_of_nonneg_left ?_ hM)
  have hq' : (0 : ℝ) < (q : ℝ) ^ Fintype.card ι := by positivity
  have := volume_sub_shrink_le S x₀ h0 h1
  gcongr

end ManinKP.Kai
