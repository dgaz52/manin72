module

public import Mathproof.Manin72Full.Kai.BoxGlueSmooth

@[expose] public section

/-! # F8: lattice points of a convex set close to its complement, at scale `ρ`

For convex `S ⊆ [-N, N]^ι`, the class points `v ∈ boxPts N S q c` that have a point `y ∉ S` at
sup-distance `≤ ρ` number at most `3^n · latErr ι (N/ρ) · (ρ/q + 1)^n`
(`card_boxPts_near_compl_le`). No fatness of `S` is needed (unlike the `shrink` lemmas): scale by
`1/ρ`, a segment from `S` to its complement meets `frontier S`, and P4f's `card_cellMeets_le`
bounds the unit cells meeting the frontier.
-/

namespace ManinKP.Kai

open MeasureTheory Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A segment from a point of `S` to a point outside `S` meets `frontier S`. -/
lemma exists_frontier_between {S : Set (ι → ℝ)} {x y : ι → ℝ} (hx : x ∈ S) (hy : y ∉ S) :
    ∃ z ∈ frontier S, z ∈ segment ℝ x y := by
  by_contra hcon
  have hsub : segment ℝ x y ⊆ interior S ∪ (closure S)ᶜ := by
    intro z hz
    by_cases h1 : z ∈ interior S
    · exact Or.inl h1
    · by_cases h2 : z ∈ closure S
      · exact absurd ⟨z, ⟨h2, h1⟩, hz⟩ hcon
      · exact Or.inr h2
  have hdisj : Disjoint (interior S) (closure S)ᶜ :=
    Set.disjoint_left.2 fun z h1 h2 => h2 (subset_closure (interior_subset h1))
  rcases (convex_segment x y).isPreconnected.subset_or_subset isOpen_interior
    isClosed_closure.isOpen_compl hdisj hsub with h | h
  · exact hy (interior_subset (h (right_mem_segment ℝ x y)))
  · exact h (left_mem_segment ℝ x y) (subset_closure hx)

lemma abs_sub_le_of_mem_segment {x y z : ι → ℝ} (hz : z ∈ segment ℝ x y) (i : ι) :
    |x i - z i| ≤ |x i - y i| := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  have h : x i - (a • x + b • y) i = b * (x i - y i) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have ha' : a = 1 - b := by linarith
    rw [ha']; ring
  rw [h, abs_mul, abs_of_nonneg hb]
  have hb1 : b ≤ 1 := by linarith
  exact mul_le_of_le_one_left (abs_nonneg _) hb1

/-- Unit cells within one step of a cell meeting `frontier S`. -/
def NearFrontier (S : Set (ι → ℝ)) (w' : ι → ℤ) : Prop :=
  ∃ w : ι → ℤ, CellMeets S w ∧ ∀ i, |w' i - w i| ≤ 1

theorem nearFrontier_of_close {S : Set (ι → ℝ)} {x y : ι → ℝ} (hx : x ∈ S) (hy : y ∉ S)
    (hxy : ∀ i, |x i - y i| ≤ 1) : NearFrontier S (fun i => ⌊x i⌋) := by
  obtain ⟨z, hzf, hzs⟩ := exists_frontier_between hx hy
  refine ⟨fun i => ⌊z i⌋, ⟨z, hzf, fun j => ⟨Int.floor_le _, Int.lt_floor_add_one _⟩⟩, fun i => ?_⟩
  have h := abs_le.1 ((abs_sub_le_of_mem_segment hzs i).trans (hxy i))
  have h1 : ⌊x i⌋ ≤ ⌊z i⌋ + 1 := by
    rw [← Int.floor_add_one]
    exact Int.floor_mono (by linarith [h.2])
  have h2 : ⌊z i⌋ ≤ ⌊x i⌋ + 1 := by
    rw [← Int.floor_add_one]
    exact Int.floor_mono (by linarith [h.1])
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem nearFrontier_finite_card {S : Set (ι → ℝ)} (hS : Convex ℝ S) {N : ℝ}
    (hN : ∀ x ∈ S, ∀ i, |x i| ≤ N) :
    {w' : ι → ℤ | NearFrontier S w'}.Finite ∧
    (({w' : ι → ℤ | NearFrontier S w'}.ncard : ℕ) : ℝ) ≤ 3 ^ Fintype.card ι * latErr ι N := by
  classical
  obtain ⟨hfin, hcard⟩ := card_cellMeets_le hS hN
  have hEf : (Fintype.piFinset fun _ : ι => Finset.Icc (-1 : ℤ) 1).card = 3 ^ Fintype.card ι := by
    rw [Fintype.card_piFinset]
    simp
  have hsub : {w' : ι → ℤ | NearFrontier S w'} ⊆
      ↑((hfin.toFinset ×ˢ (Fintype.piFinset fun _ : ι => Finset.Icc (-1 : ℤ) 1)).image
        fun p : (ι → ℤ) × (ι → ℤ) => p.1 + p.2) := by
    rintro w' ⟨w, hw, hd⟩
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨(w, w' - w), Finset.mem_product.2 ⟨hfin.mem_toFinset.2 hw,
      Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_⟩, by simp⟩
    exact abs_le.1 (hd i)
  have hfin' : {w' : ι → ℤ | NearFrontier S w'}.Finite := (Finset.finite_toSet _).subset hsub
  refine ⟨hfin', ?_⟩
  have h1 := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at h1
  have h2 := h1.trans (Finset.card_image_le.trans (le_of_eq (Finset.card_product _ _)))
  rw [hEf, ← Set.ncard_eq_toFinset_card _ hfin] at h2
  have h5 : (({w : ι → ℤ | CellMeets S w}.ncard : ℕ) : ℝ) ≤ latErr ι N := by
    unfold latErr
    exact_mod_cast hcard
  have h4 : (({w' : ι → ℤ | NearFrontier S w'}.ncard : ℕ) : ℝ) ≤
      (({w : ι → ℤ | CellMeets S w}.ncard * 3 ^ Fintype.card ι : ℕ) : ℝ) := by
    exact_mod_cast h2
  calc (({w' : ι → ℤ | NearFrontier S w'}.ncard : ℕ) : ℝ)
      ≤ (({w : ι → ℤ | CellMeets S w}.ncard * 3 ^ Fintype.card ι : ℕ) : ℝ) := h4
    _ = 3 ^ Fintype.card ι * (({w : ι → ℤ | CellMeets S w}.ncard : ℕ) : ℝ) := by
        push_cast; ring
    _ ≤ 3 ^ Fintype.card ι * latErr ι N := mul_le_mul_of_nonneg_left h5 (by positivity)

open Classical in
/-- Class points whose `ρ`-cell is a given one: at most `(ρ/q + 1)^n`. -/
theorem card_boxPts_fiber_le (N : ℝ) (S : Set (ι → ℝ)) {ρ : ℝ} (hρ : 0 < ρ) (q : ℕ) (hq : 0 < q)
    (c w' : ι → ℤ) :
    ((((boxPts N S q c).filter fun v => ∀ i, ⌊(v i : ℝ) / ρ⌋ = w' i).card : ℕ) : ℝ) ≤
      (ρ / q + 1) ^ Fintype.card ι := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hqz : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  have hL : 0 ≤ ρ / q := by positivity
  have hdiv : ∀ v ∈ (boxPts N S q c).filter fun v => ∀ i, ⌊(v i : ℝ) / ρ⌋ = w' i,
      ∀ i, (q : ℤ) ∣ v i - c i := by
    intro v hv
    have hvb := (Finset.mem_filter.1 hv).1
    unfold boxPts at hvb
    exact (Finset.mem_filter.1 hvb).2.2
  have hmaps : ∀ v ∈ (boxPts N S q c).filter fun v => ∀ i, ⌊(v i : ℝ) / ρ⌋ = w' i,
      (fun i => (v i - c i) / (q : ℤ) - ⌈(ρ * w' i - c i) / q⌉) ∈
        Fintype.piFinset fun _ : ι => Finset.Icc (0 : ℤ) ⌊ρ / q⌋ := by
    intro v hv
    have hfl := (Finset.mem_filter.1 hv).2
    refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
    obtain ⟨k, hk⟩ := hdiv v hv i
    have hkk : (v i - c i) / (q : ℤ) = k := by rw [hk, Int.mul_ediv_cancel_left _ hqz]
    rw [hkk]
    have hvk : (v i : ℝ) = c i + q * k := by
      have h := congrArg (Int.cast : ℤ → ℝ) hk
      push_cast at h
      linarith
    have h1 : (w' i : ℝ) ≤ (v i : ℝ) / ρ := by rw [← hfl i]; exact Int.floor_le _
    have h2 : (v i : ℝ) / ρ < w' i + 1 := by rw [← hfl i]; exact Int.lt_floor_add_one _
    have h1' : ρ * w' i ≤ v i := by rw [le_div_iff₀ hρ] at h1; linarith
    have h2' : (v i : ℝ) < ρ * w' i + ρ := by rw [div_lt_iff₀ hρ] at h2; linarith
    have ha : (ρ * w' i - c i) / q ≤ k := by rw [div_le_iff₀ hqr]; linarith
    have hb : (k : ℝ) < (ρ * w' i - c i) / q + ρ / q := by
      rw [← add_div, lt_div_iff₀ hqr]; linarith
    have hc1 : ⌈(ρ * w' i - c i) / q⌉ ≤ k := Int.ceil_le.2 ha
    have hle := Int.le_ceil ((ρ * w' i - c i) / q)
    have hc2 : ((k - ⌈(ρ * w' i - c i) / q⌉ : ℤ) : ℝ) ≤ ρ / q := by push_cast; linarith
    exact ⟨by linarith, Int.le_floor.2 hc2⟩
  have hinj : Set.InjOn (fun (v : ι → ℤ) (i : ι) =>
      (v i - c i) / (q : ℤ) - ⌈(ρ * w' i - c i) / q⌉)
      ↑((boxPts N S q c).filter fun v => ∀ i, ⌊(v i : ℝ) / ρ⌋ = w' i) := by
    intro v hv v' hv' he
    funext i
    have h1 := Int.mul_ediv_cancel' (hdiv v (Finset.mem_coe.1 hv) i)
    have h2 := Int.mul_ediv_cancel' (hdiv v' (Finset.mem_coe.1 hv') i)
    have h3 : (v i - c i) / (q : ℤ) = (v' i - c i) / (q : ℤ) := by
      have := congrFun he i
      simp only at this
      linarith
    rw [h3] at h1
    linarith
  have hcard := Finset.card_le_card_of_injOn _ hmaps hinj
  have hT : (Fintype.piFinset fun _ : ι => Finset.Icc (0 : ℤ) ⌊ρ / q⌋).card =
      (⌊ρ / q⌋ + 1).toNat ^ Fintype.card ι := by
    rw [Fintype.card_piFinset]
    simp
  rw [hT] at hcard
  have hfl0 : (0 : ℤ) ≤ ⌊ρ / q⌋ := Int.floor_nonneg.2 hL
  have hnat : (((⌊ρ / q⌋ + 1).toNat : ℕ) : ℝ) ≤ ρ / q + 1 := by
    have h1 : (((⌊ρ / q⌋ + 1).toNat : ℕ) : ℤ) = ⌊ρ / q⌋ + 1 := Int.toNat_of_nonneg (by linarith)
    have h2 : (((⌊ρ / q⌋ + 1).toNat : ℕ) : ℝ) = (⌊ρ / q⌋ : ℝ) + 1 := by
      have := congrArg (Int.cast : ℤ → ℝ) h1
      push_cast at this
      exact this
    rw [h2]
    linarith [Int.floor_le (ρ / q)]
  calc ((((boxPts N S q c).filter fun v => ∀ i, ⌊(v i : ℝ) / ρ⌋ = w' i).card : ℕ) : ℝ)
      ≤ (((⌊ρ / q⌋ + 1).toNat ^ Fintype.card ι : ℕ) : ℝ) := by exact_mod_cast hcard
    _ = (((⌊ρ / q⌋ + 1).toNat : ℕ) : ℝ) ^ Fintype.card ι := by push_cast; rfl
    _ ≤ (ρ / q + 1) ^ Fintype.card ι := pow_le_pow_left₀ (Nat.cast_nonneg _) hnat _

open Classical in
/-- **Class points of a convex set within `ρ` of its complement.** -/
theorem card_boxPts_near_compl_le {S : Set (ι → ℝ)} (hS : Convex ℝ S) {N : ℝ}
    (hN : ∀ x ∈ S, ∀ i, |x i| ≤ N) {ρ : ℝ} (hρ : 0 < ρ) (q : ℕ) (hq : 0 < q) (c : ι → ℤ) :
    ((((boxPts N S q c).filter fun v =>
        ∃ y : ι → ℝ, y ∉ S ∧ ∀ i, |(v i : ℝ) - y i| ≤ ρ).card : ℕ) : ℝ) ≤
      3 ^ Fintype.card ι * latErr ι (N / ρ) * (ρ / q + 1) ^ Fintype.card ι := by
  have hS' : Convex ℝ ((fun u : ι → ℝ => ρ • u) ⁻¹' S) :=
    hS.is_linear_preimage (IsLinearMap.isLinearMap_smul ρ)
  have hN' : ∀ u ∈ (fun u : ι → ℝ => ρ • u) ⁻¹' S, ∀ i, |u i| ≤ N / ρ := by
    intro u hu i
    have h : |(ρ • u) i| ≤ N := hN _ hu i
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hρ] at h
    rw [le_div_iff₀ hρ]; linarith
  obtain ⟨hfin, hcard⟩ := nearFrontier_finite_card hS' hN'
  have hsub : ((boxPts N S q c).filter fun v =>
        ∃ y : ι → ℝ, y ∉ S ∧ ∀ i, |(v i : ℝ) - y i| ≤ ρ) ⊆
      hfin.toFinset.biUnion fun w' =>
        (boxPts N S q c).filter fun v => ∀ i, ⌊(v i : ℝ) / ρ⌋ = w' i := by
    intro v hv
    obtain ⟨hvb, y, hy, hd⟩ := Finset.mem_filter.1 hv
    have hvS : (fun i => (v i : ℝ)) ∈ S := by
      have hvb' := hvb
      unfold boxPts at hvb'
      exact (Finset.mem_filter.1 hvb').2.1
    have hx : (fun i => (v i : ℝ) / ρ) ∈ (fun u : ι → ℝ => ρ • u) ⁻¹' S := by
      show ρ • (fun i => (v i : ℝ) / ρ) ∈ S
      have e : ρ • (fun i => (v i : ℝ) / ρ) = fun i => (v i : ℝ) := by
        funext i
        simp only [Pi.smul_apply, smul_eq_mul]
        field_simp
      rw [e]; exact hvS
    have hy' : (fun i => y i / ρ) ∉ (fun u : ι → ℝ => ρ • u) ⁻¹' S := by
      show ρ • (fun i => y i / ρ) ∉ S
      have e : ρ • (fun i => y i / ρ) = y := by
        funext i
        simp only [Pi.smul_apply, smul_eq_mul]
        field_simp
      rw [e]; exact hy
    have hclose : ∀ i, |(v i : ℝ) / ρ - y i / ρ| ≤ 1 := fun i => by
      rw [← sub_div, abs_div, abs_of_pos hρ, div_le_one hρ]; exact hd i
    have hnf := nearFrontier_of_close hx hy' hclose
    exact Finset.mem_biUnion.2 ⟨_, hfin.mem_toFinset.2 hnf,
      Finset.mem_filter.2 ⟨hvb, fun i => rfl⟩⟩
  have h1 : ((((boxPts N S q c).filter fun v =>
        ∃ y : ι → ℝ, y ∉ S ∧ ∀ i, |(v i : ℝ) - y i| ≤ ρ).card : ℕ) : ℝ) ≤
      ∑ w' ∈ hfin.toFinset,
        ((((boxPts N S q c).filter fun v => ∀ i, ⌊(v i : ℝ) / ρ⌋ = w' i).card : ℕ) : ℝ) := by
    have := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    exact_mod_cast this
  have h2 : ∑ w' ∈ hfin.toFinset,
        ((((boxPts N S q c).filter fun v => ∀ i, ⌊(v i : ℝ) / ρ⌋ = w' i).card : ℕ) : ℝ) ≤
      ∑ _w' ∈ hfin.toFinset, (ρ / q + 1) ^ Fintype.card ι :=
    Finset.sum_le_sum fun w' _ => card_boxPts_fiber_le N S hρ q hq c w'
  rw [Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card _ hfin] at h2
  have hpos : (0 : ℝ) ≤ (ρ / q + 1) ^ Fintype.card ι := by positivity
  calc _ ≤ _ := h1
    _ ≤ _ := h2
    _ ≤ 3 ^ Fintype.card ι * latErr ι (N / ρ) * (ρ / q + 1) ^ Fintype.card ι :=
        mul_le_mul_of_nonneg_right hcard hpos

end ManinKP.Kai
