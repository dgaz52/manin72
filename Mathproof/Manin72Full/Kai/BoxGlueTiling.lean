module

public import Mathproof.Manin72Full.Kai.BoxGlueFrontier

@[expose] public section

/-! # F10: abstract tiling of a convex set by small cells

* `volume_near_compl_le`: the volume analogue of `card_boxPts_near_compl_le`.
* `tiling_sum_le`: if `S` is covered by an exceptional set `Z` and pairwise disjoint measurable
  cells `D_k` of sup-diameter `≤ ρ`, and the sum of `f ≥ 0` over the class points of each cell
  inside `S` is `m · vol(D_k)` up to `e_k`, then the sum of `f` over `boxPts N S q c` is
  `m · vol(S)` up to `Σ e_k + L · #(bad points) + m · vol(bad region)`; bad = in `Z` or within
  `ρ` of the complement of `S`.
-/

namespace ManinKP.Kai

open MeasureTheory Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Volume of a convex set within `ρ` of its complement.** -/
theorem volume_near_compl_le {S : Set (ι → ℝ)} (hS : Convex ℝ S) {N : ℝ}
    (hN : ∀ x ∈ S, ∀ i, |x i| ≤ N) {ρ : ℝ} (hρ : 0 < ρ) :
    volume {x : ι → ℝ | x ∈ S ∧ ∃ y : ι → ℝ, y ∉ S ∧ ∀ i, |x i - y i| ≤ ρ} ≤
      ENNReal.ofReal (3 ^ Fintype.card ι * latErr ι (N / ρ) * ρ ^ Fintype.card ι) := by
  classical
  have hS' : Convex ℝ ((fun u : ι → ℝ => ρ • u) ⁻¹' S) :=
    hS.is_linear_preimage (IsLinearMap.isLinearMap_smul ρ)
  have hN' : ∀ u ∈ (fun u : ι → ℝ => ρ • u) ⁻¹' S, ∀ i, |u i| ≤ N / ρ := by
    intro u hu i
    have h : |(ρ • u) i| ≤ N := hN _ hu i
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hρ] at h
    rw [le_div_iff₀ hρ]; linarith
  obtain ⟨hfin, hcard⟩ := nearFrontier_finite_card hS' hN'
  have hsub : {x : ι → ℝ | x ∈ S ∧ ∃ y : ι → ℝ, y ∉ S ∧ ∀ i, |x i - y i| ≤ ρ} ⊆
      ⋃ w' ∈ hfin.toFinset,
        Set.Icc (fun i => ρ * (w' i : ℝ)) (fun i => ρ * ((w' i : ℝ) + 1)) := by
    rintro x ⟨hxS, y, hy, hd⟩
    have hx : (fun i => x i / ρ) ∈ (fun u : ι → ℝ => ρ • u) ⁻¹' S := by
      show ρ • (fun i => x i / ρ) ∈ S
      have e : ρ • (fun i => x i / ρ) = x := by
        funext i
        simp only [Pi.smul_apply, smul_eq_mul]
        field_simp
      rw [e]; exact hxS
    have hy' : (fun i => y i / ρ) ∉ (fun u : ι → ℝ => ρ • u) ⁻¹' S := by
      show ρ • (fun i => y i / ρ) ∉ S
      have e : ρ • (fun i => y i / ρ) = y := by
        funext i
        simp only [Pi.smul_apply, smul_eq_mul]
        field_simp
      rw [e]; exact hy
    have hclose : ∀ i, |x i / ρ - y i / ρ| ≤ 1 := fun i => by
      rw [← sub_div, abs_div, abs_of_pos hρ, div_le_one hρ]; exact hd i
    have hnf := nearFrontier_of_close hx hy' hclose
    refine Set.mem_iUnion₂.2 ⟨_, hfin.mem_toFinset.2 hnf, ?_⟩
    rw [Set.mem_Icc, Pi.le_def, Pi.le_def]
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have h := Int.floor_le (x i / ρ)
      rw [le_div_iff₀ hρ] at h
      show ρ * ((⌊x i / ρ⌋ : ℤ) : ℝ) ≤ x i
      linarith
    · have h := (Int.lt_floor_add_one (x i / ρ)).le
      rw [div_le_iff₀ hρ] at h
      show x i ≤ ρ * (((⌊x i / ρ⌋ : ℤ) : ℝ) + 1)
      linarith
  have hbox : ∀ w' : ι → ℤ,
      volume (Set.Icc (fun i => ρ * (w' i : ℝ)) (fun i => ρ * ((w' i : ℝ) + 1))) =
        ENNReal.ofReal (ρ ^ Fintype.card ι) := by
    intro w'
    rw [Real.volume_Icc_pi]
    have h : ∀ i : ι, ENNReal.ofReal (ρ * ((w' i : ℝ) + 1) - ρ * (w' i : ℝ)) =
        ENNReal.ofReal ρ := fun i => by congr 1; ring
    rw [Finset.prod_congr rfl fun i _ => h i, Finset.prod_const, Finset.card_univ,
      ENNReal.ofReal_pow hρ.le]
  calc volume {x : ι → ℝ | x ∈ S ∧ ∃ y : ι → ℝ, y ∉ S ∧ ∀ i, |x i - y i| ≤ ρ}
      ≤ volume (⋃ w' ∈ hfin.toFinset,
          Set.Icc (fun i => ρ * (w' i : ℝ)) (fun i => ρ * ((w' i : ℝ) + 1))) :=
        measure_mono hsub
    _ ≤ ∑ w' ∈ hfin.toFinset,
          volume (Set.Icc (fun i => ρ * (w' i : ℝ)) (fun i => ρ * ((w' i : ℝ) + 1))) :=
        measure_biUnion_finset_le _ _
    _ = ENNReal.ofReal ((({w' : ι → ℤ | NearFrontier ((fun u : ι → ℝ => ρ • u) ⁻¹' S) w'}.ncard
          : ℕ) : ℝ) * ρ ^ Fintype.card ι) := by
        rw [Finset.sum_congr rfl fun w' _ => hbox w', Finset.sum_const, nsmul_eq_mul,
          ← Set.ncard_eq_toFinset_card _ hfin, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (3 ^ Fintype.card ι * latErr ι (N / ρ) * ρ ^ Fintype.card ι) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard (by positivity))

open Classical in
/-- **Abstract tiling.** -/
theorem tiling_sum_le {S : Set (ι → ℝ)} (hSfin : volume S ≠ ⊤) (N : ℝ) (q : ℕ) (c : ι → ℤ)
    (f : (ι → ℤ) → ℝ) (hf0 : ∀ v, 0 ≤ f v) {L : ℝ} (hfL : ∀ v ∈ boxPts N S q c, f v ≤ L)
    {κ : Type*} (s : Finset κ) (D : κ → Set (ι → ℝ)) (hDm : ∀ k ∈ s, MeasurableSet (D k))
    (hdisj : ∀ k ∈ s, ∀ k' ∈ s, k ≠ k' → Disjoint (D k) (D k'))
    (Z : Set (ι → ℝ)) {ρ : ℝ}
    (hdiam : ∀ k ∈ s, ∀ x ∈ D k, ∀ y ∈ D k, ∀ i, |x i - y i| ≤ ρ)
    (hcov : S ⊆ Z ∪ ⋃ k ∈ s, D k)
    {m : ℝ} (hm : 0 ≤ m) (e : κ → ℝ)
    (hcell : ∀ k ∈ s, D k ⊆ S →
      |∑ v ∈ (boxPts N S q c).filter (fun v => (fun i => (v i : ℝ)) ∈ D k), f v -
        m * volume.real (D k)| ≤ e k) :
    |∑ v ∈ boxPts N S q c, f v - m * volume.real S| ≤
      ∑ k ∈ s.filter (fun k => D k ⊆ S), e k +
      L * (((boxPts N S q c).filter (fun v => (fun i => (v i : ℝ)) ∈ Z ∨
          ∃ y : ι → ℝ, y ∉ S ∧ ∀ i, |(v i : ℝ) - y i| ≤ ρ)).card : ℝ) +
      m * (volume {x : ι → ℝ | x ∈ S ∧
          (x ∈ Z ∨ ∃ y : ι → ℝ, y ∉ S ∧ ∀ i, |x i - y i| ≤ ρ)}).toReal := by
  set G := boxPts N S q c with hG
  set s' := s.filter (fun k => D k ⊆ S) with hs'
  set Bd : Set (ι → ℝ) := {x : ι → ℝ | x ∈ S ∧
          (x ∈ Z ∨ ∃ y : ι → ℝ, y ∉ S ∧ ∀ i, |x i - y i| ≤ ρ)} with hBd
  have hGS : ∀ v ∈ G, (fun i => (v i : ℝ)) ∈ S := by
    intro v hv
    rw [hG] at hv
    unfold boxPts at hv
    exact (Finset.mem_filter.1 hv).2.1
  have key : ∀ x ∈ S, (x ∈ Z ∨ ∃ y : ι → ℝ, y ∉ S ∧ ∀ i, |x i - y i| ≤ ρ) ∨
      ∃ k ∈ s', x ∈ D k := by
    intro x hx
    rcases hcov hx with hz | hU
    · exact Or.inl (Or.inl hz)
    · obtain ⟨k, hk, hxk⟩ := Set.mem_iUnion₂.1 hU
      by_cases hkS : D k ⊆ S
      · exact Or.inr ⟨k, Finset.mem_filter.2 ⟨hk, hkS⟩, hxk⟩
      · obtain ⟨y, hyk, hyS⟩ := Set.not_subset.1 hkS
        exact Or.inl (Or.inr ⟨y, hyS, hdiam k hk x hxk y hyk⟩)
  have hs's : ∀ k ∈ s', k ∈ s ∧ D k ⊆ S := fun k hk => Finset.mem_filter.1 hk
  -- the cell sums
  have hinner : ∀ v ∈ G, 0 ≤ f v - ∑ k ∈ s', (if (fun i => (v i : ℝ)) ∈ D k then f v else 0) ∧
      f v - ∑ k ∈ s', (if (fun i => (v i : ℝ)) ∈ D k then f v else 0) ≤
        (if ((fun i => (v i : ℝ)) ∈ Z ∨
          ∃ y : ι → ℝ, y ∉ S ∧ ∀ i, |(v i : ℝ) - y i| ≤ ρ) then L else 0) := by
    intro v hv
    by_cases hex : ∃ k ∈ s', (fun i => (v i : ℝ)) ∈ D k
    · obtain ⟨k, hk, hvk⟩ := hex
      have hsum : ∑ k' ∈ s', (if (fun i => (v i : ℝ)) ∈ D k' then f v else 0) = f v := by
        rw [Finset.sum_eq_single k]
        · rw [if_pos hvk]
        · intro k' hk' hne
          rw [if_neg]
          intro hvk'
          exact Set.disjoint_left.1 (hdisj k' (hs's k' hk').1 k (hs's k hk).1 hne) hvk' hvk
        · intro h; exact absurd hk h
      rw [hsum, sub_self]
      refine ⟨le_refl _, ?_⟩
      split_ifs
      · exact (hf0 v).trans (hfL v hv)
      · exact le_refl _
    · have hsum : ∑ k' ∈ s', (if (fun i => (v i : ℝ)) ∈ D k' then f v else 0) = 0 :=
        Finset.sum_eq_zero fun k' hk' => if_neg fun h => hex ⟨k', hk', h⟩
      rw [hsum, sub_zero]
      refine ⟨hf0 v, ?_⟩
      rcases key _ (hGS v hv) with hb | hc
      · rw [if_pos hb]; exact hfL v hv
      · exact absurd hc hex
  have hA : ∑ k ∈ s', ∑ v ∈ G.filter (fun v => (fun i => (v i : ℝ)) ∈ D k), f v =
      ∑ v ∈ G, ∑ k ∈ s', (if (fun i => (v i : ℝ)) ∈ D k then f v else 0) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_filter _ _
  have hA1 : 0 ≤ ∑ v ∈ G, f v -
      ∑ k ∈ s', ∑ v ∈ G.filter (fun v => (fun i => (v i : ℝ)) ∈ D k), f v := by
    rw [hA, ← Finset.sum_sub_distrib]
    exact Finset.sum_nonneg fun v hv => (hinner v hv).1
  have hA2 : ∑ v ∈ G, f v -
      ∑ k ∈ s', ∑ v ∈ G.filter (fun v => (fun i => (v i : ℝ)) ∈ D k), f v ≤
      L * ((G.filter (fun v => (fun i => (v i : ℝ)) ∈ Z ∨
          ∃ y : ι → ℝ, y ∉ S ∧ ∀ i, |(v i : ℝ) - y i| ≤ ρ)).card : ℝ) := by
    rw [hA, ← Finset.sum_sub_distrib]
    refine (Finset.sum_le_sum fun v hv => (hinner v hv).2).trans (le_of_eq ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- the volumes
  have hDfin : ∀ k ∈ s', volume (D k) ≠ ⊤ := fun k hk =>
    ne_top_of_le_ne_top hSfin (measure_mono (hs's k hk).2)
  have hUvol : volume (⋃ k ∈ s', D k) = ∑ k ∈ s', volume (D k) :=
    measure_biUnion_finset
      (fun k hk k' hk' hne => hdisj k (hs's k hk).1 k' (hs's k' hk').1 hne)
      (fun k hk => hDm k (hs's k hk).1)
  have hUS : (⋃ k ∈ s', D k) ⊆ S := Set.iUnion₂_subset fun k hk => (hs's k hk).2
  have hsumreal : ∑ k ∈ s', volume.real (D k) = (volume (⋃ k ∈ s', D k)).toReal := by
    rw [hUvol, ENNReal.toReal_sum hDfin]
    rfl
  have hV1 : ∑ k ∈ s', volume.real (D k) ≤ volume.real S := by
    rw [hsumreal]
    exact ENNReal.toReal_mono hSfin (measure_mono hUS)
  have hBdfin : volume Bd ≠ ⊤ :=
    ne_top_of_le_ne_top hSfin (measure_mono fun x hx => hx.1)
  have hV2 : volume.real S ≤ ∑ k ∈ s', volume.real (D k) + (volume Bd).toReal := by
    rw [hsumreal]
    have hsub : S ⊆ (⋃ k ∈ s', D k) ∪ Bd := by
      intro x hx
      rcases key x hx with hb | ⟨k, hk, hxk⟩
      · exact Or.inr ⟨hx, hb⟩
      · exact Or.inl (Set.mem_iUnion₂.2 ⟨k, hk, hxk⟩)
    have h1 : volume S ≤ volume (⋃ k ∈ s', D k) + volume Bd :=
      (measure_mono hsub).trans (measure_union_le _ _)
    have hUfin : volume (⋃ k ∈ s', D k) ≠ ⊤ := ne_top_of_le_ne_top hSfin (measure_mono hUS)
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hUfin, hBdfin⟩) h1
    rw [ENNReal.toReal_add hUfin hBdfin] at h2
    exact h2
  have hE : |∑ k ∈ s', ∑ v ∈ G.filter (fun v => (fun i => (v i : ℝ)) ∈ D k), f v -
      m * ∑ k ∈ s', volume.real (D k)| ≤ ∑ k ∈ s', e k := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun k hk => hcell k (hs's k hk).1 (hs's k hk).2)
  have hE' := abs_le.1 hE
  have hm1 : 0 ≤ m * (volume.real S - ∑ k ∈ s', volume.real (D k)) :=
    mul_nonneg hm (by linarith)
  have hm2 : m * (volume.real S - ∑ k ∈ s', volume.real (D k)) ≤ m * (volume Bd).toReal :=
    mul_le_mul_of_nonneg_left (by linarith) hm
  have hm3 : 0 ≤ m * (volume Bd).toReal := mul_nonneg hm ENNReal.toReal_nonneg
  rw [mul_sub] at hm1 hm2
  have hL0 : 0 ≤ L * ((G.filter (fun v => (fun i => (v i : ℝ)) ∈ Z ∨
          ∃ y : ι → ℝ, y ∉ S ∧ ∀ i, |(v i : ℝ) - y i| ≤ ρ)).card : ℝ) := le_trans hA1 hA2
  exact abs_le.2 ⟨by linarith [hE'.1], by linarith [hE'.2]⟩

end ManinKP.Kai
