module

public import Mathlib
public import Mathproof.Manin72Full.Kai.BoxAssemblyGeom
public import Mathproof.Manin72Full.Kai.BoxAssemblyZ

@[expose] public section

/-! # F18 (box PNT, Step B): the tiling estimate with all geometric terms evaluated

* `tiling_sum_le'`: `tiling_sum_le` with the frontier/exceptional count and volume replaced by
  given upper bounds.
* `near_arith`: `3^n · latErr(N/ρ) · (ρ+1)^n ≤ nearConst · N^n / M` for `ρ = C₃ N / M ≥ 1`.
* `sum_cells_le`: `Σ_k g k ≤ c' vol(S)` for disjoint measurable cells `D k ⊆ S` with
  `g k ≤ c' vol(D k)`.
* `box_sum_cells_bound`: **the geometric core of Step B.** If every polar cell
  `polarCell K M (winY j) (winY (j+1)) sg κ m` (windows from `Y₀ = t^n`) has cell-sum error
  `≤ E · winY j`, then
  `|Σ_{boxPts N S q c} Λ − δ(q,c) vol(S)| ≤ c₀ E M^(d+1) N^n + Cg (L+1) ((t+1) N^(n-1) + N^n / M)`.
  No logarithm appears here; the constants depend on `(K, a, β)` only.
-/

namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField NumberField.Units NumberField.InfinitePlace
  NumberField.mixedEmbedding Finset MeasureTheory Module
open NumberField.mixedEmbedding.fundamentalCone

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

open Classical in
/-- `tiling_sum_le` with the two exceptional terms bounded. -/
theorem tiling_sum_le' {S : Set (ι → ℝ)} (hSfin : volume S ≠ ⊤) (N : ℝ) (q : ℕ) (c : ι → ℤ)
    (f : (ι → ℤ) → ℝ) (hf0 : ∀ v, 0 ≤ f v) {L : ℝ} (hfL : ∀ v ∈ boxPts N S q c, f v ≤ L)
    {κ : Type*} (s : Finset κ) (D : κ → Set (ι → ℝ)) (hDm : ∀ k ∈ s, MeasurableSet (D k))
    (hdisj : ∀ k ∈ s, ∀ k' ∈ s, k ≠ k' → Disjoint (D k) (D k'))
    (Z : Set (ι → ℝ)) {ρ : ℝ}
    (hdiam : ∀ k ∈ s, ∀ x ∈ D k, ∀ y ∈ D k, ∀ i, |x i - y i| ≤ ρ)
    (hcov : S ⊆ Z ∪ ⋃ k ∈ s, D k)
    {m : ℝ} (hm : 0 ≤ m) (e : κ → ℝ)
    (hcell : ∀ k ∈ s, D k ⊆ S →
      |∑ v ∈ (boxPts N S q c).filter (fun v => (fun i => (v i : ℝ)) ∈ D k), f v -
        m * volume.real (D k)| ≤ e k)
    (hL : 0 ≤ L) {cZ cN vZ vN : ℝ}
    (hcZ : ((((boxPts N S q c).filter (fun v => (fun i => (v i : ℝ)) ∈ Z)).card : ℕ) : ℝ) ≤ cZ)
    (hcN : ((((boxPts N S q c).filter (fun v =>
        ∃ y : ι → ℝ, y ∉ S ∧ ∀ i, |(v i : ℝ) - y i| ≤ ρ)).card : ℕ) : ℝ) ≤ cN)
    (hvZ0 : 0 ≤ vZ) (hvN0 : 0 ≤ vN)
    (hvZ : volume {x : ι → ℝ | x ∈ S ∧ x ∈ Z} ≤ ENNReal.ofReal vZ)
    (hvN : volume {x : ι → ℝ | x ∈ S ∧ ∃ y : ι → ℝ, y ∉ S ∧ ∀ i, |x i - y i| ≤ ρ} ≤
      ENNReal.ofReal vN) :
    |∑ v ∈ boxPts N S q c, f v - m * volume.real S| ≤
      ∑ k ∈ s.filter (fun k => D k ⊆ S), e k + L * (cZ + cN) + m * (vZ + vN) := by
  have h := tiling_sum_le hSfin N q c f hf0 hfL s D hDm hdisj Z hdiam hcov hm e hcell
  refine h.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hL))
    (mul_le_mul_of_nonneg_left ?_ hm))
  · rw [Finset.filter_or]
    refine le_trans (Nat.cast_le.2 (Finset.card_union_le _ _)) ?_
    push_cast
    exact add_le_add hcZ hcN
  · have hsub : {x : ι → ℝ | x ∈ S ∧
          (x ∈ Z ∨ ∃ y : ι → ℝ, y ∉ S ∧ ∀ i, |x i - y i| ≤ ρ)} ⊆
        {x : ι → ℝ | x ∈ S ∧ x ∈ Z} ∪
          {x : ι → ℝ | x ∈ S ∧ ∃ y : ι → ℝ, y ∉ S ∧ ∀ i, |x i - y i| ≤ ρ} := by
      rintro x ⟨hx, h | h⟩
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
    refine ENNReal.toReal_le_of_le_ofReal (add_nonneg hvZ0 hvN0) ?_
    rw [ENNReal.ofReal_add hvZ0 hvN0]
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add hvZ hvN))

/-- The constant of the frontier terms. -/
noncomputable def nearConst (ι : Type*) [Fintype ι] (C₃ : ℝ) : ℝ :=
  3 ^ Fintype.card ι * (2 * (Fintype.card ι : ℝ) * (2 * (Fintype.card ι : ℝ) + 3)) *
    (2 / C₃ + 4) ^ (Fintype.card ι - 1) * (2 * C₃) ^ Fintype.card ι

lemma nearConst_nonneg {C₃ : ℝ} (hC₃ : 0 < C₃) : 0 ≤ nearConst ι C₃ := by
  unfold nearConst; positivity

/-- Frontier arithmetic: with `ρ = C₃ N / M ≥ 1`,
`3^n · latErr(N/ρ) · (ρ+1)^n ≤ nearConst · N^n / M`. -/
lemma near_arith (hn : 1 ≤ Fintype.card ι) {C₃ N Mr ρ : ℝ} (hC₃ : 0 < C₃) (hM : 1 ≤ Mr)
    (hN : 0 < N) (hρdef : ρ = C₃ * N / Mr) (hρ1 : 1 ≤ ρ) :
    3 ^ Fintype.card ι * latErr ι (N / ρ) * (ρ + 1) ^ Fintype.card ι ≤
      nearConst ι C₃ * (N ^ Fintype.card ι / Mr) := by
  have hMr : 0 < Mr := by linarith
  have hρ : 0 < ρ := by linarith
  have hNρ : N / ρ = Mr / C₃ := by
    rw [hρdef]; field_simp
  have hh : 2 * (N / ρ) + 4 ≤ (2 / C₃ + 4) * Mr := by
    rw [hNρ]
    have e : 2 * (Mr / C₃) = 2 / C₃ * Mr := by ring
    rw [add_mul, ← e]
    linarith
  have h1 : latErr ι (N / ρ) ≤ 2 * (Fintype.card ι : ℝ) * (2 * (Fintype.card ι : ℝ) + 3) *
      ((2 / C₃ + 4) * Mr) ^ (Fintype.card ι - 1) :=
    (latErr_le (by positivity)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh _) (by positivity))
  have h2 : (ρ + 1) ^ Fintype.card ι ≤ (2 * ρ) ^ Fintype.card ι :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have h3 : (2 * ρ) ^ Fintype.card ι =
      (2 * C₃) ^ Fintype.card ι * N ^ Fintype.card ι / Mr ^ Fintype.card ι := by
    rw [hρdef, show 2 * (C₃ * N / Mr) = (2 * C₃) * N / Mr by ring, div_pow, mul_pow]
  have hpow : Mr ^ (Fintype.card ι - 1) * Mr = Mr ^ Fintype.card ι := by
    rw [← pow_succ]
    congr 1
    omega
  have hX : Mr ^ (Fintype.card ι - 1) ≠ 0 := by positivity
  have hMr0 : Mr ≠ 0 := hMr.ne'
  calc 3 ^ Fintype.card ι * latErr ι (N / ρ) * (ρ + 1) ^ Fintype.card ι
      ≤ 3 ^ Fintype.card ι * (2 * (Fintype.card ι : ℝ) * (2 * (Fintype.card ι : ℝ) + 3) *
          ((2 / C₃ + 4) * Mr) ^ (Fintype.card ι - 1)) * (2 * ρ) ^ Fintype.card ι :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (by positivity)
          (by positivity)
    _ = nearConst ι C₃ * (N ^ Fintype.card ι / Mr) := by
        rw [h3, mul_pow, ← hpow]
        unfold nearConst
        field_simp

/-- Final arithmetic of the exceptional terms. -/
lemma final_arith {Czc Czv K₂ r gd L t P Y : ℝ} (hCzc : 0 ≤ Czc) (hCzv : 0 ≤ Czv) (hK₂ : 0 ≤ K₂)
    (hL : 0 ≤ L) (ht : 0 ≤ t) (hP0 : 0 ≤ P) (hY0 : 0 ≤ Y) (hgd0 : 0 ≤ gd) (hgd : gd ≤ r) :
    L * (Czc * (t + 1) * P + K₂ * Y) + gd * (Czv * t * P + K₂ * Y) ≤
      (Czc + K₂ + r * (Czv + K₂)) * (L + 1) * ((t + 1) * P + Y) := by
  have hr : 0 ≤ r := hgd0.trans hgd
  have hX0 : 0 ≤ (t + 1) * P := by positivity
  have a1 := mul_nonneg hCzc hY0
  have a2 := mul_nonneg hK₂ hX0
  have a3 := mul_nonneg hCzv hY0
  have a4 := mul_nonneg hCzv hP0
  have h1 : Czc * (t + 1) * P + K₂ * Y ≤ (Czc + K₂) * ((t + 1) * P + Y) := by nlinarith
  have h2 : Czv * t * P + K₂ * Y ≤ (Czv + K₂) * ((t + 1) * P + Y) := by nlinarith
  have h3 := mul_le_mul_of_nonneg_left h1 hL
  have h4 : gd * (Czv * t * P + K₂ * Y) ≤ r * ((Czv + K₂) * ((t + 1) * P + Y)) :=
    mul_le_mul hgd h2 (by positivity) hr
  have b1 : 0 ≤ (Czc + K₂) * ((t + 1) * P + Y) := by positivity
  have b2 : 0 ≤ r * (Czv + K₂) * L * ((t + 1) * P + Y) := by positivity
  nlinarith [h3, h4, b1, b2]

/-- Disjoint measurable cells inside `S`: `Σ g k ≤ c' vol(S)` when `g k ≤ c' vol(D k)`. -/
lemma sum_cells_le {S : Set (ι → ℝ)} (hSfin : volume S ≠ ⊤) {κ : Type*} (s : Finset κ)
    (D : κ → Set (ι → ℝ)) (g : κ → ℝ) {c' : ℝ} (hc' : 0 ≤ c')
    (hg : ∀ k ∈ s, g k ≤ c' * volume.real (D k)) (hDm : ∀ k ∈ s, MeasurableSet (D k))
    (hdisj : ∀ k ∈ s, ∀ k' ∈ s, k ≠ k' → Disjoint (D k) (D k')) (hDS : ∀ k ∈ s, D k ⊆ S) :
    ∑ k ∈ s, g k ≤ c' * volume.real S := by
  have hfin : ∀ k ∈ s, volume (D k) ≠ ⊤ := fun k hk =>
    ((measure_mono (hDS k hk)).trans_lt (lt_top_iff_ne_top.2 hSfin)).ne
  have hpd : (s : Set κ).PairwiseDisjoint D := fun k hk k' hk' hne => hdisj k hk k' hk' hne
  have hU : volume.real (⋃ k ∈ s, D k) = ∑ k ∈ s, volume.real (D k) :=
    measureReal_biUnion_finset hpd hDm hfin
  have hsub : (⋃ k ∈ s, D k) ⊆ S := Set.iUnion₂_subset hDS
  have hmono : volume.real (⋃ k ∈ s, D k) ≤ volume.real S := measureReal_mono hsub hSfin
  calc ∑ k ∈ s, g k ≤ ∑ k ∈ s, c' * volume.real (D k) := Finset.sum_le_sum hg
    _ = c' * ∑ k ∈ s, volume.real (D k) := by rw [Finset.mul_sum]
    _ ≤ c' * volume.real S := mul_le_mul_of_nonneg_left (hU ▸ hmono) hc'

open scoped Classical in
/-- **The geometric core of Step B.** -/
theorem box_sum_cells_bound {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) :
    ∃ c₀ C₃ Cg : ℝ, 0 < c₀ ∧ 0 < C₃ ∧ 0 ≤ Cg ∧ ∀ N : ℝ, 1 ≤ N → ∀ M : ℕ, polarConst K ≤ M →
      (M : ℝ) ≤ C₃ * N → ∀ t : ℝ, 1 ≤ t → t ≤ N → ∀ S : Set (ι → ℝ), Convex ℝ S →
      S ⊆ {v | ∀ i, |v i| ≤ N} → ∀ q : ℕ, 1 ≤ q → ∀ (c : ι → ℤ) (E L : ℝ), 0 ≤ E → 0 ≤ L →
      (∀ v ∈ boxPts N S q c, lam β v ≤ L) →
      (∀ (j : ℕ) (sg : {w : InfinitePlace K // IsReal w} → ℤˣ)
          (κ : {w : InfinitePlace K // IsComplex w} → ℤ) (m : Fin (rank K) → ℤ)
          (s : Finset (ι → ℤ)),
        (∀ v : ι → ℤ, v ∈ s ↔
          coordMap β (fun i => (v i : ℝ)) ∈ polarCell K M (winY (t ^ finrank ℚ K) M j)
              (winY (t ^ finrank ℚ K) M (j + 1)) sg κ m ∧ ∀ i, (q : ℤ) ∣ v i - c i) →
        |∑ v ∈ s, lam β v - genDensity β q c * volume.real (coordMap β ⁻¹'
            polarCell K M (winY (t ^ finrank ℚ K) M j) (winY (t ^ finrank ℚ K) M (j + 1))
              sg κ m)| ≤ E * winY (t ^ finrank ℚ K) M j) →
      |∑ v ∈ boxPts N S q c, lam β v - genDensity β q c * volume.real S| ≤
        c₀ * E * (M : ℝ) ^ (nrComplexPlaces K + rank K + 1) * N ^ Fintype.card ι +
          Cg * (L + 1) * ((t + 1) * N ^ (Fintype.card ι - 1) + N ^ Fintype.card ι / M) := by
  obtain ⟨C₃, hC₃, hdiam⟩ := coord_diam_le ha β
  obtain ⟨Czv, hCzv, hZvol⟩ := smallNorm_volume_le ha β
  obtain ⟨Czc, hCzc, hZcard⟩ := smallNorm_card_le ha β
  have hres := dedekindZeta_residue_pos K
  have hV : 0 < (volume (normLeOne K)).toReal := by
    rw [volume_real_normLeOne]
    have := regulator_pos K
    positivity
  have hcov := covolA_pos ha
  have hn1 : 1 ≤ Fintype.card ι := by
    rw [BoxAsm.card_eq_finrank ha β]
    exact Module.finrank_pos
  have hK₂ : 0 ≤ nearConst ι C₃ := nearConst_nonneg hC₃
  have hr : 0 ≤ (dedekindZeta_residue K)⁻¹ := by positivity
  refine ⟨covolA a * 2 ^ nrRealPlaces K * 2 ^ Fintype.card ι / (volume (normLeOne K)).toReal,
    C₃, Czc + nearConst ι C₃ + (dedekindZeta_residue K)⁻¹ * (Czv + nearConst ι C₃),
    by positivity, hC₃, by positivity, ?_⟩
  intro N hN M hM hMN t ht htN S hS hSN q hq c E L hE hL hLam hcell
  set Y₀ : ℝ := t ^ finrank ℚ K with hY₀def
  have ht0 : 0 < t := by linarith
  have hY₀ : 0 < Y₀ := by positivity
  have hN0 : (0 : ℝ) ≤ N := by linarith
  have hNpos : (0 : ℝ) < N := by linarith
  have hpc : 1 ≤ polarConst K := (one_le_polarB K).trans (polarB_le_polarConst K)
  have hMr1 : (1 : ℝ) ≤ M := hpc.trans hM
  have hMr : (0 : ℝ) < M := by linarith
  have hMpos : 0 < M := by exact_mod_cast hMr
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  set ρ : ℝ := C₃ * N / M with hρ
  have hρ1 : 1 ≤ ρ := by rw [hρ, le_div_iff₀ hMr]; linarith
  have hρpos : 0 < ρ := by linarith
  have hbox : ∀ x ∈ S, ∀ i, |x i| ≤ N := fun x hx => hSN hx
  obtain ⟨s, hs1, hs2⟩ := exists_cell_finset ha β hN0 hMpos hY₀
  have hSsub : S ⊆ Set.Icc (fun _ : ι => -N) (fun _ : ι => N) := fun x hx =>
    ⟨fun i => (abs_le.1 (hbox x hx i)).1, fun i => (abs_le.1 (hbox x hx i)).2⟩
  have hIcc : volume (Set.Icc (fun _ : ι => -N) (fun _ : ι => N)) ≠ ⊤ :=
    (isCompact_Icc.measure_lt_top).ne
  have hSfin : volume S ≠ ⊤ := ((measure_mono hSsub).trans_lt (lt_top_iff_ne_top.2 hIcc)).ne
  have hSvol : volume.real S ≤ (2 * N) ^ Fintype.card ι := by
    have h1 : volume.real S ≤ volume.real (Set.Icc (fun _ : ι => -N) (fun _ : ι => N)) :=
      measureReal_mono hSsub hIcc
    have h2 : volume.real (Set.Icc (fun _ : ι => -N) (fun _ : ι => N)) =
        (2 * N) ^ Fintype.card ι := by
      rw [measureReal_def, Real.volume_Icc_pi_toReal (fun i => by show -N ≤ N; linarith)]
      simp only [sub_neg_eq_add, Finset.prod_const, Finset.card_univ]
      rw [two_mul]
    exact h1.trans h2.le
  -- frontier arithmetic
  have hnear := near_arith hn1 hC₃ hMr1 hNpos hρ hρ1
  have hlat0 : 0 ≤ 3 ^ Fintype.card ι * latErr ι (N / ρ) :=
    mul_nonneg (by positivity) (latErr_nonneg _)
  set P : ℝ := N ^ (Fintype.card ι - 1) with hP
  have hP0 : 0 ≤ P := by positivity
  set Y : ℝ := N ^ Fintype.card ι / M with hY
  have hY0 : 0 ≤ Y := by positivity
  refine (tiling_sum_le' hSfin N q c (lam β) (fun v => vonMangoldtA_nonneg _ _) hLam s
    (fun k => coordMap β ⁻¹' cellOf K M Y₀ k)
    (fun k _ => measurableSet_preimage_polarCell β M _ _ _ _ _)
    (fun k hk k' hk' hne =>
      (cellOf_disjoint hMpos hY₀ (hs1 k hk).1 (hs1 k' hk').1 hne).preimage _)
    {x : ι → ℝ | mixedEmbedding.norm (coordMap β x) ≤ Y₀} (ρ := ρ) ?_ ?_
    (genDensity_nonneg β q c) (fun k => E * winY Y₀ M k.1) ?_ hL
    (cZ := Czc * (t + 1) * P) (cN := nearConst ι C₃ * Y) (vZ := Czv * t * P)
    (vN := nearConst ι C₃ * Y) ?_ ?_ (by positivity) (by positivity) ?_ ?_).trans ?_
  · -- diameter
    intro k hk x hx y hy i
    obtain ⟨y₀, hy₀b, hy₀c⟩ := (hs1 k hk).2
    exact hdiam M hM _ _ (lt_of_lt_of_le hY₀ (le_winY hY₀ M k.1)) (winY_succ Y₀ M k.1).le _ _ _
      N hN0 y₀ hy₀c hy₀b x hx y hy i
  · -- cover
    intro x hx
    by_cases h : mixedEmbedding.norm (coordMap β x) ≤ Y₀
    · exact Or.inl h
    · obtain ⟨k, hk, hmem⟩ := hs2 x (hbox x hx) (not_le.1 h)
      exact Or.inr (Set.mem_iUnion₂.2 ⟨k, hk, hmem⟩)
  · -- cells
    intro k hk hkS
    exact hcell k.1 k.2.1 k.2.2.1 k.2.2.2 _ (fun v => mem_boxPts_filter_iff hSN hkS q c v)
  · -- small-norm count
    refine le_trans (Nat.cast_le.2 (Finset.card_le_card ?_)) (hZcard N t hN ht0 htN S hS hSN q hq c)
    intro v hv
    simp only [Finset.mem_filter] at hv ⊢
    exact hv
  · -- frontier count
    refine (card_boxPts_near_compl_le hS hbox hρpos q (by omega) c).trans ?_
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) hlat0) hnear
    have : ρ / q ≤ ρ := div_le_self hρpos.le hqr
    linarith
  · -- small-norm volume
    exact hZvol N t hN ht0 htN S hSN
  · -- frontier volume
    refine (volume_near_compl_le hS hbox hρpos).trans (ENNReal.ofReal_le_ofReal ?_)
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρpos.le ?_ _) hlat0) hnear
    linarith
  · -- final arithmetic
    have hgd := genDensity_le β q c
    have hgd0 := genDensity_nonneg β q c
    -- the cell term
    have hA1 : ∑ k ∈ s.filter (fun k => coordMap β ⁻¹' cellOf K M Y₀ k ⊆ S), E * winY Y₀ M k.1 ≤
        covolA a * 2 ^ nrRealPlaces K * 2 ^ Fintype.card ι / (volume (normLeOne K)).toReal * E *
          (M : ℝ) ^ (nrComplexPlaces K + rank K + 1) * N ^ Fintype.card ι := by
      refine (sum_cells_le hSfin _ (fun k => coordMap β ⁻¹' cellOf K M Y₀ k)
        (fun k => E * winY Y₀ M k.1)
        (c' := E * (covolA a * 2 ^ nrRealPlaces K * (M : ℝ) ^ (nrComplexPlaces K + rank K + 1) /
          (volume (normLeOne K)).toReal)) (by positivity) ?_ ?_ ?_ ?_).trans ?_
      · intro k hk
        have hvol := volume_real_preimage_polarCell ha β hMpos
          (lt_of_lt_of_le hY₀ (le_winY hY₀ M k.1)).le
          (winY_mono (M := M) hY₀ (Nat.le_succ k.1)) k.2.1 k.2.2.1 k.2.2.2
        have hk' : volume.real (coordMap β ⁻¹' cellOf K M Y₀ k) =
            (winY Y₀ M (k.1 + 1) - winY Y₀ M k.1) * (volume (normLeOne K)).toReal /
              (2 ^ nrRealPlaces K * (M : ℝ) ^ (nrComplexPlaces K + rank K)) / covolA a := hvol
        rw [hk', winY_succ]
        refine le_of_eq ?_
        rw [pow_succ]
        field_simp
        ring
      · intro k hk
        exact measurableSet_preimage_polarCell β M _ _ _ _ _
      · intro k hk k' hk' hne
        exact (cellOf_disjoint hMpos hY₀ (hs1 k (Finset.mem_filter.1 hk).1).1
          (hs1 k' (Finset.mem_filter.1 hk').1).1 hne).preimage _
      · intro k hk
        exact (Finset.mem_filter.1 hk).2
      · have hc'' : 0 ≤ E * (covolA a * 2 ^ nrRealPlaces K *
            (M : ℝ) ^ (nrComplexPlaces K + rank K + 1) / (volume (normLeOne K)).toReal) := by
          positivity
        refine (mul_le_mul_of_nonneg_left hSvol hc'').trans (le_of_eq ?_)
        rw [mul_pow]
        ring
    exact le_trans (le_of_eq (add_assoc _ _ _))
      (add_le_add hA1 (final_arith hCzc hCzv hK₂ hL ht0.le hP0 hY0 hgd0 hgd))

end ManinKP.Kai
