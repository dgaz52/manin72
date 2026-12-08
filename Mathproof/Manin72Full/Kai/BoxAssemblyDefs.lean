module

public import Mathlib
public import Mathproof.Manin72Full.Kai.BoxGlueTiling
public import Mathproof.Manin72Full.Kai.BoxGlueDiam
public import Mathproof.Manin72Full.Kai.BoxGlueVolume
public import Mathproof.Manin72Full.Kai.BoxMainVolume
public import Mathproof.Manin72Full.Kai.BoxMainHecke

@[expose] public section

/-! # F18 (box PNT, Step B): definitions and coordinate lemmas for the assembly

* `genDensity β q c`: the density `[c generates a/qa] · res⁻¹ / #genGrid β q` of `mainTerm_eq_genGrid`.
* `CellSumError`: the per-cell estimate (Step A, lane F17) as a `Prop`. It is a hypothesis of the
  assembly, never an axiom.
* `coordLin`, `coordMap_bijective`, `exists_coordMap_bounds`: `coordMap β` is a linear isomorphism,
  with Lipschitz and anti-Lipschitz constants.
* `volume_real_preimage_polarCell`: the volume of a cell in `β`-coordinates.
* `mem_boxPts_filter_iff`: the class points of a cell inside `S`, in `boxPts` form.
* `coord_diam_le`: the coordinate diameter of a cell meeting the box `[-N,N]^ι` is `≤ C N / M`.
-/

namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField NumberField.Units NumberField.InfinitePlace
  NumberField.mixedEmbedding Finset MeasureTheory Module
open NumberField.mixedEmbedding.fundamentalCone

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

open Classical in
/-- The class density in the normalisation of `genAvg` (`mainTerm_eq_genGrid`). -/
noncomputable def genDensity {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) (c : ι → ℤ) : ℝ :=
  if Ideal.span {pt β c} ⊔ Ideal.span {(q : 𝓞 K)} * a = a then
    (dedekindZeta_residue K)⁻¹ / ((genGrid β q).card : ℝ)
  else 0

lemma genDensity_nonneg {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) (c : ι → ℤ) :
    0 ≤ genDensity β q c := by
  unfold genDensity
  have hres := dedekindZeta_residue_pos K
  split_ifs
  · positivity
  · exact le_refl _

lemma genDensity_le {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) (c : ι → ℤ) :
    genDensity β q c ≤ (dedekindZeta_residue K)⁻¹ := by
  unfold genDensity
  have hres := dedekindZeta_residue_pos K
  have hinv : 0 ≤ (dedekindZeta_residue K)⁻¹ := by positivity
  split_ifs
  · rcases Nat.eq_zero_or_pos (genGrid β q).card with h0 | h0
    · rw [h0, Nat.cast_zero, div_zero]; exact hinv
    · exact div_le_self hinv (by exact_mod_cast h0)
  · exact hinv

open Classical in
/-- **The per-cell estimate (Step A).** For a polar cell `D = polarCell K M Y₁ Y₂ sg κ m` with
`Y₁ ≤ Y₂ ≤ 2 Y₁`, `q, M ≤ (log Y₁)^B`:
`|Σ_{v ≡ c (q), coordMap β v ∈ D} Λ^a(v) − δ(q,c) · vol_β(D)| ≤ C Y₁ (log Y₁)^{-A}`,
where `vol_β` is the volume in `β`-coordinates. The sum is over ALL lattice points of the cell in
the class (`s` is any finset with that membership). -/
def CellSumError : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (a : Ideal (𝓞 K)), a ≠ ⊥ → ∀ (β : Basis ι ℤ a), ∀ A B : ℝ, 1 < A → 0 < B →
    ∃ C X₀ : ℝ, ∀ Y₁ : ℝ, X₀ ≤ Y₁ → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log Y₁ ^ B →
      ∀ M : ℕ, 1 ≤ M → (M : ℝ) ≤ Real.log Y₁ ^ B → ∀ Y₂ : ℝ, Y₁ ≤ Y₂ → Y₂ ≤ 2 * Y₁ →
      ∀ (c : ι → ℤ) (sg : {w : InfinitePlace K // IsReal w} → ℤˣ)
        (κ : {w : InfinitePlace K // IsComplex w} → ℤ) (m : Fin (rank K) → ℤ)
        (s : Finset (ι → ℤ)),
        (∀ v : ι → ℤ, v ∈ s ↔
          coordMap β (fun i => (v i : ℝ)) ∈ polarCell K M Y₁ Y₂ sg κ m ∧
            ∀ i, (q : ℤ) ∣ v i - c i) →
        |∑ v ∈ s, lam β v -
            genDensity β q c * volume.real (coordMap β ⁻¹' polarCell K M Y₁ Y₂ sg κ m)| ≤
          C * Y₁ * Real.log Y₁ ^ (-A)

/-- `coordMap β` as a linear map. -/
noncomputable def coordLin {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) :
    (ι → ℝ) →ₗ[ℝ] mixedSpace K where
  toFun := coordMap β
  map_add' x y := by
    unfold coordMap
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r x := by
    unfold coordMap
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum]

lemma coordLin_apply {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (y : ι → ℝ) :
    coordLin β y = coordMap β y := rfl

lemma coordMap_sub {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (x y : ι → ℝ) :
    coordMap β (x - y) = coordMap β x - coordMap β y := (coordLin β).map_sub x y

lemma continuous_coordMap {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) : Continuous (coordMap β) :=
  LinearMap.continuous_of_finiteDimensional (coordLin β)

open scoped Classical in
/-- `coordMap β` is a bijection `ℝ^ι → K_ℝ`. -/
theorem coordMap_bijective {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) :
    Function.Bijective (coordMap β) := by
  classical
  set I : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ :=
    FractionalIdeal.mk0 K ⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩ with hI
  let b : Basis ι ℤ (mixedEmbedding.idealLattice K I) := β.map (idealLatticeEquiv a ha)
  have h : coordMap β =
      fun y => (b.ofZLatticeBasis ℝ (mixedEmbedding.idealLattice K I)).equivFun.symm y := by
    funext y
    rw [Basis.equivFun_symm_apply]
    unfold coordMap
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Basis.ofZLatticeBasis_apply]
    rfl
  rw [h]
  exact (b.ofZLatticeBasis ℝ (mixedEmbedding.idealLattice K I)).equivFun.symm.bijective

open scoped Classical in
/-- Lipschitz and anti-Lipschitz constants of `coordMap β`. -/
theorem exists_coordMap_bounds {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ (∀ y : ι → ℝ, ‖coordMap β y‖ ≤ C₁ * ‖y‖) ∧
      ∀ y : ι → ℝ, ‖y‖ ≤ C₂ * ‖coordMap β y‖ := by
  have hker : LinearMap.ker (coordLin β) = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    exact (coordMap_bijective ha β).1
  obtain ⟨C₂, hC₂, hanti⟩ := (coordLin β).exists_antilipschitzWith hker
  refine ⟨‖LinearMap.toContinuousLinearMap (coordLin β)‖ + 1, C₂, by positivity,
    by exact_mod_cast hC₂, fun y => ?_, fun y => ?_⟩
  · have h := (LinearMap.toContinuousLinearMap (coordLin β)).le_opNorm y
    have h' : ‖coordMap β y‖ ≤ ‖LinearMap.toContinuousLinearMap (coordLin β)‖ * ‖y‖ := h
    nlinarith [norm_nonneg y]
  · have h := hanti.le_mul_dist y 0
    rw [dist_zero_right] at h
    have h0 : (coordLin β) 0 = 0 := map_zero _
    rw [h0, dist_zero_right] at h
    exact h

lemma measurableSet_preimage_polarCell {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (M : ℕ) (Y₁ Y₂ : ℝ)
    (sg : {w : InfinitePlace K // IsReal w} → ℤˣ)
    (κ : {w : InfinitePlace K // IsComplex w} → ℤ) (m : Fin (rank K) → ℤ) :
    MeasurableSet (coordMap β ⁻¹' polarCell K M Y₁ Y₂ sg κ m) :=
  (measurableSet_polarCell M Y₁ Y₂ sg κ m).preimage (continuous_coordMap β).measurable

/-- The covolume of `a` in the mixed space. -/
noncomputable def covolA (a : Ideal (𝓞 K)) : ℝ :=
  (Ideal.absNorm a : ℝ) * (2⁻¹) ^ nrComplexPlaces K * √|(discr K : ℝ)|

lemma covolA_pos {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) : 0 < covolA a := by
  unfold covolA
  have hN : (0 : ℝ) < (Ideal.absNorm a : ℝ) := by
    have : Ideal.absNorm a ≠ 0 := Ideal.absNorm_eq_zero_iff.not.2 ha
    exact_mod_cast Nat.pos_of_ne_zero this
  have hd : 0 < √|(discr K : ℝ)| :=
    Real.sqrt_pos_of_pos (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K)))
  positivity

open scoped Classical in
/-- **Volume of a polar cell in `β`-coordinates.** -/
theorem volume_real_preimage_polarCell {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a)
    {M : ℕ} (hM : 0 < M) {Y₁ Y₂ : ℝ} (hY₁ : 0 ≤ Y₁) (hY : Y₁ ≤ Y₂)
    (sg : {w : InfinitePlace K // IsReal w} → ℤˣ)
    (κ : {w : InfinitePlace K // IsComplex w} → ℤ) (m : Fin (rank K) → ℤ) :
    volume.real (coordMap β ⁻¹' polarCell K M Y₁ Y₂ sg κ m) =
      (Y₂ - Y₁) * (volume (normLeOne K)).toReal /
        (2 ^ nrRealPlaces K * (M : ℝ) ^ (nrComplexPlaces K + rank K)) / covolA a := by
  have h := volume_coordMap_image ha β (coordMap β ⁻¹' polarCell K M Y₁ Y₂ sg κ m)
  rw [Set.image_preimage_eq _ (coordMap_bijective ha β).2, volume_polarCell hM hY₁ hY] at h
  have hc := covolA_pos ha
  have hX : 0 ≤ (Y₂ - Y₁) * (volume (normLeOne K)).toReal /
      (2 ^ nrRealPlaces K * (M : ℝ) ^ (nrComplexPlaces K + rank K)) := by
    have : 0 ≤ Y₂ - Y₁ := by linarith
    positivity
  have h2 := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal hX, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by
    have := covolA_pos ha; unfold covolA at this; exact this.le)] at h2
  rw [measureReal_def, eq_div_iff hc.ne', mul_comm]
  exact h2.symm

open Classical in
/-- **The class points of a set `D ⊆ S`, in `boxPts` form.** -/
theorem mem_boxPts_filter_iff {N : ℝ} {S D : Set (ι → ℝ)} (hSN : S ⊆ {v | ∀ i, |v i| ≤ N})
    (hDS : D ⊆ S) (q : ℕ) (c : ι → ℤ) (v : ι → ℤ) :
    v ∈ (boxPts N S q c).filter (fun v => (fun i => (v i : ℝ)) ∈ D) ↔
      (fun i => (v i : ℝ)) ∈ D ∧ ∀ i, (q : ℤ) ∣ v i - c i := by
  simp only [boxPts, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨_, _, hq⟩, hD⟩
    exact ⟨hD, hq⟩
  · rintro ⟨hD, hq⟩
    refine ⟨⟨fun i => ?_, hDS hD, hq⟩, hD⟩
    have hb : |(v i : ℝ)| ≤ N := hSN (hDS hD) i
    rw [abs_le] at hb
    constructor
    · have h1 : ((-(v i) : ℤ) : ℝ) ≤ N := by push_cast; linarith [hb.1]
      have h2 := Int.le_floor.2 h1
      omega
    · exact Int.le_floor.2 hb.2

open scoped Classical in
/-- **Coordinate diameter of a cell meeting the box.** -/
theorem coord_diam_le {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) :
    ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ M : ℕ, polarConst K ≤ M → ∀ Y₁ Y₂ : ℝ, 0 < Y₁ →
      Y₂ ≤ (1 + 1 / (M : ℝ)) * Y₁ →
      ∀ (sg : {w : InfinitePlace K // IsReal w} → ℤˣ)
        (κ : {w : InfinitePlace K // IsComplex w} → ℤ) (m : Fin (rank K) → ℤ) (N : ℝ),
        0 ≤ N → ∀ x₀ ∈ coordMap β ⁻¹' polarCell K M Y₁ Y₂ sg κ m, (∀ i, |x₀ i| ≤ N) →
        ∀ x ∈ coordMap β ⁻¹' polarCell K M Y₁ Y₂ sg κ m,
        ∀ y ∈ coordMap β ⁻¹' polarCell K M Y₁ Y₂ sg κ m, ∀ i, |x i - y i| ≤ C₃ * N / M := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hlip, hanti⟩ := exists_coordMap_bounds ha β
  have hpc : 0 < polarConst K := lt_of_lt_of_le one_pos
    ((one_le_polarB K).trans (polarB_le_polarConst K))
  refine ⟨C₂ * (4 * polarConst K * C₁), by positivity, ?_⟩
  intro M hM Y₁ Y₂ hY₁ hY₂ sg κ m N hN x₀ hx₀ hx₀N x hx y hy i
  have hMpos : (0 : ℝ) < M := lt_of_lt_of_le hpc hM
  have hn0 : ‖x₀‖ ≤ N := (pi_norm_le_iff_of_nonneg hN).2 fun j => by
    rw [Real.norm_eq_abs]; exact hx₀N j
  have hc0 : ‖coordMap β x₀‖ ≤ C₁ * N :=
    (hlip x₀).trans (mul_le_mul_of_nonneg_left hn0 hC₁.le)
  have hfac : 0 ≤ 2 * polarConst K / M := by positivity
  have h1 : ‖coordMap β x - coordMap β x₀‖ ≤ 2 * polarConst K / M * (C₁ * N) :=
    (norm_sub_le_of_mem_polarCell hM hY₁ hY₂ hx₀ hx).trans
      (mul_le_mul_of_nonneg_left hc0 hfac)
  have h2 : ‖coordMap β y - coordMap β x₀‖ ≤ 2 * polarConst K / M * (C₁ * N) :=
    (norm_sub_le_of_mem_polarCell hM hY₁ hY₂ hx₀ hy).trans
      (mul_le_mul_of_nonneg_left hc0 hfac)
  have h3 : ‖coordMap β (x - y)‖ ≤ 2 * (2 * polarConst K / M * (C₁ * N)) := by
    rw [coordMap_sub]
    have e : coordMap β x - coordMap β y =
        (coordMap β x - coordMap β x₀) - (coordMap β y - coordMap β x₀) := by abel
    rw [e]
    exact (norm_sub_le _ _).trans (by linarith)
  have h4 : ‖x - y‖ ≤ C₂ * (2 * (2 * polarConst K / M * (C₁ * N))) :=
    (hanti (x - y)).trans (mul_le_mul_of_nonneg_left h3 hC₂.le)
  have h5 : |x i - y i| ≤ ‖x - y‖ := by
    have := norm_le_pi_norm (x - y) i
    rwa [Pi.sub_apply, Real.norm_eq_abs] at this
  refine h5.trans (h4.trans (le_of_eq ?_))
  field_simp
  ring

end ManinKP.Kai
