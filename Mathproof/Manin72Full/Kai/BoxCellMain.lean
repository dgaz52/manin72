module

public import Mathlib
public import Mathproof.Manin72Full.Kai.BoxCellLevel
public import Mathproof.Manin72Full.Kai.BoxMainVolume
public import Mathproof.Manin72Full.Kai.BoxGlueVolume

@[expose] public section

/-! # F17: the cell-sum theorem (Step A of the F10 handoff)

`cell_sum_polarCell`: for a polar cell `D = polarCell K M Y₁ Y₂ sg κ m` and a class `c mod q`,

`|Σ_{v : coordMap β v ∈ D, v ≡ c (q)} Λ^a(v) − δ(q, c) · vol(coordMap β ⁻¹' D)| ≤ error`,

with `δ(q, c) = [c generates a/qa] · res⁻¹ / #genGrid β q` (the value of `classDensity`,
`classDensity_eq_genGrid`).  Proof: `cell_level` at `X = Y₂/N(a)` and at `X = Y₁/N(a)`,
subtracted (`window_sub_bound`); the sum is identified in `cellT_sub_eq`, the main term in
`main_term_eq` (`volume_polarCell`, `volume_coordMap_image`, `covolume_div_cone_eq_residue_inv`).
-/

namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField NumberField.Units NumberField.InfinitePlace Finset Module
open MeasureTheory
open scoped Classical

/-! ## Scalar lemmas -/

lemma pow_sub_one_le (d : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    (1 + s) ^ d - 1 ≤ d * s * (1 + s) ^ d := by
  induction d with
  | zero => simp
  | succ n ih =>
    have hp : 1 ≤ (1 + s) ^ n := one_le_pow₀ (by linarith)
    have h1 := mul_le_mul_of_nonneg_right ih (by linarith : (0 : ℝ) ≤ 1 + s)
    have h2 := mul_nonneg hs (sub_nonneg.2 hp)
    have h3 := mul_nonneg (mul_nonneg hs hs) (by linarith : (0 : ℝ) ≤ (1 + s) ^ n)
    have h4 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [pow_succ]
    push_cast
    nlinarith

lemma one_sub_pow_le (d : ℕ) {η : ℝ} (hη : η ≤ 1) : 1 - (1 - η) ^ d ≤ d * η := by
  have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ -η by linarith) d
  have e : (1 + -η) = 1 - η := by ring
  rw [e] at h
  linarith

/-- The relative boundary loss: `((1+η/2)/(1−ε))^d − (1−η)^d ≤ 3^{d+1} d (η + ε)`. -/
lemma pu_sub_v_le (d : ℕ) {ε η : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) (hη0 : 0 ≤ η) (hη : η ≤ 1) :
    ((1 - ε) ^ d)⁻¹ * (1 + η / 2) ^ d - (1 - η) ^ d ≤ 3 ^ (d + 1) * d * (η + ε) ∧
      1 ≤ ((1 - ε) ^ d)⁻¹ ∧ ((1 - ε) ^ d)⁻¹ ≤ 2 ^ d := by
  have h1ε : (0 : ℝ) < 1 - ε := by linarith
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = (1 - ε)⁻¹ := ⟨_, rfl⟩
  have hρ : ρ * (1 - ε) = 1 := by rw [hρdef]; exact inv_mul_cancel₀ h1ε.ne'
  have hρ0 : 0 ≤ ρ := by rw [hρdef]; exact (inv_pos.2 h1ε).le
  have hρ1 : 1 ≤ ρ := by nlinarith [mul_nonneg hρ0 hε0]
  have hρ2 : ρ ≤ 2 := by nlinarith [mul_nonneg hρ0 (by linarith : (0 : ℝ) ≤ 1 / 2 - ε)]
  have hinv : ((1 - ε) ^ d)⁻¹ = ρ ^ d := by rw [hρdef, inv_pow]
  rw [hinv]
  refine ⟨?_, one_le_pow₀ hρ1, pow_le_pow_left₀ hρ0 hρ2 d⟩
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = ρ * (1 + η / 2) - 1 := ⟨_, rfl⟩
  have hs_eq : s = ρ * (η / 2 + ε) := by rw [hsdef]; linear_combination hρ
  have hs0 : 0 ≤ s := by rw [hs_eq]; exact mul_nonneg hρ0 (by linarith)
  have hs2 : s ≤ η + 2 * ε := by
    rw [hs_eq]
    have := mul_le_mul_of_nonneg_right hρ2 (by linarith : (0 : ℝ) ≤ η / 2 + ε)
    linarith
  have hmul : ρ ^ d * (1 + η / 2) ^ d = (1 + s) ^ d := by
    rw [← mul_pow, hsdef]
    congr 1
    ring
  rw [hmul]
  have B1 := pow_sub_one_le d hs0
  have h3 : (1 + s) ^ d ≤ 3 ^ d := pow_le_pow_left₀ (by linarith) (by linarith) d
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h3d : (1 : ℝ) ≤ 3 ^ d := one_le_pow₀ (by norm_num)
  have B1' : (d : ℝ) * s * (1 + s) ^ d ≤ d * (η + 2 * ε) * 3 ^ d :=
    mul_le_mul (mul_le_mul_of_nonneg_left hs2 hd0) h3 (pow_nonneg (by linarith) d)
      (mul_nonneg hd0 (by linarith))
  have B2 := one_sub_pow_le d hη
  have f1 := mul_nonneg (sub_nonneg.2 h3d) (mul_nonneg hd0 hη0)
  have f2 := mul_nonneg (by positivity : (0 : ℝ) ≤ 3 ^ d) (mul_nonneg hd0 hε0)
  have f3 := mul_nonneg (by positivity : (0 : ℝ) ≤ 3 ^ d) (mul_nonneg hd0 hη0)
  rw [pow_succ]
  linarith

/-- Subtracting two levels of the three-part cell bound. -/
lemma window_sub_bound {T₁ T₂ G₁ G₂ L M₁ M₂ E₁ E₂ E u v r p ε : ℝ}
    (hpr : p * r = 1) (hp : 1 ≤ p) (hε : 0 ≤ ε) (hL : 0 ≤ L) (hM12 : M₁ ≤ M₂)
    (hv1 : v ≤ 1) (hu : 1 ≤ u) (hE1 : E₁ ≤ E) (hE2 : E₂ ≤ E)
    (a₁ : r * T₁ ≤ u * L * M₁ + E₁) (b₁ : v * L * M₁ - E₁ ≤ T₁ + ε * G₁)
    (c₁ : r * G₁ ≤ M₁ + E₁)
    (a₂ : r * T₂ ≤ u * L * M₂ + E₂) (b₂ : v * L * M₂ - E₂ ≤ T₂ + ε * G₂)
    (c₂ : r * G₂ ≤ M₂ + E₂) :
    |T₂ - T₁ - L * (M₂ - M₁)| ≤
      (p * u - v) * (L * M₂) + ε * p * M₂ + (p + 1 + ε * p) * E := by
  have hp0 : 0 ≤ p := by linarith
  have inv : ∀ {x y : ℝ}, r * x ≤ y → x ≤ p * y := by
    intro x y h
    have h1 := mul_le_mul_of_nonneg_left h hp0
    have h2 : p * (r * x) = x := by rw [← mul_assoc, hpr, one_mul]
    linarith
  have hT1 := inv a₁
  have hT2 := inv a₂
  have hG1 := inv c₁
  have hG2 := inv c₂
  have hεp : 0 ≤ ε * p := mul_nonneg hε hp0
  have f2 := mul_le_mul_of_nonneg_left hE2 hp0
  have f2' := mul_le_mul_of_nonneg_left hE1 hp0
  have f3 := mul_le_mul_of_nonneg_left hG1 hε
  have f3' := mul_le_mul_of_nonneg_left hG2 hε
  have f4 := mul_le_mul_of_nonneg_left hM12 hεp
  have f5 := mul_le_mul_of_nonneg_left hE1 hεp
  have f5' := mul_le_mul_of_nonneg_left hE2 hεp
  have f6 := mul_le_mul_of_nonneg_left hM12 (mul_nonneg (sub_nonneg.2 hv1) hL)
  have hpu : 1 ≤ p * u := by nlinarith
  have f7 := mul_le_mul_of_nonneg_left hM12 (mul_nonneg (sub_nonneg.2 hpu) hL)
  rw [abs_le]
  constructor
  · linarith
  · linarith

lemma weight_sub {Λ : ℝ} {p A B C : Prop} {dp dp' : Decidable p} {dA : Decidable A}
    {dB : Decidable B} {dC : Decidable (p ∧ C)} (h : A ↔ B ∨ C) (h' : ¬(B ∧ C)) :
    Λ * @ite ℝ p dp 1 0 * @ite ℝ A dA 1 0 - Λ * @ite ℝ p dp' 1 0 * @ite ℝ B dB 1 0 =
      @ite ℝ (p ∧ C) dC Λ 0 := by
  by_cases hp : p <;> by_cases hB : B <;> by_cases hC : C <;> simp_all

lemma frac_bound {w i g h : ℝ} (hw : 0 ≤ w) (hi0 : 0 ≤ i) (hi : i / g ≤ 1) (hg : 0 ≤ g)
    (hh : 1 ≤ h) : 0 ≤ w * i / g / h ∧ w * i / g / h ≤ w := by
  have h1 : 0 ≤ i / g := div_nonneg hi0 hg
  have e : w * i / g / h = w * (i / g) / h := by ring
  rw [e]
  refine ⟨div_nonneg (mul_nonneg hw h1) (by linarith), ?_⟩
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg hw (sub_nonneg.2 hi), mul_nonneg hw (sub_nonneg.2 hh)]

section field

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## The main-term constant -/

/-- `2^{-r₁} · w_K · [c gen] / #genGrid / h_K`: the cell main term per unit of `X` and `e^r`. -/
noncomputable def cellJ {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) (c : ι → ℤ) : ℝ :=
  (1 / 2 : ℝ) ^ dR_box K * cellMain β q c (unitTransversal K 1) 1

lemma cellMn_eq {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) (c : ι → ℤ) (e : ℕ) (X : ℝ) :
    (1 / 2 : ℝ) ^ dR_box K * cellMain β q c (unitTransversal K e) X =
      (e : ℝ) ^ rank K * cellJ β q c * X := by
  unfold cellJ cellMain
  rw [card_unitTransversal, card_unitTransversal]
  push_cast
  ring

lemma cellJ_bounds {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) (c : ι → ℤ) :
    0 ≤ cellJ β q c ∧ cellJ β q c ≤ (torsionOrder K : ℝ) := by
  have hw : (0 : ℝ) ≤ torsionOrder K := Nat.cast_nonneg _
  have hh : (1 : ℝ) ≤ classNumber K := by exact_mod_cast (classNumber_pos K)
  have hhalf0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ dR_box K := by positivity
  have hhalf1 : (1 / 2 : ℝ) ^ dR_box K ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hcm : 0 ≤ cellMain β q c (unitTransversal K 1) 1 ∧
      cellMain β q c (unitTransversal K 1) 1 ≤ torsionOrder K := by
    unfold cellMain
    rw [card_unitTransversal]
    simp only [one_pow, mul_one]
    refine frac_bound hw ?_ ?_ (Nat.cast_nonneg _) hh
    · split_ifs <;> norm_num
    · rcases Nat.eq_zero_or_pos (genGrid β q).card with h0 | h0
      · rw [h0]
        simp
      · have h1 : (1 : ℝ) ≤ (genGrid β q).card := by exact_mod_cast h0
        rw [div_le_one (by linarith)]
        split_ifs <;> linarith
  unfold cellJ
  refine ⟨mul_nonneg hhalf0 hcm.1, ?_⟩
  have := mul_le_mul hhalf1 hcm.2 hcm.1 zero_le_one
  linarith

lemma cellL_nonneg (e M : ℕ) : 0 ≤ cellL K e M := by
  unfold cellL
  positivity

lemma cellL_mul_pow {e M : ℕ} (he : 0 < e) :
    cellL K e M * (e : ℝ) ^ rank K = 1 / (M : ℝ) ^ dT K := by
  have he' : (e : ℝ) ≠ 0 := by exact_mod_cast he.ne'
  have hd : dT K = Fintype.card {w : InfinitePlace K // IsComplex w} + rank K := by
    show Fintype.card ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K)) = _
    rw [Fintype.card_sum, Fintype.card_fin]
  have h1 : (1 / ((M : ℝ) * e)) ^ rank K * (e : ℝ) ^ rank K = (1 / (M : ℝ)) ^ rank K := by
    rw [← mul_pow]
    congr 1
    rw [one_div, one_div, mul_inv, mul_assoc, inv_mul_cancel₀ he', mul_one]
  unfold cellL
  rw [mul_assoc, h1, ← pow_add, one_div_pow, hd]

/-! ## Surjectivity of the coordinate map -/

lemma coordMap_surjective {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) :
    Function.Surjective (coordMap β) := by
  classical
  set I : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ :=
    FractionalIdeal.mk0 K ⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩ with hI
  let b : Basis ι ℤ (mixedEmbedding.idealLattice K I) := β.map (idealLatticeEquiv a ha)
  have hfun : ∀ y, coordMap β y =
      (b.ofZLatticeBasis ℝ (mixedEmbedding.idealLattice K I)).equivFun.symm y := by
    intro y
    rw [Basis.equivFun_symm_apply]
    unfold coordMap
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Basis.ofZLatticeBasis_apply]
    rfl
  intro z
  obtain ⟨y, hy⟩ :=
    (b.ofZLatticeBasis ℝ (mixedEmbedding.idealLattice K I)).equivFun.symm.surjective z
  exact ⟨y, (hfun y).trans hy⟩

/-! ## Splitting a polar cell at a norm level -/

lemma polarCell_split {M : ℕ} {Y₁ Y₂ : ℝ} (h0 : 0 ≤ Y₁) (h12 : Y₁ ≤ Y₂)
    (sg : {w : InfinitePlace K // IsReal w} → ℤˣ)
    (κ : {w : InfinitePlace K // IsComplex w} → ℤ) (m : Fin (rank K) → ℤ)
    (z : mixedEmbedding.mixedSpace K) :
    (z ∈ polarCell K M 0 Y₂ sg κ m ↔
        z ∈ polarCell K M 0 Y₁ sg κ m ∨ z ∈ polarCell K M Y₁ Y₂ sg κ m) ∧
      ¬(z ∈ polarCell K M 0 Y₁ sg κ m ∧ z ∈ polarCell K M Y₁ Y₂ sg κ m) := by
  simp only [mem_polarCell]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨⟨h1, h2⟩, hr⟩
    by_cases h : mixedEmbedding.norm z ≤ Y₁
    · exact Or.inl ⟨⟨h1, h⟩, hr⟩
    · exact Or.inr ⟨⟨lt_of_not_ge h, h2⟩, hr⟩
  · rintro (⟨⟨h1, h2⟩, hr⟩ | ⟨⟨h1, h2⟩, hr⟩)
    · exact ⟨⟨h1, h2.trans h12⟩, hr⟩
    · exact ⟨⟨lt_of_le_of_lt h0 h1, h2⟩, hr⟩
  · rintro ⟨⟨⟨-, h2⟩, -⟩, ⟨⟨h1, -⟩, -⟩⟩
    exact absurd h1 (not_lt.2 h2)

/-! ## The difference of two levels is the sum over the lattice points of the cell -/

theorem cellT_sub_eq {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) {q : ℕ} (hq : 1 ≤ q)
    {M : ℕ} (hM : 0 < M) (c : ι → ℤ) (sg : {w : InfinitePlace K // IsReal w} → ℤˣ)
    (κ : {w : InfinitePlace K // IsComplex w} → ℤ) (m : Fin (rank K) → ℤ) {X₁ X₂ : ℝ}
    (h0 : 0 ≤ X₁) (h12 : X₁ ≤ X₂) (s : Finset (ι → ℤ))
    (hs : ∀ v, v ∈ s ↔ coordMap β (fun i => (v i : ℝ)) ∈
        polarCell K M (X₁ * (Ideal.absNorm a : ℝ)) (X₂ * (Ideal.absNorm a : ℝ)) sg κ m ∧
      ∀ i, (q : ℤ) ∣ v i - c i) :
    cellT β q c M sg κ m X₂ - cellT β q c M sg κ m X₁ = ∑ v ∈ s, lam β v := by
  have he : 0 < unitExp_box K q := unitExp_pos K hq
  have hN : (0 : ℝ) ≤ (Ideal.absNorm a : ℝ) := Nat.cast_nonneg _
  have hX2 : 0 ≤ X₂ := h0.trans h12
  have hY1 : 0 ≤ X₁ * (Ideal.absNorm a : ℝ) := mul_nonneg h0 hN
  have hY12 : X₁ * (Ideal.absNorm a : ℝ) ≤ X₂ * (Ideal.absNorm a : ℝ) :=
    mul_le_mul_of_nonneg_right h12 hN
  have hsub : fundP a (unitExp_box K q) M m X₁ ⊆ fundP a (unitExp_box K q) M m X₂ := by
    intro x hx
    obtain ⟨hxa, hx0, hxX, hw⟩ := (mem_fundP ha he).1 hx
    exact (mem_fundP ha he).2 ⟨hxa, hx0, (idealOf_mem_idealsUpTo_iff ha hxa hX2).2
      (((idealOf_mem_idealsUpTo_iff ha hxa h0).1 hxX).trans hY12), hw⟩
  have h1 : cellT β q c M sg κ m X₁ =
      ∑ x ∈ fundP a (unitExp_box K q) M m X₂, cellW β q c M sg κ m X₁ x := by
    unfold cellT
    refine Finset.sum_subset hsub fun x hx hx1 => ?_
    obtain ⟨hxa, hx0, -, -⟩ := (mem_fundP ha he).1 hx
    unfold cellW
    rw [if_neg (fun hp => hx1 (mem_fundP_of_mem_polarCell ha he hM h0 hxa hx0 hp)), mul_zero]
  have h2 : ∀ x ∈ fundP a (unitExp_box K q) M m X₂,
      cellW β q c M sg κ m X₂ x - cellW β q c M sg κ m X₁ x =
        if (x - pt β c ∈ Ideal.span {(q : 𝓞 K)} * a ∧ mixedEmbedding K (x : K) ∈
            polarCell K M (X₁ * (Ideal.absNorm a : ℝ)) (X₂ * (Ideal.absNorm a : ℝ)) sg κ m)
          then vonMangoldtA a x else 0 := by
    intro x _
    have hsp := polarCell_split (M := M) hY1 hY12 sg κ m (mixedEmbedding K (x : K))
    unfold cellW
    exact weight_sub hsp.1 hsp.2
  have e2 : (fundP a (unitExp_box K q) M m X₂).filter (fun x =>
      x - pt β c ∈ Ideal.span {(q : 𝓞 K)} * a ∧ mixedEmbedding K (x : K) ∈
        polarCell K M (X₁ * (Ideal.absNorm a : ℝ)) (X₂ * (Ideal.absNorm a : ℝ)) sg κ m) =
      s.image (pt β) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hxP, hcong, hC⟩
      obtain ⟨hxa, -, -, -⟩ := (mem_fundP ha he).1 hxP
      obtain ⟨v, rfl⟩ := BoxMain.exists_pt_eq β hxa
      refine ⟨v, (hs v).2 ⟨?_, ?_⟩, rfl⟩
      · rw [coordMap_intCast]
        exact hC
      · have hd := (dvd_coords_iff β q (v - c)).2 (by rw [BoxMain.pt_sub]; exact hcong)
        intro i
        exact hd i
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨hpol, hdvd⟩ := (hs v).1 hv
      rw [coordMap_intCast] at hpol
      have hne : pt β v ≠ 0 := by
        intro h0'
        have h1' := (mem_polarCell.1 hpol).1.1
        have hzero : mixedEmbedding.norm (mixedEmbedding K (((0 : 𝓞 K)) : K)) = 0 := by simp
        rw [h0', hzero] at h1'
        linarith
      refine ⟨mem_fundP_of_mem_polarCell ha he hM hX2 (pt_mem β v) hne hpol, ?_, hpol⟩
      have hd := (dvd_coords_iff β q (v - c)).1 (fun i => hdvd i)
      rwa [BoxMain.pt_sub] at hd
  rw [h1]
  unfold cellT
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl h2, ← Finset.sum_filter, e2,
    Finset.sum_image (BoxMain.pt_injective β).injOn]
  rfl

/-! ## The main term -/

theorem main_term_eq {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) (q : ℕ) (c : ι → ℤ)
    {e M : ℕ} (he : 0 < e) (hM : 0 < M) {X₁ X₂ : ℝ} (h0 : 0 ≤ X₁) (h12 : X₁ ≤ X₂)
    (sg : {w : InfinitePlace K // IsReal w} → ℤˣ)
    (κ : {w : InfinitePlace K // IsComplex w} → ℤ) (m : Fin (rank K) → ℤ) :
    (if Ideal.span {pt β c} ⊔ Ideal.span {(q : 𝓞 K)} * a = a then
        (dedekindZeta_residue K)⁻¹ / ((genGrid β q).card : ℝ) else 0) *
        volume.real (coordMap β ⁻¹' polarCell K M (X₁ * (Ideal.absNorm a : ℝ))
          (X₂ * (Ideal.absNorm a : ℝ)) sg κ m) =
      cellL K e M * (e : ℝ) ^ rank K * cellJ β q c * (X₂ - X₁) := by
  have hN : (0 : ℝ) < Ideal.absNorm a := by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 ha)
  have hN' : (Ideal.absNorm a : ℝ) ≠ 0 := hN.ne'
  have hh : (classNumber K : ℝ) ≠ 0 := by exact_mod_cast (classNumber_pos K).ne'
  have hw : (torsionOrder K : ℝ) ≠ 0 := by exact_mod_cast (torsionOrder_pos K).ne'
  have hR : regulator K ≠ 0 := (regulator_pos K).ne'
  have hd : √|(discr K : ℝ)| ≠ 0 :=
    (Real.sqrt_pos_of_pos (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K)))).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hY1 : 0 ≤ X₁ * (Ideal.absNorm a : ℝ) := mul_nonneg h0 hN.le
  have hY12 : X₁ * (Ideal.absNorm a : ℝ) ≤ X₂ * (Ideal.absNorm a : ℝ) :=
    mul_le_mul_of_nonneg_right h12 hN.le
  have hc0 : (0 : ℝ) ≤ (Ideal.absNorm a : ℝ) * (2⁻¹) ^ nrComplexPlaces K *
      √|(discr K : ℝ)| := by positivity
  have hc0' : (Ideal.absNorm a : ℝ) * (2⁻¹) ^ nrComplexPlaces K * √|(discr K : ℝ)| ≠ 0 :=
    mul_ne_zero (mul_ne_zero hN' (pow_ne_zero _ (by norm_num))) hd
  have hV0 : 0 ≤ (X₂ * (Ideal.absNorm a : ℝ) - X₁ * (Ideal.absNorm a : ℝ)) *
      (volume (NumberField.mixedEmbedding.fundamentalCone.normLeOne K)).toReal /
      (2 ^ nrRealPlaces K * (M : ℝ) ^ (nrComplexPlaces K + rank K)) :=
    div_nonneg (mul_nonneg (by linarith) ENNReal.toReal_nonneg) (by positivity)
  have hvol : volume.real (coordMap β ⁻¹' polarCell K M (X₁ * (Ideal.absNorm a : ℝ))
      (X₂ * (Ideal.absNorm a : ℝ)) sg κ m) =
      (X₂ * (Ideal.absNorm a : ℝ) - X₁ * (Ideal.absNorm a : ℝ)) *
        (2 ^ nrRealPlaces K * Real.pi ^ nrComplexPlaces K * regulator K) /
        (2 ^ nrRealPlaces K * (M : ℝ) ^ (nrComplexPlaces K + rank K)) /
        ((Ideal.absNorm a : ℝ) * (2⁻¹) ^ nrComplexPlaces K * √|(discr K : ℝ)|) := by
    have h1 := volume_coordMap_image ha β (coordMap β ⁻¹' polarCell K M
      (X₁ * (Ideal.absNorm a : ℝ)) (X₂ * (Ideal.absNorm a : ℝ)) sg κ m)
    rw [Set.image_preimage_eq _ (coordMap_surjective ha β), volume_polarCell hM hY1 hY12] at h1
    have h2 := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hV0, ENNReal.toReal_ofReal hc0,
      volume_real_normLeOne] at h2
    rw [eq_div_iff hc0']
    exact (mul_comm _ _).trans h2.symm
  have hdR : dR_box K = nrRealPlaces K := card_real_eq
  by_cases hgen : Ideal.span {pt β c} ⊔ Ideal.span {(q : 𝓞 K)} * a = a
  · rw [if_pos hgen]
    have hJ : cellJ β q c = (1 / 2 : ℝ) ^ dR_box K *
        ((torsionOrder K : ℝ) / ((genGrid β q).card : ℝ) / (classNumber K : ℝ)) := by
      unfold cellJ cellMain
      rw [card_unitTransversal, if_pos hgen]
      push_cast
      ring
    have hkey : (dedekindZeta_residue K)⁻¹ *
        volume.real (coordMap β ⁻¹' polarCell K M (X₁ * (Ideal.absNorm a : ℝ))
          (X₂ * (Ideal.absNorm a : ℝ)) sg κ m) =
        cellL K e M * (e : ℝ) ^ rank K *
          ((1 / 2 : ℝ) ^ dR_box K * ((torsionOrder K : ℝ) / (classNumber K : ℝ))) *
          (X₂ - X₁) := by
      rw [cellL_mul_pow he, dT_eq, hdR, hvol, ← covolume_div_cone_eq_residue_inv K ha,
        one_div_pow]
      field_simp
    rw [hJ]
    calc (dedekindZeta_residue K)⁻¹ / ((genGrid β q).card : ℝ) *
          volume.real (coordMap β ⁻¹' polarCell K M (X₁ * (Ideal.absNorm a : ℝ))
            (X₂ * (Ideal.absNorm a : ℝ)) sg κ m)
        = (dedekindZeta_residue K)⁻¹ *
            volume.real (coordMap β ⁻¹' polarCell K M (X₁ * (Ideal.absNorm a : ℝ))
              (X₂ * (Ideal.absNorm a : ℝ)) sg κ m) / ((genGrid β q).card : ℝ) := by ring
      _ = _ := by
        rw [hkey]
        ring
  · rw [if_neg hgen, zero_mul]
    have hJ : cellJ β q c = 0 := by
      unfold cellJ cellMain
      rw [if_neg hgen]
      simp
    rw [hJ]
    ring

end field

/-! ## The cell-sum theorem -/

set_option maxHeartbeats 1600000 in
/-- **Step A: the cell-sum theorem.** `C`, `X₀` depend on `(K, a, β, A, B)` only. With
`d = r₂ + r`, `e = unitExp_box K q`, `ε = 4/(N_F δ²)`, the error is
`w_K (Y₂/N a) (3^{d+1} d (η+ε) M^{-d} + 2^d ε e^r + 3·2^d C e^r N_F^d (log (Y₁/N a))^{-A})`. -/
theorem cell_sum_polarCell (hH : HeckePrimeSumError)
    (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (a : Ideal (𝓞 K)) (ha : a ≠ ⊥) (β : Basis ι ℤ a) (A B : ℝ) (hA : 1 < A) (hB : 0 < B) :
    ∃ C X₀ : ℝ, 0 ≤ C ∧ ∀ q : ℕ, 1 ≤ q → ∀ M : ℕ, 0 < M → ∀ NF : ℕ, 0 < NF →
      ∀ δ η : ℝ, 0 < δ → 8 / ((NF : ℝ) * δ ^ 2) ≤ 1 →
        δ * ((M : ℝ) * (unitExp_box K q : ℕ)) ≤ η → η ≤ 1 →
      ∀ Y₁ Y₂ : ℝ, X₀ * (Ideal.absNorm a : ℝ) ≤ Y₁ → Y₁ ≤ Y₂ →
        (q : ℝ) ≤ Real.log (Y₁ / (Ideal.absNorm a : ℝ)) ^ B →
        (nrRealPlaces K : ℝ) + (NF : ℝ) * unitCharBound K ≤
          Real.log (Y₁ / (Ideal.absNorm a : ℝ)) ^ B →
      ∀ (c : ι → ℤ) (sg : {w : InfinitePlace K // IsReal w} → ℤˣ)
        (κ : {w : InfinitePlace K // IsComplex w} → ℤ) (m : Fin (rank K) → ℤ)
        (s : Finset (ι → ℤ)),
        (∀ v, v ∈ s ↔ coordMap β (fun i => (v i : ℝ)) ∈ polarCell K M Y₁ Y₂ sg κ m ∧
          ∀ i, (q : ℤ) ∣ v i - c i) →
        |∑ v ∈ s, lam β v -
            (if Ideal.span {pt β c} ⊔ Ideal.span {(q : 𝓞 K)} * a = a then
              (dedekindZeta_residue K)⁻¹ / ((genGrid β q).card : ℝ) else 0) *
              volume.real (coordMap β ⁻¹' polarCell K M Y₁ Y₂ sg κ m)| ≤
          (torsionOrder K : ℝ) * (Y₂ / (Ideal.absNorm a : ℝ)) *
            (3 ^ (nrComplexPlaces K + rank K + 1) *
                ((nrComplexPlaces K + rank K : ℕ) : ℝ) * (η + 4 / ((NF : ℝ) * δ ^ 2)) /
                (M : ℝ) ^ (nrComplexPlaces K + rank K) +
              2 ^ (nrComplexPlaces K + rank K) * (4 / ((NF : ℝ) * δ ^ 2)) *
                (unitExp_box K q : ℝ) ^ rank K +
              3 * 2 ^ (nrComplexPlaces K + rank K) * C * (unitExp_box K q : ℝ) ^ rank K *
                (NF : ℝ) ^ (nrComplexPlaces K + rank K) *
                Real.log (Y₁ / (Ideal.absNorm a : ℝ)) ^ (-A)) := by
  obtain ⟨C, X₀, hC, h⟩ := cell_level hH K a ha β A B hA hB
  refine ⟨C, max X₀ 3, hC, fun q hq M hM NF hNF δ η hδ hε8 hδη hη Y₁ Y₂ hY₁ hY12 hqB hsize
    c sg κ m s hs => ?_⟩
  have hN : (0 : ℝ) < Ideal.absNorm a := by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 ha)
  obtain ⟨X₁, rfl⟩ : ∃ X₁ : ℝ, Y₁ = X₁ * (Ideal.absNorm a : ℝ) :=
    ⟨Y₁ / (Ideal.absNorm a : ℝ), (div_mul_cancel₀ _ hN.ne').symm⟩
  obtain ⟨X₂, rfl⟩ : ∃ X₂ : ℝ, Y₂ = X₂ * (Ideal.absNorm a : ℝ) :=
    ⟨Y₂ / (Ideal.absNorm a : ℝ), (div_mul_cancel₀ _ hN.ne').symm⟩
  rw [mul_div_cancel_right₀ _ hN.ne'] at hqB hsize
  rw [mul_div_cancel_right₀ X₁ hN.ne', mul_div_cancel_right₀ X₂ hN.ne', ← dT_eq (K := K)]
  have hX₁3 : max X₀ 3 ≤ X₁ := le_of_mul_le_mul_right hY₁ hN
  have hX₁0 : X₀ ≤ X₁ := (le_max_left _ _).trans hX₁3
  have h3 : (3 : ℝ) ≤ X₁ := (le_max_right _ _).trans hX₁3
  have hX12 : X₁ ≤ X₂ := le_of_mul_le_mul_right hY12 hN
  have hX₁p : 0 ≤ X₁ := by linarith
  have hX₂p : 0 ≤ X₂ := by linarith
  have hlog1 : 0 < Real.log X₁ := Real.log_pos (by linarith)
  have hlog12 : Real.log X₁ ≤ Real.log X₂ := Real.log_le_log (by linarith) hX12
  have hrpow : Real.log X₁ ^ B ≤ Real.log X₂ ^ B := Real.rpow_le_rpow hlog1.le hlog12 hB.le
  have hlg21 : Real.log X₂ ^ (-A) ≤ Real.log X₁ ^ (-A) :=
    Real.rpow_le_rpow_of_nonpos hlog1 hlog12 (by linarith)
  have hlg0 : 0 ≤ Real.log X₁ ^ (-A) := Real.rpow_nonneg hlog1.le _
  have hNF' : (0 : ℝ) < NF := by exact_mod_cast hNF
  have hden : 0 < (NF : ℝ) * δ ^ 2 := mul_pos hNF' (pow_pos hδ 2)
  have hε0 : 0 ≤ 4 / ((NF : ℝ) * δ ^ 2) := (div_pos (by norm_num) hden).le
  have hεh : 4 / ((NF : ℝ) * δ ^ 2) ≤ 1 / 2 := by
    have e8 : 8 / ((NF : ℝ) * δ ^ 2) = 2 * (4 / ((NF : ℝ) * δ ^ 2)) := by ring
    rw [e8] at hε8
    linarith
  have he : 0 < unitExp_box K q := unitExp_pos K hq
  have hη0 : 0 ≤ η := by
    have he1 : (0 : ℝ) ≤ (unitExp_box K q : ℕ) := Nat.cast_nonneg _
    have hM1 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    exact le_trans (mul_nonneg hδ.le (mul_nonneg hM1 he1)) hδη
  obtain ⟨G₁, -, a₁, b₁, c₁⟩ := h X₁ hX₁0 hX₁p q hq hqB M hM NF hNF hsize δ η hδ
    (by linarith) hδη hη c sg κ m
  obtain ⟨G₂, -, a₂, b₂, c₂⟩ := h X₂ (hX₁0.trans hX12) hX₂p q hq (hqB.trans hrpow) M hM NF hNF
    (hsize.trans hrpow) δ η hδ (by linarith) hδη hη c sg κ m
  have hsum := cellT_sub_eq ha β hq hM c sg κ m hX₁p hX12 s hs
  have hmain := main_term_eq ha β q c he hM hX₁p hX12 sg κ m
  have hLe := cellL_mul_pow (K := K) (M := M) he
  have hRcard : ((unitTransversal K (unitExp_box K q)).card : ℝ) =
      (torsionOrder K : ℝ) * ((unitExp_box K q : ℕ) : ℝ) ^ rank K := by
    rw [card_unitTransversal, Nat.cast_mul, Nat.cast_pow]
  rw [cellMn_eq, hRcard] at a₁ b₁ c₁ a₂ b₂ c₂
  obtain ⟨hJ0, hJw⟩ := cellJ_bounds β q c
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 4 / ((NF : ℝ) * δ ^ 2) := ⟨_, rfl⟩
  rw [← hε] at hε0 hεh a₁ b₁ c₁ a₂ b₂ c₂ ⊢
  obtain ⟨e, hee⟩ : ∃ e : ℕ, e = unitExp_box K q := ⟨_, rfl⟩
  rw [← hee] at he a₁ b₁ c₁ a₂ b₂ c₂ hmain hLe ⊢
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = dT K := ⟨_, rfl⟩
  rw [← hd] at a₁ b₁ c₁ a₂ b₂ c₂ hLe ⊢
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hw0 : (0 : ℝ) ≤ torsionOrder K := Nat.cast_nonneg _
  have her0 : (0 : ℝ) ≤ (e : ℝ) ^ rank K := pow_nonneg he0 _
  have hk : 0 ≤ C * ((torsionOrder K : ℝ) * (e : ℝ) ^ rank K) * (NF : ℝ) ^ d :=
    mul_nonneg (mul_nonneg hC (mul_nonneg hw0 her0)) (pow_nonneg hNF'.le _)
  have hE1 : C * ((torsionOrder K : ℝ) * (e : ℝ) ^ rank K) * (NF : ℝ) ^ d * X₁ *
      Real.log X₁ ^ (-A) ≤
      C * ((torsionOrder K : ℝ) * (e : ℝ) ^ rank K) * (NF : ℝ) ^ d * X₂ *
        Real.log X₁ ^ (-A) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX12 hk) hlg0
  have hE2 : C * ((torsionOrder K : ℝ) * (e : ℝ) ^ rank K) * (NF : ℝ) ^ d * X₂ *
      Real.log X₂ ^ (-A) ≤
      C * ((torsionOrder K : ℝ) * (e : ℝ) ^ rank K) * (NF : ℝ) ^ d * X₂ *
        Real.log X₁ ^ (-A) :=
    mul_le_mul_of_nonneg_left hlg21 (mul_nonneg hk hX₂p)
  have hE0 : 0 ≤ C * ((torsionOrder K : ℝ) * (e : ℝ) ^ rank K) * (NF : ℝ) ^ d * X₂ *
      Real.log X₁ ^ (-A) := mul_nonneg (mul_nonneg hk hX₂p) hlg0
  obtain ⟨hpuv, hp1, hp2⟩ := pu_sub_v_le d hε0 hεh hη0 hη
  have hr0 : 0 < (1 - ε) ^ d := pow_pos (by linarith only [hεh]) d
  have hM12 : (e : ℝ) ^ rank K * cellJ β q c * X₁ ≤ (e : ℝ) ^ rank K * cellJ β q c * X₂ :=
    mul_le_mul_of_nonneg_left hX12 (mul_nonneg her0 hJ0)
  have key := window_sub_bound (inv_mul_cancel₀ hr0.ne') hp1 hε0 (cellL_nonneg (K := K) e M)
    hM12 (pow_le_one₀ (sub_nonneg.2 hη) (sub_le_self 1 hη0) : (1 - η) ^ d ≤ 1)
    (one_le_pow₀ (by linarith only [hη0]) : 1 ≤ (1 + η / 2) ^ d) hE1 hE2 a₁ b₁ c₁ a₂ b₂ c₂
  rw [hsum] at key
  have e3 : cellL K e M * ((e : ℝ) ^ rank K * cellJ β q c * X₂ -
      (e : ℝ) ^ rank K * cellJ β q c * X₁) =
      (if Ideal.span {pt β c} ⊔ Ideal.span {(q : 𝓞 K)} * a = a then
        (dedekindZeta_residue K)⁻¹ / ((genGrid β q).card : ℝ) else 0) *
        volume.real (coordMap β ⁻¹' polarCell K M (X₁ * (Ideal.absNorm a : ℝ))
          (X₂ * (Ideal.absNorm a : ℝ)) sg κ m) := by
    rw [hmain]
    ring
  rw [e3] at key
  refine key.trans ?_
  have t1 : (((1 - ε) ^ d)⁻¹ * (1 + η / 2) ^ d - (1 - η) ^ d) *
      (cellL K e M * ((e : ℝ) ^ rank K * cellJ β q c * X₂)) ≤
      (3 ^ (d + 1) * (d : ℝ) * (η + ε)) * ((torsionOrder K : ℝ) * X₂ / (M : ℝ) ^ d) := by
    have h1 : cellL K e M * ((e : ℝ) ^ rank K * cellJ β q c * X₂) =
        1 / (M : ℝ) ^ d * (cellJ β q c * X₂) := by
      rw [← hLe]
      ring
    rw [h1]
    refine mul_le_mul hpuv ?_
      (mul_nonneg (by positivity) (mul_nonneg hJ0 hX₂p))
      (mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg d)) (add_nonneg hη0 hε0))
    rw [div_mul_eq_mul_div, one_mul]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hJw hX₂p) (pow_nonneg hM0 _)
  have h2a : (e : ℝ) ^ rank K * cellJ β q c * X₂ ≤
      (e : ℝ) ^ rank K * ((torsionOrder K : ℝ) * X₂) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hJw hX₂p) her0
  have t2 : ε * ((1 - ε) ^ d)⁻¹ * ((e : ℝ) ^ rank K * cellJ β q c * X₂) ≤
      ε * 2 ^ d * ((e : ℝ) ^ rank K * ((torsionOrder K : ℝ) * X₂)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hp2 hε0) h2a
      (mul_nonneg (mul_nonneg her0 hJ0) hX₂p) (mul_nonneg hε0 (by positivity))
  have t3 : (((1 - ε) ^ d)⁻¹ + 1 + ε * ((1 - ε) ^ d)⁻¹) *
      (C * ((torsionOrder K : ℝ) * (e : ℝ) ^ rank K) * (NF : ℝ) ^ d * X₂ *
        Real.log X₁ ^ (-A)) ≤
      3 * 2 ^ d * (C * ((torsionOrder K : ℝ) * (e : ℝ) ^ rank K) * (NF : ℝ) ^ d * X₂ *
        Real.log X₁ ^ (-A)) := by
    refine mul_le_mul_of_nonneg_right ?_ hE0
    have h1 : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
    have h2 := mul_le_mul hεh hp2 (by linarith only [hp1] : (0 : ℝ) ≤ ((1 - ε) ^ d)⁻¹)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    linarith only [h1, h2, hp2]
  refine (add_le_add (add_le_add t1 t2) t3).trans (le_of_eq ?_)
  ring

end ManinKP.Kai
