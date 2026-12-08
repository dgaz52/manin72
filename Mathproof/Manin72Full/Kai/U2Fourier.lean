module

public import Mathproof.Manin72Full.Kai.Interface

@[expose] public section

/-! # K4: `U²` is controlled by the sup of linear-phase sums (discrete Parseval)

For `g : ℤ^ι → ℝ` supported on a box `B` of radius `R` and `M > 4R`:
`Re quadSum_B(g) ≤ (sup_ξ |ĝ(ξ)|)² · Σ_B g²`, where `ĝ(ξ) = Σ_B g(v) e(⟨ξ, v⟩/M)`.
Proof: `quadSum = Σ_s r(s)²` (additive energy), `r̂ = ĝ²`, Parseval for `r` on `B + B`
(separated since `M > 4R`) and for `g` on `B`.
Then the transport of `quadSum`/`quadCount` from Kai's cube `[±N]^n_a ⊆ 𝓞_K` to coordinates.
-/

namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField Module Finset ComplexConjugate

section Transport

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq G] [DecidableEq H]

lemma quadSum_image (e : G →+ H) (he : Function.Injective e) (s : Finset G) (f : H → ℂ) :
    quadSum (s.image e) f = quadSum s (f ∘ e) := by
  unfold quadSum
  rw [Finset.sum_image (fun x _ y _ h => he h)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_image (fun x _ y _ h => he h)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_image (fun x _ y _ h => he h)]
  refine Finset.sum_congr rfl fun z _ => ?_
  have h1 : e y + e z - e x = e (y + z - x) := by simp [map_sub, map_add]
  have h2 : (e (y + z - x) ∈ s.image e) ↔ (y + z - x ∈ s) := by
    rw [Finset.mem_image]; constructor
    · rintro ⟨w, hw, hwe⟩; rwa [← he hwe]
    · intro h; exact ⟨_, h, rfl⟩
  rw [h1]
  by_cases h : y + z - x ∈ s
  · rw [if_pos (h2.2 h), if_pos h]; rfl
  · rw [if_neg (fun h' => h (h2.1 h')), if_neg h]

/-- Lower bound for `quadCount` from a sub-box mapped in. -/
lemma card_le_quadCount (e : G →+ H) (he : Function.Injective e) (A : Finset H) (s : Finset G)
    (hs : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, e x ∈ A ∧ e (y + z - x) ∈ A) :
    s.card ^ 3 ≤ quadCount A := by
  unfold quadCount
  have hinj : Set.InjOn (fun t : G × G × G => (e t.1, e t.2.1, e t.2.2)) ↑(s ×ˢ s ×ˢ s) := by
    intro t _ t' _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (he h.1) (Prod.ext (he h.2.1) (he h.2.2))
  calc s.card ^ 3 = (s ×ˢ s ×ˢ s).card := by simp [Finset.card_product]; ring
    _ = ((s ×ˢ s ×ˢ s).image fun t : G × G × G => (e t.1, e t.2.1, e t.2.2)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ _ := by
        apply Finset.card_le_card
        intro p hp
        simp only [Finset.mem_image, Finset.mem_product] at hp
        obtain ⟨⟨x, y, z⟩, ⟨hx, hy, hz⟩, rfl⟩ := hp
        simp only [Finset.mem_filter, Finset.mem_product]
        have h1 := hs x hx y hy z hz
        have h2 := hs y hy x hx x hx
        have h3 := hs z hz x hx x hx
        have e1 : e y + e z - e x = e (y + z - x) := by simp [map_sub, map_add]
        refine ⟨⟨h1.1, h2.1, h3.1⟩, ?_⟩
        rw [e1]; exact h1.2

end Transport

section Parseval

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Real representation function `r(s) = Σ_{a+d=s} g(a) g(d)`. -/
noncomputable def repR (B : Finset (ι → ℤ)) (g : (ι → ℤ) → ℝ) (s : ι → ℤ) : ℝ :=
  ∑ p ∈ (B ×ˢ B).filter (fun p => p.1 + p.2 = s), g p.1 * g p.2

lemma FT_sumset (M : ℕ) (B : Finset (ι → ℤ)) (g : (ι → ℤ) → ℝ) (ξ : ι → ℕ) :
    FT M (sumset B) (repR B g) 1 ξ = FT M B g 1 ξ ^ 2 := by
  unfold FT repR sumset
  simp only [Int.cast_one, one_mul]
  have h : ∀ s, ((∑ p ∈ (B ×ˢ B).filter (fun p => p.1 + p.2 = s), g p.1 * g p.2 : ℝ) : ℂ) *
      eC (ph M ξ s) = ∑ p ∈ (B ×ˢ B).filter (fun p => p.1 + p.2 = s),
        ((g p.1 : ℂ) * eC (ph M ξ p.1)) * ((g p.2 : ℂ) * eC (ph M ξ p.2)) := by
    intro s; push_cast; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← (Finset.mem_filter.1 hp).2, ph_add, eC_add]; ring
  simp_rw [h]
  rw [Finset.sum_fiberwise_of_maps_to (g := fun p : (ι → ℤ) × (ι → ℤ) => p.1 + p.2)
    (fun p hp => Finset.mem_image_of_mem _ hp), sq, Finset.sum_mul_sum, Finset.sum_product]

lemma sepMul_of_bound (M : ℕ) (R : ℤ) (A : Finset (ι → ℤ)) (hA : ∀ x ∈ A, ∀ i, |x i| ≤ R)
    (hM : 2 * R < M) : SepMul M 1 A := by
  intro x hx x' hx' hd
  funext i
  have h1 := abs_le.1 (hA x hx i)
  have h2 := abs_le.1 (hA x' hx' i)
  have hdi := hd i
  simp only [Pi.smul_apply, one_smul, Pi.sub_apply] at hdi
  have := Int.eq_zero_of_abs_lt_dvd hdi (abs_lt.2 ⟨by linarith, by linarith⟩)
  linarith

lemma mem_sumset_bound (B : Finset (ι → ℤ)) (R : ℤ) (hB : ∀ x ∈ B, ∀ i, |x i| ≤ R) :
    ∀ s ∈ sumset B, ∀ i, |s i| ≤ 2 * R := by
  intro s hs i
  unfold sumset at hs
  simp only [Finset.mem_image, Finset.mem_product] at hs
  obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩ := hs
  have h1 := abs_le.1 (hB x hx i)
  have h2 := abs_le.1 (hB y hy i)
  simp only [Pi.add_apply]
  exact abs_le.2 ⟨by linarith, by linarith⟩


/-- **`U²` sum ≤ sup² · L²** (discrete Parseval, real `g`). -/
theorem quadSum_re_le_sup (M : ℕ) (hM : 0 < M) (R : ℤ) (hR : 0 ≤ R) (B : Finset (ι → ℤ))
    (hB : ∀ x ∈ B, ∀ i, |x i| ≤ R) (hMR : 4 * R < M) (g : (ι → ℤ) → ℝ) (E : ℝ)
    (hE : ∀ ξ ∈ grid ι M, ‖FT M B g 1 ξ‖ ≤ E) :
    (quadSum B (fun v => (g v : ℂ))).re ≤ E ^ 2 * ∑ x ∈ B, g x ^ 2 := by
  have hMpos : (0 : ℝ) < (M : ℝ) ^ Fintype.card ι := by
    have : (0 : ℝ) < M := by exact_mod_cast hM
    positivity
  have h1 : (quadSum B (fun v => (g v : ℂ))).re = ∑ s ∈ sumset B, repR B g s ^ 2 := by
    rw [quadSum_re_eq]
    refine Finset.sum_congr rfl fun s _ => ?_
    have : repf B (fun v => (g v : ℂ)) s = ((repR B g s : ℝ) : ℂ) := by
      unfold repf repR; push_cast; rfl
    rw [this, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hsepS : SepMul M 1 (sumset B) :=
    sepMul_of_bound M (2 * R) _ (mem_sumset_bound B R hB) (by linarith)
  have hsepB : SepMul M 1 B := sepMul_of_bound M R B hB (by linarith)
  have hP1 := parseval M hM (sumset B) (repR B g) 1 hsepS
  have hP2 := parseval M hM B g 1 hsepB
  simp_rw [FT_sumset] at hP1
  have h4 : ∑ ξ ∈ grid ι M, ‖FT M B g 1 ξ ^ 2‖ ^ 2 ≤
      E ^ 2 * ∑ ξ ∈ grid ι M, ‖FT M B g 1 ξ‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ξ hξ => ?_
    rw [norm_pow]
    have hn := norm_nonneg (FT M B g 1 ξ)
    have hE' : ‖FT M B g 1 ξ‖ ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ hn (hE ξ hξ) 2
    calc (‖FT M B g 1 ξ‖ ^ 2) ^ 2 = ‖FT M B g 1 ξ‖ ^ 2 * ‖FT M B g 1 ξ‖ ^ 2 := sq _
      _ ≤ E ^ 2 * ‖FT M B g 1 ξ‖ ^ 2 := mul_le_mul_of_nonneg_right hE' (by positivity)
  rw [hP1, hP2] at h4
  rw [h1]
  refine le_of_mul_le_mul_left ?_ hMpos
  have e : E ^ 2 * ((M : ℝ) ^ Fintype.card ι * ∑ x ∈ B, g x ^ 2) =
      (M : ℝ) ^ Fintype.card ι * (E ^ 2 * ∑ x ∈ B, g x ^ 2) := by ring
  rw [← e]; exact h4

end Parseval

/-! ## Kai's cube in coordinates -/

section Cube

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `pt β` as an additive map. -/
noncomputable def ptHom {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) : (ι → ℤ) →+ 𝓞 K :=
  (a.subtype.toAddMonoidHom).comp β.equivFun.symm.toLinearMap.toAddMonoidHom

lemma ptHom_apply {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (v : ι → ℤ) : ptHom β v = pt β v := rfl

lemma ptHom_injective {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) : Function.Injective (ptHom β) := by
  intro v w h
  have h' : (β.equivFun.symm v : a) = β.equivFun.symm w := Subtype.ext h
  exact β.equivFun.symm.injective h'

lemma pt_mem {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (v : ι → ℤ) : pt β v ∈ a :=
  (β.equivFun.symm v).2

lemma repr_pt {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (v : ι → ℤ) (i : ι) :
    β.repr ⟨pt β v, pt_mem β v⟩ i = v i := by
  have h1 : (⟨pt β v, pt_mem β v⟩ : a) = β.equivFun.symm v := rfl
  rw [h1]
  have := congrFun (β.equivFun.apply_symm_apply v) i
  rwa [Basis.equivFun_apply] at this

/-- The box `[−⌊N⌋, ⌊N⌋]^ι`. -/
noncomputable def boxZ (N : ℝ) : Finset (ι → ℤ) := Fintype.piFinset fun _ : ι => Finset.Icc (-⌊N⌋) ⌊N⌋

lemma mem_boxZ {N : ℝ} {v : ι → ℤ} : v ∈ boxZ N ↔ ∀ i, |v i| ≤ ⌊N⌋ := by
  simp only [boxZ, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]

lemma cubeA_eq {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (N : ℝ) [DecidableEq (𝓞 K)] :
    cubeA β N = (boxZ N).image (ptHom β) := by
  ext x
  simp only [cubeA, boxZ, Finset.mem_image]
  rfl

open Classical in
/-- `1_S (Λ − Cr)` in coordinates. -/
noncomputable def gR (Q : ℝ) {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (S : Set (ι → ℝ))
    (v : ι → ℤ) : ℝ :=
  if (fun i => (v i : ℝ)) ∈ S then lam β v - cram Q β v else 0

lemma kaiDiff_pt (Q : ℝ) {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (S : Set (ι → ℝ)) (v : ι → ℤ) :
    kaiDiff Q β S (pt β v) = ((gR Q β S v : ℝ) : ℂ) := by
  unfold kaiDiff gR
  rw [dif_pos (pt_mem β v)]
  have hrep : (fun i => (β.repr ⟨pt β v, pt_mem β v⟩ i : ℝ)) = fun i => (v i : ℝ) := by
    funext i; rw [repr_pt]
  by_cases h : (fun i => (v i : ℝ)) ∈ S
  · rw [if_pos (by rw [hrep]; exact h), if_pos h]; rfl
  · rw [if_neg (by rw [hrep]; exact h), if_neg h]; simp

lemma FT_gR (Q : ℝ) {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (S : Set (ι → ℝ)) (N : ℝ) (M : ℕ)
    (ξ : ι → ℕ) :
    FT M (boxZ N) (gR Q β S) 1 ξ = ∑ v ∈ boxPts N S 1 0,
      ((lam β v - cram Q β v : ℝ) : ℂ) * eC (dot (fun i => (ξ i : ℝ) / M) v) := by
  unfold FT boxPts
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hph : ((1 : ℤ) : ℝ) * ph M ξ v = dot (fun i => (ξ i : ℝ) / M) v := by
    unfold ph dot
    rw [Int.cast_one, one_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hph]
  unfold gR
  by_cases h : (fun i => (v i : ℝ)) ∈ S
  · rw [if_pos h, if_pos ⟨h, fun i => by simp⟩]
  · rw [if_neg h, if_neg (fun h' => h h'.1)]; simp

lemma card_boxZ_le (N : ℝ) (hN : 0 ≤ N) :
    ((boxZ (ι := ι) N).card : ℝ) ≤ (2 * N + 1) ^ Fintype.card ι := by
  have hk : 0 ≤ ⌊N⌋ := Int.floor_nonneg.2 hN
  unfold boxZ
  rw [card_piFinset_Icc _ hk]
  apply pow_le_pow_left₀ (by positivity)
  have := Int.floor_le N
  linarith

open Classical in
/-- **`U²` on Kai's cube ≤ sup of linear-phase sums × L²**, finite form:
`‖f‖⁴_{U²} · (N/3)^{3n} ≤ E² (2N+1)^n Mx²` when every phase sum of `1_S(Λ−Cr)` is `≤ E` and
`|Λ − Cr| ≤ Mx` on the box. -/
theorem gowersU2_pow_four_mul_le {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (N : ℝ) (hN : 3 ≤ N)
    (Q : ℝ) (S : Set (ι → ℝ)) (E Mx : ℝ)
    (hE : ∀ θ : ι → ℝ,
      ‖∑ v ∈ boxPts N S 1 0, ((lam β v - cram Q β v : ℝ) : ℂ) * eC (dot θ v)‖ ≤ E)
    (hMx : ∀ v ∈ boxZ N, |lam β v - cram Q β v| ≤ Mx) :
    gowersU2 (cubeA β N) (kaiDiff Q β S) ^ 4 * (N / 3) ^ (3 * Fintype.card ι) ≤
      E ^ 2 * ((2 * N + 1) ^ Fintype.card ι * Mx ^ 2) := by
  set k := ⌊N⌋ with hk
  have hk0 : 0 ≤ k := Int.floor_nonneg.2 (by linarith)
  have hkN : (k : ℝ) ≤ N := Int.floor_le N
  have hkN' : N - 1 < (k : ℝ) := Int.sub_one_lt_floor N
  have hk3 : 3 ≤ k := Int.le_floor.2 (by exact_mod_cast hN)
  -- transport
  have hQS : quadSum (cubeA β N) (kaiDiff Q β S) =
      quadSum (boxZ N) (fun v => ((gR Q β S v : ℝ) : ℂ)) := by
    rw [cubeA_eq, quadSum_image _ (ptHom_injective β)]
    congr 1; funext v; exact kaiDiff_pt Q β S v
  -- quadCount lower bound
  set m := k / 3 with hm
  have hm0 : 0 ≤ m := Int.ediv_nonneg hk0 (by norm_num)
  have h3m : 3 * m ≤ k := by omega
  have hsub : (boxZ (ι := ι) (m : ℝ)).card ^ 3 ≤ quadCount (cubeA β N) := by
    rw [cubeA_eq]
    apply card_le_quadCount _ (ptHom_injective β)
    intro x hx y hy z hz
    rw [mem_boxZ, Int.floor_intCast] at hx hy hz
    refine ⟨Finset.mem_image_of_mem _ (mem_boxZ.2 fun i => (hx i).trans (by omega)),
      Finset.mem_image_of_mem _ (mem_boxZ.2 fun i => ?_)⟩
    have h1 := abs_le.1 (hx i); have h2 := abs_le.1 (hy i); have h3 := abs_le.1 (hz i)
    simp only [Pi.sub_apply, Pi.add_apply]
    exact abs_le.2 ⟨by omega, by omega⟩
  have hcardm : ((boxZ (ι := ι) (m : ℝ)).card : ℝ) = (2 * m + 1) ^ Fintype.card ι := by
    unfold boxZ; rw [Int.floor_intCast]; exact_mod_cast card_piFinset_Icc m hm0
  have hmN : N / 3 ≤ 2 * (m : ℝ) + 1 := by
    have : (k : ℝ) < 3 * m + 3 := by
      have : k < 3 * m + 3 := by omega
      exact_mod_cast this
    have hm1 : (1 : ℝ) ≤ m := by
      have : (1 : ℤ) ≤ m := by omega
      exact_mod_cast this
    linarith
  have hqc : (N / 3) ^ (3 * Fintype.card ι) ≤ (quadCount (cubeA β N) : ℝ) := by
    calc (N / 3) ^ (3 * Fintype.card ι) ≤ (2 * (m : ℝ) + 1) ^ (3 * Fintype.card ι) :=
          pow_le_pow_left₀ (by positivity) hmN _
      _ = ((boxZ (ι := ι) (m : ℝ)).card : ℝ) ^ 3 := by rw [hcardm, ← pow_mul, mul_comm (Fintype.card ι) 3]
      _ ≤ _ := by exact_mod_cast hsub
  have hqpos : (0 : ℝ) < quadCount (cubeA β N) :=
    lt_of_lt_of_le (by positivity) hqc
  -- U⁴ = re / qc
  have hre0 : 0 ≤ (quadSum (cubeA β N) (kaiDiff Q β S)).re := quadSum_re_nonneg _ _
  have hU4 : gowersU2 (cubeA β N) (kaiDiff Q β S) ^ 4 =
      (quadSum (cubeA β N) (kaiDiff Q β S)).re / quadCount (cubeA β N) := by
    unfold gowersU2
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hre0 hqpos.le)]
    norm_num
  -- Fourier bound with M = 4k+1
  have hMpos : 0 < 4 * k.toNat + 1 := by omega
  have hre : (quadSum (cubeA β N) (kaiDiff Q β S)).re ≤
      E ^ 2 * ∑ x ∈ boxZ N, gR Q β S x ^ 2 := by
    rw [hQS]
    refine quadSum_re_le_sup (4 * k.toNat + 1) hMpos k hk0 (boxZ N)
      (fun x hx => mem_boxZ.1 hx) (by push_cast; omega) _ E fun ξ _ => ?_
    rw [FT_gR]; exact hE _
  have hMx0 : 0 ≤ Mx := (abs_nonneg _).trans (hMx 0 (mem_boxZ.2 fun i => by simpa using hk0))
  have hL2 : ∑ x ∈ boxZ N, gR Q β S x ^ 2 ≤ (2 * N + 1) ^ Fintype.card ι * Mx ^ 2 := by
    calc ∑ x ∈ boxZ N, gR Q β S x ^ 2 ≤ ∑ x ∈ boxZ (ι := ι) N, Mx ^ 2 := by
          refine Finset.sum_le_sum fun v hv => ?_
          rw [← sq_abs]
          apply pow_le_pow_left₀ (abs_nonneg _)
          unfold gR; split_ifs
          · exact hMx v hv
          · simpa using hMx0
      _ = ((boxZ (ι := ι) N).card : ℝ) * Mx ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (card_boxZ_le N (by linarith)) (by positivity)
  have hE0 : 0 ≤ E ^ 2 := sq_nonneg _
  rw [hU4]
  calc (quadSum (cubeA β N) (kaiDiff Q β S)).re / quadCount (cubeA β N) *
        (N / 3) ^ (3 * Fintype.card ι)
      ≤ (quadSum (cubeA β N) (kaiDiff Q β S)).re / quadCount (cubeA β N) *
        quadCount (cubeA β N) :=
        mul_le_mul_of_nonneg_left hqc (div_nonneg hre0 hqpos.le)
    _ = (quadSum (cubeA β N) (kaiDiff Q β S)).re := div_mul_cancel₀ _ hqpos.ne'
    _ ≤ E ^ 2 * ∑ x ∈ boxZ N, gR Q β S x ^ 2 := hre
    _ ≤ _ := mul_le_mul_of_nonneg_left hL2 hE0

end Cube

end ManinKP.Kai
