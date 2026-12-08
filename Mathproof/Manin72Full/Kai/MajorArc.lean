module

public import Mathproof.Manin72Full.Kai.Interface

@[expose] public section

/-! # K4: major arcs by block partial summation

For `θ` within `η` of `r/q` (coordinatewise), a linear-phase sum over `S ∩ [±N]^n` is bounded by
class-and-block sums: split `v` by its class mod `q` (where `e(⟨r/q, v⟩)` is constant) and by
blocks of side `h` (where `e(⟨θ − r/q, v⟩)` varies by at most `2π n η h`). Each class-and-block
piece is a sum over `S ∩ T_b ∩ {v ≡ c (q)}`, `T_b` a box, hence convex. -/

namespace ManinKP.Kai

open ManinKP.PrimeAP3 Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `⟨θ, x⟩` for real vectors. -/
noncomputable def dR (θ x : ι → ℝ) : ℝ := ∑ i, θ i * x i

lemma norm_eC_sub_le (a b : ℝ) : ‖eC a - eC b‖ ≤ 2 * Real.pi * |a - b| := by
  have h0 : eC a = eC b * eC (a - b) := by rw [← eC_add]; congr 1; ring
  have h1 : eC a - eC b = eC b * (eC (a - b) - 1) := by rw [h0]; ring
  rw [h1, norm_mul, norm_eC, one_mul]
  have h2 : eC (a - b) = Complex.exp (Complex.I * ((2 * Real.pi * (a - b) : ℝ) : ℂ)) := by
    unfold eC; congr 1; push_cast; ring
  rw [h2]
  calc _ ≤ ‖(2 * Real.pi * (a - b) : ℝ)‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = _ := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]

lemma eC_dot_congr (q : ℕ) (hq : 1 ≤ q) (r v c : ι → ℤ) (h : ∀ i, (q : ℤ) ∣ v i - c i) :
    eC (dot (fun i => (r i : ℝ) / q) v) = eC (dot (fun i => (r i : ℝ) / q) c) := by
  choose m hm using h
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have e : dot (fun i => (r i : ℝ) / q) v =
      dot (fun i => (r i : ℝ) / q) c + ((∑ i, r i * m i : ℤ) : ℝ) := by
    unfold dot; push_cast; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hv : (v i : ℝ) = c i + q * m i := by
      have : v i = c i + q * m i := by linarith [hm i]
      exact_mod_cast this
    rw [hv]; field_simp
  rw [e, eC_add, eC_int, mul_one]

lemma emod_eq_iff_dvd (v c : ℤ) (q : ℕ) (hc0 : 0 ≤ c) (hcq : c < q) :
    v % (q : ℤ) = c ↔ (q : ℤ) ∣ v - c := by
  constructor
  · intro h
    rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, h, Int.emod_eq_of_lt hc0 hcq, sub_self,
      Int.zero_emod]
  · rintro ⟨t, ht⟩
    have : v = c + (q : ℤ) * t := by linarith
    rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hc0 hcq]

/-- The block `T_b = {x : ⌊(x_i + k)/h⌋ = b_i}`. -/
noncomputable def blk (k : ℤ) (h : ℕ) (b : ι → ℤ) : Set (ι → ℝ) := {x | ∀ i, ⌊(x i + k) / h⌋ = b i}

lemma convex_blk (k : ℤ) (h : ℕ) (b : ι → ℤ) : Convex ℝ (blk k h b) := by
  intro x hx y hy s t hs ht hst i
  have hxi := Int.floor_eq_iff.1 (hx i)
  have hyi := Int.floor_eq_iff.1 (hy i)
  show ⌊((s • x + t • y) i + k) / h⌋ = b i
  rw [Int.floor_eq_iff]
  have e : ((s • x + t • y) i + k) / h = s * ((x i + k) / h) + t * ((y i + k) / h) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have : s * x i + t * y i + (k : ℝ) = s * (x i + k) + t * (y i + k) := by
      have : (k : ℝ) = (s + t) * k := by rw [hst, one_mul]
      nth_rewrite 1 [this]; ring
    rw [this, add_div, mul_div_assoc, mul_div_assoc]
  rw [e]
  have hb : (b i : ℝ) = s * b i + t * b i := by rw [← add_mul, hst, one_mul]
  have hb1 : (b i : ℝ) + 1 = s * (b i + 1) + t * (b i + 1) := by rw [← add_mul, hst, one_mul]
  constructor
  · have := mul_le_mul_of_nonneg_left hxi.1 hs
    have := mul_le_mul_of_nonneg_left hyi.1 ht
    linarith
  · rcases hs.lt_or_eq with hs' | hs'
    · have := mul_lt_mul_of_pos_left hxi.2 hs'
      have := mul_le_mul_of_nonneg_left hyi.2.le ht
      linarith
    · have ht' : 0 < t := by rw [← hs'] at hst; linarith
      have := mul_lt_mul_of_pos_left hyi.2 ht'
      have := mul_le_mul_of_nonneg_left hxi.2.le hs
      linarith

lemma card_Icc_zero (m : ℤ) (hm : 0 ≤ m) : ((Finset.Icc (0 : ℤ) m).card : ℝ) = m + 1 := by
  rw [Int.card_Icc, sub_zero]
  have h2 : (((m + 1).toNat : ℕ) : ℝ) = ((m + 1 : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ m + 1 by omega)
  rw [h2]; push_cast; ring

/-- **Major-arc bound by block partial summation.** -/
theorem majorArc_sum_le (N : ℝ) (hN : 0 ≤ N) (S : Set (ι → ℝ)) (hS : Convex ℝ S)
    (hSN : S ⊆ {v | ∀ i, |v i| ≤ N}) (f : (ι → ℤ) → ℝ) (q : ℕ) (hq : 1 ≤ q) (r : ι → ℤ)
    (θ : ι → ℝ) (η : ℝ) (hθ : ∀ i, |θ i - r i / q| ≤ η) (h : ℕ) (hh : 1 ≤ h) (E : ℝ)
    (hE : ∀ S' : Set (ι → ℝ), Convex ℝ S' → S' ⊆ {v | ∀ i, |v i| ≤ N} → ∀ c : ι → ℤ,
      |∑ v ∈ boxPts N S' q c, f v| ≤ E) :
    ‖∑ v ∈ boxPts N S 1 0, (f v : ℂ) * eC (dot θ v)‖ ≤
      (q : ℝ) ^ Fintype.card ι * (2 * N / h + 1) ^ Fintype.card ι * E +
        2 * Real.pi * (Fintype.card ι * η * h) * ∑ v ∈ boxPts N S 1 0, |f v| := by
  classical
  set k := ⌊N⌋ with hk
  have hk0 : 0 ≤ k := Int.floor_nonneg.2 hN
  have hkN : (k : ℝ) ≤ N := Int.floor_le N
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  have hqZ : (0 : ℤ) < q := by exact_mod_cast hq
  set P := boxPts N S 1 0 with hP
  set θ₀ : ι → ℝ := fun i => (r i : ℝ) / q with hθ₀
  set β' : ι → ℝ := fun i => θ i - θ₀ i with hβ'
  let bl : (ι → ℤ) → (ι → ℤ) := fun v i => ⌊((v i : ℝ) + k) / h⌋
  let cl : (ι → ℤ) → (ι → ℤ) := fun v i => v i % (q : ℤ)
  let tt : (ι → ℤ) → (ι → ℝ) := fun v i => (bl v i : ℝ) * h - k
  have hPbox : ∀ v ∈ P, ∀ i, -k ≤ v i ∧ v i ≤ k := by
    intro v hv i
    have := (Finset.mem_filter.1 hv).1
    rw [Fintype.mem_piFinset] at this
    exact Finset.mem_Icc.1 (this i)
  -- the phase splits
  have hsplit : ∀ v, eC (dot θ v) = eC (dot θ₀ v) * eC (dot β' v) := by
    intro v; rw [← eC_add]; congr 1
    unfold dot; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hβ']; ring
  -- block displacement
  have hdisp : ∀ v, ∀ i, 0 ≤ (v i : ℝ) - tt v i ∧ (v i : ℝ) - tt v i ≤ h := by
    intro v i
    have h1 := Int.floor_le (((v i : ℝ) + k) / h)
    have h2 := Int.lt_floor_add_one (((v i : ℝ) + k) / h)
    have h1' : (bl v i : ℝ) * h ≤ (v i : ℝ) + k := by
      have := mul_le_mul_of_nonneg_right h1 hhR.le
      rwa [div_mul_cancel₀ _ hhR.ne'] at this
    have h2' : (v i : ℝ) + k < ((bl v i : ℝ) + 1) * h := by
      have := mul_lt_mul_of_pos_right h2 hhR
      rwa [div_mul_cancel₀ _ hhR.ne'] at this
    simp only [tt]
    constructor <;> nlinarith
  have hphase : ∀ v, |dot β' v - dR β' (tt v)| ≤ Fintype.card ι * η * h := by
    intro v
    have e : dot β' v - dR β' (tt v) = ∑ i, β' i * ((v i : ℝ) - tt v i) := by
      unfold dot dR; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_; ring
    rw [e]
    calc |∑ i, β' i * ((v i : ℝ) - tt v i)| ≤ ∑ i, |β' i * ((v i : ℝ) - tt v i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : ι, η * h := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul]
          have hb : |β' i| ≤ η := hθ i
          have hd : |(v i : ℝ) - tt v i| ≤ h := by
            rw [abs_of_nonneg (hdisp v i).1]; exact (hdisp v i).2
          exact mul_le_mul hb hd (abs_nonneg _) ((abs_nonneg _).trans hb)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  -- decomposition into main + error
  set F : (ι → ℤ) → ℂ := fun v => (f v : ℂ) * eC (dot θ₀ v) * eC (dR β' (tt v)) with hF
  have hdecomp : ∑ v ∈ P, (f v : ℂ) * eC (dot θ v) = ∑ v ∈ P, F v +
      ∑ v ∈ P, (f v : ℂ) * eC (dot θ₀ v) * (eC (dot β' v) - eC (dR β' (tt v))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hsplit]; simp only [hF]; ring
  have herr : ‖∑ v ∈ P, (f v : ℂ) * eC (dot θ₀ v) * (eC (dot β' v) - eC (dR β' (tt v)))‖ ≤
      2 * Real.pi * (Fintype.card ι * η * h) * ∑ v ∈ P, |f v| := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [norm_mul, norm_mul, norm_eC, mul_one, Complex.norm_real, Real.norm_eq_abs]
    calc |f v| * ‖eC (dot β' v) - eC (dR β' (tt v))‖
        ≤ |f v| * (2 * Real.pi * (Fintype.card ι * η * h)) := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          exact (norm_eC_sub_le _ _).trans
            (mul_le_mul_of_nonneg_left (hphase v) (by positivity))
      _ = _ := by ring
  -- main term: fibres over (class, block)
  set Tc : Finset (ι → ℤ) := Fintype.piFinset fun _ : ι => Finset.Ico (0 : ℤ) q
  set Tb : Finset (ι → ℤ) := Fintype.piFinset fun _ : ι => Finset.Icc (0 : ℤ) ⌊(2 * k : ℝ) / h⌋
  have hmaps : ∀ v ∈ P, (cl v, bl v) ∈ Tc ×ˢ Tb := by
    intro v hv
    rw [Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset]
    refine ⟨fun i => Finset.mem_Ico.2 ⟨Int.emod_nonneg _ hqZ.ne', Int.emod_lt_of_pos _ hqZ⟩,
      fun i => Finset.mem_Icc.2 ⟨?_, ?_⟩⟩
    · have := (hPbox v hv i).1
      have : (0 : ℝ) ≤ (v i : ℝ) + k := by
        have : (0 : ℤ) ≤ v i + k := by omega
        exact_mod_cast this
      exact Int.floor_nonneg.2 (div_nonneg this hhR.le)
    · have := (hPbox v hv i).2
      have : (v i : ℝ) + k ≤ 2 * k := by
        have : v i + k ≤ 2 * k := by omega
        exact_mod_cast this
      exact Int.floor_le_floor (div_le_div_of_nonneg_right this hhR.le)
  have hfib : ∀ p ∈ Tc ×ˢ Tb, P.filter (fun v => (cl v, bl v) = p) =
      boxPts N (S ∩ blk k h p.2) q p.1 := by
    intro p hp
    rw [Finset.mem_product, Fintype.mem_piFinset] at hp
    ext v
    simp only [hP, boxPts, Finset.mem_filter, Set.mem_inter_iff, blk, Set.mem_setOf_eq,
      Prod.ext_iff]
    have hcl : cl v = p.1 ↔ ∀ i, (q : ℤ) ∣ v i - p.1 i := by
      rw [funext_iff]
      refine forall_congr' fun i => ?_
      have := Finset.mem_Ico.1 (hp.1 i)
      exact emod_eq_iff_dvd (v i) (p.1 i) q this.1 this.2
    have hbl : bl v = p.2 ↔ ∀ i, ⌊((v i : ℝ) + k) / h⌋ = p.2 i := funext_iff
    rw [hcl, hbl]
    constructor
    · rintro ⟨⟨hb, hS', _⟩, hc, hb'⟩; exact ⟨hb, ⟨hS', hb'⟩, hc⟩
    · rintro ⟨hb, ⟨hS', hb'⟩, hc⟩; exact ⟨⟨hb, hS', fun i => by simp⟩, hc, hb'⟩
  have hmain : ‖∑ v ∈ P, F v‖ ≤ ((Tc ×ˢ Tb).card : ℝ) * E := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine (norm_sum_le _ _).trans ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun p hp => ?_
    have hfac : ∑ v ∈ P with (cl v, bl v) = p, F v =
        eC (dot θ₀ p.1) * eC (dR β' (fun i => (p.2 i : ℝ) * h - k)) *
          ((∑ v ∈ P with (cl v, bl v) = p, f v : ℝ) : ℂ) := by
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hv' := (Finset.mem_filter.1 hv).2
      have hc : cl v = p.1 := by rw [← hv']
      have hb : bl v = p.2 := by rw [← hv']
      have hcls : eC (dot θ₀ v) = eC (dot θ₀ p.1) := by
        apply eC_dot_congr q hq r v p.1
        intro i
        have hp1 := (Finset.mem_product.1 hp).1
        rw [Fintype.mem_piFinset] at hp1
        have := Finset.mem_Ico.1 (hp1 i)
        exact (emod_eq_iff_dvd (v i) (p.1 i) q this.1 this.2).1 (congrFun hc i)
      have htt : tt v = fun i => (p.2 i : ℝ) * h - k := by
        funext i; simp only [tt]; rw [show bl v i = p.2 i from congrFun hb i]
      simp only [hF]
      rw [hcls, htt]; ring
    rw [hfac, norm_mul, norm_mul, norm_eC, norm_eC, one_mul, one_mul, Complex.norm_real,
      Real.norm_eq_abs, hfib p hp]
    exact hE _ (hS.inter (convex_blk k h p.2)) (Set.inter_subset_left.trans hSN) p.1
  have hcard : ((Tc ×ˢ Tb).card : ℝ) ≤
      (q : ℝ) ^ Fintype.card ι * (2 * N / h + 1) ^ Fintype.card ι := by
    rw [Finset.card_product, Nat.cast_mul]
    have hm0 : 0 ≤ ⌊(2 * k : ℝ) / h⌋ := Int.floor_nonneg.2 (by positivity)
    have h1 : (Tc.card : ℝ) = (q : ℝ) ^ Fintype.card ι := by
      simp only [Tc, Fintype.card_piFinset, Int.card_Ico, sub_zero, Int.toNat_natCast,
        Finset.prod_const, Finset.card_univ]
      push_cast; ring
    have h2 : (Tb.card : ℝ) = ((⌊(2 * k : ℝ) / h⌋ : ℝ) + 1) ^ Fintype.card ι := by
      simp only [Tb, Fintype.card_piFinset]
      push_cast
      rw [Finset.prod_congr rfl fun _ _ => card_Icc_zero _ hm0, Finset.prod_const,
        Finset.card_univ]
    rw [h1, h2]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    have := Int.floor_le ((2 * k : ℝ) / h)
    have : (2 * k : ℝ) / h ≤ 2 * N / h := div_le_div_of_nonneg_right (by linarith) hhR.le
    linarith
  have hE0 : 0 ≤ E := by
    have := hE S hS hSN 0; exact (abs_nonneg _).trans this
  rw [hdecomp]
  refine (norm_add_le _ _).trans (add_le_add ?_ herr)
  exact hmain.trans (mul_le_mul_of_nonneg_right hcard hE0)

end ManinKP.Kai
