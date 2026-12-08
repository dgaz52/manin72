module

public import Mathproof.Manin72Full.Kai.Pointwise
public import Mathproof.Manin72Full.Kai.MajorArc

@[expose] public section

/-! # K4: `KaiCor92U2` from the arc interface

`kaiCor92U2_of_arcs : BoxPNTError → CramerBoxCount → MinorArcPrimeBound → CramerMinorArc →
KaiCor92U2`.

* Every linear-phase sum of `1_S (Λ^a − Λ^a_{Cramér,Q})` over `[±N]^n_a` is
  `≤ C_E N^n (log N)^{−A'}`: on `MajorArc ((log N)^B) N θ` by block partial summation
  (`majorArc_sum_le`, blocks of side `⌈N/(log N)^G⌉`) and the two box counts with a common main
  term; off it by the two minor-arc Props (`B = max B₁ B₂`).
* `U²⁴ · (N/3)^{3n} ≤ sup² · (2N+1)^n · ‖f‖²_∞` (`gowersU2_pow_four_mul_le`, discrete Parseval) with
  `‖f‖_∞ ≤ C_M (log N)^D` (`pointwise_bound`). Taking `A' = 2A + D` gives `U² ≤ C (log N)^{−A}`.
-/

namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField Module Finset

lemma eventually_log_rpow_le (G : ℝ) : ∃ N₀ : ℝ, ∀ N ≥ N₀, Real.log N ^ G ≤ N := by
  have h := (isLittleO_log_rpow_rpow_atTop G one_pos).bound one_pos
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (h.and (Filter.eventually_gt_atTop (1 : ℝ)))
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨h1, h2⟩ := hN₀ N hN
  rw [Real.rpow_one, one_mul, Real.norm_eq_abs, Real.norm_eq_abs] at h1
  exact (le_abs_self _).trans (h1.trans (abs_of_pos (by linarith)).le)

lemma majorArc_mono {ι : Type*} {L L' N : ℝ} {θ : ι → ℝ} (hL : L ≤ L') (hN : 0 ≤ N)
    (h : MajorArc L N θ) : MajorArc L' N θ := by
  obtain ⟨q, hq1, hqL, r, hr⟩ := h
  exact ⟨q, hq1, hqL.trans hL, r, fun i => (hr i).trans (div_le_div_of_nonneg_right hL hN)⟩

/-- **K4 main theorem**: Kai Cor. 9.2 (`s = 1`) from the four arc Props. -/
theorem kaiCor92U2_of_arcs (hP : BoxPNTError) (hC : CramerBoxCount)
    (hM : MinorArcPrimeBound) (hCM : CramerMinorArc) : KaiCor92U2 := by
  intro K _ _ ι _ _ CK hCK a ha β hβ A hA
  classical
  obtain ⟨CM, D, hCM0, hD1, hpt⟩ := pointwise_bound ha β CK hCK hβ
  set n := Fintype.card ι with hn
  set A' : ℝ := 2 * A + D with hA'
  have hA'1 : 1 < A' := by linarith
  obtain ⟨B₁, C₁, N₁, hB₁, h1⟩ := hM K CK hCK a ha β hβ A' hA'1
  obtain ⟨B₂, C₂, N₂, hB₂, h2⟩ := hCM K CK hCK a ha β hβ A' hA'1
  set B := max B₁ B₂ with hBdef
  have hB : 0 < B := lt_max_of_lt_left hB₁
  set G : ℝ := B + D + A' with hG
  set A₃ : ℝ := B * n + G * n + A' with hA₃
  have hA₃1 : 1 < A₃ := by
    have : 0 ≤ B * n := by positivity
    have : 0 ≤ G * n := by
      have : 0 ≤ G := by rw [hG]; linarith
      positivity
    linarith
  obtain ⟨C₃, N₃, h3⟩ := hP K CK hCK a ha β hβ A₃ B hA₃1 hB
  obtain ⟨C₄, N₄, h4⟩ := hC K CK hCK a ha β hβ A₃ B hA₃1 hB
  obtain ⟨N₅, h5⟩ := eventually_log_rpow_le G
  set CE : ℝ := |C₁| + |C₂| + 3 ^ n * (|C₃| + |C₄|) + 4 * Real.pi * n * 3 ^ n * CM with hCE
  set KK : ℝ := CE ^ 2 * (3 ^ n * 3 ^ (3 * n) * CM ^ 2) with hKK
  refine ⟨KK ^ ((1 : ℝ) / 4), max (max (max N₁ N₂) (max N₃ N₄)) (max N₅ (max (Real.exp 1) 3)),
    ?_⟩
  intro N hN Q hQ1 hQ2 S hS hSN
  have hN1 : N₁ ≤ N := le_trans (by simp) hN
  have hN2 : N₂ ≤ N := le_trans (by simp) hN
  have hN3' : N₃ ≤ N := le_trans (by simp) hN
  have hN4 : N₄ ≤ N := le_trans (by simp) hN
  have hN5 : N₅ ≤ N := le_trans (by simp) hN
  have hNe : Real.exp 1 ≤ N := le_trans (by simp) hN
  have hN3 : 3 ≤ N := le_trans (by simp) hN
  have hN0 : 0 ≤ N := by linarith
  set ℓ := Real.log N with hℓ
  have hℓ1 : 1 ≤ ℓ := by
    rw [hℓ, ← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hNe
  have hℓ0 : 0 < ℓ := by linarith
  have hX0 : 0 ≤ (N : ℝ) ^ n * ℓ ^ (-A') := by positivity
  have hCE0 : 0 ≤ 3 ^ n * (|C₃| + |C₄|) + 4 * Real.pi * n * 3 ^ n * CM := by positivity
  -- the uniform phase bound
  have hE : ∀ θ : ι → ℝ, ‖∑ v ∈ boxPts N S 1 0, ((lam β v - cram Q β v : ℝ) : ℂ) *
      eC (dot θ v)‖ ≤ CE * N ^ n * ℓ ^ (-A') := by
    intro θ
    by_cases hmaj : MajorArc (ℓ ^ B) N θ
    · -- major arc
      obtain ⟨q, hq1, hqL, r, hr⟩ := hmaj
      have hGpos : 0 < ℓ ^ G := Real.rpow_pos_of_pos hℓ0 G
      have hNG : 1 ≤ N / ℓ ^ G := by rw [le_div_iff₀ hGpos]; linarith [h5 N hN5]
      set h := ⌈N / ℓ ^ G⌉₊ with hhdef
      have hh1 : 1 ≤ h := Nat.one_le_iff_ne_zero.2 (by
        rw [hhdef, Ne, Nat.ceil_eq_zero, not_le]; linarith)
      have hhge : N / ℓ ^ G ≤ h := Nat.le_ceil _
      have hhle : (h : ℝ) ≤ 2 * (N / ℓ ^ G) := by
        have := Nat.ceil_lt_add_one (show 0 ≤ N / ℓ ^ G by positivity)
        linarith
      set E₀ : ℝ := C₃ * N ^ n * ℓ ^ (-A₃) + C₄ * N ^ n * ℓ ^ (-A₃) with hE₀
      have hEcl : ∀ S' : Set (ι → ℝ), Convex ℝ S' → S' ⊆ {v | ∀ i, |v i| ≤ N} →
          ∀ c : ι → ℤ, |∑ v ∈ boxPts N S' q c, (lam β v - cram Q β v)| ≤ E₀ := by
        intro S' hS' hS'N c
        have ha3 := abs_le.1 (h3 N hN3' Q hQ1 hQ2 S' hS' hS'N q hq1 hqL c)
        have ha4 := abs_le.1 (h4 N hN4 Q hQ1 hQ2 S' hS' hS'N q hq1 hqL c)
        rw [Finset.sum_sub_distrib]
        exact abs_le.2 ⟨by linarith, by linarith⟩
      have hE₀0 : 0 ≤ E₀ := (abs_nonneg _).trans (hEcl S hS hSN 0)
      refine (majorArc_sum_le N hN0 S hS hSN (fun v => lam β v - cram Q β v) q hq1 r θ
        (ℓ ^ B / N) hr h hh1 E₀ hEcl).trans ?_
      -- first term
      have hq' : (q : ℝ) ^ n ≤ ℓ ^ (B * n) := by
        calc (q : ℝ) ^ n ≤ (ℓ ^ B) ^ n := pow_le_pow_left₀ (by positivity) hqL n
          _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hℓ0.le]
      have hblk : (2 * N / h + 1) ^ n ≤ 3 ^ n * ℓ ^ (G * n) := by
        have hhpos : (0 : ℝ) < h := by exact_mod_cast hh1
        have h2N : 2 * N / h ≤ 2 * ℓ ^ G := by
          calc 2 * N / h ≤ 2 * N / (N / ℓ ^ G) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hhge
            _ = 2 * ℓ ^ G := by field_simp
        have hG1 : 1 ≤ ℓ ^ G := Real.one_le_rpow hℓ1 (by
          rw [hG]; linarith)
        calc (2 * N / h + 1) ^ n ≤ (3 * ℓ ^ G) ^ n :=
              pow_le_pow_left₀ (by positivity) (by linarith) n
          _ = _ := by rw [mul_pow, ← Real.rpow_natCast (ℓ ^ G), ← Real.rpow_mul hℓ0.le]
      have hpow1 : ℓ ^ (B * n) * ℓ ^ (G * n) * ℓ ^ (-A₃) = ℓ ^ (-A') := by
        rw [← Real.rpow_add hℓ0, ← Real.rpow_add hℓ0]; congr 1; rw [hA₃]; ring
      have hT1 : (q : ℝ) ^ n * (2 * N / h + 1) ^ n * E₀ ≤
          3 ^ n * (|C₃| + |C₄|) * (N ^ n * ℓ ^ (-A')) := by
        calc (q : ℝ) ^ n * (2 * N / h + 1) ^ n * E₀
            ≤ ℓ ^ (B * n) * (3 ^ n * ℓ ^ (G * n)) * E₀ := by
              apply mul_le_mul_of_nonneg_right _ hE₀0
              exact mul_le_mul hq' hblk (by positivity) (by positivity)
          _ = 3 ^ n * (C₃ + C₄) * (N ^ n * (ℓ ^ (B * n) * ℓ ^ (G * n) * ℓ ^ (-A₃))) := by
              rw [hE₀]; ring
          _ = 3 ^ n * (C₃ + C₄) * (N ^ n * ℓ ^ (-A')) := by rw [hpow1]
          _ ≤ _ := by
              apply mul_le_mul_of_nonneg_right _ hX0
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              linarith [le_abs_self C₃, le_abs_self C₄]
      -- second term
      have hcardP : ((boxPts N S 1 0).card : ℝ) ≤ (3 * N) ^ n := by
        have h1' : ((boxPts N S 1 0).card : ℝ) ≤ ((boxZ (ι := ι) N).card : ℝ) := by
          exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
        refine h1'.trans ((card_boxZ_le N hN0).trans ?_)
        exact pow_le_pow_left₀ (by positivity) (by linarith) n
      have hsumf : ∑ v ∈ boxPts N S 1 0, |lam β v - cram Q β v| ≤
          (3 * N) ^ n * (CM * ℓ ^ D) := by
        calc ∑ v ∈ boxPts N S 1 0, |lam β v - cram Q β v|
            ≤ ∑ _v ∈ boxPts N S 1 0, CM * ℓ ^ D := by
              refine Finset.sum_le_sum fun v hv => hpt N hNe Q hQ2 v ?_
              exact (Finset.mem_filter.1 hv).1
          _ = ((boxPts N S 1 0).card : ℝ) * (CM * ℓ ^ D) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right hcardP (by positivity)
      have hηh : ℓ ^ B / N * h ≤ 2 * ℓ ^ (B - G) := by
        have hNpos : 0 < N := by linarith
        calc ℓ ^ B / N * h ≤ ℓ ^ B / N * (2 * (N / ℓ ^ G)) :=
              mul_le_mul_of_nonneg_left hhle (by positivity)
          _ = 2 * (ℓ ^ B / ℓ ^ G) := by field_simp
          _ = 2 * ℓ ^ (B - G) := by rw [Real.rpow_sub hℓ0]
      have hpow2 : ℓ ^ (B - G) * ℓ ^ D = ℓ ^ (-A') := by
        rw [← Real.rpow_add hℓ0]; congr 1; rw [hG]; ring
      have hT2 : 2 * Real.pi * (n * (ℓ ^ B / N) * h) *
          ∑ v ∈ boxPts N S 1 0, |lam β v - cram Q β v| ≤
          4 * Real.pi * n * 3 ^ n * CM * (N ^ n * ℓ ^ (-A')) := by
        calc 2 * Real.pi * (n * (ℓ ^ B / N) * h) *
              ∑ v ∈ boxPts N S 1 0, |lam β v - cram Q β v|
            = 2 * Real.pi * n * (ℓ ^ B / N * h) *
              ∑ v ∈ boxPts N S 1 0, |lam β v - cram Q β v| := by ring
          _ ≤ 2 * Real.pi * n * (2 * ℓ ^ (B - G)) * ((3 * N) ^ n * (CM * ℓ ^ D)) := by
              apply mul_le_mul _ hsumf (Finset.sum_nonneg fun _ _ => abs_nonneg _)
                (by positivity)
              exact mul_le_mul_of_nonneg_left hηh (by positivity)
          _ = 4 * Real.pi * n * 3 ^ n * CM * (N ^ n * (ℓ ^ (B - G) * ℓ ^ D)) := by
              rw [mul_pow]; ring
          _ = _ := by rw [hpow2]
      have hfin : 3 ^ n * (|C₃| + |C₄|) * (N ^ n * ℓ ^ (-A')) +
          4 * Real.pi * n * 3 ^ n * CM * (N ^ n * ℓ ^ (-A')) ≤ CE * N ^ n * ℓ ^ (-A') := by
        have : 3 ^ n * (|C₃| + |C₄|) + 4 * Real.pi * n * 3 ^ n * CM ≤ CE := by
          rw [hCE]; linarith [abs_nonneg C₁, abs_nonneg C₂]
        calc _ = (3 ^ n * (|C₃| + |C₄|) + 4 * Real.pi * n * 3 ^ n * CM) *
              (N ^ n * ℓ ^ (-A')) := by ring
          _ ≤ CE * (N ^ n * ℓ ^ (-A')) := mul_le_mul_of_nonneg_right this hX0
          _ = _ := by ring
      exact (add_le_add hT1 hT2).trans hfin
    · -- minor arc
      have hm1 : ¬ MajorArc (ℓ ^ B₁) N θ := fun h => hmaj (majorArc_mono
        (Real.rpow_le_rpow_of_exponent_le hℓ1 (le_max_left _ _)) hN0 h)
      have hm2 : ¬ MajorArc (ℓ ^ B₂) N θ := fun h => hmaj (majorArc_mono
        (Real.rpow_le_rpow_of_exponent_le hℓ1 (le_max_right _ _)) hN0 h)
      have e1 := h1 N hN1 S hS hSN θ hm1
      have e2 := h2 N hN2 Q hQ1 hQ2 S hS hSN θ hm2
      have hsub : ∑ v ∈ boxPts N S 1 0, ((lam β v - cram Q β v : ℝ) : ℂ) * eC (dot θ v) =
          ∑ v ∈ boxPts N S 1 0, (lam β v : ℂ) * eC (dot θ v) -
            ∑ v ∈ boxPts N S 1 0, (cram Q β v : ℂ) * eC (dot θ v) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        push_cast; ring
      rw [hsub]
      refine (norm_sub_le _ _).trans ?_
      have : C₁ + C₂ ≤ CE := by
        rw [hCE]; linarith [le_abs_self C₁, le_abs_self C₂]
      calc _ ≤ C₁ * N ^ n * ℓ ^ (-A') + C₂ * N ^ n * ℓ ^ (-A') := add_le_add e1 e2
        _ = (C₁ + C₂) * (N ^ n * ℓ ^ (-A')) := by ring
        _ ≤ CE * (N ^ n * ℓ ^ (-A')) := mul_le_mul_of_nonneg_right this hX0
        _ = _ := by ring
  -- U² bound
  have hU := gowersU2_pow_four_mul_le β N hN3 Q S (CE * N ^ n * ℓ ^ (-A')) (CM * ℓ ^ D) hE
    (fun v hv => hpt N hNe Q hQ2 v hv)
  set U := gowersU2 (cubeA β N) (kaiDiff Q β S) with hUdef
  set u := ℓ ^ (-A') with hu
  set w := ℓ ^ D with hw
  have huw : u * w = ℓ ^ (-2 * A) := by
    rw [hu, hw, ← Real.rpow_add hℓ0]; congr 1; rw [hA']; ring
  have hA2 : (ℓ ^ (-A)) ^ 2 = ℓ ^ (-2 * A) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hℓ0.le]; congr 1; push_cast; ring
  have h33 : (3 : ℝ) ^ (3 * n) * (N / 3) ^ (3 * n) = N ^ (3 * n) := by
    rw [← mul_pow]; congr 1; ring
  have hpos3 : (0 : ℝ) < (N / 3) ^ (3 * n) := by positivity
  have hU4 : U ^ 4 ≤ KK * (u * w) ^ 2 := by
    refine le_of_mul_le_mul_right ?_ hpos3
    calc U ^ 4 * (N / 3) ^ (3 * n)
        ≤ (CE * N ^ n * u) ^ 2 * ((2 * N + 1) ^ n * (CM * w) ^ 2) := hU
      _ ≤ (CE * N ^ n * u) ^ 2 * ((3 * N) ^ n * (CM * w) ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          exact pow_le_pow_left₀ (by positivity) (by linarith) n
      _ = CE ^ 2 * 3 ^ n * CM ^ 2 * (u * w) ^ 2 * N ^ (3 * n) := by
          rw [mul_pow]; ring
      _ = CE ^ 2 * 3 ^ n * CM ^ 2 * (u * w) ^ 2 * ((3 : ℝ) ^ (3 * n) * (N / 3) ^ (3 * n)) := by
          rw [h33]
      _ = KK * (u * w) ^ 2 * (N / 3) ^ (3 * n) := by rw [hKK]; ring
  have hKK0 : 0 ≤ KK := by positivity
  have hU0 : 0 ≤ U := by
    rw [hUdef]; unfold gowersU2
    exact Real.rpow_nonneg (div_nonneg (quadSum_re_nonneg _ _) (Nat.cast_nonneg _)) _
  have hY0 : 0 ≤ KK ^ ((1 : ℝ) / 4) * ℓ ^ (-A) := by positivity
  have hY4 : (KK ^ ((1 : ℝ) / 4) * ℓ ^ (-A)) ^ 4 = KK * (u * w) ^ 2 := by
    have hk : (KK ^ ((1 : ℝ) / 4)) ^ 4 = KK := by
      rw [show ((1 : ℝ) / 4) = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.rpow_inv_natCast_pow hKK0 (by norm_num)
    rw [mul_pow, hk, huw, ← hA2]; ring
  rw [← pow_le_pow_iff_left₀ hU0 hY0 (by norm_num : (4 : ℕ) ≠ 0), hY4]
  exact hU4

end ManinKP.Kai
