module

public import Mathproof.Manin72Full.Kai.TypeIIFinalTotal
public import Mathproof.Manin72Full.Kai.MinorTypeIWideMain

@[expose] public section

/-! # F13: `typeIIFinal : TypeIIFinal`

Scale matching and asymptotics on top of `typeII_total_le` (F13) and `typeICountWide` (F12).

With `ℓ = log N`, `R = ⌊N⌋`, `r` the unit rank, `e₁ = 8 + 2r`, `e₃ = r + 4`:
* Type I is used at the single scale `N' = k R` (`k = ⌈Ct⌉`), with `A₁ = 2A + e₁`, range exponent
  `c₁ = A + e₃ + 2`, and `U_w = Ct R^n / D₁`, `D₁² = R^n ℓ^{-(A + e₃)}`.
* Off the major arcs at level `ℓ^{B₁+1}` and scale `N`, `θ` is off the major arcs at level
  `(log N')^{B₁}` and scale `N'`.
* `B = B₁ + 1`, `c = A₁`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ManinKP.Kai.TypeII

open ManinKP.PrimeAP3 NumberField Module Finset

open scoped Classical

lemma majorArc_rescale {ι : Type*} [Fintype ι] {L L' N N' : ℝ} {θ : ι → ℝ} (hL : L' ≤ L)
    (hLN : L' / N' ≤ L / N) (h : MajorArc L' N' θ) : MajorArc L N θ := by
  obtain ⟨q, hq1, hqL, r, hr⟩ := h
  exact ⟨q, hq1, hqL.trans hL, r, fun i => (hr i).trans hLN⟩

lemma exists_log_rpow_le (g : ℝ) : ∃ N₂ : ℝ, ∀ N, N₂ ≤ N → Real.log N ^ g ≤ N / 2 := by
  have h := (isLittleO_log_rpow_rpow_atTop g zero_lt_one).bound (half_pos one_pos)
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp h
  refine ⟨max N₂ 1, fun N hN => ?_⟩
  have h1 := hN₂ N (le_trans (le_max_left _ _) hN)
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  rw [Real.rpow_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by linarith : (0 : ℝ) < N)]
    at h1
  have := le_abs_self (Real.log N ^ g)
  linarith

lemma rpow_fact1 {l : ℝ} (hl : 0 < l) (A : ℝ) (e : ℕ) :
    l ^ e * l ^ (-(2 * A + (e : ℝ))) = (l ^ (-A)) ^ 2 := by
  rw [← Real.rpow_natCast l e, ← Real.rpow_add hl, ← Real.rpow_natCast (l ^ (-A)) 2,
    ← Real.rpow_mul hl.le]
  congr 1
  push_cast
  ring

lemma rpow_fact2 {l : ℝ} (hl : 0 < l) (A : ℝ) (e : ℕ) :
    l ^ e * l ^ (-(A + (e : ℝ))) = l ^ (-A) := by
  rw [← Real.rpow_natCast l e, ← Real.rpow_add hl]
  congr 1
  ring

section Majorant

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- K3/F12's Type I majorant on `idealsNormLe K Uw`, extended by the trivial bound, in F2's
`latticeIn`/`eK` form. -/
lemma exists_typeI_majorant {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (θ : ι → ℝ) (N' : ℤ) (Uw : ℝ)
    (T₀ : Ideal (𝓞 K) → ℝ)
    (h₀ : ∀ d ∈ idealsNormLe K Uw, ∀ S : Set (ι → ℝ), Convex ℝ S →
      ‖∑ v ∈ (boxPts (N' : ℝ) S 1 0).filter (fun v => pt β v ∈ d * a), eC (dot θ v)‖ ≤ T₀ d) :
    ∃ T : Ideal (𝓞 K) → ℝ, (∀ 𝔣, 0 ≤ T 𝔣) ∧
      (∀ 𝔣 : Ideal (𝓞 K), 𝔣 ≠ ⊥ → ∀ S'' : Set (ι → ℝ), Convex ℝ S'' →
        ‖∑ v ∈ (latticeIn S'' N').filter (fun v => pt β v ∈ 𝔣 * a), eK (ph θ v)‖ ≤ T 𝔣) ∧
      ∑ 𝔣 ∈ idealsNormLe K Uw, T 𝔣 = ∑ 𝔣 ∈ idealsNormLe K Uw, T₀ 𝔣 := by
  have key : ∀ d ∈ idealsNormLe K Uw, ∀ S : Set (ι → ℝ), Convex ℝ S →
      ‖∑ v ∈ (latticeIn S N').filter (fun v => pt β v ∈ d * a), eK (ph θ v)‖ ≤ T₀ d := by
    intro d hd S hS
    have := h₀ d hd S hS
    rw [boxPts_one_zero, Int.floor_intCast] at this
    simpa only [eK_eq_eC, ph_eq_dot] using this
  refine ⟨fun 𝔣 => if 𝔣 ∈ idealsNormLe K Uw then T₀ 𝔣 else
    ((latticeIn (Set.univ : Set (ι → ℝ)) N').card : ℝ), ?_, ?_, ?_⟩
  · intro 𝔣
    show 0 ≤ if 𝔣 ∈ idealsNormLe K Uw then T₀ 𝔣 else _
    split_ifs with h
    · exact le_trans (norm_nonneg _) (key 𝔣 h Set.univ convex_univ)
    · positivity
  · intro 𝔣 h𝔣 S'' hS''
    show _ ≤ if 𝔣 ∈ idealsNormLe K Uw then T₀ 𝔣 else _
    split_ifs with h
    · exact key 𝔣 h S'' hS''
    · refine (norm_sum_le _ _).trans ?_
      have h1 : ∑ v ∈ (latticeIn S'' N').filter (fun v => pt β v ∈ 𝔣 * a), ‖eK (ph θ v)‖ =
          (((latticeIn S'' N').filter (fun v => pt β v ∈ 𝔣 * a)).card : ℝ) := by
        simp [norm_eK]
      rw [h1]
      have h2 : (latticeIn S'' N').filter (fun v => pt β v ∈ 𝔣 * a) ⊆
          latticeIn (Set.univ : Set (ι → ℝ)) N' := fun v hv =>
        mem_latticeIn.mpr ⟨(mem_latticeIn.mp (mem_filter.mp hv).1).1, Set.mem_univ _⟩
      exact_mod_cast card_le_card h2
  · exact sum_congr rfl fun 𝔣 h => by simp [h]

end Majorant

set_option maxHeartbeats 1600000 in
/-- **The final Type II estimate**, from the wide Type I count. -/
theorem typeIIFinal_of_wide (hW : TypeICountWide) : TypeIIFinal := by
  intro K _ _ ι _ _ CK hCK a ha β hβ A hA
  have hn : Fintype.card ι = finrank ℚ K := card_eq_finrank_Q β ha
  have hn0 : 0 < finrank ℚ K := finrank_pos
  obtain ⟨Ct, hCt1, hTot⟩ := typeII_total_le ha β
  have hCt0 : 0 ≤ Ct := by linarith
  set e₁ : ℕ := 8 + 2 * NumberField.Units.rank K with he₁
  set e₃ : ℕ := NumberField.Units.rank K + 4 with he₃
  have he₁0 : (0 : ℝ) ≤ (e₁ : ℝ) := Nat.cast_nonneg _
  have he₃0 : (0 : ℝ) ≤ (e₃ : ℝ) := Nat.cast_nonneg _
  set A₁ : ℝ := 2 * A + (e₁ : ℝ) with hA₁def
  set g : ℝ := A + (e₃ : ℝ) with hgdef
  have hA₁ : 0 < A₁ := by rw [hA₁def]; linarith
  have hg : 0 < g := by rw [hgdef]; linarith
  obtain ⟨B₁, C₁, N₁, hB₁, H⟩ := hW K CK hCK a ha β hβ A₁ hA₁ (g + 2) (by linarith)
  obtain ⟨N₂, hN₂⟩ := exists_log_rpow_le g
  set k : ℕ := ⌈Ct⌉₊ with hkdef
  have hk : Ct ≤ (k : ℝ) := Nat.le_ceil Ct
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := hCt1.trans hk
  have h2A : (0 : ℝ) < (2 : ℝ) ^ A₁ := Real.rpow_pos_of_pos two_pos _
  have h2B : (0 : ℝ) < (2 : ℝ) ^ B₁ := Real.rpow_pos_of_pos two_pos _
  have h2g : (1 : ℝ) ≤ (2 : ℝ) ^ g := Real.one_le_rpow one_le_two hg.le
  set τ₁ : ℝ := |C₁| * (k : ℝ) ^ finrank ℚ K * (2 : ℝ) ^ A₁ with hτ₁
  have hτ₁0 : 0 ≤ τ₁ := by rw [hτ₁]; positivity
  set Kb : ℝ := Ct * 2 ^ e₁ * (2 + τ₁) with hKb
  have hKb0 : 0 ≤ Kb := by rw [hKb]; positivity
  set q : ℝ := (2 : ℝ) ^ g * Ct ^ 2 with hq
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  set L₀ : ℝ := 2 + 2 * (2 : ℝ) ^ B₁ + 4 * q with hL₀
  refine ⟨B₁ + 1, A₁, Ct * Real.sqrt Kb + Ct * 2 ^ e₃,
    max (max 4 (k : ℝ)) (max (2 * N₁) (max (Real.exp L₀) N₂)), by linarith, hA₁, ?_⟩
  intro N hN U V hU hV X S hS θ hθ
  have hN4 : 4 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNk : (k : ℝ) ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNN₁ : 2 * N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNexp : Real.exp L₀ ≤ N :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hN
  have hNN₂ : N₂ ≤ N :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hN
  have hN0 : 0 < N := by linarith
  set l : ℝ := Real.log N with hl
  have hlL : L₀ ≤ l := (Real.le_log_iff_exp_le hN0).mpr hNexp
  have hl2 : 2 ≤ l := by rw [hL₀] at hlL; linarith
  have hlB : 2 * (2 : ℝ) ^ B₁ ≤ l := by rw [hL₀] at hlL; linarith
  have hlq : 4 * q ≤ l := by rw [hL₀] at hlL; linarith
  have hl0 : 0 < l := by linarith
  have hlogg : l ^ g ≤ N / 2 := hN₂ N hNN₂
  set R : ℤ := ⌊N⌋ with hRdef
  have hRle : (R : ℝ) ≤ N := Int.floor_le N
  have hRgt : N - 1 < (R : ℝ) := Int.sub_one_lt_floor N
  have hRhalf : N / 2 ≤ (R : ℝ) := by linarith
  have hRr1 : (1 : ℝ) ≤ (R : ℝ) := by linarith
  have hR : 1 ≤ R := by exact_mod_cast hRr1
  have hlR_le : Real.log R ≤ l := Real.log_le_log (by linarith) hRle
  have hlR_ge : l / 2 ≤ Real.log R := by
    have h1 : Real.log (N / 2) ≤ Real.log R := Real.log_le_log (by linarith) hRhalf
    rw [Real.log_div (by linarith) (by norm_num)] at h1
    have h2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    linarith
  set N' : ℤ := (k : ℤ) * R with hN'def
  have hN'eq : (N' : ℝ) = (k : ℝ) * (R : ℝ) := by rw [hN'def]; push_cast; ring
  have hN'ge : (R : ℝ) ≤ (N' : ℝ) := by rw [hN'eq]; nlinarith
  have hN'le : (N' : ℝ) ≤ N * N := by
    rw [hN'eq]; exact mul_le_mul hNk hRle (by linarith) (by linarith)
  have hN'0 : (0 : ℝ) < (N' : ℝ) := by linarith
  set y : ℝ := Real.log (N' : ℝ) with hy
  have hy_ge : l / 2 ≤ y := hlR_ge.trans (Real.log_le_log (by linarith) hN'ge)
  have hy_le : y ≤ 2 * l := by
    have := Real.log_le_log hN'0 hN'le
    rw [Real.log_mul hN0.ne' hN0.ne'] at this
    linarith
  have hy0 : 0 < y := by linarith
  -- the minor arc at scale N'
  have hminor : ¬ MajorArc (y ^ B₁) (N' : ℝ) θ := by
    intro hmaj
    apply hθ
    have hyB : y ^ B₁ ≤ (2 : ℝ) ^ B₁ * l ^ B₁ := by
      rw [← Real.mul_rpow (by norm_num) hl0.le]
      exact Real.rpow_le_rpow hy0.le hy_le hB₁.le
    have hlB1 : l ^ (B₁ + 1) = l ^ B₁ * l := by rw [Real.rpow_add hl0, Real.rpow_one]
    have hlB0 : 0 ≤ l ^ B₁ := Real.rpow_nonneg hl0.le _
    refine majorArc_rescale ?_ ?_ hmaj
    · rw [hlB1]
      calc y ^ B₁ ≤ (2 : ℝ) ^ B₁ * l ^ B₁ := hyB
        _ = l ^ B₁ * (2 : ℝ) ^ B₁ := by ring
        _ ≤ l ^ B₁ * l := mul_le_mul_of_nonneg_left (by linarith) hlB0
    · rw [div_le_div_iff₀ hN'0 hN0]
      calc y ^ B₁ * N ≤ (2 : ℝ) ^ B₁ * l ^ B₁ * N := mul_le_mul_of_nonneg_right hyB hN0.le
        _ = l ^ B₁ * (2 * (2 : ℝ) ^ B₁) * (N / 2) := by ring
        _ ≤ l ^ B₁ * l * (N' : ℝ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hlB hlB0) (hRhalf.trans hN'ge)
              (by linarith) (mul_nonneg hlB0 hl0.le)
        _ = l ^ (B₁ + 1) * (N' : ℝ) := by rw [hlB1]
  -- sizes
  set Rn : ℝ := (R : ℝ) ^ finrank ℚ K with hRn
  set Nn : ℝ := N ^ finrank ℚ K with hNn
  have hRn0 : 0 < Rn := by rw [hRn]; positivity
  have hNn0 : 0 ≤ Nn := by rw [hNn]; positivity
  have hRnR : (R : ℝ) ≤ Rn := le_self_pow₀ hRr1 hn0.ne'
  have hRnN : Rn ≤ Nn := pow_le_pow_left₀ (by linarith) hRle _
  have hlg1 : 1 ≤ l ^ g := Real.one_le_rpow (by linarith) hg.le
  have hlg0 : 0 < l ^ g := by linarith
  have hgRn : l ^ g ≤ Rn := by linarith
  set D2 : ℝ := Rn * l ^ (-g) with hD2
  have hD2eq : D2 = Rn / l ^ g := by rw [hD2, Real.rpow_neg hl0.le, div_eq_mul_inv]
  have hD2ge : 1 ≤ D2 := by rw [hD2eq, one_le_div hlg0]; exact hgRn
  have hD2le : D2 ≤ Rn := by rw [hD2eq]; exact div_le_self hRn0.le hlg1
  set D₁ : ℝ := Real.sqrt D2 with hD₁def
  have hD₁ : 1 ≤ D₁ := by
    rw [hD₁def, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt hD2ge
  have hD₁sq : D₁ ^ 2 = D2 := Real.sq_sqrt (by linarith)
  have hD₁R : D₁ ≤ Rn := by nlinarith
  have hD₁0 : 0 < D₁ := by linarith
  -- Type I at scale N'
  set Uw : ℝ := Ct * Rn / D₁ with hUwdef
  have hUw : Uw ^ 2 ≤ (N' : ℝ) ^ Fintype.card ι * y ^ (g + 2) := by
    rw [hn]
    have h1 : Uw ^ 2 = Rn * (Ct ^ 2 * l ^ g) := by
      rw [hUwdef, div_pow, hD₁sq, hD2eq]
      field_simp
    have h2 : Rn ≤ (N' : ℝ) ^ finrank ℚ K := pow_le_pow_left₀ (by linarith) hN'ge _
    have h3 : Ct ^ 2 * l ^ g ≤ y ^ (g + 2) := by
      rw [Real.rpow_add hy0, Real.rpow_two]
      have h4 : (l / 2) ^ g ≤ y ^ g := Real.rpow_le_rpow (by linarith) hy_ge hg.le
      rw [Real.div_rpow hl0.le (by norm_num)] at h4
      have a1 : (l / 2) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (by linarith) hy_ge 2
      have a2 : q ≤ (l / 2) ^ 2 := by nlinarith
      have h5 : (2 : ℝ) ^ g * Ct ^ 2 ≤ y ^ 2 := a2.trans a1
      have h2g0 : (0 : ℝ) < (2 : ℝ) ^ g := by linarith
      calc Ct ^ 2 * l ^ g = l ^ g / (2 : ℝ) ^ g * ((2 : ℝ) ^ g * Ct ^ 2) := by field_simp
        _ ≤ y ^ g * y ^ 2 := mul_le_mul h4 h5 hq0 (Real.rpow_nonneg hy0.le _)
    rw [h1]
    exact mul_le_mul h2 h3 (mul_nonneg (sq_nonneg _) hlg0.le) (by positivity)
  have hN₁N' : N₁ ≤ (N' : ℝ) := by linarith
  obtain ⟨T₀, h₀, hsum⟩ := H (N' : ℝ) hN₁N' Uw hUw θ hminor
  obtain ⟨T, hT0, hT, hTsum⟩ := exists_typeI_majorant β θ N' Uw T₀ h₀
  set Ttot : ℝ := ∑ 𝔣 ∈ idealsNormLe K Uw, T 𝔣 with hTtot
  have hTtot0 : 0 ≤ Ttot := sum_nonneg fun 𝔣 _ => hT0 𝔣
  have hlA₁0 : 0 < l ^ (-A₁) := Real.rpow_pos_of_pos hl0 _
  have hlA0 : 0 < l ^ (-A) := Real.rpow_pos_of_pos hl0 _
  have hTtotle : Ttot ≤ τ₁ * Nn * l ^ (-A₁) := by
    rw [hTsum]
    refine hsum.trans ?_
    rw [hn]
    have h1 : (N' : ℝ) ^ finrank ℚ K ≤ (k : ℝ) ^ finrank ℚ K * Nn := by
      rw [hNn, ← mul_pow]
      refine pow_le_pow_left₀ hN'0.le ?_ _
      rw [hN'eq]; exact mul_le_mul_of_nonneg_left hRle (by linarith)
    have h2 : y ^ (-A₁) ≤ (2 : ℝ) ^ A₁ * l ^ (-A₁) := by
      have h3 := Real.rpow_le_rpow_of_nonpos (by linarith : (0 : ℝ) < l / 2) hy_ge
        (by linarith : -A₁ ≤ 0)
      rw [Real.div_rpow hl0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) A₁,
        div_inv_eq_mul] at h3
      linarith
    have hy1 : 0 ≤ y ^ (-A₁) := Real.rpow_nonneg hy0.le _
    have hN'n : 0 ≤ (N' : ℝ) ^ finrank ℚ K := by positivity
    calc C₁ * (N' : ℝ) ^ finrank ℚ K * y ^ (-A₁)
        ≤ |C₁| * (N' : ℝ) ^ finrank ℚ K * y ^ (-A₁) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hN'n) hy1
      _ ≤ |C₁| * ((k : ℝ) ^ finrank ℚ K * Nn) * ((2 : ℝ) ^ A₁ * l ^ (-A₁)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) h2 hy1 (by positivity)
      _ = τ₁ * Nn * l ^ (-A₁) := by rw [hτ₁]; ring
  -- the hypotheses of `typeII_total_le`
  have hU1 : 1 ≤ U := (Real.one_le_rpow (by linarith) hA₁.le).trans hU
  have hV1 : 1 ≤ V := (Real.one_le_rpow (by linarith) hA₁.le).trans hV
  set Bd : ℝ := Real.sqrt Kb * (Nn * l ^ (-A)) with hBd
  have hBd0 : 0 ≤ Bd := by rw [hBd]; positivity
  have hBdsq : Bd ^ 2 = Kb * Nn ^ 2 * (l ^ (-A)) ^ 2 := by
    rw [hBd, mul_pow, Real.sq_sqrt hKb0, mul_pow]; ring
  have hLr : 1 + Real.log R ≤ 2 * l := by linarith
  have hLr0 : 0 ≤ 1 + Real.log R := by linarith
  have hpow : ∀ e : ℕ, (1 + Real.log R) ^ e ≤ 2 ^ e * l ^ e := fun e => by
    rw [← mul_pow]; exact pow_le_pow_left₀ hLr0 hLr _
  have hBd2 : Ct * (1 + Real.log R) ^ e₁ * Rn * (Rn / V + Rn / U + Ttot) ≤ Bd ^ 2 := by
    have hV' : Rn / V ≤ Nn * l ^ (-A₁) := by
      rw [Real.rpow_neg hl0.le, ← div_eq_mul_inv]
      exact div_le_div₀ hNn0 hRnN (Real.rpow_pos_of_pos hl0 _) hV
    have hU' : Rn / U ≤ Nn * l ^ (-A₁) := by
      rw [Real.rpow_neg hl0.le, ← div_eq_mul_inv]
      exact div_le_div₀ hNn0 hRnN (Real.rpow_pos_of_pos hl0 _) hU
    have h2 : Rn / V + Rn / U + Ttot ≤ (2 + τ₁) * (Nn * l ^ (-A₁)) := by
      have : (2 + τ₁) * (Nn * l ^ (-A₁)) =
          Nn * l ^ (-A₁) + Nn * l ^ (-A₁) + τ₁ * Nn * l ^ (-A₁) := by ring
      rw [this]; linarith
    have h3 : 0 ≤ Rn / V + Rn / U + Ttot := by
      have : 0 ≤ Rn / V := div_nonneg hRn0.le (by linarith)
      have : 0 ≤ Rn / U := div_nonneg hRn0.le (by linarith)
      linarith
    have hpw : l ^ e₁ * l ^ (-A₁) = (l ^ (-A)) ^ 2 := rpow_fact1 hl0 A e₁
    have hle1 : 0 ≤ l ^ e₁ := pow_nonneg hl0.le _
    calc Ct * (1 + Real.log R) ^ e₁ * Rn * (Rn / V + Rn / U + Ttot)
        ≤ Ct * (2 ^ e₁ * l ^ e₁) * Nn * ((2 + τ₁) * (Nn * l ^ (-A₁))) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hpow e₁) hCt0) hRnN hRn0.le
            (by positivity)) h2 h3 (by positivity)
      _ = Kb * Nn ^ 2 * (l ^ e₁ * l ^ (-A₁)) := by rw [hKb]; ring
      _ = Kb * Nn ^ 2 * (l ^ (-A)) ^ 2 := by rw [hpw]
      _ = Bd ^ 2 := hBdsq.symm
  have hmain := hTot R hR D₁ hD₁ hD₁R U V hU1 hV1 N'
    (by rw [hN'eq]; exact mul_le_mul_of_nonneg_right hk (by linarith))
    ((idealsNormLe K X).filter (fun 𝔪 => U < (Ideal.absNorm 𝔪 : ℝ)))
    (fun 𝔪 h => ⟨by
      have h1 := (mem_filter.mp h).1
      unfold idealsNormLe at h1
      exact (mem_filter.mp h1).2, (mem_filter.mp h).2.le⟩)
    ((idealsNormLe K X).filter (fun 𝔢 => V < (Ideal.absNorm 𝔢 : ℝ)))
    (fun 𝔢 h => ⟨by
      have h1 := (mem_filter.mp h).1
      unfold idealsNormLe at h1
      exact (mem_filter.mp h1).2, (mem_filter.mp h).2.le⟩)
    (fun 𝔪 => ((∑ d ∈ idealDivs 𝔪, truncGt U mobiusK d : ℝ) : ℂ))
    (fun 𝔢 => ((truncGt V vonMangoldtK 𝔢 : ℝ) : ℂ))
    (fun 𝔪 h => typeII_coeff_A_le U (by
      have h1 := (mem_filter.mp h).1
      unfold idealsNormLe at h1
      exact (mem_filter.mp h1).2))
    (fun 𝔢 h => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (typeII_coeff_B_nonneg V 𝔢)]
      exact typeII_coeff_B_le V 𝔢)
    S hS θ T hT0 hT Ttot le_rfl Bd hBd0 hBd2
  refine hmain.trans ?_
  have htriv : Ct * (1 + Real.log R) ^ e₃ * D₁ ^ 2 ≤ Ct * 2 ^ e₃ * (Nn * l ^ (-A)) := by
    rw [hD₁sq]
    have hpw : l ^ e₃ * l ^ (-g) = l ^ (-A) := rpow_fact2 hl0 A e₃
    have hlg' : 0 ≤ l ^ (-g) := Real.rpow_nonneg hl0.le _
    have hle3 : 0 ≤ l ^ e₃ := pow_nonneg hl0.le _
    calc Ct * (1 + Real.log R) ^ e₃ * D2 ≤ Ct * (2 ^ e₃ * l ^ e₃) * (Nn * l ^ (-g)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hpow e₃) hCt0)
            (mul_le_mul_of_nonneg_right hRnN hlg') (by linarith) (by positivity)
      _ = Ct * 2 ^ e₃ * (Nn * (l ^ e₃ * l ^ (-g))) := by ring
      _ = _ := by rw [hpw]
  rw [hn]
  calc Ct * Bd + Ct * (1 + Real.log R) ^ e₃ * D₁ ^ 2
      ≤ Ct * Bd + Ct * 2 ^ e₃ * (Nn * l ^ (-A)) := by linarith
    _ = (Ct * Real.sqrt Kb + Ct * 2 ^ e₃) * N ^ finrank ℚ K * l ^ (-A) := by rw [hBd]; ring

/-- **The final Type II estimate** (F2-3's `TypeIIFinal`), unconditionally. -/
theorem typeIIFinal : TypeIIFinal := typeIIFinal_of_wide typeICountWide

end ManinKP.Kai.TypeII
