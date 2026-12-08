module

public import Mathlib.NumberTheory.LSeries.AbstractFuncEq
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import TauCeti.Analysis.Complex.GrowthOrder
import all TauCeti.Analysis.Complex.GrowthOrder

@[expose] public section

/-!
# Order `≤ 1` for the entire function of a theta-type `WeakFEPair`  (lane F7)

Classical fact (Hecke 1920; Iwaniec–Kowalski §5.1): if the two kernels of a Mellin functional
equation pair decay like `exp (-c x ^ δ)` at infinity (as every theta kernel does), then the entire
function `Λ₀` is of order at most `1`.  No Stirling formula and no Phragmén–Lindelöf argument is
needed: on `x > 1` one has `x ^ (σ + 1) * exp (-c x ^ δ) ≤ B ^ B` with `B ≍ |σ|`, and the piece on
`(0, 1)` is the same thing for the dual kernel.

* `rpow_mul_exp_neg_le` : `y ^ b * exp (-c y) ≤ (b / c) ^ b`.
* `norm_Λ₀_le_of_exp_decay` : explicit bound `‖Λ₀ s‖ ≤ 2 (1 + ‖ε‖) A · B ^ B`, `B = growthB k c δ (Re s)`.
* `orderLE_Λ₀_of_exp_decay` : `TauCeti.OrderLE P.Λ₀ 1`.
-/

namespace ManinKP.Kai

open Complex Set MeasureTheory Filter Asymptotics Bornology Topology

/-- `y ^ b e ^ (-c y) ≤ (b / c) ^ b` for `y, b, c > 0`. -/
lemma rpow_mul_exp_neg_le {y b c : ℝ} (hy : 0 < y) (hb : 0 < b) (hc : 0 < c) :
    y ^ b * Real.exp (-c * y) ≤ (b / c) ^ b := by
  have ht : 0 < c * y / b := by positivity
  have hbc : 0 < b / c := div_pos hb hc
  have h1 : c * y / b ≤ Real.exp (c * y / b) := by
    linarith [Real.add_one_le_exp (c * y / b)]
  have h2 : (c * y / b) ^ b ≤ Real.exp (c * y / b) ^ b :=
    Real.rpow_le_rpow ht.le h1 hb.le
  have h3 : Real.exp (c * y / b) ^ b = Real.exp (c * y) := by
    rw [← Real.exp_mul]
    congr 1
    field_simp
  have h4 : y ^ b = (b / c) ^ b * (c * y / b) ^ b := by
    rw [← Real.mul_rpow hbc.le ht.le]
    congr 1
    field_simp
  have h5 : (c * y / b) ^ b * Real.exp (-c * y) ≤ 1 := by
    have h6 : Real.exp (c * y) * Real.exp (-c * y) = 1 := by
      rw [← Real.exp_add]
      simp
    calc (c * y / b) ^ b * Real.exp (-c * y)
        ≤ Real.exp (c * y) * Real.exp (-c * y) :=
          mul_le_mul_of_nonneg_right (h2.trans h3.le) (Real.exp_pos _).le
      _ = 1 := h6
  rw [h4, mul_assoc]
  calc (b / c) ^ b * ((c * y / b) ^ b * Real.exp (-c * y))
      ≤ (b / c) ^ b * 1 := mul_le_mul_of_nonneg_left h5 (Real.rpow_nonneg hbc.le _)
    _ = (b / c) ^ b := mul_one _

/-- Version with a common majorant `B ^ B`. -/
lemma rpow_mul_exp_neg_le_self_rpow {y b c B : ℝ} (hy : 0 < y) (hb : 0 < b) (hc : 0 < c)
    (hbB : b ≤ B) (hcB : b / c ≤ B) (hB : 1 ≤ B) :
    y ^ b * Real.exp (-c * y) ≤ B ^ B :=
  (rpow_mul_exp_neg_le hy hb hc).trans
    ((Real.rpow_le_rpow (div_pos hb hc).le hcB hb.le).trans
      (Real.rpow_le_rpow_of_exponent_le hB hbB))

/-- The size parameter of the bound for `Λ₀` on the vertical line `Re s = σ`. -/
noncomputable def growthB (k c δ σ : ℝ) : ℝ :=
  (|σ| + 1 + k) / δ + (|σ| + 1 + k) / δ / c + 1

lemma one_le_growthB {k c δ : ℝ} (hk : 0 < k) (hc : 0 < c) (hδ : 0 < δ) (σ : ℝ) :
    1 ≤ growthB k c δ σ := by
  have h1 : 0 ≤ (|σ| + 1 + k) / δ := by positivity
  have h2 : 0 ≤ (|σ| + 1 + k) / δ / c := by positivity
  unfold growthB
  linarith

lemma inv_rpow_eq_rpow_neg {u : ℝ} (hu : 0 < u) (a : ℝ) : (u⁻¹) ^ a = u ^ (-a) := by
  rw [Real.inv_rpow hu.le, Real.rpow_neg hu.le]

/-- The majorant used to bound the Mellin integral of `f_modif`. -/
noncomputable def maj (M : ℝ) (x : ℝ) : ℝ := if x ≤ 1 then M else M * x ^ (-2 : ℝ)

lemma integrableOn_maj (M : ℝ) : IntegrableOn (maj M) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  refine IntegrableOn.union ?_ ?_
  · have h : IntegrableOn (fun _ : ℝ ↦ M) (Ioc 0 1) := continuous_const.integrableOn_Ioc
    refine h.congr_fun (fun x hx ↦ ?_) measurableSet_Ioc
    simp [maj, hx.2]
  · have h : IntegrableOn (fun x : ℝ ↦ M * x ^ (-2 : ℝ)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) one_pos).const_mul M
    refine h.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    simp [maj, not_le.mpr (mem_Ioi.mp hx)]

lemma integral_maj (M : ℝ) : ∫ x in Ioi (0 : ℝ), maj M x = 2 * M := by
  have hI := integrableOn_maj M
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)] at hI ⊢
  rw [setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hI.left_of_union
    hI.right_of_union]
  have h1 : ∫ x in Ioc (0 : ℝ) 1, maj M x = M := by
    have : ∫ x in Ioc (0 : ℝ) 1, maj M x = ∫ _x in Ioc (0 : ℝ) 1, M :=
      setIntegral_congr_fun measurableSet_Ioc (fun x hx ↦ by simp [maj, hx.2])
    rw [this, ← intervalIntegral.integral_of_le (zero_le_one' ℝ), intervalIntegral.integral_const]
    simp
  have h2 : ∫ x in Ioi (1 : ℝ), maj M x = M := by
    have : ∫ x in Ioi (1 : ℝ), maj M x = ∫ x in Ioi (1 : ℝ), M * x ^ (-2 : ℝ) :=
      setIntegral_congr_fun measurableSet_Ioi
        (fun x hx ↦ by simp [maj, not_le.mpr (mem_Ioi.mp hx)])
    rw [this, integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) one_pos]
    norm_num
  rw [h1, h2]
  ring

/-- **Explicit bound for `Λ₀`** of a `WeakFEPair` whose kernels decay like `A exp (-c x ^ δ)`. -/
theorem norm_Λ₀_le_of_exp_decay (P : WeakFEPair ℂ) {A c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (hf : ∀ x : ℝ, 1 < x → ‖P.f x - P.f₀‖ ≤ A * Real.exp (-c * x ^ δ))
    (hg : ∀ x : ℝ, 1 < x → ‖P.g x - P.g₀‖ ≤ A * Real.exp (-c * x ^ δ)) (s : ℂ) :
    ‖P.Λ₀ s‖ ≤ 2 * ((1 + ‖P.ε‖) * A * growthB P.k c δ s.re ^ growthB P.k c δ s.re) := by
  have hk : 0 < P.k := P.hk
  have hA : 0 ≤ A := by
    have h := (norm_nonneg _).trans (hf 2 (by norm_num))
    exact nonneg_of_mul_nonneg_left h (Real.exp_pos _)
  set σ : ℝ := s.re with hσ
  set b' : ℝ := (|σ| + 1 + P.k) / δ with hb'
  have hb'pos : 0 < b' := by positivity
  set B : ℝ := growthB P.k c δ σ with hBdef
  have hBeq : B = b' + b' / c + 1 := rfl
  have hB1 : 1 ≤ B := one_le_growthB hk hc hδ σ
  have hb'B : b' ≤ B := by
    have : 0 ≤ b' / c := by positivity
    linarith
  have hb'cB : b' / c ≤ B := by linarith
  have hBB : 0 ≤ B ^ B := Real.rpow_nonneg (zero_le_one.trans hB1) _
  set M : ℝ := (1 + ‖P.ε‖) * A * B ^ B with hM
  have hM0 : 0 ≤ M := by positivity
  -- the two kernel estimates
  have key : ∀ u : ℝ, 1 < u → ∀ a : ℝ, a ≤ |σ| + 1 + P.k →
      u ^ a * Real.exp (-c * u ^ δ) ≤ B ^ B := by
    intro u hu a ha
    have hu0 : 0 < u := zero_lt_one.trans hu
    have h1 : u ^ a ≤ u ^ (|σ| + 1 + P.k) := Real.rpow_le_rpow_of_exponent_le hu.le ha
    have h2 : u ^ (|σ| + 1 + P.k) = (u ^ δ) ^ b' := by
      rw [← Real.rpow_mul hu0.le, hb', mul_div_cancel₀ _ hδ.ne']
    calc u ^ a * Real.exp (-c * u ^ δ)
        ≤ (u ^ δ) ^ b' * Real.exp (-c * u ^ δ) :=
          mul_le_mul_of_nonneg_right (h1.trans h2.le) (Real.exp_pos _).le
      _ ≤ B ^ B :=
          rpow_mul_exp_neg_le_self_rpow (Real.rpow_pos_of_pos hu0 _) hb'pos hc hb'B hb'cB hB1
  have hpt : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi 0)),
      ‖(x : ℂ) ^ (s - 1) • P.f_modif x‖ ≤ maj M x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := hx
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    have hre : (s - 1).re = σ - 1 := by simp [hσ]
    rw [hre]
    rcases lt_trichotomy x 1 with hx1 | hx1 | hx1
    · -- `0 < x < 1`: use the functional equation
      have hu : 1 < x⁻¹ := (one_lt_inv₀ hx0).mpr hx1
      have hu0 : 0 < x⁻¹ := inv_pos.mpr hx0
      have hfx : P.f x = (P.ε * ((x ^ (-P.k) : ℝ) : ℂ)) • P.g x⁻¹ := by
        have h := P.h_feq x⁻¹ (mem_Ioi.mpr hu0)
        rw [one_div, inv_inv, inv_rpow_eq_rpow_neg hx0] at h
        exact h
      have hmod : P.f_modif x = (P.ε * ((x ^ (-P.k) : ℝ) : ℂ)) • (P.g x⁻¹ - P.g₀) := by
        simp only [WeakFEPair.f_modif, Pi.add_apply]
        rw [indicator_of_notMem (fun h ↦ absurd (mem_Ioi.mp h) (not_lt.mpr hx1.le)),
          indicator_of_mem (mem_Ioo.mpr ⟨hx0, hx1⟩), zero_add, hfx, smul_sub]
      have hxk : 0 < x ^ (-P.k) := Real.rpow_pos_of_pos hx0 _
      have hmaj : maj M x = M := by simp [maj, hx1.le]
      rw [hmod, norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hxk, hmaj]
      have hg' := hg x⁻¹ hu
      have e1 : x ^ (σ - 1) = (x⁻¹) ^ (1 - σ) := by
        rw [inv_rpow_eq_rpow_neg hx0]
        congr 1
        ring
      have e2 : x ^ (-P.k) = (x⁻¹) ^ P.k := by
        rw [inv_rpow_eq_rpow_neg hx0]
      have e3 : (x⁻¹) ^ (1 - σ) * (x⁻¹) ^ P.k = (x⁻¹) ^ (1 - σ + P.k) :=
        (Real.rpow_add hu0 _ _).symm
      have hk1 := key x⁻¹ hu (1 - σ + P.k) (by linarith [neg_abs_le σ])
      have hpos1 : 0 ≤ x ^ (σ - 1) * (‖P.ε‖ * x ^ (-P.k)) := by positivity
      calc x ^ (σ - 1) * (‖P.ε‖ * x ^ (-P.k) * ‖P.g x⁻¹ - P.g₀‖)
          = x ^ (σ - 1) * (‖P.ε‖ * x ^ (-P.k)) * ‖P.g x⁻¹ - P.g₀‖ := by ring
        _ ≤ x ^ (σ - 1) * (‖P.ε‖ * x ^ (-P.k)) * (A * Real.exp (-c * (x⁻¹) ^ δ)) :=
            mul_le_mul_of_nonneg_left hg' hpos1
        _ = ‖P.ε‖ * A * ((x⁻¹) ^ (1 - σ + P.k) * Real.exp (-c * (x⁻¹) ^ δ)) := by
            rw [← e3, e1, e2]
            ring
        _ ≤ ‖P.ε‖ * A * B ^ B :=
            mul_le_mul_of_nonneg_left hk1 (mul_nonneg (norm_nonneg _) hA)
        _ ≤ M := by
            rw [hM]
            have : ‖P.ε‖ * A ≤ (1 + ‖P.ε‖) * A := by nlinarith
            exact mul_le_mul_of_nonneg_right this hBB
    · -- `x = 1`
      have hmod : P.f_modif x = 0 := by
        subst hx1
        simp [WeakFEPair.f_modif]
      have hmaj : maj M x = M := by simp [maj, hx1.le]
      rw [hmod, norm_zero, mul_zero, hmaj]
      exact hM0
    · -- `1 < x`
      have hmod : P.f_modif x = P.f x - P.f₀ := by
        simp only [WeakFEPair.f_modif, Pi.add_apply]
        rw [indicator_of_mem (mem_Ioi.mpr hx1),
          indicator_of_notMem (fun h ↦ absurd (mem_Ioo.mp h).2 (not_lt.mpr hx1.le)), add_zero]
      have hmaj : maj M x = M * x ^ (-2 : ℝ) := by simp [maj, not_le.mpr hx1]
      rw [hmod, hmaj]
      have hf' := hf x hx1
      have e1 : x ^ (σ - 1) = x ^ (-2 : ℝ) * x ^ (σ + 1) := by
        rw [← Real.rpow_add hx0]
        congr 1
        ring
      have hk1 := key x hx1 (σ + 1) (by linarith [le_abs_self σ])
      have hx2 : 0 ≤ x ^ (-2 : ℝ) := Real.rpow_nonneg hx0.le _
      calc x ^ (σ - 1) * ‖P.f x - P.f₀‖
          ≤ x ^ (σ - 1) * (A * Real.exp (-c * x ^ δ)) :=
            mul_le_mul_of_nonneg_left hf' (Real.rpow_nonneg hx0.le _)
        _ = A * x ^ (-2 : ℝ) * (x ^ (σ + 1) * Real.exp (-c * x ^ δ)) := by
            rw [e1]
            ring
        _ ≤ A * x ^ (-2 : ℝ) * B ^ B :=
            mul_le_mul_of_nonneg_left hk1 (mul_nonneg hA hx2)
        _ ≤ M * x ^ (-2 : ℝ) := by
            rw [hM]
            have h1 : A ≤ (1 + ‖P.ε‖) * A := by nlinarith [norm_nonneg P.ε]
            have h2 : A * B ^ B ≤ (1 + ‖P.ε‖) * A * B ^ B :=
              mul_le_mul_of_nonneg_right h1 hBB
            calc A * x ^ (-2 : ℝ) * B ^ B = A * B ^ B * x ^ (-2 : ℝ) := by ring
              _ ≤ (1 + ‖P.ε‖) * A * B ^ B * x ^ (-2 : ℝ) :=
                  mul_le_mul_of_nonneg_right h2 hx2
  have hmain : ‖∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) • P.f_modif x‖ ≤
      ∫ x in Ioi (0 : ℝ), maj M x :=
    norm_integral_le_of_norm_le (integrableOn_maj M) hpt
  rw [integral_maj] at hmain
  exact hmain

/-- `(K r) ^ (K r)`-type quantities are `≤ exp (r ^ A')` eventually, for every `A' > 1`. -/
lemma eventually_self_rpow_le_exp {a b₀ A' : ℝ} (ha : 0 < a) (hb₀ : 1 ≤ b₀)
    (hA' : 1 < A') :
    ∀ᶠ r : ℝ in atTop, (a * r + b₀) ^ (a * r + b₀) ≤ Real.exp (r ^ A') := by
  set η : ℝ := (A' - 1) / 2 with hη
  have hη0 : 0 < η := by rw [hη]; linarith
  have hlog : ∀ᶠ x : ℝ in atTop, Real.log x ≤ x ^ η := by
    have h := (isLittleO_log_rpow_atTop hη0).bound (zero_lt_one' ℝ)
    filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with x hx hx1
    have h1 : 0 ≤ Real.log x := Real.log_nonneg hx1
    have h2 : 0 ≤ x ^ η := Real.rpow_nonneg (zero_le_one.trans hx1) _
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h1, abs_of_nonneg h2, one_mul] at hx
  have hX : Tendsto (fun r : ℝ ↦ a * r + b₀) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop ha)
  have hbig : ∀ᶠ r : ℝ in atTop, (a + b₀) ^ (1 + η) ≤ r ^ η :=
    (tendsto_rpow_atTop hη0).eventually_ge_atTop _
  filter_upwards [hX.eventually hlog, hbig, eventually_ge_atTop (1 : ℝ)] with r hr hr2 hr1
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hXpos : 0 < a * r + b₀ := by positivity
  have hXle : a * r + b₀ ≤ (a + b₀) * r := by nlinarith
  have hab : 0 < a + b₀ := by linarith
  rw [Real.rpow_def_of_pos hXpos]
  refine Real.exp_le_exp.mpr ?_
  calc Real.log (a * r + b₀) * (a * r + b₀)
      ≤ (a * r + b₀) ^ η * (a * r + b₀) := mul_le_mul_of_nonneg_right hr hXpos.le
    _ = (a * r + b₀) ^ (1 + η) := by
        rw [Real.rpow_add hXpos, Real.rpow_one]
        ring
    _ ≤ ((a + b₀) * r) ^ (1 + η) := Real.rpow_le_rpow hXpos.le hXle (by linarith)
    _ = (a + b₀) ^ (1 + η) * r ^ (1 + η) := Real.mul_rpow hab.le hr0.le
    _ ≤ r ^ η * r ^ (1 + η) :=
        mul_le_mul_of_nonneg_right hr2 (Real.rpow_nonneg hr0.le _)
    _ = r ^ A' := by
        rw [← Real.rpow_add hr0]
        congr 1
        rw [hη]
        ring

/-- **Order `≤ 1`** for `Λ₀` of a `WeakFEPair` with kernels decaying like `A exp (-c x ^ δ)`. -/
theorem orderLE_Λ₀_of_exp_decay (P : WeakFEPair ℂ) {A c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (hf : ∀ x : ℝ, 1 < x → ‖P.f x - P.f₀‖ ≤ A * Real.exp (-c * x ^ δ))
    (hg : ∀ x : ℝ, 1 < x → ‖P.g x - P.g₀‖ ≤ A * Real.exp (-c * x ^ δ)) :
    TauCeti.OrderLE P.Λ₀ 1 := by
  intro A' hA'
  have hk : 0 < P.k := P.hk
  have hA : 0 ≤ A := by
    have h := (norm_nonneg _).trans (hf 2 (by norm_num))
    exact nonneg_of_mul_nonneg_left h (Real.exp_pos _)
  set a : ℝ := 1 / δ + 1 / δ / c with ha
  set b₀ : ℝ := (1 + P.k) / δ + (1 + P.k) / δ / c + 1 with hb₀
  have ha0 : 0 < a := by positivity
  have hb1 : 1 ≤ b₀ := by
    have h1 : 0 ≤ (1 + P.k) / δ := by positivity
    have h2 : 0 ≤ (1 + P.k) / δ / c := by positivity
    linarith
  have hev : ∀ᶠ s : ℂ in cobounded ℂ,
      (a * ‖s‖ + b₀) ^ (a * ‖s‖ + b₀) ≤ Real.exp (‖s‖ ^ A') :=
    (tendsto_norm_cobounded_atTop (E := ℂ)).eventually
      (eventually_self_rpow_le_exp ha0 hb1 hA')
  refine IsBigO.of_bound (2 * ((1 + ‖P.ε‖) * A)) ?_
  filter_upwards [hev] with s hs
  have hB1 : 1 ≤ growthB P.k c δ s.re := one_le_growthB hk hc hδ _
  have hBX : growthB P.k c δ s.re ≤ a * ‖s‖ + b₀ := by
    have habs : |s.re| ≤ ‖s‖ := Complex.abs_re_le_norm s
    have h1 : (|s.re| + 1 + P.k) / δ ≤ (‖s‖ + 1 + P.k) / δ :=
      div_le_div_of_nonneg_right (by linarith) hδ.le
    have h2 : (|s.re| + 1 + P.k) / δ / c ≤ (‖s‖ + 1 + P.k) / δ / c :=
      div_le_div_of_nonneg_right h1 hc.le
    have h3 : a * ‖s‖ + b₀ = (‖s‖ + 1 + P.k) / δ + (‖s‖ + 1 + P.k) / δ / c + 1 := by
      rw [ha, hb₀]
      field_simp
      ring
    rw [h3]
    unfold growthB
    linarith
  have hpow : growthB P.k c δ s.re ^ growthB P.k c δ s.re ≤
      (a * ‖s‖ + b₀) ^ (a * ‖s‖ + b₀) :=
    (Real.rpow_le_rpow (zero_le_one.trans hB1) hBX (zero_le_one.trans hB1)).trans
      (Real.rpow_le_rpow_of_exponent_le (hB1.trans hBX) hBX)
  have hC : 0 ≤ 2 * ((1 + ‖P.ε‖) * A) := by positivity
  calc ‖P.Λ₀ s‖
      ≤ 2 * ((1 + ‖P.ε‖) * A * growthB P.k c δ s.re ^ growthB P.k c δ s.re) :=
        norm_Λ₀_le_of_exp_decay P hc hδ hf hg s
    _ = 2 * ((1 + ‖P.ε‖) * A) * growthB P.k c δ s.re ^ growthB P.k c δ s.re := by ring
    _ ≤ 2 * ((1 + ‖P.ε‖) * A) * Real.exp (‖s‖ ^ A') :=
        mul_le_mul_of_nonneg_left (hpow.trans hs) hC
    _ = 2 * ((1 + ‖P.ε‖) * A) * ‖Real.exp (‖s‖ ^ A')‖ := by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

end ManinKP.Kai
