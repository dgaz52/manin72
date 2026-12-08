module

public import Mathproof.Manin72Full.ZywinaRegionsDyadicGlobal
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

@[expose] public section

/-! # Lane P3: `DyadicSquareClassCount` proved

Local count at EVERY finite place `v`: `|K_v^×/K_v^×²| = 4 · N(v)^{e}`, `e = v(2)` (`card_sqCl_local`).
With `U = O_v^×`, `U_{n+1} = {u : v(u-1) < exp(-n)}`, `f = squaring`:
`[K_v^× : □] = 2 [U : f U]` (parity of the valuation), Hensel `U_{2e+1} ⊆ f U`, `f⁻¹(U_{2e+1}) ∩ U = ±U_{e+1}`,
so `[U : f U] = [±U_{e+1} : U_{2e+1}] = 2 [U_{e+1} : U_{2e+1}] = 2 N(v)^e` (`a ↦ 1 + π^{e+1} a`, kernel `v^e`).
Global: `∏_{v | 2} N(v)^{e_v} = N((2)) = 2^{[K:ℚ]}`.
-/

namespace ManinKP.DischargeDyadic

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField WithZero
open ManinKP.ZywinaPhiHat ManinKP.ZywinaRegions ManinKP.ZywinaDyadic

variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

/-! ## Integer-valued valuation arithmetic -/

lemma lt_exp_succ_iff (x : ℤᵐ⁰) (m : ℤ) : x < exp (m + 1) ↔ x ≤ exp m := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [← exp_log hx, exp_lt_exp, exp_le_exp]; omega

lemma eq_one_of_mul_self {x : ℤᵐ⁰} (h : x * x = 1) : x = 1 := by
  have hx : x ≠ 0 := by rintro rfl; simp at h
  rw [← exp_log hx, ← exp_add, ← exp_zero, exp_inj] at h
  rw [← exp_log hx, ← exp_zero, exp_inj]; omega

/-! ## Unit filtration of `K_v^×` -/

/-- Valuation-one units `O_v^×`. -/
def U : Subgroup (v.adicCompletion K)ˣ where
  carrier := {u | Valued.v (u : v.adicCompletion K) = 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, Units.val_mul, map_mul] at *; rw [ha, hb, one_mul]
  one_mem' := by simp
  inv_mem' {a} ha := by
    simp only [Set.mem_setOf_eq, Units.val_inv_eq_inv_val, map_inv₀] at *; rw [ha, inv_one]

lemma val_eq_one_of_sub_lt {x : v.adicCompletion K} (h : Valued.v (x - 1) < 1) :
    Valued.v x = 1 := by
  have := Valuation.map_one_add_of_lt (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰) h
  rwa [add_sub_cancel] at this

/-- Higher unit groups `U_{n+1} = 1 + 𝔪^{n+1}`, written `{u | v(u - 1) < exp(-n)}`. -/
def Un (n : ℕ) : Subgroup (v.adicCompletion K)ˣ where
  carrier := {u | Valued.v ((u : v.adicCompletion K) - 1) < exp (-(n : ℤ))}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, Units.val_mul] at *
    have hr : exp (-(n : ℤ)) ≤ 1 := by rw [← exp_zero, exp_le_exp]; omega
    have ha1 := val_eq_one_of_sub_lt v (lt_of_lt_of_le ha hr)
    have e : (a : v.adicCompletion K) * b - 1 = a * (b - 1) + (a - 1) := by ring
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ha)
    rw [map_mul, ha1, one_mul]; exact hb
  one_mem' := by simp
  inv_mem' {a} ha := by
    simp only [Set.mem_setOf_eq, Units.val_inv_eq_inv_val] at *
    have hr : exp (-(n : ℤ)) ≤ 1 := by rw [← exp_zero, exp_le_exp]; omega
    have ha1 := val_eq_one_of_sub_lt v (lt_of_lt_of_le ha hr)
    have ha0 : (a : v.adicCompletion K) ≠ 0 := a.ne_zero
    have e : (a : v.adicCompletion K)⁻¹ - 1 = -((a - 1) * (a : v.adicCompletion K)⁻¹) := by
      field_simp; ring
    rw [e, Valuation.map_neg, map_mul, map_inv₀, ha1, inv_one, mul_one]; exact ha

lemma Un_le_U (n : ℕ) : Un v n ≤ U v := by
  intro u hu
  have hr : exp (-(n : ℤ)) ≤ 1 := by rw [← exp_zero, exp_le_exp]; omega
  exact val_eq_one_of_sub_lt v (lt_of_lt_of_le hu hr)

lemma Un_anti {m n : ℕ} (h : m ≤ n) : Un v n ≤ Un v m := by
  intro u hu
  exact lt_of_lt_of_le hu (show exp (-(n : ℤ)) ≤ exp (-(m : ℤ)) by rw [exp_le_exp]; omega)

/-- Squares in `K_v^×`. -/
noncomputable abbrev Sq : Subgroup (v.adicCompletion K)ˣ := (powMonoidHom 2 : (v.adicCompletion K)ˣ →* _).range

lemma map_U : (U v).map (powMonoidHom 2) = Sq v ⊓ U v := by
  ext s
  simp only [Subgroup.mem_map, Subgroup.mem_inf, MonoidHom.mem_range, powMonoidHom_apply]
  constructor
  · rintro ⟨r, hr, rfl⟩
    refine ⟨⟨r, rfl⟩, ?_⟩
    show Valued.v ((r ^ 2 : (v.adicCompletion K)ˣ) : v.adicCompletion K) = 1
    rw [Units.val_pow_eq_pow_val, map_pow, show Valued.v (r : v.adicCompletion K) = 1 from hr, one_pow]
  · rintro ⟨⟨r, rfl⟩, hs⟩
    refine ⟨r, ?_, rfl⟩
    show Valued.v (r : v.adicCompletion K) = 1
    have : Valued.v ((r ^ 2 : (v.adicCompletion K)ˣ) : v.adicCompletion K) = 1 := hs
    rw [Units.val_pow_eq_pow_val, map_pow, sq] at this
    exact eq_one_of_mul_self this

end ManinKP.DischargeDyadic
namespace ManinKP.DischargeDyadic

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField WithZero
open ManinKP.ZywinaPhiHat ManinKP.ZywinaRegions ManinKP.ZywinaDyadic

variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

lemma mul_lt_exp {a b : ℤᵐ⁰} {m k : ℤ} (ha : a < exp m) (hb : b ≤ exp k) :
    a * b < exp (m + k) := by
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [zero_mul]; exact zero_lt_iff.2 (exp_ne_zero)
  rcases eq_or_ne b 0 with rfl | hb0
  · rw [mul_zero]; exact zero_lt_iff.2 (exp_ne_zero)
  rw [← exp_log ha0, exp_lt_exp] at ha
  rw [← exp_log hb0, exp_le_exp] at hb
  rw [← exp_log ha0, ← exp_log hb0, ← exp_add, exp_lt_exp]; omega

lemma exp_le_mul {a b : ℤᵐ⁰} {m k : ℤ} (ha : exp m ≤ a) (hb : exp k ≤ b) :
    exp (m + k) ≤ a * b := by
  have ha0 : a ≠ 0 := fun h => by rw [h] at ha; exact exp_ne_zero (le_zero_iff.1 ha)
  have hb0 : b ≠ 0 := fun h => by rw [h] at hb; exact exp_ne_zero (le_zero_iff.1 hb)
  rw [← exp_log ha0, exp_le_exp] at ha
  rw [← exp_log hb0, exp_le_exp] at hb
  rw [← exp_log ha0, ← exp_log hb0, ← exp_add, exp_le_exp]; omega

lemma mem_zpowers_neg_one {G : Type*} [Group G] [HasDistribNeg G] {z : G}
    (hz : z ∈ Subgroup.zpowers (-1 : G)) : z = 1 ∨ z = -1 := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hz
  rcases Int.even_or_odd k with hk | hk
  · left; exact hk.neg_one_zpow
  · right; exact hk.neg_one_zpow

section E

variable {e : ℕ} (he : Valued.v (2 : v.adicCompletion K) = exp (-(e : ℤ)))
include he

lemma val_four_e : Valued.v (4 : v.adicCompletion K) = exp (-((2 * e : ℕ) : ℤ)) := by
  rw [val_four_eq, he, ← exp_add]; congr 1; push_cast; ring

lemma hensel_le : Un v (2 * e) ≤ (U v).map (powMonoidHom 2) := by
  intro t ht
  have ht' : Valued.v ((t : v.adicCompletion K) - 1) < Valued.v (4 : v.adicCompletion K) := by
    rw [val_four_e v he]; exact ht
  obtain ⟨r, hr⟩ := henselFour_adic v _ ht'
  have hr0 : r ≠ 0 := by rintro rfl; rw [mul_zero] at hr; exact t.ne_zero hr
  have ht1 : Valued.v (t : v.adicCompletion K) = 1 := Un_le_U v _ ht
  refine ⟨Units.mk0 r hr0, ?_, ?_⟩
  · show Valued.v r = 1
    rw [hr, map_mul] at ht1; exact eq_one_of_mul_self ht1
  · ext; simp [hr, sq]

lemma neg_one_not_mem : (-1 : (v.adicCompletion K)ˣ) ∉ Un v e := by
  intro h
  have h' : Valued.v (((-1 : (v.adicCompletion K)ˣ) : v.adicCompletion K) - 1) <
      exp (-(e : ℤ)) := h
  rw [Units.val_neg, Units.val_one, show (-1 : v.adicCompletion K) - 1 = -2 by ring,
    Valuation.map_neg, he] at h'
  exact lt_irrefl _ h'

lemma val_add_one_le {y : v.adicCompletion K} (hy : Valued.v (y - 1) < exp (-(e : ℤ))) :
    Valued.v (y + 1) ≤ exp (-(e : ℤ)) := by
  rw [show y + 1 = (y - 1) + 2 by ring]
  exact (Valuation.map_add _ _ _).trans (max_le hy.le he.le)

lemma root : (Un v (2 * e)).comap (powMonoidHom 2) ⊓ U v =
    Un v e ⊔ Subgroup.zpowers (-1 : (v.adicCompletion K)ˣ) := by
  ext x
  simp only [Subgroup.mem_inf, Subgroup.mem_comap, powMonoidHom_apply]
  constructor
  · rintro ⟨hx2, hxU⟩
    have hx2' : Valued.v (((x ^ 2 : (v.adicCompletion K)ˣ) : v.adicCompletion K) - 1) <
        exp (-((2 * e : ℕ) : ℤ)) := hx2
    rw [Units.val_pow_eq_pow_val,
      show (x : v.adicCompletion K) ^ 2 - 1 = (x - 1) * (x + 1) by ring, map_mul] at hx2'
    by_cases h1 : Valued.v ((x : v.adicCompletion K) - 1) < exp (-(e : ℤ))
    · exact Subgroup.mem_sup.2 ⟨x, h1, 1, Subgroup.one_mem _, mul_one x⟩
    by_cases h2 : Valued.v ((x : v.adicCompletion K) + 1) < exp (-(e : ℤ))
    · refine Subgroup.mem_sup.2 ⟨-x, ?_, -1, Subgroup.mem_zpowers _, by simp⟩
      show Valued.v (((-x : (v.adicCompletion K)ˣ) : v.adicCompletion K) - 1) < exp (-(e : ℤ))
      rw [Units.val_neg, show -(x : v.adicCompletion K) - 1 = -(x + 1) by ring, Valuation.map_neg]
      exact h2
    exfalso
    have := exp_le_mul (not_lt.1 h1) (not_lt.1 h2)
    have h3 : exp (-(e : ℤ) + -(e : ℤ)) = exp (-((2 * e : ℕ) : ℤ)) := by
      congr 1; push_cast; ring
    rw [h3] at this
    exact lt_irrefl _ (lt_of_le_of_lt this hx2')
  · intro hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Subgroup.mem_sup.1 hx
    have hz2 : z ^ 2 = 1 := by
      rcases mem_zpowers_neg_one hz with rfl | rfl <;> simp
    have hzU : z ∈ U v := by
      rcases mem_zpowers_neg_one hz with rfl | rfl
      · exact Subgroup.one_mem _
      · show Valued.v (((-1 : (v.adicCompletion K)ˣ) : v.adicCompletion K)) = 1
        rw [Units.val_neg, Units.val_one, Valuation.map_neg, map_one]
    refine ⟨?_, Subgroup.mul_mem _ (Un_le_U v e hy) hzU⟩
    rw [mul_pow, hz2, mul_one]
    show Valued.v (((y ^ 2 : (v.adicCompletion K)ˣ) : v.adicCompletion K) - 1) <
      exp (-((2 * e : ℕ) : ℤ))
    rw [Units.val_pow_eq_pow_val,
      show (y : v.adicCompletion K) ^ 2 - 1 = (y - 1) * (y + 1) by ring, map_mul]
    have := mul_lt_exp (show Valued.v ((y : v.adicCompletion K) - 1) < exp (-(e : ℤ)) from hy)
      (val_add_one_le v he hy)
    convert this using 2; push_cast; ring

lemma relIndex_T : (Un v e).relIndex (Un v e ⊔ Subgroup.zpowers (-1)) = 2 := by
  rw [Subgroup.relIndex_sup_left, ← Subgroup.inf_relIndex_right]
  have hbot : Un v e ⊓ Subgroup.zpowers (-1 : (v.adicCompletion K)ˣ) = ⊥ := by
    rw [eq_bot_iff]
    rintro z ⟨hz1, hz2⟩
    rcases mem_zpowers_neg_one hz2 with h | h
    · exact (Subgroup.mem_bot).2 h
    · rw [h] at hz1; exact absurd hz1 (neg_one_not_mem v he)
  rw [hbot, Subgroup.relIndex_bot_left, Nat.card_zpowers]
  have hne : (-1 : (v.adicCompletion K)ˣ) ≠ 1 := fun h =>
    neg_one_not_mem v he (by rw [h]; exact Subgroup.one_mem _)
  exact orderOf_eq_prime (by simp) hne

end E

end ManinKP.DischargeDyadic
namespace ManinKP.DischargeDyadic

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField WithZero
open ManinKP.ZywinaPhiHat ManinKP.ZywinaRegions ManinKP.ZywinaDyadic

variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

/-- `x⁻¹ y ∈ U_{n+1}` iff `v(y - x) < exp(-n)`, for `x` of valuation one. -/
lemma inv_mul_mem_Un_iff {x y : (v.adicCompletion K)ˣ} (hx : Valued.v (x : v.adicCompletion K) = 1)
    (n : ℕ) : x⁻¹ * y ∈ Un v n ↔ Valued.v ((y : v.adicCompletion K) - x) < exp (-(n : ℤ)) := by
  have hx0 : (x : v.adicCompletion K) ≠ 0 := x.ne_zero
  show Valued.v (((x⁻¹ * y : (v.adicCompletion K)ˣ) : v.adicCompletion K) - 1) < _ ↔ _
  have e : (((x⁻¹ * y : (v.adicCompletion K)ˣ) : v.adicCompletion K) - 1) =
      ((y : v.adicCompletion K) - x) * (x : v.adicCompletion K)⁻¹ := by
    rw [Units.val_mul, Units.val_inv_eq_inv_val]; field_simp
  rw [e, map_mul, map_inv₀, hx, inv_one, mul_one]

/-- Every element of `O_v` is `exp(-n)`-close to a global integer. -/
theorem exists_int_close_exp (w : v.adicCompletion K) (hw : Valued.v w ≤ 1) (n : ℕ) :
    ∃ a : 𝓞 K, Valued.v (w - algebraMap (𝓞 K) (v.adicCompletion K) a) < exp (-(n : ℤ)) := by
  obtain ⟨π₀, hπ₀⟩ := v.valuation_exists_uniformizer' K
  set c : v.adicCompletion K := algebraMap (𝓞 K) (v.adicCompletion K) π₀ ^ n
  have hc : Valued.v c = exp (-(n : ℤ)) := by
    rw [map_pow, IsScalarTower.algebraMap_apply (𝓞 K) K (v.adicCompletion K), val_algebraMap, hπ₀,
      ← exp_nsmul]; congr 1; simp
  have hc0 : c ≠ 0 := fun h => by rw [h, map_zero] at hc; exact exp_ne_zero hc.symm
  have hcl : w ∈ closure (Set.range (algebraMap K (v.adicCompletion K))) := by
    rw [(denseRange_algebraMap K v).closure_range]; trivial
  obtain ⟨_, hk, ⟨k, rfl⟩⟩ := mem_closure_iff_nhds.1 hcl _ (ball_mem_nhds w c hc0)
  simp only [Set.mem_setOf_eq] at hk
  have hk1 : v.valuation K k ≤ 1 := by
    rw [← val_algebraMap]
    have : algebraMap K (v.adicCompletion K) k = w + (algebraMap K _ k - w) := by ring
    rw [this]
    refine (Valuation.map_add _ _ _).trans (max_le hw (hk.le.trans ?_))
    rw [hc, ← exp_zero, exp_le_exp]; omega
  obtain ⟨a, ha⟩ := exists_valuation_sub_lt_of_integer (R := 𝓞 K) v hk1
    (Units.mk0 (exp (-(n : ℤ))) exp_ne_zero)
  refine ⟨a, ?_⟩
  have e : w - algebraMap (𝓞 K) (v.adicCompletion K) a =
      -((algebraMap K (v.adicCompletion K) k - w) +
        algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K a - k)) := by
    rw [map_sub, ← IsScalarTower.algebraMap_apply]; ring
  rw [e, Valuation.map_neg]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (hc ▸ hk) ?_)
  rw [val_algebraMap]
  simpa using ha

/-- `[O_v^× : U_{n+1}]` is finite. -/
theorem relIndex_Un_U_ne_zero (n : ℕ) : (Un v n).relIndex (U v) ≠ 0 := by
  classical
  set ι := algebraMap (𝓞 K) (v.adicCompletion K)
  set J : Ideal (𝓞 K) := v.asIdeal ^ (n + 1)
  have hJ : J ≠ ⊥ := pow_ne_zero _ v.ne_bot
  haveI : Finite (𝓞 K ⧸ J) := Ideal.finiteQuotientOfFreeOfNeBot J hJ
  have hr : exp (-(n : ℤ)) ≤ 1 := by rw [← exp_zero, exp_le_exp]; omega
  let g : 𝓞 K → (U v) ⧸ (Un v n).subgroupOf (U v) := fun b =>
    if h : Valued.v (ι b) = 1 then
      QuotientGroup.mk (⟨Units.mk0 (ι b) (fun h0 => by rw [h0, map_zero] at h; exact zero_ne_one h), h⟩ : U v)
    else 1
  haveI : Finite ((U v) ⧸ (Un v n).subgroupOf (U v)) := by
    refine Finite.of_surjective (fun q : 𝓞 K ⧸ J => g (Classical.choose (Ideal.Quotient.mk_surjective q))) ?_
    intro c
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
    have hx1 : Valued.v ((x : (v.adicCompletion K)ˣ) : v.adicCompletion K) = 1 := x.2
    obtain ⟨a, ha⟩ := exists_int_close_exp v ((x : (v.adicCompletion K)ˣ) : v.adicCompletion K)
      hx1.le n
    refine ⟨Ideal.Quotient.mk J a, ?_⟩
    set b := Classical.choose (Ideal.Quotient.mk_surjective (Ideal.Quotient.mk J a))
    have hba : b - a ∈ J := Ideal.Quotient.eq.1 (Classical.choose_spec (Ideal.Quotient.mk_surjective (Ideal.Quotient.mk J a)))
    have hvb : Valued.v (ι b - ι a) ≤ exp (-((n + 1 : ℕ) : ℤ)) := by
      rw [← map_sub, val_algebraMap_int, intValuation_le_pow_iff_mem]; exact hba
    have hxb : Valued.v (((x : (v.adicCompletion K)ˣ) : v.adicCompletion K) - ι b) <
        exp (-(n : ℤ)) := by
      have e : ((x : (v.adicCompletion K)ˣ) : v.adicCompletion K) - ι b =
          (((x : (v.adicCompletion K)ˣ) : v.adicCompletion K) - ι a) + -(ι b - ι a) := by ring
      rw [e]
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ha ?_)
      rw [Valuation.map_neg]
      exact lt_of_le_of_lt hvb (by rw [exp_lt_exp]; push_cast; omega)
    have hb1 : Valued.v (ι b) = 1 := by
      have e : ι b = ((x : (v.adicCompletion K)ˣ) : v.adicCompletion K) +
          -(((x : (v.adicCompletion K)ˣ) : v.adicCompletion K) - ι b) := by ring
      rw [e, Valuation.map_add_eq_of_lt_left, hx1]
      rw [Valuation.map_neg, hx1]; exact lt_of_lt_of_le hxb hr
    have hb0 : ι b ≠ 0 := fun h0 => by rw [h0, map_zero] at hb1; exact zero_ne_one hb1
    change g b = _
    rw [show g b = QuotientGroup.mk (⟨Units.mk0 (ι b) hb0, hb1⟩ : U v) from dif_pos hb1]
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
    rw [Subgroup.coe_mul, Subgroup.coe_inv]
    exact (inv_mul_mem_Un_iff v (x := Units.mk0 (ι b) hb0) (by rw [Units.val_mk0]; exact hb1) n).2
      (by rw [Units.val_mk0]; exact hxb)
  exact Subgroup.index_ne_zero_of_finite

end ManinKP.DischargeDyadic
namespace ManinKP.DischargeDyadic

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField WithZero
open ManinKP.ZywinaPhiHat ManinKP.ZywinaRegions ManinKP.ZywinaDyadic

variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

lemma val_int_le_one (a : 𝓞 K) :
    Valued.v (algebraMap (𝓞 K) (v.adicCompletion K) a) ≤ 1 := by
  rw [val_algebraMap_int]; exact v.intValuation_le_one a

lemma mul_exp_lt_iff (x : ℤᵐ⁰) (e : ℕ) :
    exp (-((e : ℤ) + 1)) * x < exp (-((2 * e : ℕ) : ℤ)) ↔ x ≤ exp (-(e : ℤ)) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [mul_zero]
    exact ⟨fun _ => zero_le', fun _ => zero_lt_iff.2 exp_ne_zero⟩
  · rw [← exp_log hx, ← exp_add, exp_lt_exp, exp_le_exp]; push_cast; omega

section Psi

variable {e : ℕ} (π₀ : 𝓞 K)
  (hπ : Valued.v (algebraMap (𝓞 K) (v.adicCompletion K) π₀) = exp (-1))

/-- `ϖ = π^{e+1}`. -/
noncomputable def varpi : v.adicCompletion K :=
  algebraMap (𝓞 K) (v.adicCompletion K) π₀ ^ (e + 1)

include hπ in
lemma val_varpi : Valued.v (varpi v (e := e) π₀) = exp (-((e : ℤ) + 1)) := by
  rw [varpi, map_pow, hπ, ← exp_nsmul]; congr 1; simp

include hπ in
lemma val_varpi_mul_le (a : 𝓞 K) :
    Valued.v (varpi v (e := e) π₀ * algebraMap (𝓞 K) (v.adicCompletion K) a) ≤
      exp (-((e : ℤ) + 1)) := by
  rw [map_mul, val_varpi v π₀ hπ]
  calc exp (-((e : ℤ) + 1)) * Valued.v (algebraMap (𝓞 K) (v.adicCompletion K) a)
      ≤ exp (-((e : ℤ) + 1)) * 1 := mul_le_mul' le_rfl (val_int_le_one v a)
    _ = _ := mul_one _

include hπ in
lemma one_add_ne_zero (a : 𝓞 K) :
    1 + varpi v (e := e) π₀ * algebraMap (𝓞 K) (v.adicCompletion K) a ≠ 0 := by
  have h1 : Valued.v (varpi v (e := e) π₀ * algebraMap (𝓞 K) (v.adicCompletion K) a) < 1 :=
    lt_of_le_of_lt (val_varpi_mul_le v π₀ hπ a) (by rw [← exp_zero, exp_lt_exp]; omega)
  intro h
  have := Valuation.map_one_add_of_lt _ h1
  rw [h, map_zero] at this; exact zero_ne_one this

/-- `1 + ϖ a`, a unit. -/
noncomputable def uOf (a : 𝓞 K) : (v.adicCompletion K)ˣ :=
  Units.mk0 _ (one_add_ne_zero v π₀ hπ (e := e) a)

lemma uOf_val (a : 𝓞 K) : ((uOf v π₀ hπ (e := e) a : (v.adicCompletion K)ˣ) : v.adicCompletion K) =
    1 + varpi v (e := e) π₀ * algebraMap (𝓞 K) (v.adicCompletion K) a := rfl

lemma uOf_mem (a : 𝓞 K) : uOf v π₀ hπ (e := e) a ∈ Un v e := by
  show Valued.v (((uOf v π₀ hπ (e := e) a : (v.adicCompletion K)ˣ) : v.adicCompletion K) - 1) < _
  rw [uOf_val, add_sub_cancel_left]
  exact lt_of_le_of_lt (val_varpi_mul_le v π₀ hπ a) (by rw [exp_lt_exp]; omega)

/-- Equality in `U_{e+1}/U_{2e+1}`. -/
lemma classEq (x y : Un v e) :
    (QuotientGroup.mk x : Un v e ⧸ (Un v (2 * e)).subgroupOf (Un v e)) = QuotientGroup.mk y ↔
      Valued.v (((y : (v.adicCompletion K)ˣ) : v.adicCompletion K) -
        ((x : (v.adicCompletion K)ˣ) : v.adicCompletion K)) < exp (-((2 * e : ℕ) : ℤ)) := by
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv]
  exact inv_mul_mem_Un_iff v (Un_le_U v e x.2) (2 * e)

/-- The map `a ↦ 1 + ϖ a`, `O_K → U_{e+1}/U_{2e+1}`. -/
noncomputable def psi : 𝓞 K →+ Additive (Un v e ⧸ (Un v (2 * e)).subgroupOf (Un v e)) where
  toFun a := Additive.ofMul (QuotientGroup.mk ⟨uOf v π₀ hπ a, uOf_mem v π₀ hπ a⟩)
  map_zero' := by
    have h0 : (⟨uOf v π₀ hπ (e := e) 0, uOf_mem v π₀ hπ 0⟩ : Un v e) = 1 := by
      ext; simp [uOf_val]
    rw [h0, QuotientGroup.mk_one, ofMul_one]
  map_add' a b := by
    rw [← ofMul_mul, ← QuotientGroup.mk_mul]
    congr 1
    rw [classEq]
    show Valued.v ((uOf v π₀ hπ (e := e) a : v.adicCompletion K) * (uOf v π₀ hπ (e := e) b) -
      (uOf v π₀ hπ (e := e) (a + b))) < _
    rw [uOf_val, uOf_val, uOf_val, map_add]
    have e1 : (1 + varpi v (e := e) π₀ * algebraMap (𝓞 K) (v.adicCompletion K) a) *
        (1 + varpi v (e := e) π₀ * algebraMap (𝓞 K) (v.adicCompletion K) b) -
        (1 + varpi v (e := e) π₀ * (algebraMap (𝓞 K) (v.adicCompletion K) a +
          algebraMap (𝓞 K) (v.adicCompletion K) b)) =
        (varpi v (e := e) π₀ * algebraMap (𝓞 K) (v.adicCompletion K) a) *
          (varpi v (e := e) π₀ * algebraMap (𝓞 K) (v.adicCompletion K) b) := by ring
    rw [e1, map_mul]
    have h := mul_lt_exp (lt_of_le_of_lt (val_varpi_mul_le v (e := e) π₀ hπ a)
      (show exp (-((e : ℤ) + 1)) < exp (-((e : ℤ) + 1) + 1) by rw [exp_lt_exp]; omega))
      (val_varpi_mul_le v (e := e) π₀ hπ b)
    exact lt_of_lt_of_le h (by rw [exp_le_exp]; push_cast; omega)

lemma psi_ker : (psi v π₀ hπ (e := e)).ker = (v.asIdeal ^ e).toAddSubgroup := by
  ext a
  rw [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup, ← intValuation_le_pow_iff_mem,
    ← val_algebraMap_int]
  show Additive.ofMul _ = 0 ↔ _
  rw [ofMul_eq_zero, ← QuotientGroup.mk_one, eq_comm, classEq]
  show Valued.v ((uOf v π₀ hπ (e := e) a : v.adicCompletion K) - 1) < _ ↔ _
  rw [uOf_val, add_sub_cancel_left, map_mul, val_varpi v π₀ hπ]
  exact mul_exp_lt_iff _ e

lemma psi_surjective : Function.Surjective (psi v π₀ hπ (e := e)) := by
  intro z
  obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (Additive.toMul z)
  set u : v.adicCompletion K := ((x : (v.adicCompletion K)ˣ) : v.adicCompletion K)
  have hu : Valued.v (u - 1) < exp (-(e : ℤ)) := x.2
  have hu' : Valued.v (u - 1) ≤ exp (-((e : ℤ) + 1)) := by
    rw [← lt_exp_succ_iff]; convert hu using 2; ring
  have hϖ := val_varpi v (e := e) π₀ hπ
  have hϖ0 : varpi v (e := e) π₀ ≠ 0 := fun h => by
    rw [h, map_zero] at hϖ; exact exp_ne_zero hϖ.symm
  set w := (u - 1) * (varpi v (e := e) π₀)⁻¹
  have hw : Valued.v w ≤ 1 := by
    rw [map_mul, map_inv₀, hϖ]
    calc Valued.v (u - 1) * (exp (-((e : ℤ) + 1)))⁻¹
        ≤ exp (-((e : ℤ) + 1)) * (exp (-((e : ℤ) + 1)))⁻¹ := mul_le_mul' hu' le_rfl
      _ = 1 := mul_inv_cancel₀ exp_ne_zero
  obtain ⟨a, ha⟩ := exists_int_close_exp v w hw e
  refine ⟨a, ?_⟩
  change Additive.ofMul _ = Additive.ofMul (Additive.toMul z)
  rw [← hx]

  congr 1
  rw [classEq]
  show Valued.v (u - (uOf v π₀ hπ (e := e) a : v.adicCompletion K)) < _
  rw [uOf_val]
  have e1 : u - (1 + varpi v (e := e) π₀ * algebraMap (𝓞 K) (v.adicCompletion K) a) =
      (w - algebraMap (𝓞 K) (v.adicCompletion K) a) * varpi v (e := e) π₀ := by
    simp only [w]; field_simp; ring
  rw [e1, map_mul]
  exact lt_of_lt_of_le (mul_lt_exp ha hϖ.le) (by rw [exp_le_exp]; push_cast; omega)

include hπ in
/-- `[U_{e+1} : U_{2e+1}] = N(v)^e`. -/
theorem relIndex_W_V : (Un v (2 * e)).relIndex (Un v e) = Ideal.absNorm (v.asIdeal ^ e) := by
  have h1 : (Un v (2 * e)).relIndex (Un v e) =
      Nat.card (Additive (Un v e ⧸ (Un v (2 * e)).subgroupOf (Un v e))) := rfl
  rw [h1, ← Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective _
    (psi_surjective v π₀ hπ (e := e))).toEquiv, psi_ker]
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]; rfl

end Psi

end ManinKP.DischargeDyadic
namespace ManinKP.DischargeDyadic

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open ManinKP.ZywinaPhiHat

variable {K : Type} [Field K] [NumberField K]

theorem absNorm_span_two :
    Ideal.absNorm (Ideal.span {(2 : 𝓞 K)}) = 2 ^ Module.finrank ℚ K := by
  rw [Ideal.absNorm_span_singleton]
  have : (2 : 𝓞 K) = algebraMap ℤ (𝓞 K) 2 := (map_ofNat _ 2).symm
  rw [this, Algebra.norm_algebraMap, RingOfIntegers.rank]
  simp

open Classical in
theorem prod_of_local (A : Finset (HeightOneSpectrum (𝓞 K)))
    (hA : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ A)
    (hloc : ∀ v : HeightOneSpectrum (𝓞 K), Nat.card (SqCl (v.adicCompletion K)) =
      4 * Ideal.absNorm (v.maxPowDividing (Ideal.span {(2 : 𝓞 K)}))) :
    ∏ v ∈ A.filter (fun v => (2 : 𝓞 K) ∈ v.asIdeal), Nat.card (SqCl (v.adicCompletion K)) =
      4 ^ (A.filter (fun v => (2 : 𝓞 K) ∈ v.asIdeal)).card * 2 ^ Module.finrank ℚ K := by
  set I : Ideal (𝓞 K) := Ideal.span {(2 : 𝓞 K)}
  have hI : I ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; norm_num
  have hsupp : Function.mulSupport (fun v : HeightOneSpectrum (𝓞 K) => v.maxPowDividing I) ⊆
      ↑(A.filter (fun v => (2 : 𝓞 K) ∈ v.asIdeal)) := by
    intro v hv
    rw [Function.mem_mulSupport] at hv
    have hc : (Associates.mk v.asIdeal).count (Associates.mk I).factors ≠ 0 := by
      intro h0; apply hv; rw [maxPowDividing, h0, pow_zero]
    rw [Associates.count_ne_zero_iff_dvd hI v.irreducible, Ideal.dvd_span_singleton] at hc
    simp only [Finset.coe_filter, Set.mem_setOf_eq]
    exact ⟨hA v hc, hc⟩
  have h := Ideal.finprod_heightOneSpectrum_factorization hI
  rw [finprod_eq_prod_of_mulSupport_subset _ hsupp] at h
  rw [Finset.prod_congr rfl (fun v _ => hloc v), Finset.prod_mul_distrib, Finset.prod_const,
    ← map_prod, h, absNorm_span_two]

end ManinKP.DischargeDyadic
namespace ManinKP.DischargeDyadic

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField WithZero
open ManinKP.ZywinaPhiHat ManinKP.ZywinaRegions ManinKP.ZywinaDyadic

variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

section Two

variable (π₀ : 𝓞 K) (hπ : Valued.v (algebraMap (𝓞 K) (v.adicCompletion K) π₀) = exp (-1))
include hπ

lemma pi_ne_zero : algebraMap (𝓞 K) (v.adicCompletion K) π₀ ≠ 0 := fun h => by
  rw [h, map_zero] at hπ; exact exp_ne_zero hπ.symm

/-- The uniformizer as a unit of `K_v`. -/
noncomputable def piU : (v.adicCompletion K)ˣ := Units.mk0 _ (pi_ne_zero v π₀ hπ)

lemma val_piU_zpow (k : ℤ) :
    Valued.v (((piU v π₀ hπ ^ k : (v.adicCompletion K)ˣ)) : v.adicCompletion K) = exp (-k) := by
  rw [Units.val_zpow_eq_zpow_val, map_zpow₀]
  show Valued.v (algebraMap (𝓞 K) (v.adicCompletion K) π₀) ^ k = _
  rw [hπ, ← exp_zsmul]; congr 1; simp

lemma mem_sup_iff (b : (v.adicCompletion K)ˣ) :
    b ∈ U v ⊔ Sq v ↔ ∃ k : ℤ, Valued.v (b : v.adicCompletion K) = exp (2 * k) := by
  constructor
  · intro hb
    obtain ⟨y, hy, z, ⟨r, rfl⟩, rfl⟩ := Subgroup.mem_sup.1 hb
    have hy1 : Valued.v (y : v.adicCompletion K) = 1 := hy
    have hr0 : Valued.v (r : v.adicCompletion K) ≠ 0 := (Valuation.ne_zero_iff _).2 r.ne_zero
    refine ⟨log (Valued.v (r : v.adicCompletion K)), ?_⟩
    rw [powMonoidHom_apply, Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, hy1, one_mul,
      ← exp_log hr0, ← exp_nsmul, log_exp]
    congr 1
  · rintro ⟨k, hk⟩
    have e1 : b = (b * piU v π₀ hπ ^ (2 * k)) * (piU v π₀ hπ ^ (-k)) ^ 2 := by
      rw [← zpow_natCast, ← zpow_mul, mul_assoc, ← zpow_add]
      rw [show 2 * k + -k * ((2 : ℕ) : ℤ) = 0 by push_cast; ring, zpow_zero, mul_one]
    rw [e1]
    refine Subgroup.mul_mem_sup ?_ ⟨piU v π₀ hπ ^ (-k), rfl⟩
    show Valued.v (((b * piU v π₀ hπ ^ (2 * k) : (v.adicCompletion K)ˣ)) : v.adicCompletion K) = 1
    rw [Units.val_mul, map_mul, hk, val_piU_zpow, ← exp_add, ← exp_zero]; congr 1; ring


lemma index_sup : (U v ⊔ Sq v).index = 2 := by
  rw [Subgroup.index_eq_two_iff]
  refine ⟨piU v π₀ hπ, fun b => ?_⟩
  rw [mem_sup_iff v π₀ hπ, mem_sup_iff v π₀ hπ, Units.val_mul, map_mul]
  have hb0 : Valued.v (b : v.adicCompletion K) ≠ 0 := (Valuation.ne_zero_iff _).2 b.ne_zero
  have hp : Valued.v ((piU v π₀ hπ : (v.adicCompletion K)ˣ) : v.adicCompletion K) = exp (-1) := hπ
  rw [hp, ← exp_log hb0, ← exp_add]
  simp only [exp_inj]
  set m := log (Valued.v (b : v.adicCompletion K))
  rcases Int.even_or_odd' m with ⟨j, hj | hj⟩
  · exact Or.inr ⟨⟨j, by omega⟩, fun ⟨k, hk⟩ => by omega⟩
  · exact Or.inl ⟨⟨j, by omega⟩, fun ⟨k, hk⟩ => by omega⟩

end Two

/-- **Local count**: `|K_v^×/K_v^×²| = 4 · N(v)^{v(2)}` at every finite place. -/
theorem card_sqCl_local :
    Nat.card (SqCl (v.adicCompletion K)) =
      4 * Ideal.absNorm (v.maxPowDividing (Ideal.span {(2 : 𝓞 K)})) := by
  set e := (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {(2 : 𝓞 K)})).factors
  have he : Valued.v (2 : v.adicCompletion K) = exp (-(e : ℤ)) := by
    rw [← map_ofNat (algebraMap (𝓞 K) (v.adicCompletion K)) 2, val_algebraMap_int,
      intValuation_if_neg _ (by norm_num)]
  obtain ⟨π₀, hπ₀⟩ := v.valuation_exists_uniformizer' K
  have hπ : Valued.v (algebraMap (𝓞 K) (v.adicCompletion K) π₀) = exp (-1) := by
    rw [IsScalarTower.algebraMap_apply (𝓞 K) K (v.adicCompletion K), val_algebraMap]; exact hπ₀
  show (Sq v).index = 4 * Ideal.absNorm (v.asIdeal ^ e)
  have hT : Subgroup.zpowers (-1 : (v.adicCompletion K)ˣ) ≤ U v := by
    rw [Subgroup.zpowers_le]
    show Valued.v (((-1 : (v.adicCompletion K)ˣ)) : v.adicCompletion K) = 1
    rw [Units.val_neg, Units.val_one, Valuation.map_neg, map_one]
  have hmapU : (U v).map (powMonoidHom 2) ≤ U v := by rw [map_U]; exact inf_le_right
  have hsupU : Un v e ⊔ Subgroup.zpowers (-1) ≤ U v := sup_le (Un_le_U v e) hT
  -- [K_v^× : □] = [O^× : O^× ∩ □] · 2
  rw [← Subgroup.relIndex_mul_index (le_sup_right : Sq v ≤ U v ⊔ Sq v), index_sup v π₀ hπ,
    Subgroup.relIndex_sup_right, ← Subgroup.inf_relIndex_right, ← map_U]
  -- the unit index
  have h1 := Subgroup.relIndex_mul_relIndex (Un v (2 * e)) ((U v).map (powMonoidHom 2)) (U v)
    (hensel_le v he) hmapU
  have h2 := Subgroup.relIndex_mul_relIndex (Un v (2 * e)) (Un v e ⊔ Subgroup.zpowers (-1)) (U v)
    ((Un_anti v (by omega)).trans le_sup_left) hsupU
  have h3 := Subgroup.relIndex_mul_relIndex (Un v (2 * e)) (Un v e) (Un v e ⊔ Subgroup.zpowers (-1))
    (Un_anti v (by omega)) le_sup_left
  rw [← Subgroup.relIndex_comap, ← Subgroup.inf_relIndex_right, root v he] at h1
  rw [relIndex_T v he, relIndex_W_V v π₀ hπ] at h3
  have hx : (Un v e ⊔ Subgroup.zpowers (-1 : (v.adicCompletion K)ˣ)).relIndex (U v) ≠ 0 := by
    intro h0
    have := Subgroup.relIndex_dvd_of_le_left (U v) (le_sup_left :
      Un v e ≤ Un v e ⊔ Subgroup.zpowers (-1 : (v.adicCompletion K)ˣ))
    rw [h0, zero_dvd_iff] at this
    exact relIndex_Un_U_ne_zero v e this
  rw [← h3, ← h1] at h2
  have key := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hx) ((mul_comm _ _).trans h2)
  rw [← key]; ring

/-- **`DyadicSquareClassCount` proved.** -/
theorem dyadicSquareClassCount_proved : ZywinaRegions.DyadicSquareClassCount := by
  intro K _ _ A hA
  exact prod_of_local A hA (fun v => card_sqCl_local v)

end ManinKP.DischargeDyadic

