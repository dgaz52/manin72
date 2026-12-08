module

public import Mathproof.Manin72Full.ZywinaPhiHat
public import Mathproof.Manin72Full.ZywinaSelmer
public import Mathproof.Manin72Full.TauHilbertLocal

import all Mathlib.Analysis.Normed.Field.WithAbs

@[expose] public section

/-! # Zywina's regions, local part (lane 13): square classes and local images

Zywina, arXiv 2505.16960, Lemmas 2.1(iii), 2.2(vi), 3.3 (odd-place count), 3.6 (`p ∈ S₂`).
Statements use lane 10's `ZywinaPhiHat.finCard` / `infCard` for `E'_d`, i.e.
`finCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) v`.

* `card_sqCl_odd` : `|K_p^×/K_p^×²| = 4` for `p ∤ 2` (Hensel + finite residue field).
* `finCard_eq_four_of_caseS2` : Lemma 3.6 at `p ∈ S₂` (lane 10's `hS2`).
* `infCard_eq_one`, `prod_infCard_eq_one` : trivial local image at every infinite place when
  `zB a b d < 0` at the real places (lane 10's `h33`, infinite factor).
(`p ∈ S₃` and `q₃`, i.e. `hS3`, `hq3`, are lane 8's `ZywinaLocal.finCard_eq_one_of_case001`.)
-/

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField

namespace ManinKP.ZywinaRegions

section Odd

variable {K : Type*} [Field K] [NumberField K] (p : HeightOneSpectrum (𝓞 K))

theorem val_algebraMap (k : K) :
    Valued.v (algebraMap K (p.adicCompletion K) k) = p.valuation K k :=
  valuedAdicCompletion_eq_valuation' p k

theorem val_algebraMap_int (r : 𝓞 K) :
    Valued.v (algebraMap (𝓞 K) (p.adicCompletion K) r) = p.intValuation r := by
  rw [IsScalarTower.algebraMap_apply (𝓞 K) K, val_algebraMap, valuation_of_algebraMap]

/-- The open unit ball around a point of `K_p` is open. -/
theorem isOpen_ball_one (w : p.adicCompletion K) :
    IsOpen {z : p.adicCompletion K | Valued.v (w - z) < 1} := by
  have h := Valued.isOpen_ball (p.adicCompletion K) 1
  have h' : {z : p.adicCompletion K | Valued.v z < 1} =
      {x | (Valued.v : Valuation (p.adicCompletion K) _).restrict x < 1} := by
    ext z
    simp only [Set.mem_setOf_eq]
    rw [← Valuation.restrict_lt_one_iff]
  rw [← h'] at h
  exact h.preimage (continuous_const.sub continuous_id)

/-- Every element of `O_p` is congruent mod `𝔪_p` to a global integer. -/
theorem exists_int_close (w : p.adicCompletion K) (hw : Valued.v w ≤ 1) :
    ∃ a : 𝓞 K, Valued.v (w - algebraMap (𝓞 K) (p.adicCompletion K) a) < 1 := by
  obtain ⟨k, hk⟩ := (denseRange_algebraMap K p).exists_mem_open
    (isOpen_ball_one p w) ⟨w, by simp⟩
  simp only [Set.mem_setOf_eq] at hk
  have hk1 : p.valuation K k ≤ 1 := by
    rw [← val_algebraMap]
    have : algebraMap K (p.adicCompletion K) k = w - (w - algebraMap K _ k) := by ring
    rw [this]
    exact (Valuation.map_sub _ _ _).trans (max_le hw hk.le)
  obtain ⟨a, ha⟩ := exists_valuation_sub_lt_of_integer (R := 𝓞 K) p hk1 1
  refine ⟨a, ?_⟩
  have e : w - algebraMap (𝓞 K) (p.adicCompletion K) a =
      (w - algebraMap K _ k) - algebraMap K (p.adicCompletion K) (algebraMap (𝓞 K) K a - k) := by
    rw [map_sub, ← IsScalarTower.algebraMap_apply]; ring
  rw [e]
  refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hk ?_)
  rw [val_algebraMap]
  simpa using ha

end Odd

end ManinKP.ZywinaRegions
open ManinKP.ZywinaPhiHat

namespace ManinKP.ZywinaRegions

section SqClassAlg

variable {F : Type*} [Field F]

theorem sqClass_of_ne {x : F} (hx : x ≠ 0) :
    sqClass x = (QuotientGroup.mk (Units.mk0 x hx) : SqCl F) := by
  unfold sqClass; rw [dif_neg hx]

theorem sqClass_mul {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    sqClass (x * y) = sqClass x * sqClass y := by
  rw [sqClass_of_ne hx, sqClass_of_ne hy, sqClass_of_ne (mul_ne_zero hx hy), ← QuotientGroup.mk_mul]
  congr 1; ext; simp

theorem sqClass_eq_one_iff {x : F} (hx : x ≠ 0) : sqClass x = 1 ↔ IsSquare x := by
  rw [sqClass_of_ne hx, Units.modPow.mk_eq_one_iff_isSquare]; rfl

theorem sqClass_one : sqClass (1 : F) = 1 :=
  (sqClass_eq_one_iff one_ne_zero).2 ⟨1, by ring⟩

theorem sqClass_mul_sq {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : sqClass (x * y ^ 2) = sqClass x := by
  rw [sqClass_mul hx (pow_ne_zero 2 hy), (sqClass_eq_one_iff (pow_ne_zero 2 hy)).2 ⟨y, sq y⟩,
    mul_one]

theorem sqClass_surjective (c : SqCl F) : ∃ x : F, x ≠ 0 ∧ c = sqClass x := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective c
  refine ⟨u, u.ne_zero, ?_⟩
  rw [sqClass_of_ne u.ne_zero]; congr 1; ext; rfl

theorem sqClass_mul_self (c : SqCl F) : c * c = 1 := by
  rw [← sq]; exact Units.modPow.pow_eq_one c

theorem sqClass_eq_iff {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    sqClass x = sqClass y ↔ IsSquare (x * y) := by
  rw [← sqClass_eq_one_iff (mul_ne_zero hx hy), sqClass_mul hx hy]
  constructor
  · intro h; rw [h, sqClass_mul_self]
  · intro h
    calc sqClass x = sqClass x * (sqClass y * sqClass y) := by rw [sqClass_mul_self, mul_one]
      _ = sqClass y := by rw [← mul_assoc, h, one_mul]

end SqClassAlg

section Odd

variable {K : Type*} [Field K] [NumberField K] (p : HeightOneSpectrum (𝓞 K))

/-- Hensel comparison at an odd place. -/
theorem isSquare_of_close (hp2 : (2 : 𝓞 K) ∉ p.asIdeal) {c s : p.adicCompletion K} (hs : s ≠ 0)
    (h : Valued.v (c - s ^ 2) < Valued.v (s ^ 2)) : IsSquare c := by
  have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
  have hv : Valued.v (s ^ 2) ≠ 0 := (Valuation.ne_zero_iff _).2 hs2
  have ht : Valued.v (c / s ^ 2 - 1) < 1 := by
    rw [show c / s ^ 2 - 1 = (c - s ^ 2) / s ^ 2 by field_simp, map_div₀]
    exact (div_lt_one₀ (zero_lt_iff.2 hv)).2 h
  obtain ⟨r, hr⟩ := ManinKP.TauHilbert.adicCompletion_isSquare_of_val_sub_one_lt p hp2 _ ht
  exact ⟨r * s, by rw [show r * s * (r * s) = (r * r) * s ^ 2 by ring, ← hr]; field_simp⟩

theorem val_lt_one_iff_mem (a : 𝓞 K) :
    Valued.v (algebraMap (𝓞 K) (p.adicCompletion K) a) < 1 ↔ a ∈ p.asIdeal := by
  rw [val_algebraMap_int, intValuation_lt_one_iff_mem]

theorem val_eq_one_iff_not_mem (a : 𝓞 K) :
    Valued.v (algebraMap (𝓞 K) (p.adicCompletion K) a) = 1 ↔ a ∉ p.asIdeal := by
  rw [val_algebraMap_int, intValuation_eq_one_iff]

/-- The residue field `𝓞 K / p`. -/
abbrev Res := 𝓞 K ⧸ p.asIdeal

noncomputable instance : Field (Res p) :=
  haveI := p.isMaximal; Ideal.Quotient.field p.asIdeal

instance : Finite (Res p) := p.asIdeal.finiteQuotientOfFreeOfNeBot p.ne_bot

noncomputable instance : Fintype (Res p) := Fintype.ofFinite _

theorem ringChar_res_ne_two (hp2 : (2 : 𝓞 K) ∉ p.asIdeal) : ringChar (Res p) ≠ 2 := by
  intro h
  apply hp2
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have := ringChar.Nat.cast_ringChar (R := Res p)
  rw [h] at this
  rw [map_ofNat]; exact_mod_cast this

/-- A global integer that is a unit at `p` and a nonsquare modulo `p`. -/
theorem exists_nonsquare_unit (hp2 : (2 : 𝓞 K) ∉ p.asIdeal) :
    ∃ u : 𝓞 K, u ∉ p.asIdeal ∧ ¬ IsSquare (Ideal.Quotient.mk p.asIdeal u) := by
  obtain ⟨g, hg⟩ := FiniteField.exists_nonsquare (ringChar_res_ne_two p hp2)
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective g
  refine ⟨u, fun hu => hg ?_, hg⟩
  rw [Ideal.Quotient.eq_zero_iff_mem.2 hu]; exact ⟨0, by ring⟩

/-- Congruence mod `p` in `𝓞 K` gives closeness in `K_p`. -/
theorem val_sub_lt_one_of_mk_eq {a b : 𝓞 K}
    (h : Ideal.Quotient.mk p.asIdeal a = Ideal.Quotient.mk p.asIdeal b) :
    Valued.v (algebraMap (𝓞 K) (p.adicCompletion K) a -
      algebraMap (𝓞 K) (p.adicCompletion K) b) < 1 := by
  rw [← map_sub, val_lt_one_iff_mem]
  exact Ideal.Quotient.eq.1 h

/-- **Units of `K_p` (`p ∤ 2`) up to squares**: a unit is a square or `u` times a square. -/
theorem unit_isSquare_or (hp2 : (2 : 𝓞 K) ∉ p.asIdeal) {u : 𝓞 K} (hu : u ∉ p.asIdeal)
    (hnsq : ¬ IsSquare (Ideal.Quotient.mk p.asIdeal u)) {w : p.adicCompletion K}
    (hw : Valued.v w = 1) :
    IsSquare w ∨ IsSquare (algebraMap (𝓞 K) (p.adicCompletion K) u * w) := by
  classical
  obtain ⟨a, ha⟩ := exists_int_close p w hw.le
  set ι := algebraMap (𝓞 K) (p.adicCompletion K)
  have hva : Valued.v (ι a) = 1 := by
    have e : ι a = w - (w - ι a) := by ring
    rw [e, Valuation.map_sub_eq_of_lt_left _ (by rw [hw]; exact ha), hw]
  have haP : a ∉ p.asIdeal := (val_eq_one_iff_not_mem p a).1 hva
  have hvu : Valued.v (ι u) = 1 := (val_eq_one_iff_not_mem p u).2 hu
  have hmka : Ideal.Quotient.mk p.asIdeal a ≠ 0 := fun h => haP (Ideal.Quotient.eq_zero_iff_mem.1 h)
  have hmku : Ideal.Quotient.mk p.asIdeal u ≠ 0 := fun h => hu (Ideal.Quotient.eq_zero_iff_mem.1 h)
  -- squares of global integers that are units
  have key : ∀ (c : 𝓞 K) (z : p.adicCompletion K), Valued.v (z - ι c) < 1 →
      IsSquare (Ideal.Quotient.mk p.asIdeal c) → Ideal.Quotient.mk p.asIdeal c ≠ 0 →
      IsSquare z := by
    intro c z hz ⟨t, ht⟩ hc0
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective t
    have hcs : Ideal.Quotient.mk p.asIdeal c = Ideal.Quotient.mk p.asIdeal (s * s) := by
      rw [ht, map_mul]
    have hsP : s ∉ p.asIdeal := by
      intro hs; apply hc0; rw [ht, Ideal.Quotient.eq_zero_iff_mem.2 hs, zero_mul]
    have hvs : Valued.v (ι s) = 1 := (val_eq_one_iff_not_mem p s).2 hsP
    have hs0 : ι s ≠ 0 := fun h => by rw [h, map_zero] at hvs; exact zero_ne_one hvs
    refine isSquare_of_close p hp2 hs0 ?_
    rw [map_pow, hvs, one_pow]
    have e : z - ι s ^ 2 = (z - ι c) + (ι c - ι (s * s)) := by rw [map_mul]; ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _)
      (max_lt hz (val_sub_lt_one_of_mk_eq p hcs))
  by_cases hsq : IsSquare (Ideal.Quotient.mk p.asIdeal a)
  · exact Or.inl (key a w ha hsq hmka)
  · right
    have hF := ringChar_res_ne_two p hp2
    have hsq' : IsSquare (Ideal.Quotient.mk p.asIdeal (u * a)) := by
      rw [map_mul, ← quadraticChar_one_iff_isSquare (mul_ne_zero hmku hmka),
        map_mul, quadraticChar_neg_one_iff_not_isSquare.2 hnsq,
        quadraticChar_neg_one_iff_not_isSquare.2 hsq]
      norm_num
    refine key (u * a) _ ?_ hsq' (by rw [map_mul]; exact mul_ne_zero hmku hmka)
    rw [map_mul, ← mul_sub, map_mul, hvu, one_mul]
    exact ha

/-- The lift of a nonsquare residue is not a square in `K_p`. -/
theorem not_isSquare_of_nonsquare (u : 𝓞 K) (hu : u ∉ p.asIdeal)
    (hnsq : ¬ IsSquare (Ideal.Quotient.mk p.asIdeal u)) :
    ¬ IsSquare (algebraMap (𝓞 K) (p.adicCompletion K) u) := by
  rintro ⟨z, hz⟩
  set ι := algebraMap (𝓞 K) (p.adicCompletion K)
  have hvu : Valued.v (ι u) = 1 := (val_eq_one_iff_not_mem p u).2 hu
  have hvz : Valued.v z = 1 := by
    have h1 : Valued.v z * Valued.v z = 1 := by rw [← map_mul, ← hz, hvu]
    rcases lt_trichotomy (Valued.v z) 1 with h | h | h
    · exfalso
      have : Valued.v z * Valued.v z ≤ 1 * Valued.v z := mul_le_mul_left h.le _
      rw [h1, one_mul] at this; exact lt_irrefl _ (lt_of_le_of_lt this h)
    · exact h
    · exfalso
      have : 1 * Valued.v z ≤ Valued.v z * Valued.v z := mul_le_mul_left h.le _
      rw [h1, one_mul] at this; exact lt_irrefl _ (lt_of_lt_of_le h this)
  obtain ⟨a, ha⟩ := exists_int_close p z hvz.le
  apply hnsq
  refine ⟨Ideal.Quotient.mk p.asIdeal a, ?_⟩
  rw [← map_mul, Ideal.Quotient.eq, ← val_lt_one_iff_mem, map_sub, hz, map_mul]
  have e : z * z - ι a * ι a = (z - ι a) * (z + ι a) := by ring
  rw [e, map_mul]
  have h2 : Valued.v (z + ι a) ≤ 1 := by
    refine (Valuation.map_add _ _ _).trans (max_le hvz.le ?_)
    rw [val_algebraMap_int]; exact intValuation_le_one p a
  exact lt_of_le_of_lt (mul_le_of_le_one_right' h2) ha

end Odd

end ManinKP.ZywinaRegions

namespace ManinKP.ZywinaRegions

section Card

variable {K : Type*} [Field K] [NumberField K] (p : HeightOneSpectrum (𝓞 K))

theorem not_isSquare_of_val_exp {F : Type*} [Field F] [Valued F (WithZero (Multiplicative ℤ))] {z : F} {m : ℤ}
    (hm : Odd m) (hz : Valued.v z = WithZero.exp m) : ¬ IsSquare z := by
  rintro ⟨r, rfl⟩
  rw [map_mul] at hz
  rcases eq_or_ne (Valued.v r) 0 with h | h
  · rw [h, zero_mul] at hz; exact WithZero.coe_ne_zero hz.symm
  · rw [← WithZero.exp_log h, ← WithZero.exp_add, WithZero.exp_inj] at hz
    obtain ⟨k, hk⟩ := hm
    omega

theorem val_zpow_unif {π : p.adicCompletion K} (hπ : Valued.v π = WithZero.exp (-1)) (k : ℤ) :
    Valued.v (π ^ k) = WithZero.exp (-k) := by
  rw [map_zpow₀, hπ, ← WithZero.exp_zsmul]; congr 1; simp

/-- **`|K_p^×/K_p^×²| = 4` at a finite place `p ∤ 2`.** -/
theorem card_sqCl_odd (hp2 : (2 : 𝓞 K) ∉ p.asIdeal) :
    Nat.card (SqCl (p.adicCompletion K)) = 4 := by
  classical
  obtain ⟨u, hu, hnsq⟩ := exists_nonsquare_unit p hp2
  obtain ⟨π₀, hπ₀⟩ := p.valuation_exists_uniformizer K
  set ι := algebraMap (𝓞 K) (p.adicCompletion K)
  set π := algebraMap K (p.adicCompletion K) π₀
  have hπ : Valued.v π = WithZero.exp (-1) := by rw [val_algebraMap, hπ₀]
  have hπ0 : π ≠ 0 := fun h => by rw [h, map_zero] at hπ; exact WithZero.zero_ne_coe hπ
  have hvu : Valued.v (ι u) = 1 := (val_eq_one_iff_not_mem p u).2 hu
  have hu0 : ι u ≠ 0 := fun h => by rw [h, map_zero] at hvu; exact zero_ne_one hvu
  have hunsq := not_isSquare_of_nonsquare p u hu hnsq
  set e1 : SqCl (p.adicCompletion K) := sqClass 1
  set e2 : SqCl (p.adicCompletion K) := sqClass (ι u)
  set e3 : SqCl (p.adicCompletion K) := sqClass π
  set e4 : SqCl (p.adicCompletion K) := sqClass (ι u * π)
  have he1 : e1 = 1 := sqClass_one
  -- classes of units
  have hunit : ∀ w : p.adicCompletion K, Valued.v w = 1 → sqClass w = e1 ∨ sqClass w = e2 := by
    intro w hw
    have hw0 : w ≠ 0 := fun h => by rw [h, map_zero] at hw; exact zero_ne_one hw
    rcases unit_isSquare_or p hp2 hu hnsq hw with h | h
    · left; rw [he1]; exact (sqClass_eq_one_iff hw0).2 h
    · right
      have h1 := (sqClass_eq_one_iff (mul_ne_zero hu0 hw0)).2 h
      rw [sqClass_mul hu0 hw0] at h1
      calc sqClass w = sqClass (ι u) * (sqClass (ι u) * sqClass w) := by
            rw [← mul_assoc, sqClass_mul_self, one_mul]
        _ = e2 := by rw [h1, mul_one]
  have hcover : ∀ c : SqCl (p.adicCompletion K), c ∈ ({e1, e2, e3, e4} : Finset _) := by
    intro c
    obtain ⟨z, hz0, rfl⟩ := sqClass_surjective c
    have hvz : Valued.v z ≠ 0 := (Valuation.ne_zero_iff _).2 hz0
    set m := WithZero.log (Valued.v z)
    have hm : Valued.v z = WithZero.exp m := (WithZero.exp_log hvz).symm
    obtain ⟨k, hk | hk⟩ := Int.even_or_odd' m
    · -- even valuation
      set t := π ^ (-k)
      have ht0 : t ≠ 0 := zpow_ne_zero _ hπ0
      have hvt : Valued.v t = WithZero.exp k := by rw [val_zpow_unif p hπ, neg_neg]
      have hw : Valued.v (z / t ^ 2) = 1 := by
        rw [map_div₀, map_pow, hvt, hm, hk, ← WithZero.exp_nsmul, ← WithZero.exp_sub]
        rw [show 2 * k - 2 • k = 0 by rw [nsmul_eq_mul]; push_cast; ring]; simp
      have e : sqClass z = sqClass (z / t ^ 2) := by
        rw [← sqClass_mul_sq (div_ne_zero hz0 (pow_ne_zero 2 ht0)) ht0]
        congr 1; field_simp
      rw [e]
      rcases hunit _ hw with h | h <;> simp [h]
    · -- odd valuation
      set t := π ^ (-k)
      have ht0 : t ≠ 0 := zpow_ne_zero _ hπ0
      have hvt : Valued.v t = WithZero.exp k := by rw [val_zpow_unif p hπ, neg_neg]
      set w := z / t ^ 2 * π
      have hw0 : z / t ^ 2 ≠ 0 := div_ne_zero hz0 (pow_ne_zero 2 ht0)
      have hw : Valued.v w = 1 := by
        rw [map_mul, map_div₀, map_pow, hvt, hm, hk, hπ, ← WithZero.exp_nsmul, ← WithZero.exp_sub,
          ← WithZero.exp_add]
        rw [show 2 * k + 1 - 2 • k + -1 = 0 by rw [nsmul_eq_mul]; push_cast; ring]; simp
      have e : sqClass z = sqClass w * e3 := by
        rw [sqClass_mul hw0 hπ0, mul_assoc, sqClass_mul_self, mul_one,
          ← sqClass_mul_sq hw0 ht0]
        congr 1; field_simp
      rw [e]
      rcases hunit _ hw with h | h
      · rw [h, he1, one_mul]; simp
      · have he4 : e4 = e2 * e3 := sqClass_mul hu0 hπ0
        rw [h, ← he4]; simp
  -- distinctness
  have hπns : ¬ IsSquare π := not_isSquare_of_val_exp ⟨-1, by ring⟩ hπ
  have huπ : Valued.v (ι u * π) = WithZero.exp (-1) := by rw [map_mul, hvu, hπ, one_mul]
  have huπ0 : ι u * π ≠ 0 := mul_ne_zero hu0 hπ0
  have huπns : ¬ IsSquare (ι u * π) := not_isSquare_of_val_exp ⟨-1, by ring⟩ huπ
  have h12 : e1 ≠ e2 := by
    rw [Ne, sqClass_eq_iff one_ne_zero hu0, one_mul]; exact hunsq
  have h13 : e1 ≠ e3 := by
    rw [Ne, sqClass_eq_iff one_ne_zero hπ0, one_mul]; exact hπns
  have h14 : e1 ≠ e4 := by
    rw [Ne, sqClass_eq_iff one_ne_zero huπ0, one_mul]; exact huπns
  have h23 : e2 ≠ e3 := by
    rw [Ne, sqClass_eq_iff hu0 hπ0]; exact huπns
  have h24 : e2 ≠ e4 := by
    rw [Ne, sqClass_eq_iff hu0 huπ0]
    refine not_isSquare_of_val_exp (m := -1) ⟨-1, by ring⟩ ?_
    simp [map_mul, hvu, hπ]
  have h34 : e3 ≠ e4 := by
    rw [Ne, sqClass_eq_iff hπ0 huπ0]
    rintro ⟨r, hr⟩
    apply hunsq
    refine ⟨r / π, ?_⟩
    field_simp
    linear_combination hr
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv hcover).symm, Nat.card_eq_fintype_card,
    Fintype.card_coe, Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
    Finset.card_insert_of_notMem (by simp [h23, h24]), Finset.card_pair h34]

end Card

end ManinKP.ZywinaRegions

namespace ManinKP.ZywinaRegions

section S2

variable {K : Type*} [Field K] [NumberField K] (p : HeightOneSpectrum (𝓞 K))

theorem val_zpow_of {π : p.adicCompletion K} (hπ : Valued.v π = WithZero.exp (-1)) (k : ℤ) :
    Valued.v (π ^ k) = WithZero.exp (-k) := val_zpow_unif p hπ k

/-- **Zywina Lemma 3.6 for `p ∈ S₂`** (= Lemma 2.2(vi)): at `p ∤ 2` with
`(v_p(a), v_p(a+b)) = (-1, 1)`, `v_p(d) = 0` and `-2a(a+b)d` a square in `K_p`, the local image
of `δ_{d,p}` is all of `K_p^×/K_p^×²`, so `finCard = 4`. -/
theorem finCard_eq_four_of_caseS2 (hp2 : (2 : 𝓞 K) ∉ p.asIdeal) {a b d : K}
    (ha : p.valuation K a = WithZero.exp 1) (hab : p.valuation K (a + b) = WithZero.exp (-1))
    (hd : p.valuation K d = 1)
    (hsq : IsSquare (algebraMap K (p.adicCompletion K) (-2 * a * (a + b) * d))) :
    finCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) p = 4 := by
  set ι := algebraMap K (p.adicCompletion K)
  have h2 : Valued.v (2 : p.adicCompletion K) = 1 := ManinKP.TauHilbert.adicCompletion_val_two p hp2
  set A := ι (-2 * zA a b d)
  set B := ι (zA a b d ^ 2 - 4 * zB a b d)
  obtain ⟨γ, hγ⟩ := hsq
  have hA : A = 4 * (γ * γ) := by
    rw [← hγ]; simp only [A, zA, map_mul, map_neg, map_ofNat, map_add]; ring
  have hB : B = 8 * ι a * ι (a + b) ^ 3 * ι d ^ 2 := by
    simp only [B, zA, zB, map_mul, map_sub, map_pow, map_ofNat, map_add]; ring
  have va : Valued.v (ι a) = WithZero.exp 1 := by rw [val_algebraMap, ha]
  have vab : Valued.v (ι (a + b)) = WithZero.exp (-1) := by rw [val_algebraMap, hab]
  have vd : Valued.v (ι d) = 1 := by rw [val_algebraMap, hd]
  have v8 : Valued.v (8 : p.adicCompletion K) = 1 := by
    rw [show (8 : p.adicCompletion K) = 2 ^ 3 by norm_num, map_pow, h2, one_pow]
  have vA : Valued.v A = 1 := by
    have : A = -(8 * ι a * ι (a + b) * ι d) := by
      simp only [A, zA, map_mul, map_neg, map_ofNat, map_add]; ring
    rw [this, Valuation.map_neg, map_mul, map_mul, map_mul, v8, va, vab, vd, one_mul, mul_one,
      ← WithZero.exp_add]; simp
  have vB : Valued.v B = WithZero.exp (-2) := by
    rw [hB, map_mul, map_mul, map_mul, map_pow, map_pow, v8, va, vab, vd, one_mul, one_pow,
      mul_one, ← WithZero.exp_nsmul, ← WithZero.exp_add]; congr 1
  have hγ0 : γ ≠ 0 := by
    rintro rfl; rw [hA, mul_zero, mul_zero, map_zero] at vA; exact zero_ne_one vA
  have h20 : (2 : p.adicCompletion K) ≠ 0 := fun h => by rw [h, map_zero] at h2; exact zero_ne_one h2
  -- every `x` of valuation `exp (-1)` is in the image
  have hmem : ∀ x : p.adicCompletion K, Valued.v x = WithZero.exp (-1) →
      sqClass x ∈ kummerImage A B := by
    intro x hx
    have hx0 : x ≠ 0 := fun h => by rw [h, map_zero] at hx; exact WithZero.zero_ne_coe hx
    set s := 2 * γ * x
    have hs0 : s ≠ 0 := mul_ne_zero (mul_ne_zero h20 hγ0) hx0
    have vγ : Valued.v γ * Valued.v γ = 1 := by
      have := vA; rw [hA, map_mul, map_mul, show (4 : p.adicCompletion K) = 2 ^ 2 by norm_num,
        map_pow, h2, one_pow, one_mul] at this; exact this
    have vs2 : Valued.v (s ^ 2) = Valued.v x * Valued.v x := by
      rw [map_pow, map_mul, map_mul, h2, one_mul, sq]
      calc Valued.v γ * Valued.v x * (Valued.v γ * Valued.v x)
          = (Valued.v γ * Valued.v γ) * (Valued.v x * Valued.v x) := mul_mul_mul_comm _ _ _ _
        _ = _ := by rw [vγ, one_mul]
    have hsqr : IsSquare (x ^ 3 + A * x ^ 2 + B * x) := by
      refine isSquare_of_close p hp2 hs0 ?_
      have e : x ^ 3 + A * x ^ 2 + B * x - s ^ 2 = x ^ 3 + B * x := by
        simp only [s]; rw [hA]; ring
      rw [e, vs2]
      have h3 : Valued.v (x ^ 3) < Valued.v x * Valued.v x := by
        rw [map_pow, hx, ← WithZero.exp_nsmul, ← WithZero.exp_add, WithZero.exp_lt_exp]; norm_num
      have h4 : Valued.v (B * x) < Valued.v x * Valued.v x := by
        rw [map_mul, vB, hx, ← WithZero.exp_add, ← WithZero.exp_add, WithZero.exp_lt_exp]; norm_num
      exact Valuation.map_add_lt _ h3 h4
    obtain ⟨y, hy⟩ := hsqr
    exact Subgroup.subset_closure (Or.inr ⟨x, y, hx0, by rw [hy]; ring, rfl⟩)
  -- the uniformizer `a + b`
  set ϖ := ι (a + b)
  have hϖ0 : ϖ ≠ 0 := fun h => by rw [h, map_zero] at vab; exact WithZero.zero_ne_coe vab
  have htop : kummerImage A B = ⊤ := by
    refine eq_top_iff.2 fun c _ => ?_
    obtain ⟨z, hz0, rfl⟩ := sqClass_surjective c
    have hvz : Valued.v z ≠ 0 := (Valuation.ne_zero_iff _).2 hz0
    set m := WithZero.log (Valued.v z)
    have hm : Valued.v z = WithZero.exp m := (WithZero.exp_log hvz).symm
    obtain ⟨k, hk | hk⟩ := Int.even_or_odd' m
    · set t := ϖ ^ (-k)
      have ht0 : t ≠ 0 := zpow_ne_zero _ hϖ0
      have hvt : Valued.v t = WithZero.exp k := by rw [val_zpow_of p vab, neg_neg]
      have hw0 : z / t ^ 2 ≠ 0 := div_ne_zero hz0 (pow_ne_zero 2 ht0)
      have hw : Valued.v (z / t ^ 2 * ϖ) = WithZero.exp (-1) := by
        rw [map_mul, map_div₀, map_pow, hvt, hm, hk, vab, ← WithZero.exp_nsmul, ← WithZero.exp_sub,
          ← WithZero.exp_add]
        congr 1; rw [nsmul_eq_mul]; push_cast; ring
      have e : sqClass z = sqClass (z / t ^ 2 * ϖ) * sqClass ϖ := by
        rw [sqClass_mul hw0 hϖ0, mul_assoc, sqClass_mul_self, mul_one,
          ← sqClass_mul_sq hw0 ht0]
        congr 1; field_simp
      rw [e]
      exact (kummerImage A B).mul_mem (hmem _ hw) (hmem _ vab)
    · set t := ϖ ^ (-(k + 1))
      have ht0 : t ≠ 0 := zpow_ne_zero _ hϖ0
      have hvt : Valued.v t = WithZero.exp (k + 1) := by rw [val_zpow_of p vab, neg_neg]
      have hw : Valued.v (z / t ^ 2) = WithZero.exp (-1) := by
        rw [map_div₀, map_pow, hvt, hm, hk, ← WithZero.exp_nsmul, ← WithZero.exp_sub]
        congr 1; rw [nsmul_eq_mul]; push_cast; ring
      have e : sqClass z = sqClass (z / t ^ 2) := by
        rw [← sqClass_mul_sq (div_ne_zero hz0 (pow_ne_zero 2 ht0)) ht0]
        congr 1; field_simp
      rw [e]; exact hmem _ hw
  unfold finCard
  change Nat.card (kummerImage A B) = 4
  rw [htop, Subgroup.card_top, card_sqCl_odd p hp2]

end S2

section Infinite

variable {K : Type*} [Field K] [NumberField K]

open NumberField.InfinitePlace NumberField.InfinitePlace.Completion

theorem card_subgroup_eq_one_of_bot {G : Type*} [Group G] {H : Subgroup G} (h : H = ⊥) :
    Nat.card H = 1 := by
  rw [h]; exact Subgroup.card_bot

/-- At a complex place every element of `K_w` is a square. -/
theorem kummerImage_eq_bot_of_isComplex (w : InfinitePlace K) (hw : w.IsComplex)
    (α β : w.Completion) : kummerImage α β = ⊥ := by
  refine eq_bot_iff.2 fun c _ => ?_
  obtain ⟨z, hz0, rfl⟩ := sqClass_surjective c
  rw [Subgroup.mem_bot, sqClass_eq_one_iff hz0]
  set e := ringEquivComplexOfIsComplex hw
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (e z) (by norm_num : 0 < 2)
  refine ⟨e.symm r, ?_⟩
  apply e.injective
  rw [map_mul, RingEquiv.apply_symm_apply, ← sq, hr]

/-- **Zywina Lemma 2.1(iii)**, for lane 10's `infCard`: at a real place where `β < 0`, the local
image of `δ` on `E' : y² = x³ − 2αx² + (α² − 4β)x` is trivial. -/
theorem kummerImage_eq_bot_of_isReal (w : InfinitePlace K) (hw : w.IsReal) {α β : K}
    (hneg : embedding_of_isReal hw β < 0) :
    kummerImage (algebraMap K w.Completion (-2 * α))
      (algebraMap K w.Completion (α ^ 2 - 4 * β)) = ⊥ := by
  set e := ringEquivRealOfIsReal hw
  have he : ∀ k : K, e (algebraMap K w.Completion k) = embedding_of_isReal hw k := by
    intro k; exact extensionEmbeddingOfIsReal_coe hw _
  have hsq : ∀ z : w.Completion, 0 < e z → IsSquare z := by
    intro z hz
    refine ⟨e.symm (Real.sqrt (e z)), ?_⟩
    apply e.injective
    rw [map_mul, RingEquiv.apply_symm_apply, Real.mul_self_sqrt hz.le]
  set σ := embedding_of_isReal hw
  refine eq_bot_iff.2 ((Subgroup.closure_le (⊥ : Subgroup (SqCl w.Completion))).2 fun c hc => ?_)
  rcases hc with rfl | ⟨x, y, hx0, hxy, rfl⟩
  · by_cases h0 : algebraMap K w.Completion (α ^ 2 - 4 * β) = 0
    · simp [sqClass, h0]
    · rw [SetLike.mem_coe, Subgroup.mem_bot, sqClass_eq_one_iff h0]
      refine hsq _ ?_
      rw [he, map_sub, map_pow, map_mul, map_ofNat]
      nlinarith [sq_nonneg (σ α)]
  · rw [SetLike.mem_coe, Subgroup.mem_bot, sqClass_eq_one_iff hx0]
    refine hsq _ ?_
    have hE : e y ^ 2 = e x * (e x ^ 2 + σ (-2 * α) * e x + σ (α ^ 2 - 4 * β)) := by
      rw [← he, ← he, ← map_pow, hxy]; simp only [map_add, map_mul, map_pow]; ring
    have hx0' : e x ≠ 0 := by simpa using hx0
    simp only [map_mul, map_neg, map_sub, map_pow, map_ofNat] at hE
    have hQ : 0 < e x ^ 2 + -2 * σ α * e x + (σ α ^ 2 - 4 * σ β) := by
      nlinarith [sq_nonneg (e x - σ α)]
    rcases lt_or_gt_of_ne hx0' with hn | hp
    · exfalso
      have := mul_neg_of_neg_of_pos hn hQ
      nlinarith [sq_nonneg (e y)]
    · exact hp

/-- **`infCard = 1` at every infinite place** for Zywina's `E'_d` when `zB a b d < 0` at every
real place (Zywina: `0 < a < b` there). This is the infinite-place part of lane 10's `h33`. -/
theorem infCard_eq_one {a b d : K}
    (hneg : ∀ (w : InfinitePlace K) (hw : w.IsReal), embedding_of_isReal hw (zB a b d) < 0)
    (w : InfinitePlace K) : infCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) w = 1 := by
  unfold infCard
  rcases w.isReal_or_isComplex with hw | hw
  · exact card_subgroup_eq_one_of_bot (kummerImage_eq_bot_of_isReal w hw (hneg w hw))
  · exact card_subgroup_eq_one_of_bot (kummerImage_eq_bot_of_isComplex w hw _ _)

theorem prod_infCard_eq_one {a b d : K}
    (hneg : ∀ (w : InfinitePlace K) (hw : w.IsReal), embedding_of_isReal hw (zB a b d) < 0) :
    ∏ w, infCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) w = 1 :=
  Finset.prod_eq_one fun w _ => infCard_eq_one hneg w

end Infinite

end ManinKP.ZywinaRegions

