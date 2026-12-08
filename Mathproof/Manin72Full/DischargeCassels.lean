module

public import Mathproof.Manin72Full.DischargeDyadic
public import Mathproof.Manin72Full.ZywinaCountCard
public import Mathproof.Manin72Full.ZywinaKillHilbert
public import Mathproof.Manin72Full.ZywinaLocalBridge

@[expose] public section

/-! # Lane P3b: Cassels' Selmer-ratio formula from reciprocity, Chebotarev and local duality

`casselsSelmerRatio_of : QuadraticReciprocityK → MultiquadraticFrobenius → LocalCasselsDuality →
ZywinaPhiHat.CasselsSelmerRatio`.

Reference: J. W. S. Cassels, *Arithmetic on curves of genus 1. VIII*, J. reine angew. Math. 217
(1965), 180–199: Thm 1.1 (1.26) via Lemma 3.1 (3.1), whose local input is Tate local duality
(3.5)–(3.6); Lemma 4.1 (unramified classes at good places). The global argument here is the
`𝔽₂`-linear-algebra form of Cassels 1965 §7, (7.11)–(7.30) (cf. Poonen–Rains 2012, §4): with
`V = ∏_{v ∈ S ∪ S∞} K_v^×/□` and the sum `B` of local Hilbert pairings,
* `W = res K(S,2)` is isotropic (Hilbert reciprocity, `QuadraticReciprocityK`) and `res` is
  injective on `K(S,2)` (reciprocity with an `S`-generator of each `q ∉ S`, then Chebotarev for one
  quadratic extension, `MultiquadraticFrobenius` with `m = 1`), and `|K(S,2)|² = |V|`
  (lane 16 `card_selmerGroup_two`, P3 `dyadicSquareClassCount_proved`), so `W = W^⊥`;
* `L = ∏ Im δ_v` and `L^⊥ = ∏ Im δ̂_v` (local Kummer duality), `Sel^φ ≅ W ∩ L`,
  `Sel^φ̂ ≅ W ∩ L^⊥` (at good odd places both images are the unramified classes, derived here from
  duality: `local_images_good`);
* `card_inf_mul_card_eq`: `|W ∩ L|·|W| = |W ∩ L^⊥|·|L|` for any maximal isotropic `W` of a
  nondegenerate symmetric `𝔽₂`-space.

The local package `LocalCasselsDuality = LocalHilbertNondeg ∧ LocalKummerDuality` consists of
(i) `HilbertPairingNondeg` (bimultiplicativity + nondegeneracy of `(·,·)_v`) and
(ii)+(iii) `KummerDuality` (`Im δ̂_v` is the exact annihilator of `Im δ_v`), at every place.
-/

namespace ManinKP.DischargeCassels

open Module

section Abstract

variable {G : Type*} [CommGroup G]

theorem two_nsmul_additive (hG : ∀ g : G, g * g = 1) (x : Additive G) : (2 : ℕ) • x = 0 := by
  rw [two_nsmul]
  exact hG (Additive.toMul x)

theorem zmod2_add_self (z : ZMod 2) : z + z = 0 := by
  have h : ∀ z : ZMod 2, z + z = 0 := by decide
  exact h z

variable [Finite G]

/-- Abstract Cassels/Poonen–Rains count. `G` elementary abelian 2-group with a nondegenerate
symmetric biadditive pairing `P` to `𝔽₂`; `W` is isotropic with `|W|² = |G|` (so maximal
isotropic), `Lh` is the orthogonal complement of `L`. Then `|W ∩ L| · |W| = |W ∩ Lh| · |L|`. -/
theorem card_inf_mul_card_eq (hG : ∀ g : G, g * g = 1)
    (P : G → G → ZMod 2) (hmul : ∀ a b c, P a (b * c) = P a b + P a c)
    (hsymm : ∀ a b, P a b = P b a) (hnd : ∀ a, (∀ b, P a b = 0) → a = 1)
    (W L Lh : Subgroup G) (hiso : ∀ a ∈ W, ∀ b ∈ W, P a b = 0)
    (hW : Nat.card W * Nat.card W = Nat.card G)
    (hLh : ∀ a, a ∈ Lh ↔ ∀ b ∈ L, P a b = 0) :
    Nat.card (W ⊓ L : Subgroup G) * Nat.card W = Nat.card (W ⊓ Lh : Subgroup G) * Nat.card L := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI : Module (ZMod 2) (Additive G) := AddCommGroup.zmodModule (two_nsmul_additive hG)
  have hP1 : ∀ a, P a 1 = 0 := fun a => by
    have h := hmul a 1 1
    rw [mul_one] at h
    have : P a 1 + P a 1 = 0 := by
      exact zmod2_add_self _
    rw [← h] at this
    exact this
  let inner : Additive G → (Additive G →ₗ[ZMod 2] ZMod 2) := fun a =>
    AddMonoidHom.toZModLinearMap 2
      { toFun := fun b => P (Additive.toMul a) (Additive.toMul b)
        map_zero' := hP1 _
        map_add' := fun b c => hmul _ _ _ }
  let B : LinearMap.BilinForm (ZMod 2) (Additive G) :=
    AddMonoidHom.toZModLinearMap 2
      { toFun := inner
        map_zero' := by
          ext b
          show P 1 _ = 0
          rw [hsymm]; exact hP1 _
        map_add' := fun a a' => by
          ext b
          show P (Additive.toMul a * Additive.toMul a') (Additive.toMul b) =
            P (Additive.toMul a) (Additive.toMul b) + P (Additive.toMul a') (Additive.toMul b)
          rw [hsymm, hmul, hsymm (Additive.toMul b), hsymm (Additive.toMul b)] }
  have hB : ∀ a b, B a b = P (Additive.toMul a) (Additive.toMul b) := fun _ _ => rfl
  have hBnd : B.Nondegenerate := by
    refine ⟨fun m hm => hnd (Additive.toMul m) fun b => hm (Additive.ofMul b),
      fun m hm => hnd (Additive.toMul m) fun b => by rw [hsymm]; exact hm (Additive.ofMul b)⟩
  let sub : Subgroup G → Submodule (ZMod 2) (Additive G) := fun H =>
    AddSubgroup.toZModSubmodule 2 (Subgroup.toAddSubgroup H)
  have hmem : ∀ (H : Subgroup G) (x : Additive G), x ∈ sub H ↔ Additive.toMul x ∈ H :=
    fun _ _ => Iff.rfl
  have hcard : ∀ H : Subgroup G, Nat.card H = Nat.card (sub H) := fun H =>
    Nat.card_congr (Equiv.subtypeEquiv Additive.ofMul fun _ => Iff.rfl)
  have : Finite (Additive G) := inferInstanceAs (Finite G)
  have : Module.Finite (ZMod 2) (Additive G) := Module.Finite.of_finite
  have hpow : ∀ N : Submodule (ZMod 2) (Additive G), Nat.card N = 2 ^ finrank (ZMod 2) N := by
    intro N
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  have hpowV : Nat.card G = 2 ^ finrank (ZMod 2) (Additive G) := by
    rw [show Nat.card G = Nat.card (Additive G) from rfl,
      Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]

  have hle : sub W ≤ B.orthogonal (sub W) := fun x hx y hy => by
    show B y x = 0
    rw [hB]; exact hiso _ hy _ hx
  have hdim : 2 * finrank (ZMod 2) (sub W) = finrank (ZMod 2) (Additive G) := by
    have h := hW
    rw [hcard, hpow, ← pow_add, hpowV] at h
    have := Nat.pow_right_injective (le_refl 2) h
    omega
  have hWfin := Submodule.finrank_le (R := ZMod 2) (sub W)
  have horth : B.orthogonal (sub W) = sub W := by
    symm
    apply Submodule.eq_of_le_of_finrank_eq hle
    rw [LinearMap.BilinForm.finrank_orthogonal hBnd]; omega
  have hLh' : sub Lh = B.orthogonal (sub L) := by
    ext x
    rw [hmem, hLh, LinearMap.BilinForm.mem_orthogonal_iff]
    constructor
    · intro h y hy; show B y x = 0; rw [hB, hsymm]; exact h _ hy
    · intro h b hb
      have := h (Additive.ofMul b) hb
      rw [hsymm]; exact this
  have hsupo : B.orthogonal (sub W ⊔ sub L) = B.orthogonal (sub W) ⊓ B.orthogonal (sub L) := by
    ext x
    simp only [Submodule.mem_inf, LinearMap.BilinForm.mem_orthogonal_iff]
    constructor
    · intro h
      exact ⟨fun n hn => h n (Submodule.mem_sup_left hn),
        fun n hn => h n (Submodule.mem_sup_right hn)⟩
    · rintro ⟨h1, h2⟩ n hn
      obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.1 hn
      rw [map_add, LinearMap.add_apply, h1 a ha, h2 c hc, add_zero]
  have hinf : sub (W ⊓ Lh) = B.orthogonal (sub W ⊔ sub L) := by
    rw [hsupo, horth, ← hLh']; rfl
  have hinf2 : sub (W ⊓ L) = sub W ⊓ sub L := rfl
  rw [hcard, hcard W, hcard (W ⊓ Lh), hcard L, hinf, hinf2, hpow, hpow, hpow, hpow,
    LinearMap.BilinForm.finrank_orthogonal hBnd, ← pow_add, ← pow_add]
  have hsi := Submodule.finrank_sup_add_finrank_inf_eq (sub W) (sub L)
  have hsle := Submodule.finrank_le (R := ZMod 2) (sub W ⊔ sub L)
  congr 1
  omega

end Abstract

end ManinKP.DischargeCassels
namespace ManinKP.DischargeCassels

open IsDedekindDomain NumberField ManinKP.ZywinaPhiHat ManinKP.ZywinaSelmer
open ManinKP.ZywinaRegions ManinKP.ZywinaKill

section LocalPairing

variable {F : Type*} [Field F]

theorem hs_congr_left {a a' b : F} (ha : a ≠ 0) (ha' : a' ≠ 0) (h : sqClass a = sqClass a') :
    HilbertSolvable F a b ↔ HilbertSolvable F a' b := by
  have key : ∀ {a a' : F}, a ≠ 0 → a' ≠ 0 → sqClass a = sqClass a' →
      HilbertSolvable F a b → HilbertSolvable F a' b := by
    intro a a' ha ha' h hab
    obtain ⟨t, ht⟩ := (sqClass_eq_iff ha ha').1 h
    have ht0 : t ≠ 0 := by
      rintro rfl; rw [mul_zero] at ht; exact mul_ne_zero ha ha' ht
    have e : a * (t / a) ^ 2 = a' := by
      field_simp
      rw [sq]; exact ht.symm
    rw [hilbertSolvable_comm] at hab ⊢
    rw [← e]
    exact hilbertSolvable_mul_sq_right (div_ne_zero ht0 ha) hab
  exact ⟨key ha ha' h, key ha' ha h.symm⟩

theorem hs_congr {a a' b b' : F} (ha : a ≠ 0) (ha' : a' ≠ 0) (hb : b ≠ 0) (hb' : b' ≠ 0)
    (h : sqClass a = sqClass a') (h' : sqClass b = sqClass b') :
    HilbertSolvable F a b ↔ HilbertSolvable F a' b' := by
  rw [hs_congr_left ha ha' h, hilbertSolvable_comm, hs_congr_left hb hb' h',
    hilbertSolvable_comm]

/-- A nonzero representative of a square class. -/
noncomputable def hrep (x : SqCl F) : F := (sqClass_surjective x).choose

theorem hrep_ne (x : SqCl F) : hrep x ≠ 0 := (sqClass_surjective x).choose_spec.1

theorem sqClass_hrep (x : SqCl F) : sqClass (hrep x) = x :=
  (sqClass_surjective x).choose_spec.2.symm

open Classical in
/-- The Hilbert pairing on `F^×/F^×²` with values in `𝔽₂` (`0` iff `aX² + bY² = Z²` is
nontrivially solvable). -/
noncomputable def hpair (x y : SqCl F) : ZMod 2 :=
  if HilbertSolvable F (hrep x) (hrep y) then 0 else 1

open Classical in
theorem hpair_sqClass {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    hpair (sqClass a) (sqClass b) = if HilbertSolvable F a b then 0 else 1 := by
  classical
  unfold hpair
  rw [if_congr (hs_congr (hrep_ne _) ha (hrep_ne _) hb (sqClass_hrep _) (sqClass_hrep _)) rfl rfl]

theorem hpair_eq_zero_iff {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    hpair (sqClass a) (sqClass b) = 0 ↔ HilbertSolvable F a b := by
  classical
  rw [hpair_sqClass ha hb]
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun h1 => absurd h1 (by decide), fun h1 => absurd h1 h⟩

theorem hpair_symm (x y : SqCl F) : hpair x y = hpair y x := by
  classical
  unfold hpair
  rw [if_congr hilbertSolvable_comm rfl rfl]

theorem hpair_one (x : SqCl F) : hpair x 1 = 0 := by
  rw [← sqClass_hrep x, ← sqClass_one, hpair_eq_zero_iff (hrep_ne x) one_ne_zero]
  exact hilbertSolvable_comm.1 (hilbertSolvable_of_isSquare_left ⟨1, by ring⟩)

/-- **(i) Local Hilbert pairing**: `(a, ·)` is multiplicative and the pairing on `F^×/F^×²` is
nondegenerate. True for every local field of characteristic `0` (Serre, *A Course in
Arithmetic* III.1.1 Thm 1 / Prop. 2 for `ℚ_p`; O'Meara 63:10–63:13 / Neukirch V.3.4–V.3.5 for
finite extensions of `ℚ_p`, i.e. local class field theory for quadratic extensions: `N(F(√a)^×)`
has index `2` for `a ∉ F^×²`), for `ℝ` and for `ℂ`. -/
def HilbertPairingNondeg (F : Type*) [Field F] : Prop :=
  (∀ a b c : F, a ≠ 0 → b ≠ 0 → c ≠ 0 →
    (HilbertSolvable F a (b * c) ↔ (HilbertSolvable F a b ↔ HilbertSolvable F a c))) ∧
  ∀ a : F, a ≠ 0 → (∀ b : F, b ≠ 0 → HilbertSolvable F a b) → IsSquare a

theorem hpair_mul (hF : HilbertPairingNondeg F) (x y z : SqCl F) :
    hpair x (y * z) = hpair x y + hpair x z := by
  classical
  rw [← sqClass_hrep x, ← sqClass_hrep y, ← sqClass_hrep z,
    ← sqClass_mul (hrep_ne y) (hrep_ne z),
    hpair_sqClass (hrep_ne x) (mul_ne_zero (hrep_ne y) (hrep_ne z)),
    hpair_sqClass (hrep_ne x) (hrep_ne y), hpair_sqClass (hrep_ne x) (hrep_ne z),
    hF.1 _ _ _ (hrep_ne x) (hrep_ne y) (hrep_ne z)]
  by_cases h1 : HilbertSolvable F (hrep x) (hrep y) <;>
    by_cases h2 : HilbertSolvable F (hrep x) (hrep z) <;> simp [h1, h2] <;> decide

theorem hpair_nondeg (hF : HilbertPairingNondeg F) (x : SqCl F) (h : ∀ y, hpair x y = 0) :
    x = 1 := by
  rw [← sqClass_hrep x, sqClass_eq_one_iff (hrep_ne x)]
  refine hF.2 _ (hrep_ne x) fun b hb => ?_
  have := h (sqClass b)
  rwa [← sqClass_hrep x, hpair_eq_zero_iff (hrep_ne x) hb] at this

/-- **(ii)+(iii) Local Kummer duality** for the 2-isogeny `φ : E → E'`,
`E : y² = x³ + αx² + βx`, `E' : y² = x³ − 2αx² + (α² − 4β)x`: the image of
`δ̂ : E(F) → F^×/F^×²` is the exact annihilator, under the Hilbert pairing, of the image of
`δ : E'(F) → F^×/F^×²`. True for every local field of characteristic `0`, `ℝ` and `ℂ`
(Tate local duality for `E[φ] × E'[φ̂] → μ₂`. Cassels 1965, J. reine angew. Math. 217: local
duality (7.15)–(7.16), orthogonality (7.17) `λ_p(M¹_p, M²_p) = 1`, and the count
`|M¹_p|·|M²_p| = |H¹(Γ_p, Δ)|` from (3.5)–(3.6) with (4.2), as used in (7.28). Sizes of the local
images: Schaefer, J. Number Theory 56 (1996), Lemma 3.8 and p. 92; Schaefer–Stoll, Trans. AMS 356
(2004), Lemma 4.4 and §5, stated there for odd `p` only. That paper has no Prop. 2.3; its §2 is
notation. Split by lane P3c in `DischargeKummerLocal`.) -/
def KummerDuality (F : Type*) [Field F] : Prop :=
  ∀ α β : F, β * (α ^ 2 - 4 * β) ≠ 0 → ∀ a : F, a ≠ 0 →
    (sqClass a ∈ kummerImage α β ↔
      ∀ b : F, b ≠ 0 → sqClass b ∈ kummerImage (-2 * α) (α ^ 2 - 4 * β) → HilbertSolvable F a b)

theorem kummerDuality_pair (hK : KummerDuality F) {α β : F} (hne : β * (α ^ 2 - 4 * β) ≠ 0)
    (x : SqCl F) :
    x ∈ kummerImage α β ↔ ∀ y ∈ kummerImage (-2 * α) (α ^ 2 - 4 * β), hpair x y = 0 := by
  rw [← sqClass_hrep x, hK α β hne _ (hrep_ne x)]
  constructor
  · intro h y hy
    rw [← sqClass_hrep y] at hy ⊢
    rw [hpair_eq_zero_iff (hrep_ne x) (hrep_ne y)]
    exact h _ (hrep_ne y) hy
  · intro h b hb hbm
    rw [← hpair_eq_zero_iff (hrep_ne x) hb]
    exact h _ hbm

end LocalPairing

end ManinKP.DischargeCassels
namespace ManinKP.DischargeCassels

open IsDedekindDomain NumberField ManinKP.ZywinaPhiHat ManinKP.ZywinaSelmer
open ManinKP.ZywinaRegions ManinKP.ZywinaKill ManinKP.TwistSelmer

section Good

variable {L : Type*} [Field L] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
  (ν : Valuation L Γ₀)

/-- Good reduction: `ν α ≤ 1`, `ν β = 1` force the Kummer image into the unramified classes. -/
theorem kummerImage_le_even {α β : L} (hA : ν α ≤ 1) (hB : ν β = 1) :
    kummerImage α β ≤ evenClasses ν := by
  rw [kummerImage, Subgroup.closure_le]
  rintro c (rfl | ⟨x, y, hx, hxy, rfl⟩)
  · rw [ZywinaLocal.sqClass_eq_sqc]
    have hB0 : β ≠ 0 := fun h0 => by rw [h0, map_zero] at hB; exact zero_ne_one hB
    exact sqc_mem_evenClasses ν hB0 ⟨1, by rw [hB]; simp⟩
  · rw [ZywinaLocal.sqClass_eq_sqc]
    exact sqc_mem_evenClasses ν hx
      (ZywinaLocal.evenVal_x_of_good ν hA hB (by rw [hxy]; ring) hx)

theorem exists_unit_of_mem_even {x : SqCl L} (hx : x ∈ evenClasses ν) :
    ∃ u : L, u ≠ 0 ∧ ν u = 1 ∧ x = sqClass u := by
  obtain ⟨u, rfl, s, hs⟩ := hx
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_pow two_ne_zero] at hs
    exact u.ne_zero ((map_eq_zero ν).1 hs)
  refine ⟨u / s ^ 2, div_ne_zero u.ne_zero (pow_ne_zero 2 hs0), ?_, ?_⟩
  · rw [map_div₀, map_pow, hs, div_self (pow_ne_zero 2 ((map_ne_zero ν).2 hs0))]
  · rw [div_eq_mul_inv, ← inv_pow, sqClass_mul_sq u.ne_zero (inv_ne_zero hs0),
      sqClass_of_ne u.ne_zero]
    congr 1; ext; rfl

end Good

section GoodAdic

variable {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
  (hv2 : (2 : 𝓞 K) ∉ v.asIdeal)
include hv2

theorem hpair_even (x y : SqCl (v.adicCompletion K)) (hx : x ∈ evenClasses Valued.v)
    (hy : y ∈ evenClasses Valued.v) : hpair x y = 0 := by
  obtain ⟨u, hu0, hu, rfl⟩ := exists_unit_of_mem_even _ hx
  obtain ⟨w, hw0, hw, rfl⟩ := exists_unit_of_mem_even _ hy
  rw [hpair_eq_zero_iff hu0 hw0]
  exact adic_hilbertSolvable_of_units v hv2 hu hw

/-- At a good odd place, the unramified classes lie in the Kummer image (from duality). -/
theorem even_le_kummerImage (hK : KummerDuality (v.adicCompletion K)) {α β : v.adicCompletion K}
    (hne : β * (α ^ 2 - 4 * β) ≠ 0) (hA : Valued.v (-2 * α) ≤ 1)
    (hB : Valued.v (α ^ 2 - 4 * β) = 1) :
    evenClasses Valued.v ≤ kummerImage α β := by
  intro x hx
  rw [kummerDuality_pair hK hne]
  intro y hy
  exact hpair_even v hv2 x y hx (kummerImage_le_even _ hA hB hy)

theorem card_evenClasses :
    Nat.card (evenClasses (Valued.v : Valuation (v.adicCompletion K)
      (WithZero (Multiplicative ℤ)))) = 2 := by
  classical
  have h4 := card_sqCl_odd v hv2
  have : Finite (SqCl (v.adicCompletion K)) := Nat.finite_of_card_ne_zero (by rw [h4]; norm_num)
  set H := evenClasses (Valued.v : Valuation (v.adicCompletion K) (WithZero (Multiplicative ℤ)))
  have hdvd := Subgroup.card_subgroup_dvd_card H
  rw [h4, show (4 : ℕ) = 2 ^ 2 by norm_num] at hdvd
  obtain ⟨k, hk, hkH⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hdvd
  -- not bot: a nonsquare unit
  have hnb : H ≠ ⊥ := by
    obtain ⟨u, hu, hnsq⟩ := exists_nonsquare_unit v hv2
    have hvu := (val_eq_one_iff_not_mem v u).2 hu
    have hu0 : algebraMap (𝓞 K) (v.adicCompletion K) u ≠ 0 := fun h => by
      rw [h, map_zero] at hvu; exact zero_ne_one hvu
    intro hb
    have hmem : sqClass (algebraMap (𝓞 K) (v.adicCompletion K) u) ∈ H := by
      rw [ZywinaLocal.sqClass_eq_sqc]
      exact sqc_mem_evenClasses _ hu0 ⟨1, by rw [hvu]; simp⟩
    rw [hb, Subgroup.mem_bot, sqClass_eq_one_iff hu0] at hmem
    exact not_isSquare_of_nonsquare v u hu hnsq hmem
  have hnt : H ≠ ⊤ := by
    obtain ⟨π₀, hπ₀⟩ := v.valuation_exists_uniformizer K
    have hπ : Valued.v (algebraMap K (v.adicCompletion K) π₀) = WithZero.exp (-1) := by
      rw [val_algebraMap, hπ₀]
    have hπ0 : algebraMap K (v.adicCompletion K) π₀ ≠ 0 := fun h => by
      rw [h, map_zero] at hπ; exact WithZero.zero_ne_coe hπ
    intro ht
    have hmem : sqClass (algebraMap K (v.adicCompletion K) π₀) ∈ H := by rw [ht]; trivial
    rw [sqClass_of_ne hπ0] at hmem
    obtain ⟨s, hs⟩ := evenVal_of_mk_mem _ hmem
    exact ZywinaLocal.sq_ne_exp_neg_one _ s (by rw [← hs]; exact hπ)
  interval_cases k
  · exact absurd (Subgroup.eq_bot_of_card_eq H hkH) hnb
  · exact hkH
  · exact absurd (Subgroup.eq_top_of_card_eq H (by rw [hkH, h4]; norm_num)) hnt

end GoodAdic

end ManinKP.DischargeCassels
namespace ManinKP.DischargeCassels

open IsDedekindDomain NumberField ManinKP.ZywinaPhiHat ManinKP.ZywinaSelmer
open ManinKP.ZywinaRegions ManinKP.ZywinaKill ManinKP.TwistSelmer
open scoped nonZeroDivisors

section Pi

variable {K : Type} [Field K] [NumberField K]

/-- If `Cl(O_{K,S})` is trivial, every prime `q ∉ S` has an `S`-generator: `π ∈ K` with
`v_q(π) = 1` and `v(π) = 0` at every other `v ∉ S`. -/
theorem exists_sGenerator (S : Set (HeightOneSpectrum (𝓞 K)))
    [Subsingleton (ClassGroup (S.integer K))] (q : HeightOneSpectrum (𝓞 K)) (hq : q ∉ S) :
    ∃ π : K, π ≠ 0 ∧ q.valuation K π = WithZero.exp (-1) ∧
      ∀ v ∉ S, v ≠ q → v.valuation K π = 1 := by
  set P := SInteger.primeOfNotMem K S hq
  have hPne : P.asIdeal ∈ (Ideal (S.integer K))⁰ :=
    mem_nonZeroDivisors_of_ne_zero P.ne_bot
  have hprin : (P.asIdeal).IsPrincipal :=
    (ClassGroup.mk0_eq_one_iff hPne).1 (Subsingleton.elim _ _)
  obtain ⟨g, hg⟩ := hprin
  have hg0 : g ≠ 0 := by
    rintro rfl
    apply P.ne_bot
    rw [hg]; simp
  have hgK : (g : K) ≠ 0 := fun h => hg0 (Subtype.ext h)
  have hval : ∀ v (hv : v ∉ S), v.valuation K (g : K) =
      (SInteger.primeOfNotMem K S hv).intValuation g := by
    intro v hv
    rw [← SInteger.valuation_heightOneSpectrumEquiv K S ⟨v, hv⟩ (g : K)]
    exact HeightOneSpectrum.valuation_of_algebraMap _ g
  refine ⟨g, hgK, ?_, fun v hv hvq => ?_⟩
  · rw [hval q hq]
    exact HeightOneSpectrum.intValuation_singleton _ hg0 hg
  · rw [hval v hv, HeightOneSpectrum.intValuation_eq_one_iff]
    intro hmem
    have hle : P.asIdeal ≤ (SInteger.primeOfNotMem K S hv).asIdeal := by
      rw [hg, Ideal.submodule_span_eq, Ideal.span_singleton_le_iff_mem]; exact hmem
    have hmax : P.asIdeal.IsMaximal := SInteger.isMaximal_map_asIdeal K S hq
    have heq := hmax.eq_of_le (SInteger.primeOfNotMem K S hv).isPrime.ne_top hle
    apply hvq
    have := congrArg Subtype.val ((SInteger.heightOneSpectrumEquiv K S).injective
      (a₁ := ⟨v, hv⟩) (a₂ := ⟨q, hq⟩) (HeightOneSpectrum.ext heq.symm))
    exact this

end Pi

end ManinKP.DischargeCassels
namespace ManinKP.DischargeCassels

open IsDedekindDomain NumberField ManinKP.ZywinaPhiHat ManinKP.ZywinaSelmer
open ManinKP.ZywinaRegions ManinKP.ZywinaKill ManinKP.TwistSelmer

section Global

variable {K : Type} [Field K] [NumberField K]

/-- The square classes of `K(S,2)` are unramified at every `v ∉ S`. -/
theorem resSq_mem_even_of_mem (S : Set (HeightOneSpectrum (𝓞 K))) {x : SqCl K}
    (hx : x ∈ selmerGroup (R := 𝓞 K) (K := K) (S := S) (n := 2)) {v : HeightOneSpectrum (𝓞 K)}
    (hv : v ∉ S) : resSq (v.adicCompletion K) x ∈ evenClasses Valued.v := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
  have h := hx v hv
  rw [HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff_stoll] at h
  obtain ⟨k, hk⟩ := h
  obtain ⟨π₀, hπ₀⟩ := v.valuation_exists_uniformizer K
  have hπ : Valued.v (algebraMap K (v.adicCompletion K) π₀) = WithZero.exp (-1) := by
    rw [val_algebraMap, hπ₀]
  rw [resSq, Units.modPow.map_mk]
  refine ⟨_, rfl, (algebraMap K (v.adicCompletion K) π₀) ^ (-k), ?_⟩
  rw [val_zpow_unif v hπ]
  simp only [Units.coe_map, MonoidHom.coe_coe, RingHom.toMonoidHom_eq_coe]
  rw [val_algebraMap, ← HeightOneSpectrum.valuationOfNeZero_eq]
  rw [← ofAdd_toAdd (v.valuationOfNeZero u), hk, ← WithZero.exp_nsmul]
  simp [WithZero.exp]

end Global

end ManinKP.DischargeCassels
namespace ManinKP.DischargeCassels

open IsDedekindDomain NumberField ManinKP.ZywinaPhiHat ManinKP.ZywinaSelmer
open ManinKP.ZywinaRegions ManinKP.ZywinaKill ManinKP.TwistSelmer

section Global2

variable {K : Type} [Field K] [NumberField K]

/-- `∏_{v ∈ S} K_v^×/□ × ∏_{w | ∞} K_w^×/□`. -/
abbrev GS (K : Type) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K))) :=
  (∀ v : S, SqCl ((v : HeightOneSpectrum (𝓞 K)).adicCompletion K)) ×
    (∀ w : InfinitePlace K, SqCl w.Completion)

/-- Restriction `K^×/□ → ∏_{S ∪ S∞} K_v^×/□`. -/
noncomputable def resG (S : Finset (HeightOneSpectrum (𝓞 K))) : SqCl K →* GS K S :=
  MonoidHom.prod (MonoidHom.pi fun v => resSq ((v : HeightOneSpectrum (𝓞 K)).adicCompletion K))
    (MonoidHom.pi fun w => resSq w.Completion)

/-- The sum of the local Hilbert pairings over `S ∪ S∞`. -/
noncomputable def gpair (S : Finset (HeightOneSpectrum (𝓞 K))) (g h : GS K S) : ZMod 2 :=
  ∑ v, hpair (g.1 v) (h.1 v) + ∑ w, hpair (g.2 w) (h.2 w)

theorem sum_ite_card {ι : Type*} (s : Finset ι) (p : ι → Prop) [DecidablePred p] :
    ∑ i ∈ s, (if p i then (0 : ZMod 2) else 1) = ((s.filter (fun i => ¬ p i)).card : ZMod 2) := by
  rw [Finset.sum_ite]; simp

open Classical in
/-- **Isotropy from reciprocity**: if `(a, b)_v = 1` outside `S`, the pairing of the
restrictions of `[a]`, `[b]` over `S ∪ S∞` vanishes. -/
theorem gpair_res_eq_zero (hQR : QuadraticReciprocityK) (S : Finset (HeightOneSpectrum (𝓞 K)))
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hgood : ∀ v ∉ S, HilbertSolvable (v.adicCompletion K) (algebraMap K _ a) (algebraMap K _ b)) :
    gpair S (resG S (sqClass a)) (resG S (sqClass b)) = 0 := by
  obtain ⟨Sf, Si, hSf, hSi, hev⟩ := hQR K a b ha hb
  have e1 : ∑ v : S, hpair ((resG S (sqClass a)).1 v) ((resG S (sqClass b)).1 v) =
      (Sf.card : ZMod 2) := by
    have : ∀ v : S, hpair ((resG S (sqClass a)).1 v) ((resG S (sqClass b)).1 v) =
        if HilbertSolvable ((v : HeightOneSpectrum (𝓞 K)).adicCompletion K)
          (algebraMap K _ a) (algebraMap K _ b) then 0 else 1 := fun v => by
      show hpair (resSq _ (sqClass a)) (resSq _ (sqClass b)) = _
      rw [resSq_sqClass, resSq_sqClass, hpair_sqClass ((map_ne_zero _).2 ha) ((map_ne_zero _).2 hb)]
    rw [Finset.sum_congr rfl fun v _ => this v,
      Finset.sum_coe_sort S (fun v => if HilbertSolvable (v.adicCompletion K)
        (algebraMap K _ a) (algebraMap K _ b) then (0 : ZMod 2) else 1), sum_ite_card]
    congr 2
    ext v
    rw [Finset.mem_filter, hSf]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      by_contra hv
      exact h (hgood v hv)
  have e2 : ∑ w, hpair ((resG S (sqClass a)).2 w) ((resG S (sqClass b)).2 w) =
      (Si.card : ZMod 2) := by
    have : ∀ w, hpair ((resG S (sqClass a)).2 w) ((resG S (sqClass b)).2 w) =
        if HilbertSolvable w.Completion (algebraMap K _ a) (algebraMap K _ b) then 0 else 1 :=
      fun w => by
        show hpair (resSq _ (sqClass a)) (resSq _ (sqClass b)) = _
        rw [resSq_sqClass, resSq_sqClass,
          hpair_sqClass ((map_ne_zero _).2 ha) ((map_ne_zero _).2 hb)]
    rw [Finset.sum_congr rfl fun w _ => this w, sum_ite_card]
    congr 2
    ext w
    rw [Finset.mem_filter, hSi]
    simp
  unfold gpair
  rw [e1, e2, ← Nat.cast_add, ZMod.natCast_eq_zero_iff_even]
  exact hev

theorem resSq_eq_one_isSquare {F : Type*} [Field F] [Algebra K F] {x : SqCl K}
    (h : resSq F x = 1) : IsSquare (algebraMap K F (hrep x)) := by
  rw [← sqClass_hrep x, resSq_sqClass, sqClass_eq_one_iff
    ((map_ne_zero _).2 (hrep_ne x))] at h
  exact h

theorem hilbertSolvable_of_even {S : Set (HeightOneSpectrum (𝓞 K))}
    (hodd : ∀ v ∉ S, (2 : 𝓞 K) ∉ v.asIdeal) {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ S)
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hea : sqClass (algebraMap K (v.adicCompletion K) a) ∈ evenClasses Valued.v)
    (heb : sqClass (algebraMap K (v.adicCompletion K) b) ∈ evenClasses Valued.v) :
    HilbertSolvable (v.adicCompletion K) (algebraMap K _ a) (algebraMap K _ b) := by
  rw [← hpair_eq_zero_iff ((map_ne_zero _).2 ha) ((map_ne_zero _).2 hb)]
  exact hpair_even v (hodd v hv) _ _ hea heb

/-- `W = res(K(S,2))` is isotropic. -/
theorem gpair_res_KS (hQR : QuadraticReciprocityK) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hodd : ∀ v ∉ S, (2 : 𝓞 K) ∉ v.asIdeal) {x y : SqCl K}
    (hx : x ∈ selmerGroup (R := 𝓞 K) (K := K) (S := (S : Set (HeightOneSpectrum (𝓞 K)))) (n := 2))
    (hy : y ∈ selmerGroup (R := 𝓞 K) (K := K) (S := (S : Set (HeightOneSpectrum (𝓞 K)))) (n := 2)) :
    gpair S (resG S x) (resG S y) = 0 := by
  rw [← sqClass_hrep x, ← sqClass_hrep y]
  refine gpair_res_eq_zero hQR S (hrep_ne x) (hrep_ne y) fun v hv => ?_
  have hv' : v ∉ (S : Set (HeightOneSpectrum (𝓞 K))) := by simpa using hv
  have h1 := resSq_mem_even_of_mem _ hx hv'
  have h2 := resSq_mem_even_of_mem _ hy hv'
  rw [← sqClass_hrep x, resSq_sqClass] at h1
  rw [← sqClass_hrep y, resSq_sqClass] at h2
  exact hilbertSolvable_of_even (S := (S : Set _)) (fun v hv => hodd v (by simpa using hv)) hv'
    (hrep_ne x) (hrep_ne y) h1 h2

/-- **Injectivity of `K(S,2) → ∏_{S ∪ S∞} K_v^×/□`** (Cl_S trivial, `S ⊇` dyadic places), from
Hilbert reciprocity and Chebotarev for one quadratic extension. -/
theorem eq_one_of_resG (hQR : QuadraticReciprocityK) (hMF : MultiquadraticFrobenius)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    [Subsingleton (ClassGroup ((S : Set (HeightOneSpectrum (𝓞 K))).integer K))]
    (hodd : ∀ v ∉ S, (2 : 𝓞 K) ∉ v.asIdeal) {x : SqCl K}
    (hx : x ∈ selmerGroup (R := 𝓞 K) (K := K) (S := (S : Set (HeightOneSpectrum (𝓞 K)))) (n := 2))
    (h1 : resG S x = 1) : x = 1 := by
  set a := hrep x with ha_def
  have ha0 : a ≠ 0 := hrep_ne x
  have hxa : sqClass a = x := sqClass_hrep x
  have hfin : ∀ v (hv : v ∈ S), IsSquare (algebraMap K (v.adicCompletion K) a) := fun v hv =>
    resSq_eq_one_isSquare (congrFun (congrArg Prod.fst h1) ⟨v, hv⟩)
  have hinf : ∀ w : InfinitePlace K, IsSquare (algebraMap K w.Completion a) := fun w =>
    resSq_eq_one_isSquare (congrFun (congrArg Prod.snd h1) w)
  have hevS : ∀ v ∉ S, sqClass (algebraMap K (v.adicCompletion K) a) ∈ evenClasses Valued.v :=
    fun v hv => by
      have := resSq_mem_even_of_mem _ hx (v := v) (by simpa using hv)
      rwa [← hxa, resSq_sqClass] at this
  have hloc : ∀ q : HeightOneSpectrum (𝓞 K), IsLocSq q a := by
    intro q
    by_cases hq : q ∈ S
    · exact hfin q hq
    obtain ⟨π, hπ0, hπq, hπv⟩ :=
      exists_sGenerator (S : Set (HeightOneSpectrum (𝓞 K))) q (by simpa using hq)
    obtain ⟨Sf, Si, hSf, hSi, hev⟩ := hQR K a π ha0 hπ0
    have hSi0 : Si = ∅ := by
      ext w
      rw [hSi]
      simp only [Finset.notMem_empty, iff_false, not_not]
      exact hilbertSolvable_of_isSquare_left (hinf w)
    have hSfq : Sf ⊆ {q} := by
      intro v hv
      rw [hSf] at hv
      rw [Finset.mem_singleton]
      by_contra hvq
      apply hv
      by_cases hvS : v ∈ S
      · exact hilbertSolvable_of_isSquare_left (hfin v hvS)
      · have hπ1 : Valued.v (algebraMap K (v.adicCompletion K) π) = 1 := by
          rw [val_algebraMap]; exact hπv v (by simpa using hvS) hvq
        have hπ0' : algebraMap K (v.adicCompletion K) π ≠ 0 := (map_ne_zero _).2 hπ0
        refine hilbertSolvable_of_even (S := (S : Set _)) (fun v hv => hodd v (by simpa using hv))
          (by simpa using hvS) ha0 hπ0 (hevS v hvS) ?_
        rw [ZywinaLocal.sqClass_eq_sqc]
        exact sqc_mem_evenClasses _ hπ0' ⟨1, by rw [hπ1]; simp⟩
    have hSf0 : Sf = ∅ := by
      have hc : Sf.card ≤ 1 := (Finset.card_le_card hSfq).trans (Finset.card_singleton q).le
      rw [hSi0, Finset.card_empty, add_zero] at hev
      have : Sf.card = 0 := by
        rcases Nat.even_or_odd Sf.card with h | h
        · obtain ⟨k, hk⟩ := h; omega
        · exact absurd h (by rw [Nat.not_odd_iff_even]; exact hev)
      exact Finset.card_eq_zero.1 this
    have hHS : HilbertSolvable (q.adicCompletion K) (algebraMap K _ a) (algebraMap K _ π) := by
      by_contra h
      have := (hSf q).2 h
      rw [hSf0] at this
      simp at this
    obtain ⟨u, hu0, hu1, hus⟩ := exists_unit_of_mem_even _ (hevS q hq)
    have hHS' := (hs_congr_left ((map_ne_zero _).2 ha0) hu0 hus).1 hHS
    have hnev : ¬ EvenVal Valued.v (algebraMap K (q.adicCompletion K) π) := by
      rintro ⟨s, hs⟩
      rw [val_algebraMap, hπq] at hs
      exact ZywinaLocal.sq_ne_exp_neg_one _ s hs.symm
    have husq := (adic_hilbertSolvable_unit_odd_iff q (hodd q hq) hu1 hnev).1 hHS'
    show IsSquare (algebraMap K (q.adicCompletion K) a)
    rw [← sqClass_eq_one_iff ((map_ne_zero _).2 ha0), hus, sqClass_eq_one_iff hu0]
    exact husq
  by_contra hne1
  have hnsq : ¬ IsSquare a := fun h => hne1 (by rw [← hxa, sqClass_eq_one_iff ha0]; exact h)
  obtain ⟨p, -, hp⟩ := hMF K 1 (fun _ => a) (fun _ => 1) (fun _ => ha0) (fun s hs => by
    rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp
    · have hs1 : s = {0} := by
        ext j
        simp only [Finset.mem_singleton]
        constructor
        · intro _; exact Subsingleton.elim _ _
        · intro hj; rw [hj, Subsingleton.elim (0 : Fin 1) i]; exact hi
      subst hs1
      simp only [Finset.prod_singleton] at hs
      exact absurd hs hnsq) ∅
  exact absurd ((hp 0).1 (hloc p)) (by decide)

end Global2

end ManinKP.DischargeCassels
namespace ManinKP.DischargeCassels

open IsDedekindDomain NumberField ManinKP.ZywinaPhiHat ManinKP.ZywinaSelmer
open ManinKP.ZywinaRegions ManinKP.ZywinaKill ManinKP.TwistSelmer

section Assembly

variable {K : Type} [Field K] [NumberField K]

theorem mem_selmer_iff (a b : K) (x : SqCl K) :
    x ∈ ZywinaPhiHat.selmer a b ↔
      (∀ v : HeightOneSpectrum (𝓞 K), resSq (v.adicCompletion K) x ∈
        kummerImage (algebraMap K (v.adicCompletion K) a) (algebraMap K (v.adicCompletion K) b)) ∧
      ∀ w : InfinitePlace K, resSq w.Completion x ∈
        kummerImage (algebraMap K w.Completion a) (algebraMap K w.Completion b) := by
  unfold ZywinaPhiHat.selmer
  simp only [Subgroup.mem_inf, Subgroup.mem_iInf, Subgroup.mem_comap]

/-- `∏_{v ∈ S} Im δ_v × ∏_{w|∞} Im δ_w ≤ GS K S` for `y² = x³ + a x² + b x`. -/
noncomputable def Lprod (a b : K) (S : Finset (HeightOneSpectrum (𝓞 K))) : Subgroup (GS K S) :=
  (Subgroup.pi Set.univ fun v : S => kummerImage
      (algebraMap K ((v : HeightOneSpectrum (𝓞 K)).adicCompletion K) a)
      (algebraMap K ((v : HeightOneSpectrum (𝓞 K)).adicCompletion K) b)).prod
    (Subgroup.pi Set.univ fun w : InfinitePlace K =>
      kummerImage (algebraMap K w.Completion a) (algebraMap K w.Completion b))

theorem mem_Lprod (a b : K) (S : Finset (HeightOneSpectrum (𝓞 K))) (g : GS K S) :
    g ∈ Lprod a b S ↔ (∀ v : S, g.1 v ∈ kummerImage
      (algebraMap K ((v : HeightOneSpectrum (𝓞 K)).adicCompletion K) a)
      (algebraMap K ((v : HeightOneSpectrum (𝓞 K)).adicCompletion K) b)) ∧
      ∀ w : InfinitePlace K, g.2 w ∈
        kummerImage (algebraMap K w.Completion a) (algebraMap K w.Completion b) := by
  unfold Lprod
  rw [Subgroup.mem_prod, Subgroup.mem_pi, Subgroup.mem_pi]
  simp

theorem card_Lprod (a b : K) (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Nat.card (Lprod a b S) = (∏ v ∈ S, finCard a b v) * ∏ w, infCard a b w := by
  rw [← Finset.prod_coe_sort S]
  have e : Lprod a b S ≃ (∀ v : S, kummerImage
      (algebraMap K ((v : HeightOneSpectrum (𝓞 K)).adicCompletion K) a)
      (algebraMap K ((v : HeightOneSpectrum (𝓞 K)).adicCompletion K) b)) ×
      (∀ w : InfinitePlace K,
        kummerImage (algebraMap K w.Completion a) (algebraMap K w.Completion b)) :=
    { toFun := fun g => (fun v => ⟨g.1.1 v, ((mem_Lprod a b S g.1).1 g.2).1 v⟩,
        fun w => ⟨g.1.2 w, ((mem_Lprod a b S g.1).1 g.2).2 w⟩)
      invFun := fun h => ⟨(fun v => (h.1 v).1, fun w => (h.2 w).1),
        (mem_Lprod a b S _).2 ⟨fun v => (h.1 v).2, fun w => (h.2 w).2⟩⟩
      left_inv := fun g => rfl
      right_inv := fun h => rfl }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_pi, Nat.card_pi]
  rfl

theorem card_map_of_injOn {A B : Type*} [Group A] [Group B] (f : A →* B) (H : Subgroup A)
    (hinj : ∀ x ∈ H, f x = 1 → x = 1) : Nat.card (H.map f) = Nat.card H := by
  refine (Nat.card_congr (Equiv.ofBijective (fun x : H => (⟨f x, Subgroup.mem_map_of_mem f x.2⟩ :
    H.map f)) ⟨fun x y hxy => ?_, fun y => ?_⟩)).symm
  · have h := congrArg Subtype.val hxy
    simp only at h
    have : x.1 * y.1⁻¹ = 1 := hinj _ (H.mul_mem x.2 (H.inv_mem y.2))
      (by rw [map_mul, map_inv, h, mul_inv_cancel])
    exact Subtype.ext (mul_inv_eq_one.1 this)
  · obtain ⟨x, hx, hxy⟩ := Subgroup.mem_map.1 y.2
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩

theorem selmer_le_KS (a b : K) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hle : ∀ v ∉ S, kummerImage (algebraMap K (v.adicCompletion K) a)
      (algebraMap K (v.adicCompletion K) b) ≤ evenClasses Valued.v) :
    ZywinaPhiHat.selmer a b ≤ selmerGroup (R := 𝓞 K) (K := K) (S := (S : Set (HeightOneSpectrum (𝓞 K))))
      (n := 2) := by
  classical
  intro x hx v hv
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
  exact valuationOfNeZeroMod_eq_one_of_mem v u
    (hle v (by simpa using hv) (((mem_selmer_iff a b _).1 hx).1 v))

theorem map_selmer_eq (a b : K) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hKS : ZywinaPhiHat.selmer a b ≤ selmerGroup (R := 𝓞 K) (K := K)
      (S := (S : Set (HeightOneSpectrum (𝓞 K)))) (n := 2))
    (hev : ∀ v ∉ S, evenClasses Valued.v ≤ kummerImage (algebraMap K (v.adicCompletion K) a)
      (algebraMap K (v.adicCompletion K) b)) :
    (ZywinaPhiHat.selmer a b).map (resG S) =
      (selmerGroup (R := 𝓞 K) (K := K) (S := (S : Set (HeightOneSpectrum (𝓞 K)))) (n := 2)).map
        (resG S) ⊓ Lprod a b S := by
  ext g
  rw [Subgroup.mem_inf, Subgroup.mem_map, Subgroup.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨x, hKS hx, rfl⟩, (mem_Lprod a b S _).2 ⟨fun v => ?_, fun w => ?_⟩⟩
    · exact ((mem_selmer_iff a b x).1 hx).1 v
    · exact ((mem_selmer_iff a b x).1 hx).2 w
  · rintro ⟨⟨x, hxKS, rfl⟩, hL⟩
    refine ⟨x, (mem_selmer_iff a b x).2 ⟨fun v => ?_, fun w => ((mem_Lprod a b S _).1 hL).2 w⟩, rfl⟩
    by_cases hv : v ∈ S
    · exact ((mem_Lprod a b S _).1 hL).1 ⟨v, hv⟩
    · exact hev v hv (resSq_mem_even_of_mem _ hxKS (by simpa using hv))

end Assembly

end ManinKP.DischargeCassels
namespace ManinKP.DischargeCassels

open IsDedekindDomain NumberField ManinKP.ZywinaPhiHat ManinKP.ZywinaSelmer
open ManinKP.ZywinaRegions ManinKP.ZywinaKill ManinKP.TwistSelmer

section Core

variable {K : Type} [Field K] [NumberField K]

theorem ne_zero_alg {F : Type*} [Field F] [Algebra K F] {α β : K}
    (hne : β * (α ^ 2 - 4 * β) ≠ 0) :
    algebraMap K F β * (algebraMap K F α ^ 2 - 4 * algebraMap K F β) ≠ 0 := by
  have := (map_ne_zero (algebraMap K F)).2 hne
  simpa [map_mul, map_sub, map_pow, map_ofNat] using this

theorem dual_at {F : Type*} [Field F] [Algebra K F] (hK : KummerDuality F) {α β : K}
    (hne : β * (α ^ 2 - 4 * β) ≠ 0) (x : SqCl F) :
    x ∈ kummerImage (algebraMap K F α) (algebraMap K F β) ↔
      ∀ y ∈ kummerImage (algebraMap K F (-2 * α)) (algebraMap K F (α ^ 2 - 4 * β)),
        hpair x y = 0 := by
  have e : kummerImage (algebraMap K F (-2 * α)) (algebraMap K F (α ^ 2 - 4 * β)) =
      kummerImage (-2 * algebraMap K F α) (algebraMap K F α ^ 2 - 4 * algebraMap K F β) := by
    simp [map_mul, map_sub, map_pow, map_ofNat]
  rw [e]
  exact kummerDuality_pair hK (ne_zero_alg hne) x

theorem gpair_single_fin [DecidableEq (HeightOneSpectrum (𝓞 K))]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (g : GS K S) (v : S)
    (y : SqCl ((v : HeightOneSpectrum (𝓞 K)).adicCompletion K)) :
    gpair S g (Pi.mulSingle v y, 1) = hpair (g.1 v) y := by
  unfold gpair
  simp only
  rw [Finset.sum_eq_single v (fun b _ hb => by rw [Pi.mulSingle_eq_of_ne hb, hpair_one])
    (by simp), Pi.mulSingle_eq_same]
  simp [hpair_one]

theorem gpair_single_inf [DecidableEq (InfinitePlace K)] (S : Finset (HeightOneSpectrum (𝓞 K))) (g : GS K S)
    (w : InfinitePlace K) (y : SqCl w.Completion) :
    gpair S g (1, Pi.mulSingle w y) = hpair (g.2 w) y := by
  classical
  unfold gpair
  simp only
  rw [Finset.sum_eq_single w (fun b _ hb => by rw [Pi.mulSingle_eq_of_ne hb, hpair_one])
    (by simp), Pi.mulSingle_eq_same]
  simp [hpair_one]

/-- **Cassels' formula from the local inputs** (fixed auxiliary `S`). -/
theorem cassels_core (hQR : QuadraticReciprocityK) (hMF : MultiquadraticFrobenius)
    (hNd : ∀ v : HeightOneSpectrum (𝓞 K), HilbertPairingNondeg (v.adicCompletion K))
    (hNdI : ∀ w : InfinitePlace K, HilbertPairingNondeg w.Completion)
    (hKD : ∀ v : HeightOneSpectrum (𝓞 K), KummerDuality (v.adicCompletion K))
    (hKDI : ∀ w : InfinitePlace K, KummerDuality w.Completion)
    (α β : K) (hne : β * (α ^ 2 - 4 * β) ≠ 0) (S : Finset (HeightOneSpectrum (𝓞 K)))
    [Subsingleton (ClassGroup ((S : Set (HeightOneSpectrum (𝓞 K))).integer K))]
    (hgood : ∀ v ∉ S, (2 : 𝓞 K) ∉ v.asIdeal ∧ v.valuation K α ≤ 1 ∧ v.valuation K β = 1 ∧
      v.valuation K (α ^ 2 - 4 * β) = 1) :
    Nat.card (selPhi α β) * 2 ^ (S.card + Fintype.card (InfinitePlace K)) =
      Nat.card (selPhiHat α β) *
        ((∏ v ∈ S, finCard (-2 * α) (α ^ 2 - 4 * β) v) *
          ∏ w, infCard (-2 * α) (α ^ 2 - 4 * β) w) := by
  classical
  have hodd : ∀ v ∉ S, (2 : 𝓞 K) ∉ v.asIdeal := fun v hv => (hgood v hv).1
  set KS := selmerGroup (R := 𝓞 K) (K := K) (S := (S : Set (HeightOneSpectrum (𝓞 K)))) (n := 2)
    with hKSdef
  -- local valuations at good places
  have hval : ∀ v ∉ S,
      Valued.v (algebraMap K (v.adicCompletion K) α) ≤ 1 ∧
      Valued.v (algebraMap K (v.adicCompletion K) β) = 1 ∧
      Valued.v (algebraMap K (v.adicCompletion K) (-2 * α)) ≤ 1 ∧
      Valued.v (algebraMap K (v.adicCompletion K) (α ^ 2 - 4 * β)) = 1 ∧
      Valued.v (-2 * algebraMap K (v.adicCompletion K) α) ≤ 1 ∧
      Valued.v (algebraMap K (v.adicCompletion K) α ^ 2 - 4 * algebraMap K (v.adicCompletion K) β)
        = 1 ∧
      Valued.v (-2 * algebraMap K (v.adicCompletion K) (-2 * α)) ≤ 1 ∧
      Valued.v (algebraMap K (v.adicCompletion K) (-2 * α) ^ 2 -
        4 * algebraMap K (v.adicCompletion K) (α ^ 2 - 4 * β)) = 1 := by
    intro v hv
    obtain ⟨h2, hα, hβ, hβ'⟩ := hgood v hv
    have v2 : Valued.v (2 : v.adicCompletion K) = 1 := TauHilbert.adicCompletion_val_two v h2
    have vα : Valued.v (algebraMap K (v.adicCompletion K) α) ≤ 1 := by rw [val_algebraMap]; exact hα
    have vβ : Valued.v (algebraMap K (v.adicCompletion K) β) = 1 := by rw [val_algebraMap]; exact hβ
    have vβ' : Valued.v (algebraMap K (v.adicCompletion K) (α ^ 2 - 4 * β)) = 1 := by
      rw [val_algebraMap]; exact hβ'
    have vm2 : Valued.v (-2 : v.adicCompletion K) = 1 := by rw [Valuation.map_neg, v2]
    have vα' : Valued.v (-2 * algebraMap K (v.adicCompletion K) α) ≤ 1 := by
      rw [map_mul, vm2, one_mul]; exact vα
    have e1 : algebraMap K (v.adicCompletion K) (-2 * α) =
        -2 * algebraMap K (v.adicCompletion K) α := by
      rw [map_mul, map_neg, map_ofNat]
    have e2 : algebraMap K (v.adicCompletion K) α ^ 2 - 4 * algebraMap K (v.adicCompletion K) β =
        algebraMap K (v.adicCompletion K) (α ^ 2 - 4 * β) := by
      rw [map_sub, map_mul, map_pow, map_ofNat]
    have e3 : algebraMap K (v.adicCompletion K) (-2 * α) ^ 2 -
        4 * algebraMap K (v.adicCompletion K) (α ^ 2 - 4 * β) =
        2 ^ 4 * algebraMap K (v.adicCompletion K) β := by
      simp only [map_mul, map_sub, map_neg, map_pow, map_ofNat]; ring
    refine ⟨vα, vβ, by rw [e1]; exact vα', vβ', vα', by rw [e2]; exact vβ', ?_, ?_⟩
    · rw [map_mul, vm2, one_mul, e1]; exact vα'
    · rw [e3, map_mul, map_pow, v2, vβ]; simp
  have hleH : ∀ v ∉ S, kummerImage (algebraMap K (v.adicCompletion K) α)
      (algebraMap K (v.adicCompletion K) β) ≤ evenClasses Valued.v := fun v hv =>
    kummerImage_le_even _ (hval v hv).1 (hval v hv).2.1
  have hleP : ∀ v ∉ S, kummerImage (algebraMap K (v.adicCompletion K) (-2 * α))
      (algebraMap K (v.adicCompletion K) (α ^ 2 - 4 * β)) ≤ evenClasses Valued.v := fun v hv =>
    kummerImage_le_even _ (hval v hv).2.2.1 (hval v hv).2.2.2.1
  have hne' : (α ^ 2 - 4 * β) * ((-2 * α) ^ 2 - 4 * (α ^ 2 - 4 * β)) ≠ 0 := by
    have : (α ^ 2 - 4 * β) * ((-2 * α) ^ 2 - 4 * (α ^ 2 - 4 * β)) =
        16 * (β * (α ^ 2 - 4 * β)) := by ring
    rw [this]; exact mul_ne_zero (by norm_num) hne
  have hevH : ∀ v ∉ S, evenClasses Valued.v ≤ kummerImage (algebraMap K (v.adicCompletion K) α)
      (algebraMap K (v.adicCompletion K) β) := fun v hv =>
    even_le_kummerImage v (hodd v hv) (hKD v) (ne_zero_alg hne) (hval v hv).2.2.2.2.1
      (hval v hv).2.2.2.2.2.1
  have hevP : ∀ v ∉ S, evenClasses Valued.v ≤ kummerImage
      (algebraMap K (v.adicCompletion K) (-2 * α))
      (algebraMap K (v.adicCompletion K) (α ^ 2 - 4 * β)) := fun v hv =>
    even_le_kummerImage v (hodd v hv) (hKD v) (ne_zero_alg hne') (hval v hv).2.2.2.2.2.2.1
      (hval v hv).2.2.2.2.2.2.2
  -- Selmer groups inside K(S,2)
  have hKSH : selmer α β ≤ KS := selmer_le_KS α β S hleH
  have hKSP : selmer (-2 * α) (α ^ 2 - 4 * β) ≤ KS := selmer_le_KS _ _ S hleP
  have hinj : ∀ x ∈ KS, resG S x = 1 → x = 1 := fun x hx h1 =>
    eq_one_of_resG hQR hMF S hodd hx h1
  set W := KS.map (resG S)
  -- cardinalities
  have hcardKS : Nat.card KS = 2 ^ (Fintype.card (InfinitePlace K) + S.card) := by
    rw [hKSdef, ZywinaCount.card_selmerGroup_two _ (Finset.finite_toSet S), Set.ncard_coe_finset]
  have hcardW : Nat.card W = 2 ^ (Fintype.card (InfinitePlace K) + S.card) := by
    rw [card_map_of_injOn _ _ hinj, hcardKS]
  have hdy : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S := fun v h2 => by
    by_contra hv; exact hodd v hv h2
  have hcardG : Nat.card (GS K S) = 2 ^ (Fintype.card (InfinitePlace K) + S.card) *
      2 ^ (Fintype.card (InfinitePlace K) + S.card) := by
    rw [Nat.card_prod, Nat.card_pi, Nat.card_pi,
      Finset.prod_coe_sort S (fun v => Nat.card (SqCl (v.adicCompletion K))),
      ZywinaCount.prod_card_sqCl_finite DischargeDyadic.dyadicSquareClassCount_proved S hdy,
      ZywinaCount.prod_card_sqCl_infinitePlace,
      ← InfinitePlace.card_add_two_mul_card_eq_rank,
      InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
    rw [← pow_add, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add, ← pow_add]
    congr 1
    ring
  have : Finite (GS K S) := Nat.finite_of_card_ne_zero (by rw [hcardG]; positivity)
  have hcardSelH : Nat.card (selPhiHat α β) = Nat.card (W ⊓ Lprod α β S : Subgroup (GS K S)) := by
    rw [← map_selmer_eq α β S hKSH hevH, card_map_of_injOn _ _ fun x hx => hinj x (hKSH hx)]
    rfl
  have hcardSelP : Nat.card (selPhi α β) = Nat.card (W ⊓ Lprod (-2 * α) (α ^ 2 - 4 * β) S : Subgroup (GS K S)) := by
    rw [← map_selmer_eq _ _ S hKSP hevP, card_map_of_injOn _ _ fun x hx => hinj x (hKSP hx)]
    rfl
  -- the abstract count
  have key := card_inf_mul_card_eq (G := GS K S)
    (fun g => Prod.ext (funext fun v => sqClass_mul_self _) (funext fun w => sqClass_mul_self _))
    (gpair S)
    (fun g h k => by
      unfold gpair
      simp only [Prod.fst_mul, Prod.snd_mul, Pi.mul_apply]
      have e1 : ∀ v : S, hpair (g.1 v) (h.1 v * k.1 v) = hpair (g.1 v) (h.1 v) +
          hpair (g.1 v) (k.1 v) := fun v => hpair_mul (hNd (v : HeightOneSpectrum (𝓞 K))) _ _ _
      have e2 : ∀ w : InfinitePlace K, hpair (g.2 w) (h.2 w * k.2 w) = hpair (g.2 w) (h.2 w) +
          hpair (g.2 w) (k.2 w) := fun w => hpair_mul (hNdI w) _ _ _
      simp only [e1, e2, Finset.sum_add_distrib]
      ring)
    (fun g h => by
      unfold gpair
      rw [Finset.sum_congr rfl fun v _ => hpair_symm (g.1 v) (h.1 v),
        Finset.sum_congr rfl fun w _ => hpair_symm (g.2 w) (h.2 w)])
    (fun g hg => Prod.ext (funext fun (v : S) =>
        hpair_nondeg (hNd (v : HeightOneSpectrum (𝓞 K))) _ fun y => by
        rw [← gpair_single_fin S g v y]; exact hg _)
      (funext fun w => hpair_nondeg (hNdI w) _ fun y => by
        rw [← gpair_single_inf S g w y]; exact hg _))
    W (Lprod (-2 * α) (α ^ 2 - 4 * β) S) (Lprod α β S)
    (fun a ha b hb => by
      obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.1 ha
      obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.1 hb
      exact gpair_res_KS hQR S hodd hx hy)
    (by rw [hcardW, hcardG])
    (fun g => by
      rw [mem_Lprod]
      constructor
      · rintro ⟨h1, h2⟩ h hh
        rw [mem_Lprod] at hh
        unfold gpair
        rw [Finset.sum_eq_zero fun (v : S) _ =>
            (dual_at (hKD (v : HeightOneSpectrum (𝓞 K))) hne _).1 (h1 v) _ (hh.1 v),
          Finset.sum_eq_zero fun (w : InfinitePlace K) _ =>
            (dual_at (hKDI w) hne _).1 (h2 w) _ (hh.2 w), add_zero]
      · intro H
        refine ⟨fun (v : S) => (dual_at (hKD (v : HeightOneSpectrum (𝓞 K))) hne _).2
          fun y hy => ?_,
          fun w => (dual_at (hKDI w) hne _).2 fun y hy => ?_⟩
        · rw [← gpair_single_fin S g v y]
          refine H _ ((mem_Lprod _ _ S _).2 ⟨fun v' => ?_, fun w => one_mem _⟩)
          by_cases h : v' = v
          · subst h; dsimp only; rw [Pi.mulSingle_eq_same]; exact hy
          · dsimp only; rw [Pi.mulSingle_eq_of_ne h]; exact one_mem _
        · rw [← gpair_single_inf S g w y]
          refine H _ ((mem_Lprod _ _ S _).2 ⟨fun v => one_mem _, fun w' => ?_⟩)
          by_cases h : w' = w
          · subst h; dsimp only; rw [Pi.mulSingle_eq_same]; exact hy
          · dsimp only; rw [Pi.mulSingle_eq_of_ne h]; exact one_mem _)
  rw [hcardSelP, hcardSelH, ← card_Lprod, ← key, hcardW, add_comm S.card]

end Core

end ManinKP.DischargeCassels
namespace ManinKP.DischargeCassels

open IsDedekindDomain NumberField ManinKP.ZywinaPhiHat ManinKP.ZywinaSelmer
open ManinKP.ZywinaRegions ManinKP.ZywinaKill ManinKP.TwistSelmer

section Final

/-- **(i) at every place**: the local Hilbert pairing is bimultiplicative and nondegenerate at
every finite and every infinite place of every number field. -/
def LocalHilbertNondeg : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    (∀ v : HeightOneSpectrum (𝓞 K), HilbertPairingNondeg (v.adicCompletion K)) ∧
    ∀ w : InfinitePlace K, HilbertPairingNondeg w.Completion

/-- **(ii)+(iii) at every place**: local Kummer duality for 2-isogenies at every finite and every
infinite place of every number field. -/
def LocalKummerDuality : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    (∀ v : HeightOneSpectrum (𝓞 K), KummerDuality (v.adicCompletion K)) ∧
    ∀ w : InfinitePlace K, KummerDuality w.Completion

/-- The local input of Cassels' theorem: (i) and (ii)+(iii) at every place. -/
def LocalCasselsDuality : Prop := LocalHilbertNondeg ∧ LocalKummerDuality

variable {K : Type} [Field K] [NumberField K]

/-- At a good odd place both local images are exactly the unramified classes. -/
theorem local_images_good (hKD : ∀ v : HeightOneSpectrum (𝓞 K), KummerDuality (v.adicCompletion K))
    (α β : K) (hne : β * (α ^ 2 - 4 * β) ≠ 0) (v : HeightOneSpectrum (𝓞 K))
    (h2 : (2 : 𝓞 K) ∉ v.asIdeal) (hα : v.valuation K α ≤ 1) (hβ : v.valuation K β = 1)
    (hβ' : v.valuation K (α ^ 2 - 4 * β) = 1) :
    kummerImage (algebraMap K (v.adicCompletion K) (-2 * α))
        (algebraMap K (v.adicCompletion K) (α ^ 2 - 4 * β)) = evenClasses Valued.v ∧
      kummerImage (algebraMap K (v.adicCompletion K) α) (algebraMap K (v.adicCompletion K) β) =
        evenClasses Valued.v := by
  have v2 : Valued.v (2 : v.adicCompletion K) = 1 := TauHilbert.adicCompletion_val_two v h2
  have vα : Valued.v (algebraMap K (v.adicCompletion K) α) ≤ 1 := by rw [val_algebraMap]; exact hα
  have vβ : Valued.v (algebraMap K (v.adicCompletion K) β) = 1 := by rw [val_algebraMap]; exact hβ
  have vβ' : Valued.v (algebraMap K (v.adicCompletion K) (α ^ 2 - 4 * β)) = 1 := by
    rw [val_algebraMap]; exact hβ'
  have vm2 : Valued.v (-2 : v.adicCompletion K) = 1 := by rw [Valuation.map_neg, v2]
  have vα' : Valued.v (-2 * algebraMap K (v.adicCompletion K) α) ≤ 1 := by
    rw [map_mul, vm2, one_mul]; exact vα
  have e1 : algebraMap K (v.adicCompletion K) (-2 * α) =
      -2 * algebraMap K (v.adicCompletion K) α := by
    rw [map_mul, map_neg, map_ofNat]
  have e2 : algebraMap K (v.adicCompletion K) α ^ 2 - 4 * algebraMap K (v.adicCompletion K) β =
      algebraMap K (v.adicCompletion K) (α ^ 2 - 4 * β) := by
    rw [map_sub, map_mul, map_pow, map_ofNat]
  have e3 : algebraMap K (v.adicCompletion K) (-2 * α) ^ 2 -
      4 * algebraMap K (v.adicCompletion K) (α ^ 2 - 4 * β) =
      2 ^ 4 * algebraMap K (v.adicCompletion K) β := by
    simp only [map_mul, map_sub, map_neg, map_pow, map_ofNat]; ring
  have hne' : (α ^ 2 - 4 * β) * ((-2 * α) ^ 2 - 4 * (α ^ 2 - 4 * β)) ≠ 0 := by
    have : (α ^ 2 - 4 * β) * ((-2 * α) ^ 2 - 4 * (α ^ 2 - 4 * β)) =
        16 * (β * (α ^ 2 - 4 * β)) := by ring
    rw [this]; exact mul_ne_zero (by norm_num) hne
  refine ⟨le_antisymm (kummerImage_le_even _ (by rw [e1]; exact vα') vβ')
      (even_le_kummerImage v h2 (hKD v) (ne_zero_alg hne')
        (by rw [map_mul, vm2, one_mul, e1]; exact vα')
        (by rw [e3, map_mul, map_pow, v2, vβ]; simp)),
    le_antisymm (kummerImage_le_even _ vα vβ)
      (even_le_kummerImage v h2 (hKD v) (ne_zero_alg hne) vα' (by rw [e2]; exact vβ'))⟩

theorem two_not_mem_of_val {v : HeightOneSpectrum (𝓞 K)} (h : v.valuation K (2 : K) = 1) :
    (2 : 𝓞 K) ∉ v.asIdeal := by
  refine (val_eq_one_iff_not_mem v 2).1 ?_
  rw [map_ofNat, ← map_ofNat (algebraMap K (v.adicCompletion K)) 2, val_algebraMap]
  exact h

/-- The finite set of bad places: `v | 2`, `α` non-integral, `β` or `α² − 4β` not a unit. -/
theorem exists_good_finset (α β : K) (hne : β * (α ^ 2 - 4 * β) ≠ 0) :
    ∃ S₀ : Finset (HeightOneSpectrum (𝓞 K)), ∀ v ∉ S₀, (2 : 𝓞 K) ∉ v.asIdeal ∧
      v.valuation K α ≤ 1 ∧ v.valuation K β = 1 ∧ v.valuation K (α ^ 2 - 4 * β) = 1 := by
  classical
  have hβ0 : β ≠ 0 := left_ne_zero_of_mul hne
  have hβ'0 : α ^ 2 - 4 * β ≠ 0 := right_ne_zero_of_mul hne
  set α₁ : K := if α = 0 then 1 else α
  have hα₁ : α₁ ≠ 0 := by simp only [α₁]; split_ifs with h; exacts [one_ne_zero, h]
  have hfin := ((((ZywinaDyadic.finite_setOf_valuation_ne_one (K := K) (two_ne_zero' K)).union
    (ZywinaDyadic.finite_setOf_valuation_ne_one hα₁)).union (ZywinaDyadic.finite_setOf_valuation_ne_one hβ0)).union
    (ZywinaDyadic.finite_setOf_valuation_ne_one hβ'0))
  refine ⟨hfin.toFinset, fun v hv => ?_⟩
  simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hv
  obtain ⟨⟨⟨h2, hα⟩, hβ⟩, hβ'⟩ := hv
  refine ⟨two_not_mem_of_val h2, ?_, hβ, hβ'⟩
  by_cases h : α = 0
  · rw [h, map_zero]; exact zero_le'
  · simp only [α₁, if_neg h] at hα; exact hα.le

/-- **Cassels' Selmer-ratio formula** from Hilbert reciprocity, Chebotarev for one quadratic
extension, and the local duality package. -/
theorem casselsSelmerRatio_of (hQR : QuadraticReciprocityK) (hMF : MultiquadraticFrobenius)
    (hLoc : LocalCasselsDuality) : CasselsSelmerRatio := by
  intro K _ _ α β hne
  classical
  obtain ⟨hNd, hNdI⟩ := hLoc.1 K
  obtain ⟨hKD, hKDI⟩ := hLoc.2 K
  obtain ⟨Scl, hScl⟩ := ZywinaCount.exists_classGroup_trivial (K := K)
  obtain ⟨Sb, hSb⟩ := exists_good_finset α β hne
  set S₀ := Scl ∪ Sb
  have hgood : ∀ v ∉ S₀, (2 : 𝓞 K) ∉ v.asIdeal ∧ v.valuation K α ≤ 1 ∧ v.valuation K β = 1 ∧
      v.valuation K (α ^ 2 - 4 * β) = 1 := fun v hv =>
    hSb v fun h => hv (Finset.mem_union_right _ h)
  have himg := fun v (hv : v ∉ S₀) => local_images_good hKD α β hne v (hgood v hv).1
    (hgood v hv).2.1 (hgood v hv).2.2.1 (hgood v hv).2.2.2
  have hfinKS := finite_selmerGroup_of_numberField_stoll K (S₀ : Set (HeightOneSpectrum (𝓞 K))) 2
    (Finset.finite_toSet S₀)
  refine ⟨?_, ?_, ⟨S₀, fun v hv => ?_⟩, fun T hT => ?_⟩
  · exact Finite.of_injective _ (Subgroup.inclusion_injective
      (selmer_le_KS _ _ S₀ fun v hv => (himg v hv).1.le))
  · exact Finite.of_injective _ (Subgroup.inclusion_injective
      (selmer_le_KS _ _ S₀ fun v hv => (himg v hv).2.le))
  · unfold finCard
    rw [(himg v hv).1]
    exact card_evenClasses v (hgood v hv).1
  · set S := T ∪ (S₀ \ T)
    have hS : Scl ⊆ S := fun v hv => by
      by_cases hvT : v ∈ T
      · exact Finset.mem_union_left _ hvT
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨Finset.mem_union_left _ hv, hvT⟩)
    haveI := hScl S hS
    have hgoodS : ∀ v ∉ S, (2 : 𝓞 K) ∉ v.asIdeal ∧ v.valuation K α ≤ 1 ∧
        v.valuation K β = 1 ∧ v.valuation K (α ^ 2 - 4 * β) = 1 := fun v hv => by
      refine hgood v fun h => hv ?_
      by_cases hvT : v ∈ T
      · exact Finset.mem_union_left _ hvT
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨h, hvT⟩)
    have core := cassels_core hQR hMF hNd hNdI hKD hKDI α β hne S hgoodS
    have hdisj : Disjoint T (S₀ \ T) := Finset.disjoint_sdiff
    have h2 : ∏ v ∈ S₀ \ T, finCard (-2 * α) (α ^ 2 - 4 * β) v = 2 ^ (S₀ \ T).card := by
      rw [Finset.prod_congr rfl fun v hv => hT v (Finset.mem_sdiff.1 hv).2, Finset.prod_const]
    rw [Finset.prod_union hdisj, h2, Finset.card_union_of_disjoint hdisj] at core
    apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 ^ (S₀ \ T).card by positivity)
    calc Nat.card (selPhi α β) * 2 ^ (T.card + Fintype.card (InfinitePlace K)) *
          2 ^ (S₀ \ T).card
        = Nat.card (selPhi α β) * 2 ^ (T.card + (S₀ \ T).card + Fintype.card (InfinitePlace K)) := by
          rw [mul_assoc, ← pow_add]; congr 2; ring
      _ = _ := by rw [core]; ring

end Final

end ManinKP.DischargeCassels

