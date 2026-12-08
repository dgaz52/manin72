module

public import Mathproof.Manin72Full.DischargeCasselsLocal

@[expose] public section

/-! # Lane P3c: local Kummer duality from orthogonality + a size bound; the real places

`KummerDuality F` (`Im δ̂` is the exact annihilator of `Im δ` under the Hilbert pairing) is
reduced, for any field with `2 ≠ 0`, a nondegenerate Hilbert pairing and finitely many square
classes, to two sharper statements (`kummerDuality_of_orth_size`):

* `KummerPointOrthogonal F`: `(x(P), X(Q)) = 1` for affine points `P ∈ E(F)`, `Q ∈ E'(F)` with
  `x, X ≠ 0` (Cassels 1965, (7.17): `λ_p(ξ_p, η_p) = 1` for `ξ_p ∈ M¹_p`, `η_p ∈ M²_p`, citing
  Tate and Cassels III Lemma 3.1). The three other generator pairs (`[β]` or `[α² − 4β]` against
  anything) are proved here by explicit identities.
* `KummerSizeLower F`: `|F^×/F^×²| ≤ |Im δ̂|·|Im δ|` (Cassels 1965 (3.5)–(3.6) with the exact
  sequence (4.2), as used in (7.28); for finite `v` it is `|E'(K_v)/φE(K_v)|·|E(K_v)/φ̂E'(K_v)|
  = |E(K_v)[φ]|·|E'(K_v)[φ̂]|·|2|_v^{-1} = 4·|2|_v^{-1}`, Schaefer, *Class groups and Selmer
  groups*, J. Number Theory 56 (1996), Lemma 3.8 and p. 92; cf. Schaefer–Stoll, *How to do a
  p-descent on an elliptic curve*, Lemma 4.4 and §5, stated there for odd `p` only).

At the real places both are proved here (`kummerDuality_real`), so the remaining local input is
`KummerOrthogonalFinite ∧ KummerSizeFinite` (finite places only), plus
`DyadicQuadraticNormIndex` for nondegeneracy (proved natively from TauCeti in the v4.36 tree:
`ManinKP.DischargeCasselsTau.dyadicQuadraticNormIndex_proved`).
-/

namespace ManinKP.DischargeCassels

open IsDedekindDomain NumberField ManinKP.ZywinaPhiHat ManinKP.ZywinaSelmer
open ManinKP.ZywinaRegions ManinKP.ZywinaKill

section Abstract

variable {G : Type*} [CommGroup G] [Finite G]

/-- `|L^⊥|·|L| = |G|` for a nondegenerate symmetric `𝔽₂`-pairing on an elementary abelian
2-group. -/
theorem card_perp_mul_card (hG : ∀ g : G, g * g = 1)
    (P : G → G → ZMod 2) (hmul : ∀ a b c, P a (b * c) = P a b + P a c)
    (hsymm : ∀ a b, P a b = P b a) (hnd : ∀ a, (∀ b, P a b = 0) → a = 1)
    (L Lh : Subgroup G) (hLh : ∀ a, a ∈ Lh ↔ ∀ b ∈ L, P a b = 0) :
    Nat.card Lh * Nat.card L = Nat.card G := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI : Module (ZMod 2) (Additive G) := AddCommGroup.zmodModule (two_nsmul_additive hG)
  have hP1 : ∀ a, P a 1 = 0 := fun a => by
    have h := hmul a 1 1
    rw [mul_one] at h
    have : P a 1 + P a 1 = 0 := zmod2_add_self _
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
  have hpow : ∀ N : Submodule (ZMod 2) (Additive G),
      Nat.card N = 2 ^ Module.finrank (ZMod 2) N := by
    intro N
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  have hpowV : Nat.card G = 2 ^ Module.finrank (ZMod 2) (Additive G) := by
    rw [show Nat.card G = Nat.card (Additive G) from rfl,
      Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  have hLh' : sub Lh = B.orthogonal (sub L) := by
    ext x
    rw [hmem, hLh, LinearMap.BilinForm.mem_orthogonal_iff]
    constructor
    · intro h y hy; show B y x = 0; rw [hB, hsymm]; exact h _ hy
    · intro h b hb
      have := h (Additive.ofMul b) hb
      rw [hsymm]; exact this
  rw [hcard, hcard L, hLh', hpow, hpow, hpowV, ← pow_add,
    LinearMap.BilinForm.finrank_orthogonal hBnd]
  have := Submodule.finrank_le (R := ZMod 2) (sub L)
  congr 1
  omega

end Abstract

section Reduction

variable {F : Type*} [Field F]

/-- **Orthogonality of the Kummer images on affine points** (Cassels 1965, J. reine angew.
Math. 217, (7.17): the local cup product of the images `M¹_p`, `M²_p` of `𝔊₂ₚ/ν₁𝔊₁ₚ` and
`𝔊₁ₚ/ν₂𝔊₂ₚ` vanishes; Tate, Séminaire Bourbaki 156, and Cassels, *Arithmetic on curves of
genus 1. III*, Lemma 3.1). For the 2-isogeny `E : y² = x³ + αx² + βx → E' : Y² = X³ − 2αX² +
(α² − 4β)X` it says `(x, X) = 1` for affine points with `x, X ≠ 0`. -/
def KummerPointOrthogonal (F : Type*) [Field F] : Prop :=
  ∀ α β : F, β * (α ^ 2 - 4 * β) ≠ 0 → ∀ x y X Y : F, x ≠ 0 → X ≠ 0 →
    y ^ 2 = x ^ 3 + α * x ^ 2 + β * x →
    Y ^ 2 = X ^ 3 + (-2 * α) * X ^ 2 + (α ^ 2 - 4 * β) * X → HilbertSolvable F x X

/-- **Lower bound for the product of the local Kummer images**:
`|F^×/F^×²| ≤ |Im δ̂|·|Im δ|`. (Equality holds; the upper bound follows from orthogonality and
nondegeneracy.) Cassels 1965 (3.5)–(3.6) (Tate local duality `WC_p ≅ (𝔊_p/𝔘_p)^∨`) with the
exact sequence (4.2), as combined in (7.28); for finite `v`, Schaefer 1996 Lemma 3.8 gives
`|E'(K_v)/φE(K_v)| = |E(K_v)[φ]|·|φ'(0)|_v^{-1}·c(E')/c(E)`, and the product over `φ`, `φ̂`
is `4·|2|_v^{-1} = |K_v^×/K_v^×²|`. -/
def KummerSizeLower (F : Type*) [Field F] : Prop :=
  ∀ α β : F, β * (α ^ 2 - 4 * β) ≠ 0 →
    Nat.card (SqCl F) ≤
      Nat.card (kummerImage α β) * Nat.card (kummerImage (-2 * α) (α ^ 2 - 4 * β))

theorem hs_beta_delta {α β : F} : HilbertSolvable F β (α ^ 2 - 4 * β) :=
  ⟨2, 1, α, Or.inr (Or.inl one_ne_zero), by ring⟩

theorem hs_beta_X (h2 : (2 : F) ≠ 0) {α β X Y : F} (hX : X ≠ 0)
    (hXY : Y ^ 2 = X ^ 3 + (-2 * α) * X ^ 2 + (α ^ 2 - 4 * β) * X) :
    HilbertSolvable F β X :=
  ⟨2 * X, Y, X * (X - α), Or.inl (mul_ne_zero h2 hX), by linear_combination X * hXY⟩

theorem hs_x_delta {α β x y : F} (hx : x ≠ 0) (hxy : y ^ 2 = x ^ 3 + α * x ^ 2 + β * x) :
    HilbertSolvable F x (α ^ 2 - 4 * β) :=
  ⟨2 * y, x, x * (2 * x + α), Or.inr (Or.inl hx), by linear_combination (4 * x) * hxy⟩

/-- Orthogonality of all generator pairs, from `KummerPointOrthogonal`. -/
theorem hpair_kummerSet (h2 : (2 : F) ≠ 0) (hO : KummerPointOrthogonal F) {α β : F}
    (hne : β * (α ^ 2 - 4 * β) ≠ 0) :
    ∀ g ∈ kummerSet α β, ∀ g' ∈ kummerSet (-2 * α) (α ^ 2 - 4 * β), hpair g g' = 0 := by
  have hβ : β ≠ 0 := left_ne_zero_of_mul hne
  have hΔ : α ^ 2 - 4 * β ≠ 0 := right_ne_zero_of_mul hne
  rintro g (rfl | ⟨x, y, hx, hxy, rfl⟩) g' (rfl | ⟨X, Y, hX, hXY, rfl⟩)
  · exact (hpair_eq_zero_iff hβ hΔ).2 hs_beta_delta
  · exact (hpair_eq_zero_iff hβ hX).2 (hs_beta_X h2 hX hXY)
  · exact (hpair_eq_zero_iff hx hΔ).2 (hs_x_delta hx hxy)
  · exact (hpair_eq_zero_iff hx hX).2 (hO α β hne x y X Y hx hX hxy hXY)

/-- The annihilator of a subgroup under the Hilbert pairing. -/
noncomputable def perpSub (hF : HilbertPairingNondeg F) (B : Subgroup (SqCl F)) :
    Subgroup (SqCl F) where
  carrier := {x | ∀ y ∈ B, hpair x y = 0}
  one_mem' := fun y _ => by rw [hpair_symm, hpair_one]
  mul_mem' := fun {x z} hx hz y hy => by
    rw [hpair_symm, hpair_mul hF, hpair_symm, hpair_symm y, hx y hy, hz y hy, add_zero]
  inv_mem' := fun {x} hx => by
    rw [inv_eq_of_mul_eq_one_right (sqClass_mul_self x)]
    exact hx

-- v4.36 port: elaboration is slower than on v4.33
set_option maxHeartbeats 1600000 in
/-- **Local Kummer duality from orthogonality and the size bound.** -/
theorem kummerDuality_of_orth_size (h2 : (2 : F) ≠ 0) (hF : HilbertPairingNondeg F)
    [Finite (SqCl F)] (hO : KummerPointOrthogonal F) (hS : KummerSizeLower F) :
    KummerDuality F := by
  intro α β hne a ha
  set A := kummerImage α β with hA_def
  set B := kummerImage (-2 * α) (α ^ 2 - 4 * β) with hB_def
  set Bp := perpSub hF B
  have hAB : A ≤ Bp := by
    rw [hA_def, kummerImage, Subgroup.closure_le]
    intro g hg y hy
    have hy' : y ∈ Subgroup.closure (kummerSet (-2 * α) (α ^ 2 - 4 * β)) := hy
    clear hy
    induction hy' using Subgroup.closure_induction with
    | mem y hy'' => exact hpair_kummerSet h2 hO hne g hg y hy''
    | one => exact hpair_one g
    | mul y z _ _ h1 h2 => rw [hpair_mul hF, h1, h2, add_zero]
    | inv y _ h => rw [inv_eq_of_mul_eq_one_right (sqClass_mul_self y)]; exact h
  have hcard : Nat.card Bp * Nat.card B = Nat.card (SqCl F) :=
    card_perp_mul_card sqClass_mul_self hpair (hpair_mul hF) hpair_symm (hpair_nondeg hF)
      B Bp (fun _ => Iff.rfl)
  have hBpos : 0 < Nat.card B := Nat.card_pos
  have hle : Nat.card Bp ≤ Nat.card A := by
    have := hS α β hne
    rw [← hcard] at this
    exact Nat.le_of_mul_le_mul_right this hBpos
  have hEq : A = Bp := Subgroup.eq_of_le_of_card_ge hAB hle
  rw [hEq]
  constructor
  · intro h b hb hbB
    exact (hpair_eq_zero_iff ha hb).1 (h _ hbB)
  · intro h y hy
    rw [← sqClass_hrep y] at hy ⊢
    exact (hpair_eq_zero_iff ha (hrep_ne y)).2 (h _ (hrep_ne y) hy)

end Reduction

section Real

theorem real_point_sign {α β x y X Y : ℝ} (hx : x < 0) (hX : X < 0)
    (hxy : y ^ 2 = x ^ 3 + α * x ^ 2 + β * x)
    (hXY : Y ^ 2 = X ^ 3 + (-2 * α) * X ^ 2 + (α ^ 2 - 4 * β) * X) : False := by
  have h1 : x ^ 2 + α * x + β ≤ 0 := by
    by_contra h
    push_neg at h
    have : x * (x ^ 2 + α * x + β) < 0 := mul_neg_of_neg_of_pos hx h
    nlinarith [sq_nonneg y]
  have h2 : X ^ 2 - 2 * α * X + (α ^ 2 - 4 * β) ≤ 0 := by
    by_contra h
    push_neg at h
    have : X * (X ^ 2 - 2 * α * X + (α ^ 2 - 4 * β)) < 0 := mul_neg_of_neg_of_pos hX h
    nlinarith [sq_nonneg Y]
  rcases le_or_gt 0 α with hα | hα
  · -- `(X − α)² > α² ≥ 4β ≥ (X − α)²`
    have hd : 4 * β ≤ α ^ 2 := by nlinarith [sq_nonneg (2 * x + α)]
    nlinarith
  · -- `x² + αx + β ≤ 0` with `x, α < 0` forces `β < 0`, but `(X − α)² ≤ 4β`
    have hb : β < 0 := by nlinarith [mul_pos_of_neg_of_neg hx hα]
    nlinarith [sq_nonneg (X - α)]

theorem real_hs_of_pos {a : ℝ} (ha : 0 < a) (b : ℝ) : HilbertSolvable ℝ a b :=
  ⟨1, 0, Real.sqrt a, Or.inl one_ne_zero, by rw [Real.sq_sqrt ha.le]; ring⟩

variable {K : Type} [Field K] [NumberField K] (w : InfinitePlace K) (hw : w.IsReal)
include hw

theorem real_nonneg_of_isSquare {z : w.Completion} (h : IsSquare z) :
    0 ≤ InfinitePlace.Completion.ringEquivRealOfIsReal hw z := by
  obtain ⟨r, rfl⟩ := h
  rw [map_mul]
  exact mul_self_nonneg _

theorem kummerPointOrthogonal_real : KummerPointOrthogonal w.Completion := by
  intro α β _ x y X Y hx hX hxy hXY
  set e := InfinitePlace.Completion.ringEquivRealOfIsReal hw
  rw [DischargeReciprocity.hilbertSolvable_ringEquiv e]
  have hex : e x ≠ 0 := (map_ne_zero e).2 hx
  have heX : e X ≠ 0 := (map_ne_zero e).2 hX
  have h1 := congrArg e hxy
  have h2 := congrArg e hXY
  simp only [map_add, map_mul, map_pow, map_neg, map_sub, map_ofNat] at h1 h2
  rcases hex.lt_or_gt with hxn | hxp
  · rcases heX.lt_or_gt with hXn | hXp
    · exact (real_point_sign hxn hXn h1 h2).elim
    · exact hilbertSolvable_comm.1 (real_hs_of_pos hXp _)
  · exact real_hs_of_pos hxp _

theorem one_lt_card_of_neg {H : Subgroup (SqCl w.Completion)} [Finite (SqCl w.Completion)]
    {z : w.Completion} (hz : z ≠ 0)
    (hneg : InfinitePlace.Completion.ringEquivRealOfIsReal hw z < 0) (hmem : sqClass z ∈ H) :
    2 ≤ Nat.card H := by
  have hne : H ≠ ⊥ := by
    intro hb
    rw [hb, Subgroup.mem_bot, sqClass_eq_one_iff hz] at hmem
    exact absurd (real_nonneg_of_isSquare w hw hmem) (not_le.2 hneg)
  exact (Subgroup.one_lt_card_iff_ne_bot H).2 hne

theorem kummerSizeLower_real : KummerSizeLower w.Completion := by
  intro α β hne
  set e := InfinitePlace.Completion.ringEquivRealOfIsReal hw
  have hc := ZywinaCount.card_sqCl_infinitePlace w
  rw [if_pos hw] at hc
  have : Finite (SqCl w.Completion) := Nat.finite_of_card_ne_zero (by rw [hc]; norm_num)
  have h2 := DischargeReciprocity.two_ne_zero_of_algebra (K := K) (L := w.Completion)
  have hβ : β ≠ 0 := left_ne_zero_of_mul hne
  have hΔ : α ^ 2 - 4 * β ≠ 0 := right_ne_zero_of_mul hne
  have hA1 : 1 ≤ Nat.card (kummerImage α β) := Nat.card_pos
  have hB1 : 1 ≤ Nat.card (kummerImage (-2 * α) (α ^ 2 - 4 * β)) := Nat.card_pos
  rw [hc]
  -- one of the two images is nontrivial
  suffices h : 2 ≤ Nat.card (kummerImage α β) ∨
      2 ≤ Nat.card (kummerImage (-2 * α) (α ^ 2 - 4 * β)) by
    rcases h with h | h <;> nlinarith
  have heβ : e β ≠ 0 := (map_ne_zero e).2 hβ
  have heΔ : e (α ^ 2 - 4 * β) = e α ^ 2 - 4 * e β := by
    simp only [map_sub, map_mul, map_pow, map_ofNat]
  rcases heβ.lt_or_gt with hbn | hbp
  · exact Or.inl (one_lt_card_of_neg w hw hβ hbn (Subgroup.subset_closure (Or.inl rfl)))
  have heΔ0 : e (α ^ 2 - 4 * β) ≠ 0 := (map_ne_zero e).2 hΔ
  rcases heΔ0.lt_or_gt with hdn | hdp
  · exact Or.inr (one_lt_card_of_neg w hw hΔ hdn (Subgroup.subset_closure (Or.inl rfl)))
  rw [heΔ] at hdp
  have hα0 : e α ≠ 0 := by
    intro h0
    rw [h0] at hdp
    nlinarith
  rcases hα0.lt_or_gt with han | hap
  · -- the point `X = α` of `E'`, with `X(X² − 2αX + α² − 4β) = −4αβ > 0`
    have hval : 0 ≤ e (α ^ 3 + (-2 * α) * α ^ 2 + (α ^ 2 - 4 * β) * α) := by
      simp only [map_add, map_mul, map_pow, map_neg, map_sub, map_ofNat]
      nlinarith
    have hα : α ≠ 0 := fun h => hα0 (by rw [h, map_zero])
    refine Or.inr (one_lt_card_of_neg w hw hα han (Subgroup.subset_closure (Or.inr
      ⟨α, e.symm (Real.sqrt (e (α ^ 3 + (-2 * α) * α ^ 2 + (α ^ 2 - 4 * β) * α))), hα, ?_, rfl⟩)))
    apply e.injective
    rw [map_pow, e.apply_symm_apply, Real.sq_sqrt hval]
  · -- the point `x = −α/2` of `E`, with `x(x² + αx + β) = α(α² − 4β)/8 > 0`
    set x : w.Completion := -α / 2 with hx_def
    have hex : e x = -(e α) / 2 := by
      rw [hx_def, map_div₀, map_neg, map_ofNat]
    have hx : x ≠ 0 := fun h => by
      have := hex; rw [h, map_zero] at this; linarith
    have hxn : e x < 0 := by rw [hex]; linarith
    have hval : 0 ≤ e (x ^ 3 + α * x ^ 2 + β * x) := by
      simp only [map_add, map_mul, map_pow]
      rw [hex]
      nlinarith [mul_pos hap hdp]
    refine Or.inl (one_lt_card_of_neg w hw hx hxn (Subgroup.subset_closure (Or.inr
      ⟨x, e.symm (Real.sqrt (e (x ^ 3 + α * x ^ 2 + β * x))), hx, ?_, rfl⟩)))
    apply e.injective
    rw [map_pow, e.apply_symm_apply, Real.sq_sqrt hval]

/-- **Local Kummer duality at the real places: PROVED.** -/
theorem kummerDuality_real : KummerDuality w.Completion := by
  have hc := ZywinaCount.card_sqCl_infinitePlace w
  rw [if_pos hw] at hc
  have : Finite (SqCl w.Completion) := Nat.finite_of_card_ne_zero (by rw [hc]; norm_num)
  exact kummerDuality_of_orth_size (DischargeReciprocity.two_ne_zero_of_algebra (K := K))
    (hilbertPairingNondeg_of_normIndex (quadraticNormIndex_real w hw))
    (kummerPointOrthogonal_real w hw) (kummerSizeLower_real w hw)

end Real

section Finite

/-- **Remaining (ii)**: orthogonality of the Kummer images at every finite place
(Cassels 1965 (7.17)). -/
def KummerOrthogonalFinite : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)),
    KummerPointOrthogonal (v.adicCompletion K)

/-- **Remaining (iii)**: `|K_v^×/K_v^×²| ≤ |Im δ̂_v|·|Im δ_v|` at every finite place
(Cassels 1965 (3.5)–(3.6), (4.2), (7.28); Schaefer 1996 Lemma 3.8). -/
def KummerSizeFinite : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)),
    KummerSizeLower (v.adicCompletion K)

theorem finite_sqCl_adic {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) :
    Finite (SqCl (v.adicCompletion K)) := by
  apply Nat.finite_of_card_ne_zero
  rw [DischargeDyadic.card_sqCl_local]
  refine mul_ne_zero (by norm_num) ?_
  rw [Ne, Ideal.absNorm_eq_zero_iff]
  rw [HeightOneSpectrum.maxPowDividing]
  exact pow_ne_zero _ v.ne_bot

theorem kummerDualityFiniteReal_of (hDy : DyadicQuadraticNormIndex) (hO : KummerOrthogonalFinite)
    (hS : KummerSizeFinite) : KummerDualityFiniteReal := by
  intro K _ _
  refine ⟨fun v => ?_, fun w hw => kummerDuality_real w hw⟩
  have := finite_sqCl_adic v
  have hN : QuadraticNormIndex (v.adicCompletion K) := by
    by_cases h2 : (2 : 𝓞 K) ∈ v.asIdeal
    · exact hDy K v h2
    · exact quadraticNormIndex_odd v h2
  exact kummerDuality_of_orth_size (DischargeReciprocity.two_ne_zero_of_algebra (K := K))
    (hilbertPairingNondeg_of_normIndex hN) (hO K v) (hS K v)

/-- **Cassels' Selmer-ratio formula**, reduced to QR, MF, the dyadic norm index, and the two
finite-place statements (orthogonality, size). -/
theorem casselsSelmerRatio_of_local (hQR : QuadraticReciprocityK)
    (hMF : MultiquadraticFrobenius) (hDy : DyadicQuadraticNormIndex)
    (hO : KummerOrthogonalFinite) (hS : KummerSizeFinite) : CasselsSelmerRatio :=
  casselsSelmerRatio_of_reduced hQR hMF hDy (kummerDualityFiniteReal_of hDy hO hS)

end Finite

end ManinKP.DischargeCassels

