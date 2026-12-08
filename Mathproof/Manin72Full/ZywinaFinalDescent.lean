module

public import Mathproof.Manin72Full.ZywinaAssembly
public import Mathproof.Manin72Full.ZywinaIsogenyDescent
public import Mathproof.Manin72Full.ZywinaRegionsLocal

@[expose] public section

/-! # Zywina route, lane 17: from Selmer counts to `#E(K)/2E(K)` (Zywina Lemma 3.11, (3.17))

Glue between lane 7 (`isoKummer`, `kummer`, `phi`, `phiHat`, `ker_isoKummer`, `rank_add_two_eq`),
lane 10 (`selPhi`, `selPhiHat`, `sqClass`) and lane 11 (`ZywinaTwoDescentCounts`).

* `isoKummer_mem_selPhi`: the image of lane 7's connecting map `δ : E'(K) → K^×/K^×²` lies in
  lane 10's `Sel^φ(E/K)` (the curves agree by `rfl`: `isoCurve' α β = isoCurve (-2α) (α²-4β)`).
* `kummer_mem_selPhiHat`: the same for `δ̂ : E(K) → K^×/K^×²` and `Sel^φ̂`.
* `ker_kummer_eq_range_phiHat`: `ker δ̂ = φ̂(E'(K))` (Silverman X.4.9 for the dual isogeny).
* `card_quot_phi_eq_two`, `card_quot_phiHat_le`, `four_le_card_quot_phiHat`: Zywina Lemma 3.11.
* `zywina_index_of_selmer`: Zywina (3.17) from `|Sel^φ_d| = 2` and `|Sel^φ̂_1| = 4`,
  `|Sel^φ̂_D| = 2`.
-/

namespace ManinKP.ZywinaFinal

open WeierstrassCurve WeierstrassCurve.Affine IsDedekindDomain NumberField
open ManinKP ManinKP.ZywinaPhiHat ManinKP.ZywinaRegions

/-! ## Abstract quotient counting -/

section Abstract

variable {G : Type*} [AddGroup G] {M : Type*} [CommGroup M]

theorem card_quot_eq_card_range (f : G →+ Additive M) (H : AddSubgroup G) (hker : f.ker = H) :
    Nat.card (G ⧸ H) = Nat.card f.range := by
  subst hker
  exact Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv

/-- The range of `f` injects into a subgroup containing all values. -/
noncomputable def rangeToSub (f : G →+ Additive M) (S : Subgroup M)
    (hS : ∀ g, Additive.toMul (f g) ∈ S) : f.range → S :=
  fun z => ⟨Additive.toMul z.1, by obtain ⟨g, hg⟩ := z.2; rw [← hg]; exact hS g⟩

theorem rangeToSub_injective (f : G →+ Additive M) (S : Subgroup M)
    (hS : ∀ g, Additive.toMul (f g) ∈ S) : Function.Injective (rangeToSub f S hS) := by
  intro a b hab
  apply Subtype.ext
  have := congrArg Subtype.val hab
  simpa [rangeToSub] using this

theorem finite_range_of_sub (f : G →+ Additive M) (S : Subgroup M) [Finite S]
    (hS : ∀ g, Additive.toMul (f g) ∈ S) : Finite f.range :=
  Finite.of_injective _ (rangeToSub_injective f S hS)

theorem card_range_le_of_sub (f : G →+ Additive M) (S : Subgroup M) [Finite S]
    (hS : ∀ g, Additive.toMul (f g) ∈ S) : Nat.card f.range ≤ Nat.card S :=
  Nat.card_le_card_of_injective _ (rangeToSub_injective f S hS)

theorem finite_of_card_eq {α : Type*} {n : ℕ} (hn : n ≠ 0) (h : Nat.card α = n) : Finite α :=
  Nat.finite_of_card_ne_zero (h ▸ hn)

theorem card_quot_le_of_sub (f : G →+ Additive M) (H : AddSubgroup G) (hker : f.ker = H)
    (S : Subgroup M) [Finite S] (hS : ∀ g, Additive.toMul (f g) ∈ S) :
    Nat.card (G ⧸ H) ≤ Nat.card S := by
  rw [card_quot_eq_card_range f H hker]; exact card_range_le_of_sub f S hS

theorem finite_quot_of_sub (f : G →+ Additive M) (H : AddSubgroup G) (hker : f.ker = H)
    (S : Subgroup M) [Finite S] (hS : ∀ g, Additive.toMul (f g) ∈ S) : Finite (G ⧸ H) := by
  subst hker
  haveI := finite_range_of_sub f S hS
  exact Finite.of_equiv _ (QuotientAddGroup.quotientKerEquivRange f).toEquiv.symm

theorem one_lt_card_quot {G : Type*} [AddCommGroup G] (H : AddSubgroup G) [Finite (G ⧸ H)]
    {g : G} (hg : g ∉ H) :
    1 < Nat.card (G ⧸ H) := by
  rw [Finite.one_lt_card_iff_nontrivial]
  refine ⟨⟨(g : G ⧸ H), 0, fun e => hg ?_⟩⟩
  exact (QuotientAddGroup.eq_zero_iff g).mp e

/-- Four elements `0, a, b, a + b` of an exponent-2 group, `a, b, a + b ≠ 0`, are distinct. -/
theorem four_le_card_of_mem (S : AddSubgroup (Additive M)) [Finite S] {a b : Additive M}
    (ha : a ∈ S) (hb : b ∈ S) (h2 : ∀ c : Additive M, c + c = 0) (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hab : a + b ≠ 0) : 4 ≤ Nat.card S := by
  classical
  have hne_ab : a ≠ b := by rintro rfl; exact hab (h2 a)
  have hne_b : b ≠ a + b := by
    intro e; apply ha0
    have : a + b = 0 + b := by rw [← e, zero_add]
    exact add_right_cancel this
  have hne_a : a ≠ a + b := by
    intro e; apply hb0
    have : a + b = a + 0 := by rw [← e, add_zero]
    exact add_left_cancel this
  let s : Finset (Additive M) := {0, a, b, a + b}
  have hs : s.card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hne_b]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne_ab, hne_a⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨Ne.symm ha0, Ne.symm hb0, Ne.symm hab⟩
  have hsub : ∀ x ∈ s, x ∈ S := by
    intro x hx
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact zero_mem _
    · exact ha
    · exact hb
    · exact add_mem ha hb
  have := Nat.card_le_card_of_injective (fun x : s => (⟨x.1, hsub x.1 x.2⟩ : S))
    (fun x y hxy => Subtype.ext (by have := congrArg Subtype.val hxy; exact this))
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, hs] at this
  exact this

theorem four_le_card_quot (f : G →+ Additive M) (H : AddSubgroup G) (hker : f.ker = H)
    (S : Subgroup M) [Finite S] (hS : ∀ g, Additive.toMul (f g) ∈ S)
    (h2 : ∀ c : Additive M, c + c = 0) (g₁ g₂ : G) (h1 : f g₁ ≠ 0) (h2' : f g₂ ≠ 0)
    (h12 : f g₁ + f g₂ ≠ 0) : 4 ≤ Nat.card (G ⧸ H) := by
  rw [card_quot_eq_card_range f H hker]
  haveI := finite_range_of_sub f S hS
  exact four_le_card_of_mem _ ⟨g₁, rfl⟩ ⟨g₂, rfl⟩ h2 h1 h2' h12

end Abstract

/-! ## Connecting maps land in lane 10's Selmer groups -/

section Glue

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K]

theorem toMul_ofMul_mk_eq_sqClass {x : K} (hx : x ≠ 0) :
    Additive.toMul (Additive.ofMul (QuotientGroup.mk (Units.mk0 x hx) :
      Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range)) = sqClass x := by
  rw [toMul_ofMul, sqClass_of_ne hx]

/-- **Item (1)**: lane 7's `δ = isoKummer` takes values in lane 10's `Sel^φ(E/K) = selPhi α β`. -/
theorem isoKummer_mem_selPhi {α β : K} (h : β * (α ^ 2 - 4 * β) ≠ 0)
    (P : (isoCurve' α β).toAffine.Point) :
    Additive.toMul (isoKummer α β h P) ∈ selPhi α β := by
  haveI : (isoCurve (-2 * α) (α ^ 2 - 4 * β)).IsElliptic := isoCurve_isElliptic (iso_disc' h)
  have hB' : α ^ 2 - 4 * β ≠ 0 := right_ne_zero_of_mul h
  rcases P with _ | ⟨X, Y, hQ⟩
  · change Additive.toMul (isoKummer α β h 0) ∈ _
    rw [map_zero, toMul_zero]; exact one_mem _
  have he' := iso_equation_iff.mp
    (hQ.1 : (isoCurve (-2 * α) (α ^ 2 - 4 * β)).toAffine.Equation X Y)
  by_cases hX : X = 0
  · subst hX
    have e : isoKummer α β h (Point.some 0 Y hQ) =
        Additive.ofMul (QuotientGroup.mk (Units.mk0 _ hB')) :=
      kummer_some_zero (A := -2 * α) (B := α ^ 2 - 4 * β) (y := Y) hQ hB'
    rw [e, toMul_ofMul_mk_eq_sqClass]
    exact sqClass_const_mem_selPhiHat (-2 * α) (α ^ 2 - 4 * β)
  · have e : isoKummer α β h (Point.some X Y hQ) =
        Additive.ofMul (QuotientGroup.mk (Units.mk0 _ hX)) :=
      kummer_some (A := -2 * α) (B := α ^ 2 - 4 * β) hQ hX
    rw [e, toMul_ofMul_mk_eq_sqClass]
    exact sqClass_mem_selPhiHat (-2 * α) (α ^ 2 - 4 * β) X Y hX he'

/-- `δ̂ = kummer α β` (on `E`) takes values in lane 10's `Sel^φ̂ = selPhiHat α β`. -/
theorem kummer_mem_selPhiHat {α β : K} [(isoCurve α β).IsElliptic] (hB : β ≠ 0)
    (P : (isoCurve α β).toAffine.Point) :
    Additive.toMul (kummer α β P) ∈ selPhiHat α β := by
  rcases P with _ | ⟨x, y, hxy⟩
  · change Additive.toMul (kummer α β 0) ∈ _
    rw [map_zero, toMul_zero]; exact one_mem _
  have he := iso_equation_iff.mp hxy.1
  by_cases hx : x = 0
  · subst hx
    rw [kummer_some_zero hxy hB, toMul_ofMul_mk_eq_sqClass]
    exact sqClass_const_mem_selPhiHat α β
  · rw [kummer_some hxy hx, toMul_ofMul_mk_eq_sqClass]
    exact sqClass_mem_selPhiHat α β x y hx he

end Glue

/-! ## `ker δ̂ = φ̂(E'(K))` -/

section DualKernel

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] {α β : K}

/-- The image formula of `φ̂` gives a point of `E`. -/
theorem phiHat_formula_nonsingular [(isoCurve α β).IsElliptic] {X Y : K} (hX : X ≠ 0)
    (he' : Y ^ 2 = X ^ 3 + -2 * α * X ^ 2 + (α ^ 2 - 4 * β) * X) :
    (isoCurve α β).toAffine.Nonsingular (Y ^ 2 / (4 * X ^ 2))
      (Y * (α ^ 2 - 4 * β - X ^ 2) / (8 * X ^ 2)) := by
  refine equation_iff_nonsingular.mp (iso_equation_iff.mpr ?_)
  rw [div_pow, mul_pow, div_pow, he']
  field_simp
  ring

theorem phiHat_some' (h : β * (α ^ 2 - 4 * β) ≠ 0) {X Y : K}
    (hQ : (isoCurve' α β).toAffine.Nonsingular X Y) (hX : X ≠ 0) :
    haveI := isoCurve_isElliptic h
    ∃ hns : (isoCurve α β).toAffine.Nonsingular (Y ^ 2 / (4 * X ^ 2))
        (Y * (α ^ 2 - 4 * β - X ^ 2) / (8 * X ^ 2)),
      phiHat α β h (.some X Y hQ) = .some _ _ hns := by
  haveI := isoCurve_isElliptic h
  have he' := iso_equation_iff.mp
    (hQ.1 : (isoCurve (-2 * α) (α ^ 2 - 4 * β)).toAffine.Equation X Y)
  exact ⟨phiHat_formula_nonsingular hX he', phiHat_some h hQ hX _ rfl rfl⟩

/-- **2-isogeny descent for the dual isogeny** (Silverman X.4.9): `ker δ̂ = φ̂(E'(K))`. -/
theorem ker_kummer_eq_range_phiHat (h : β * (α ^ 2 - 4 * β) ≠ 0) :
    haveI := isoCurve_isElliptic h
    (kummer α β).ker = (phiHat α β h).range := by
  haveI := isoCurve_isElliptic h
  haveI : (isoCurve (-2 * α) (α ^ 2 - 4 * β)).IsElliptic := isoCurve_isElliptic (iso_disc' h)
  haveI : (isoCurve' α β).IsElliptic := isoCurve'_isElliptic h
  have hB : β ≠ 0 := left_ne_zero_of_mul h
  have hB' : α ^ 2 - 4 * β ≠ 0 := right_ne_zero_of_mul h
  -- points of `E'` with `X = 0` map to `0`
  have hzero : ∀ (Y : K) (hQ : (isoCurve' α β).toAffine.Nonsingular 0 Y),
      phiHat α β h (Point.some 0 Y hQ) = 0 := by
    intro Y hQ
    have he' := iso_equation_iff.mp
      (hQ.1 : (isoCurve (-2 * α) (α ^ 2 - 4 * β)).toAffine.Equation 0 Y)
    have hY : Y = 0 := by
      have : Y ^ 2 = 0 := by rw [he']; ring
      exact (pow_eq_zero_iff (n := 2) (by norm_num)).mp this
    subst hY
    exact (phiHat_eq_zero_iff h _).mpr (Or.inr (Point.some_eq_some _ rfl rfl))
  ext Q
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
  rcases Q with _ | ⟨x, y, hxy⟩
  · exact ⟨fun _ => ⟨0, map_zero _⟩, fun _ => map_zero _⟩
  have he := iso_equation_iff.mp hxy.1
  by_cases hx : x = 0
  · subst hx
    have hy : y = 0 := by
      have : y ^ 2 = 0 := by rw [he]; ring
      exact (pow_eq_zero_iff (n := 2) (by norm_num)).mp this
    subst hy
    rw [kummer_some_zero hxy hB, ofMul_mk_eq_zero_iff, Units.val_mk0]
    constructor
    · rintro ⟨s, hs⟩
      have hX : α + 2 * s ≠ 0 := by
        intro h0
        apply hB'
        have : α = -(2 * s) := by linear_combination h0
        rw [this, hs]; ring
      have hQ : (isoCurve' α β).toAffine.Nonsingular (α + 2 * s) 0 :=
        equation_iff_nonsingular.mp ((iso_equation_iff (A := -2 * α) (B := α ^ 2 - 4 * β)).mpr
          (by rw [hs]; ring))
      exact ⟨Point.some _ _ hQ, phiHat_some h hQ hX hxy (by ring) (by ring)⟩
    · rintro ⟨P, hP⟩
      rcases P with _ | ⟨X, Y, hQ⟩
      · exact absurd (hP.symm.trans (map_zero _)) (Point.some_ne_zero _)
      have he' := iso_equation_iff.mp
        (hQ.1 : (isoCurve (-2 * α) (α ^ 2 - 4 * β)).toAffine.Equation X Y)
      by_cases hX : X = 0
      · subst hX
        exact absurd (hP.symm.trans (hzero Y hQ)) (Point.some_ne_zero _)
      obtain ⟨hns, hval⟩ := phiHat_some' h hQ hX
      rw [hval, Point.some.injEq] at hP
      have hY : Y = 0 := by
        have h1 := hP.1
        rw [div_eq_zero_iff] at h1
        rcases h1 with h1 | h1
        · exact (pow_eq_zero_iff (n := 2) (by norm_num)).mp h1
        · exact absurd h1 (mul_ne_zero (by norm_num) (pow_ne_zero 2 hX))
      subst hY
      have hq : X * ((X - α) ^ 2 - 4 * β) = 0 := by linear_combination -he'
      have hq' : (X - α) ^ 2 - 4 * β = 0 := (mul_eq_zero.mp hq).resolve_left hX
      exact ⟨(X - α) / 2, by linear_combination -hq' / 4⟩
  · rw [kummer_some hxy hx, ofMul_mk_eq_zero_iff, Units.val_mk0]
    constructor
    · rintro ⟨u, rfl⟩
      have hu : u ≠ 0 := by rintro rfl; exact hx (mul_zero 0)
      obtain ⟨w, rfl⟩ : ∃ w, y = u * w := ⟨y / u, by field_simp⟩
      have hβ : β = w ^ 2 - u ^ 4 - α * u ^ 2 := by
        have : u ^ 2 * (β - (w ^ 2 - u ^ 4 - α * u ^ 2)) = 0 := by linear_combination -he
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hu))
      have hX : 2 * u ^ 2 + α - 2 * w ≠ 0 := by
        intro h0
        apply hB'
        have : α = 2 * w - 2 * u ^ 2 := by linear_combination h0
        rw [hβ, this]; ring
      have hQ : (isoCurve' α β).toAffine.Nonsingular (2 * u ^ 2 + α - 2 * w)
          (2 * u * (2 * u ^ 2 + α - 2 * w)) :=
        equation_iff_nonsingular.mp ((iso_equation_iff (A := -2 * α) (B := α ^ 2 - 4 * β)).mpr
          (by rw [hβ]; ring))
      refine ⟨Point.some _ _ hQ, phiHat_some h hQ hX hxy ?_ ?_⟩
      · rw [eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 hX))]; ring
      · rw [eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 hX)), hβ]; ring
    · rintro ⟨P, hP⟩
      rcases P with _ | ⟨X, Y, hQ⟩
      · exact absurd (hP.symm.trans (map_zero _)) (Point.some_ne_zero _)
      by_cases hX : X = 0
      · subst hX
        exact absurd (hP.symm.trans (hzero Y hQ)) (Point.some_ne_zero _)
      obtain ⟨hns, hval⟩ := phiHat_some' h hQ hX
      rw [hval, Point.some.injEq] at hP
      exact ⟨Y / (2 * X), by rw [← hP.1]; field_simp; ring⟩

end DualKernel

/-! ## Counting: Zywina Lemma 3.11 -/

section Counts

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K] {α β : K}

theorem add_self_sqCl (c : Additive (Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range)) : c + c = 0 := by
  show Additive.ofMul (Additive.toMul c * Additive.toMul c) = 0
  rw [sqClass_mul_self]; rfl

set_option maxHeartbeats 1600000 in
/-- `E'(K)/φ(E(K)) ≅ ℤ/2` when `|Sel^φ| = 2` and `x² + αx + β` has no root
(Zywina Lemma 3.11(i)). -/
theorem card_quot_phi_eq_two (h : β * (α ^ 2 - 4 * β) ≠ 0)
    (hroot : ∀ x : K, x ^ 2 + α * x + β ≠ 0) (hS : Nat.card (selPhi α β) = 2) :
    Nat.card ((isoCurve' α β).toAffine.Point ⧸ (phi α β h).range) = 2 := by
  haveI : (isoCurve (-2 * α) (α ^ 2 - 4 * β)).IsElliptic := isoCurve_isElliptic (iso_disc' h)
  haveI : Finite (selPhi α β) := finite_of_card_eq two_ne_zero hS
  have hle := card_quot_le_of_sub (G := (isoCurve' α β).toAffine.Point)
    (M := Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range) (isoKummer α β h) (phi α β h).range
    (ker_isoKummer h) (selPhi α β) (isoKummer_mem_selPhi h)
  haveI := finite_quot_of_sub (G := (isoCurve' α β).toAffine.Point)
    (M := Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range) (isoKummer α β h) (phi α β h).range
    (ker_isoKummer h) (selPhi α β) (isoKummer_mem_selPhi h)
  have h1 := one_lt_card_quot (phi α β h).range (isoT'_not_mem_range h hroot)
  rw [hS] at hle
  omega

set_option maxHeartbeats 1600000 in
/-- `E(K)/φ̂(E'(K)) ↪ Sel^φ̂`. -/
theorem card_quot_phiHat_le (h : β * (α ^ 2 - 4 * β) ≠ 0) [Finite (selPhiHat α β)] :
    Nat.card ((isoCurve α β).toAffine.Point ⧸ (phiHat α β h).range) ≤
      Nat.card (selPhiHat α β) := by
  haveI := isoCurve_isElliptic h
  exact card_quot_le_of_sub (G := (isoCurve α β).toAffine.Point)
    (M := Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range) (kummer α β) (phiHat α β h).range
    (ker_kummer_eq_range_phiHat h) (selPhiHat α β) (kummer_mem_selPhiHat (left_ne_zero_of_mul h))

/-- `δ̂(P₀)`, `δ̂(P₁)` independent: `#E(K)/φ̂(E'(K)) ≥ 4` (Zywina Lemma 3.11(iii)). -/
theorem four_le_card_quot_phiHat (h : β * (α ^ 2 - 4 * β) ≠ 0) [Finite (selPhiHat α β)]
    {x₁ y₁ : K} (hx₁ : x₁ ≠ 0) (he₁ : y₁ ^ 2 = x₁ ^ 3 + α * x₁ ^ 2 + β * x₁)
    (hβ : ¬ IsSquare β) (hx : ¬ IsSquare x₁) (hβx : ¬ IsSquare (β * x₁)) :
    4 ≤ Nat.card ((isoCurve α β).toAffine.Point ⧸ (phiHat α β h).range) := by
  haveI := isoCurve_isElliptic h
  have hB : β ≠ 0 := left_ne_zero_of_mul h
  have hP : (isoCurve α β).toAffine.Nonsingular x₁ y₁ :=
    equation_iff_nonsingular.mp (iso_equation_iff.mpr he₁)
  have eT : kummer α β (isoT α β) = Additive.ofMul (sqClass β) := by
    rw [isoT, kummer_some_zero _ hB, sqClass_of_ne hB]
  have eP : kummer α β (Point.some x₁ y₁ hP) = Additive.ofMul (sqClass x₁) := by
    rw [kummer_some hP hx₁, sqClass_of_ne hx₁]
  refine four_le_card_quot (G := (isoCurve α β).toAffine.Point)
    (M := Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range) (kummer α β) (phiHat α β h).range
    (ker_kummer_eq_range_phiHat h) (selPhiHat α β) (kummer_mem_selPhiHat hB) add_self_sqCl
    (isoT α β) (Point.some x₁ y₁ hP) ?_ ?_ ?_
  · rw [eT]; intro e
    exact hβ ((sqClass_eq_one_iff hB).mp (congrArg Additive.toMul e))
  · rw [eP]; intro e
    exact hx ((sqClass_eq_one_iff hx₁).mp (congrArg Additive.toMul e))
  · rw [eT, eP]; intro e
    apply hβx
    rw [← sqClass_eq_one_iff (mul_ne_zero hB hx₁), sqClass_mul hB hx₁]
    exact congrArg Additive.toMul e

theorem nat_log_two_two : Nat.log 2 2 = 1 := by
  simpa using Nat.log_pow (b := 2) one_lt_two 1

theorem nat_log_two_four : Nat.log 2 4 = 2 := by
  simpa using Nat.log_pow (b := 2) one_lt_two 2

/-- Rank one from `|Sel^φ| = 2`, `|Sel^φ̂| = 4` and the two independent points. -/
theorem finrank_eq_one_of_selmer (h : β * (α ^ 2 - 4 * β) ≠ 0)
    (hroot : ∀ x : K, x ^ 2 + α * x + β ≠ 0) (hφ : Nat.card (selPhi α β) = 2)
    (hψ : Nat.card (selPhiHat α β) = 4)
    {x₁ y₁ : K} (hx₁ : x₁ ≠ 0) (he₁ : y₁ ^ 2 = x₁ ^ 3 + α * x₁ ^ 2 + β * x₁)
    (hβ : ¬ IsSquare β) (hx : ¬ IsSquare x₁) (hβx : ¬ IsSquare (β * x₁)) :
    Module.finrank ℤ (isoCurve α β).toAffine.Point = 1 := by
  haveI : Finite (selPhiHat α β) := finite_of_card_eq (by norm_num) hψ
  have e := rank_add_two_eq h hroot
  have h4 : Nat.card ((isoCurve α β).toAffine.Point ⧸ (phiHat α β h).range) = 4 :=
    le_antisymm (hψ ▸ card_quot_phiHat_le h) (four_le_card_quot_phiHat h hx₁ he₁ hβ hx hβx)
  rw [card_quot_phi_eq_two h hroot hφ, h4, nat_log_two_two, nat_log_two_four] at e
  omega

/-- Rank zero from `|Sel^φ| = 2` and `|Sel^φ̂| = 2`. -/
theorem finrank_eq_zero_of_selmer (h : β * (α ^ 2 - 4 * β) ≠ 0)
    (hroot : ∀ x : K, x ^ 2 + α * x + β ≠ 0) (hφ : Nat.card (selPhi α β) = 2)
    (hψ : Nat.card (selPhiHat α β) = 2) :
    Module.finrank ℤ (isoCurve α β).toAffine.Point = 0 := by
  haveI : Finite (selPhiHat α β) := finite_of_card_eq (by norm_num) hψ
  have e := rank_add_two_eq h hroot
  have hle : Nat.log 2 (Nat.card ((isoCurve α β).toAffine.Point ⧸ (phiHat α β h).range)) ≤ 1 :=
    nat_log_two_two ▸ Nat.log_mono_right (hψ ▸ card_quot_phiHat_le h)
  rw [card_quot_phi_eq_two h hroot hφ, nat_log_two_two] at e
  omega

end Counts

/-! ## Zywina (3.17) from the Selmer counts -/

section Zywina

variable {K : Type} [Field K] [NumberField K] [DecidableEq K]

theorem zywina_noRoot {a b d : K} (hab : a * b * (a + b) * (a - b) ≠ 0) (hd : d ≠ 0)
    (hns : ¬ IsSquare (2 * a * (a + b))) :
    ∀ x : K, x ^ 2 + zA a b d * x + zB a b d ≠ 0 := by
  intro x hx
  have hp : a + b ≠ 0 := fun h => hab (by rw [h]; ring)
  apply hns
  refine isSquare_of_isSquare_mul_sq (y := 2 * (a + b) * d) (by simp [hp, hd]) ⟨2 * x + zA a b d, ?_⟩
  simp only [zA, zB] at hx ⊢
  linear_combination (-4) * hx

/-- **Zywina (3.17)** from the Selmer counts (Lemmas 3.9-3.11): `#E₁(K)/2E₁(K) = 4`,
`#E_D(K)/2E_D(K) = 2`. -/
theorem zywina_index_of_selmer {a b D : K} (hab : a * b * (a + b) * (a - b) ≠ 0) (hD : D ≠ 0)
    (hnsP : ¬ IsSquare (2 * a * (a + b))) (hnsM : ¬ IsSquare (2 * a * (a - b)))
    (hnsn : ¬ IsSquare (-2 * a * (a + b)))
    (hnsp : ¬ IsSquare (2 * a * (a - b) * (-2 * a * (a + b))))
    (hφ1 : Nat.card (selPhi (zA a b 1) (zB a b 1)) = 2)
    (hφD : Nat.card (selPhi (zA a b D) (zB a b D)) = 2)
    (hψ1 : Nat.card (selPhiHat (zA a b 1) (zB a b 1)) = 4)
    (hψD : Nat.card (selPhiHat (zA a b D) (zB a b D)) = 2) :
    (nsmulAddMonoidHom (α := (zywinaCurve a b 1).toAffine.Point) 2).range.index = 4 ∧
      (nsmulAddMonoidHom (α := (zywinaCurve a b D).toAffine.Point) 2).range.index = 2 := by
  have ha : a ≠ 0 := fun h => hab (by rw [h]; ring)
  have hp : a + b ≠ 0 := fun h => hab (by rw [h]; ring)
  have hp2 : (a + b) ^ 2 ≠ 0 := pow_ne_zero 2 hp
  have r1 : Module.finrank ℤ (zywinaCurve a b 1).toAffine.Point = 1 := by
    refine finrank_eq_one_of_selmer (zywina_nondeg hab one_ne_zero)
      (zywina_noRoot hab one_ne_zero hnsP) hφ1 hψ1
      (x₁ := -2 * a * (a + b)) (y₁ := 2 * a * (a + b) ^ 2)
      (by have : (-2 : K) ≠ 0 := by norm_num
          exact mul_ne_zero (mul_ne_zero this ha) hp) (zywina_P1_on_curve a b) ?_ hnsn ?_
    · intro hsq; apply hnsM
      refine isSquare_of_isSquare_mul_sq (y := a + b) hp ?_
      convert hsq using 1; (try simp only [zB]); ring
    · intro hsq; apply hnsp
      refine isSquare_of_isSquare_mul_sq (y := a + b) hp ?_
      convert hsq using 1; (try simp only [zB]); ring
  have rD : Module.finrank ℤ (zywinaCurve a b D).toAffine.Point = 0 :=
    finrank_eq_zero_of_selmer (zywina_nondeg hab hD) (zywina_noRoot hab hD hnsP) hφD hψD
  haveI := zywinaCurve_isElliptic hab one_ne_zero
  haveI := zywinaCurve_isElliptic hab hD
  haveI : (zywinaCurve a b 1).toAffine.IsCharNeTwoNF := ⟨rfl, rfl⟩
  haveI : (zywinaCurve a b D).toAffine.IsCharNeTwoNF := ⟨rfl, rfl⟩
  constructor
  · rw [index_two_eq_of_card_ker_two _ (zywinaCurve_card_ker_two hab one_ne_zero hnsP), r1]
    norm_num
  · rw [index_two_eq_of_card_ker_two _ (zywinaCurve_card_ker_two hab hD hnsP), rD]
    norm_num

end Zywina

end ManinKP.ZywinaFinal

