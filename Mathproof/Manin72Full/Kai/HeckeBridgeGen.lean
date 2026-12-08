module

public import Mathproof.Manin72Full.Kai.HeckeBridgeDecomp

@[expose] public section

/-! # F3 bridge, part 7: the generators of `a/qa` are a torsor under `(𝓞/q)^×`

`genGrid β q` is the set of coordinate vectors `u ∈ [0,q)^ι` of generators of `a/qa`. Fixing one
generator `x₀`, the map `γ ↦ coordinates of x₀·γ̃ mod q` is a bijection from `(𝓞 K/q)^×` onto
`genGrid β q` (`sum_genGrid`, `card_genGrid`).
-/

namespace ManinKP.Kai

open NumberField Module Finset ManinKP.PrimeAP3

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) [NeZero q]

/-- The ideal `(q)`. -/
abbrev qIdeal (K : Type*) [Field K] [NumberField K] (q : ℕ) : Ideal (𝓞 K) :=
  Ideal.span {((q : ℕ) : 𝓞 K)}

omit [Fintype ι] [DecidableEq ι] [NeZero q] in
theorem repr_equivFun_symm [Fintype ι] (k : ι → ℤ) (i : ι) :
    β.repr (β.equivFun.symm k) i = k i := by
  show β.equivFun (β.equivFun.symm k) i = k i
  rw [LinearEquiv.apply_symm_apply]

omit [DecidableEq ι] [NeZero q] in
/-- `y ∈ q·a` iff all coordinates of `y` are divisible by `q`. -/
theorem mem_qa_iff {y : 𝓞 K} (hy : y ∈ a) :
    y ∈ qIdeal K q * a ↔ ∀ i, (q : ℤ) ∣ β.repr ⟨y, hy⟩ i := by
  constructor
  · intro h i
    obtain ⟨z, hz, hzy⟩ := Ideal.mem_span_singleton_mul.mp h
    have h1 : (⟨y, hy⟩ : a) = ((q : ℕ) : ℤ) • (⟨z, hz⟩ : a) := by
      apply Subtype.ext
      show y = (((((q : ℕ) : ℤ) • (⟨z, hz⟩ : a) : a)) : 𝓞 K)
      rw [AddSubgroupClass.coe_zsmul, zsmul_eq_mul, Int.cast_natCast]
      exact hzy.symm
    rw [h1, map_zsmul]
    exact ⟨β.repr ⟨z, hz⟩ i, by simp⟩
  · intro h
    choose k hk using h
    have h1 : (⟨y, hy⟩ : a) = ((q : ℕ) : ℤ) • β.equivFun.symm k := by
      apply β.repr.injective
      ext i
      rw [map_zsmul, Finsupp.smul_apply, repr_equivFun_symm, hk i, smul_eq_mul]
    have h2 : y = ((q : ℕ) : 𝓞 K) * ((β.equivFun.symm k : a) : 𝓞 K) := by
      have h3 : y = ((((q : ℕ) : ℤ) • β.equivFun.symm k : a) : 𝓞 K) :=
        congrArg Subtype.val h1
      rw [AddSubgroupClass.coe_zsmul, zsmul_eq_mul, Int.cast_natCast] at h3
      exact h3
    rw [h2]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (β.equivFun.symm k).2

/-- Coordinates of `y ∈ a` reduced mod `q` to `[0, q)`. -/
noncomputable def redCoord {y : 𝓞 K} (hy : y ∈ a) : ι → ℕ :=
  fun i => (β.repr ⟨y, hy⟩ i % (q : ℤ)).toNat

omit [DecidableEq ι] in
theorem cast_redCoord {y : 𝓞 K} (hy : y ∈ a) (i : ι) :
    ((redCoord β q hy i : ℕ) : ℤ) = β.repr ⟨y, hy⟩ i % (q : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr (NeZero.ne q)))

theorem redCoord_mem_grid {y : 𝓞 K} (hy : y ∈ a) : redCoord β q hy ∈ grid ι q := by
  refine Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_
  have h1 := cast_redCoord β q hy i
  have h2 : β.repr ⟨y, hy⟩ i % (q : ℤ) < q :=
    Int.emod_lt_of_pos _ (Int.natCast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q)))
  omega

theorem pt_redCoord_sub_mem {y : 𝓞 K} (hy : y ∈ a) :
    pt β (fun i => (redCoord β q hy i : ℤ)) - y ∈ qIdeal K q * a := by
  rw [mem_qa_iff β q (a.sub_mem (pt_mem β _) hy)]
  intro i
  have h1 : (⟨pt β (fun i => (redCoord β q hy i : ℤ)) - y, a.sub_mem (pt_mem β _) hy⟩ : a) =
      ⟨pt β (fun i => (redCoord β q hy i : ℤ)), pt_mem β _⟩ - ⟨y, hy⟩ := rfl
  rw [h1, map_sub, Finsupp.sub_apply, repr_pt, cast_redCoord]
  exact ⟨-(β.repr ⟨y, hy⟩ i / (q : ℤ)), by rw [Int.emod_def]; ring⟩

theorem eq_redCoord_of_sub_mem {y : 𝓞 K} (hy : y ∈ a) {u : ι → ℕ} (hu : u ∈ grid ι q)
    (h : pt β (fun i => (u i : ℤ)) - y ∈ qIdeal K q * a) : u = redCoord β q hy := by
  funext i
  rw [mem_qa_iff β q (a.sub_mem (pt_mem β _) hy)] at h
  have hd := h i
  have h1 : (⟨pt β (fun i => (u i : ℤ)) - y, a.sub_mem (pt_mem β _) hy⟩ : a) =
      ⟨pt β (fun i => (u i : ℤ)), pt_mem β _⟩ - ⟨y, hy⟩ := rfl
  rw [h1, map_sub, Finsupp.sub_apply, repr_pt] at hd
  have hlt : u i < q := Finset.mem_range.mp (Fintype.mem_piFinset.mp hu i)
  have h2 : ((u i : ℕ) : ℤ) % (q : ℤ) = β.repr ⟨y, hy⟩ i % (q : ℤ) :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hd)
  have h3 : ((u i : ℕ) : ℤ) % (q : ℤ) = u i :=
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)
  have h4 := cast_redCoord β q hy i
  omega

omit [Fintype ι] [DecidableEq ι] [NeZero q] in
theorem isGen_congr {y y' : 𝓞 K} (h : y - y' ∈ qIdeal K q * a) :
    Ideal.span {y} ⊔ qIdeal K q * a = Ideal.span {y'} ⊔ qIdeal K q * a := by
  apply le_antisymm
  · refine sup_le ((Ideal.span_singleton_le_iff_mem _).mpr ?_) le_sup_right
    have h1 : y = y' + (y - y') := by ring
    rw [h1]
    exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
      (Ideal.mem_sup_right h)
  · refine sup_le ((Ideal.span_singleton_le_iff_mem _).mpr ?_) le_sup_right
    have h1 : y' = y + -(y - y') := by ring
    rw [h1]
    exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
      (Ideal.mem_sup_right (neg_mem h))

section Gen

variable {x0 : 𝓞 K} (hx0 : x0 ∈ a) (hgen : Ideal.span {x0} ⊔ qIdeal K q * a = a)
include hx0 hgen

omit [Fintype ι] [DecidableEq ι] [NeZero q] in
/-- For a generator `x₀` of `a/qa`: `x₀ c ∈ q a ↔ c ∈ (q)`. -/
theorem mul_mem_qa_iff (ha : a ≠ ⊥) {c : 𝓞 K} : x0 * c ∈ qIdeal K q * a ↔ c ∈ qIdeal K q := by
  constructor
  · intro h
    have h1 : Ideal.span {c} * a ≤ qIdeal K q * a := by
      rw [Ideal.span_singleton_mul_le_iff]
      intro z hz
      have hz' : z ∈ Ideal.span {x0} ⊔ qIdeal K q * a := by rw [hgen]; exact hz
      obtain ⟨p, hp, w, hw, rfl⟩ := Submodule.mem_sup.mp hz'
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hp
      have h2 : c * (r * x0 + w) = r * (x0 * c) + c * w := by ring
      rw [h2]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h) (Ideal.mul_mem_left _ _ hw)
    have h2 : qIdeal K q ∣ Ideal.span {c} :=
      (mul_dvd_mul_iff_right ha).mp (Ideal.dvd_iff_le.mpr h1)
    exact (Ideal.span_singleton_le_iff_mem _).mp (Ideal.dvd_iff_le.mp h2)
  · intro h
    rw [mul_comm x0 c]
    exact Ideal.mul_mem_mul h hx0

omit [Fintype ι] [DecidableEq ι] [NeZero q] in
theorem isGen_mul {c c' : 𝓞 K} (h : c * c' - 1 ∈ qIdeal K q) :
    Ideal.span {x0 * c} ⊔ qIdeal K q * a = a := by
  apply le_antisymm
  · exact sup_le ((Ideal.span_singleton_le_iff_mem _).mpr (a.mul_mem_right _ hx0))
      Ideal.mul_le_right
  · intro z hz
    have hz' : z ∈ Ideal.span {x0} ⊔ qIdeal K q * a := by rw [hgen]; exact hz
    have hx : x0 ∈ Ideal.span {x0 * c} ⊔ qIdeal K q * a := by
      have h1 : x0 * c * c' + -((c * c' - 1) * x0) = x0 := by ring
      have h2 : x0 * c * c' + -((c * c' - 1) * x0) ∈
          Ideal.span {x0 * c} ⊔ qIdeal K q * a :=
        Ideal.add_mem _
          (Ideal.mem_sup_left (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)))
          (Ideal.mem_sup_right (neg_mem (Ideal.mul_mem_mul h hx0)))
      rwa [h1] at h2
    exact (sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hx) le_sup_right) hz'

omit [Fintype ι] [DecidableEq ι] [NeZero q] in
theorem exists_unit_of_isGen (ha : a ≠ ⊥) {y : 𝓞 K} (hy : y ∈ a)
    (hygen : Ideal.span {y} ⊔ qIdeal K q * a = a) :
    ∃ c c' : 𝓞 K, c * c' - 1 ∈ qIdeal K q ∧ y - x0 * c ∈ qIdeal K q * a := by
  have hy' : y ∈ Ideal.span {x0} ⊔ qIdeal K q * a := by rw [hgen]; exact hy
  obtain ⟨p, hp, z, hz, hpz⟩ := Submodule.mem_sup.mp hy'
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hp
  have hx' : x0 ∈ Ideal.span {y} ⊔ qIdeal K q * a := by rw [hygen]; exact hx0
  obtain ⟨p', hp', z', hz', hpz'⟩ := Submodule.mem_sup.mp hx'
  obtain ⟨c', rfl⟩ := Ideal.mem_span_singleton'.mp hp'
  refine ⟨c, c', ?_, ?_⟩
  · rw [← mul_mem_qa_iff q hx0 hgen ha]
    have h1 : x0 * (c * c' - 1) = -(c' * z + z') := by
      rw [← hpz] at hpz'
      linear_combination hpz'
    rw [h1]
    exact neg_mem (Ideal.add_mem _ (Ideal.mul_mem_left _ _ hz) hz')
  · have h1 : y - x0 * c = z := by rw [← hpz]; ring
    rw [h1]
    exact hz

end Gen

/-- **Parametrisation of the generators.** Let `s : G → 𝓞 K` be a system of representatives of
`(𝓞 K/q)^×` (each `s g` is a unit mod `q`, distinct `g` give distinct classes, every unit class is
hit) and `x₀` a generator of `a/qa`. Summing a `q`-periodic `Φ` over the coordinate grid of
generators of `a/qa` is summing `Φ(x₀ · s g)` over `g ∈ G`, and `#G = #genGrid`. -/
theorem sum_genGrid (ha : a ≠ ⊥) {x0 : 𝓞 K} (hx0 : x0 ∈ a)
    (hgen : Ideal.span {x0} ⊔ qIdeal K q * a = a) (Φ : (ι → ℤ) → ℂ) (hΦ : QPeriodic q Φ)
    {G : Type*} [Fintype G] (s : G → 𝓞 K)
    (hinv : ∀ g, ∃ c' : 𝓞 K, s g * c' - 1 ∈ qIdeal K q)
    (hsinj : ∀ g g', s g - s g' ∈ qIdeal K q → g = g')
    (hssurj : ∀ c c' : 𝓞 K, c * c' - 1 ∈ qIdeal K q → ∃ g, c - s g ∈ qIdeal K q) :
    ∑ g : G, resPart β Φ (x0 * s g) = ∑ u ∈ genGrid β q, Φ (fun i => (u i : ℤ)) ∧
    Fintype.card G = (genGrid β q).card := by
  classical
  have hm : ∀ g : G, x0 * s g ∈ a := fun g => a.mul_mem_right _ hx0
  have hmaps : ∀ g : G, redCoord β q (hm g) ∈ genGrid β q := by
    intro g
    obtain ⟨c', hc'⟩ := hinv g
    refine Finset.mem_filter.mpr ⟨redCoord_mem_grid β q _, ?_⟩
    rw [isGen_congr q (pt_redCoord_sub_mem β q (hm g))]
    exact isGen_mul q hx0 hgen hc'
  have hinj : ∀ g g' : G, redCoord β q (hm g) = redCoord β q (hm g') → g = g' := by
    intro g g' h
    have h1 := pt_redCoord_sub_mem β q (hm g)
    have h2 := pt_redCoord_sub_mem β q (hm g')
    rw [h] at h1
    have h3 : x0 * (s g - s g') ∈ qIdeal K q * a := by
      have := (qIdeal K q * a).sub_mem h2 h1
      have h4 : pt β (fun i => (redCoord β q (hm g') i : ℤ)) - x0 * s g' -
          (pt β (fun i => (redCoord β q (hm g') i : ℤ)) - x0 * s g) =
          x0 * (s g - s g') := by ring
      rwa [h4] at this
    exact hsinj g g' ((mul_mem_qa_iff q hx0 hgen ha).mp h3)
  have hsurj : ∀ u ∈ genGrid β q, ∃ g : G, redCoord β q (hm g) = u := by
    intro u hu
    obtain ⟨hug, hugen⟩ := Finset.mem_filter.mp hu
    obtain ⟨c, c', hcc, hyc⟩ := exists_unit_of_isGen q hx0 hgen ha (pt_mem β _) hugen
    obtain ⟨g, hg⟩ := hssurj c c' hcc
    refine ⟨g, (eq_redCoord_of_sub_mem β q (hm g) hug ?_).symm⟩
    have h2 : pt β (fun i => (u i : ℤ)) - x0 * s g =
        (pt β (fun i => (u i : ℤ)) - x0 * c) + x0 * (c - s g) := by ring
    rw [h2]
    exact Ideal.add_mem _ hyc ((mul_mem_qa_iff q hx0 hgen ha).mpr hg)
  have hval : ∀ g : G, resPart β Φ (x0 * s g) = Φ (fun i => (redCoord β q (hm g) i : ℤ)) := by
    intro g
    unfold resPart
    rw [dif_pos (hm g),
      ← hΦ (fun i => (redCoord β q (hm g) i : ℤ)) (fun i => β.repr ⟨_, hm g⟩ i / (q : ℤ))]
    congr 1
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cast_redCoord]
    exact (Int.emod_add_mul_ediv _ _).symm
  constructor
  · exact Finset.sum_bij (fun g _ => redCoord β q (hm g)) (fun g _ => hmaps g)
      (fun g _ g' _ h => hinj g g' h) (fun u hu => by
        obtain ⟨g, hg⟩ := hsurj u hu
        exact ⟨g, Finset.mem_univ _, hg⟩) (fun g _ => hval g)
  · rw [← Finset.card_univ]
    exact Finset.card_bij (fun g _ => redCoord β q (hm g)) (fun g _ => hmaps g)
      (fun g _ g' _ h => hinj g g' h) (fun u hu => by
        obtain ⟨g, hg⟩ := hsurj u hu
        exact ⟨g, Finset.mem_univ _, hg⟩)

end ManinKP.Kai
