module

public import Mathlib
public import TauCeti.NumberTheory.GeometryOfNumbers.LatticePointCount
import all TauCeti.NumberTheory.GeometryOfNumbers.LatticePointCount

@[expose] public section

/-! # Shared lemma file (P4f-6): lattice cells meeting the frontier of a convex set

For a convex `S ⊆ [-N, N]^ι`, the unit lattice cells `w + [0,1)^ι` (`w ∈ ℤ^ι`) that meet
`frontier S` number at most `(2n)² (2⌈N⌉ + 2)^(n-1)` (`card_cellPts_le`), uniformly in `S`.

Argument: every frontier point `x` has a supporting functional `ν ≠ 0`
(`exists_support`, Hahn–Banach on `interior S`, or a hyperplane containing `S` when the
interior is empty). Sort `x` by a coordinate `i` where `|ν i|` is maximal and by the sign of
`ν i`. Within one class the frontier is a `1`-Lipschitz graph over the other coordinates
(`coord_close`: `|x i − x' i| ≤ Σ_{j ≠ i} |x j − x' j|`), so above each base cell there are
fewer than `2n` cells of the class.

Combined with TauCeti's `abs_ncard_inter_mul_sub_measureReal_le` this gives the Davenport-type
count `|#(S ∩ ℤ^n) − vol S| ≪ N^{n−1}` for convex `S`, used by `CramerBoxCount` and
`BoxPNTError`.
-/

namespace ManinKP.Kai

open Finset
open scoped Pointwise

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `⟨ν, y⟩`. -/
def ip (ν y : ι → ℝ) : ℝ := ∑ i, ν i * y i

lemma linear_eq_ip (f : (ι → ℝ) →ₗ[ℝ] ℝ) (y : ι → ℝ) :
    f y = ip (fun i => f (fun j => if i = j then 1 else 0)) y := by
  conv_lhs => rw [pi_eq_sum_univ y]
  rw [map_sum]
  unfold ip
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul]; exact mul_comm _ _

/-- **Supporting functional** at a frontier point of a convex set. -/
theorem exists_support {S : Set (ι → ℝ)} (hS : Convex ℝ S) {x : ι → ℝ} (hx : x ∈ frontier S) :
    ∃ ν : ι → ℝ, ν ≠ 0 ∧ ∀ y ∈ closure S, ip ν y ≤ ip ν x := by
  have hxc : x ∈ closure S := frontier_subset_closure hx
  by_cases hint : (interior S).Nonempty
  · have hxi : x ∉ interior S := hx.2
    obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hS.interior isOpen_interior hxi
    have hfe : ∀ y, f y = ip (fun i => f (fun j => if i = j then 1 else 0)) y :=
      fun y => linear_eq_ip f.toLinearMap y
    refine ⟨fun i => f (fun j => if i = j then 1 else 0), ?_, ?_⟩
    · intro h0
      obtain ⟨a, ha⟩ := hint
      have := hf a ha
      rw [hfe a, hfe x, h0] at this
      simp [ip] at this
    · intro y hy
      rw [← hS.closure_interior_eq_closure_of_nonempty_interior hint] at hy
      have hcl : IsClosed {z : ι → ℝ | f z ≤ f x} := isClosed_le f.continuous continuous_const
      have hsub : interior S ⊆ {z | f z ≤ f x} := fun a ha => (hf a ha).le
      have := hcl.closure_subset_iff.2 hsub hy
      rw [← hfe, ← hfe]
      exact this
  · have hne : affineSpan ℝ S ≠ ⊤ := fun h =>
      hint ((hS.interior_nonempty_iff_affineSpan_eq_top).2 h)
    obtain ⟨s0, hs0⟩ : S.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      rw [h, closure_empty] at hxc
      exact hxc
    have hlt : (affineSpan ℝ S).direction < ⊤ := by
      refine lt_top_iff_ne_top.2 fun h => hne ?_
      exact (AffineSubspace.direction_eq_top_iff_of_nonempty ⟨s0, mem_affineSpan ℝ hs0⟩).1 h
    obtain ⟨f, hf0, hW⟩ := (affineSpan ℝ S).direction.exists_le_ker_of_lt_top hlt
    have hfe : ∀ y, f y = ip (fun i => f (fun j => if i = j then 1 else 0)) y :=
      fun y => linear_eq_ip f y
    have hconst : ∀ y ∈ S, f y = f s0 := fun y hy => by
      have hm : y -ᵥ s0 ∈ (affineSpan ℝ S).direction :=
        AffineSubspace.vsub_mem_direction (mem_affineSpan ℝ hy) (mem_affineSpan ℝ hs0)
      have := hW hm
      rw [LinearMap.mem_ker, vsub_eq_sub, map_sub, sub_eq_zero] at this
      exact this
    have hcont : Continuous f := LinearMap.continuous_of_finiteDimensional f
    have hcl : IsClosed {z : ι → ℝ | f z = f s0} := isClosed_eq hcont continuous_const
    have hsub : closure S ⊆ {z | f z = f s0} := hcl.closure_subset_iff.2 hconst
    refine ⟨fun i => f (fun j => if i = j then 1 else 0), ?_, ?_⟩
    · intro h0
      apply hf0
      refine LinearMap.ext fun y => ?_
      rw [hfe y, h0]
      simp [ip]
    · intro y hy
      rw [← hfe, ← hfe]
      have h1 : f y = f s0 := hsub hy
      have h2 : f x = f s0 := hsub hxc
      rw [h1, h2]

/-- One half of the Lipschitz estimate. -/
lemma half_close {S : Set (ι → ℝ)} {x x' ν : ι → ℝ} (h : ∀ y ∈ closure S, ip ν y ≤ ip ν x)
    (hx' : x' ∈ closure S) (i : ι) (s : ℝ) (hs : s = 1 ∨ s = -1) (ha : 0 < s * ν i)
    (hdom : ∀ j, |ν j| ≤ s * ν i) :
    s * (x' i - x i) ≤ ∑ j ∈ univ.erase i, |x' j - x j| := by
  have h1 := h x' hx'
  have hsplit : ip ν x' - ip ν x =
      ν i * (x' i - x i) + ∑ j ∈ univ.erase i, ν j * (x' j - x j) := by
    unfold ip
    rw [← Finset.sum_sub_distrib]
    simp only [← mul_sub]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hb : -(∑ j ∈ univ.erase i, ν j * (x' j - x j)) ≤
      (s * ν i) * ∑ j ∈ univ.erase i, |x' j - x j| := by
    rw [Finset.mul_sum]
    calc -(∑ j ∈ univ.erase i, ν j * (x' j - x j))
        ≤ |∑ j ∈ univ.erase i, ν j * (x' j - x j)| := neg_le_abs _
      _ ≤ ∑ j ∈ univ.erase i, |ν j * (x' j - x j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := Finset.sum_le_sum fun j _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hdom j) (abs_nonneg _)
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have key : (s * ν i) * (s * (x' i - x i)) ≤
      (s * ν i) * ∑ j ∈ univ.erase i, |x' j - x j| := by
    have e : (s * ν i) * (s * (x' i - x i)) = ν i * (x' i - x i) := by
      linear_combination (ν i * (x' i - x i)) * hss
    rw [e]
    linarith
  exact le_of_mul_le_mul_left key ha

/-- **Lipschitz estimate within a class**: two frontier points whose supporting functionals have
their dominant coordinate at `i` with the same sign satisfy
`|x i − x' i| ≤ Σ_{j ≠ i} |x j − x' j|`. -/
theorem coord_close {S : Set (ι → ℝ)} {x x' ν ν' : ι → ℝ} (hx : x ∈ closure S)
    (hx' : x' ∈ closure S) (hν : ∀ y ∈ closure S, ip ν y ≤ ip ν x)
    (hν' : ∀ y ∈ closure S, ip ν' y ≤ ip ν' x') (i : ι) (s : ℝ) (hs : s = 1 ∨ s = -1)
    (ha : 0 < s * ν i) (hdom : ∀ j, |ν j| ≤ s * ν i) (ha' : 0 < s * ν' i)
    (hdom' : ∀ j, |ν' j| ≤ s * ν' i) :
    |x i - x' i| ≤ ∑ j ∈ univ.erase i, |x j - x' j| := by
  have h1 := half_close hν hx' i s hs ha hdom
  have h2 := half_close hν' hx i s hs ha' hdom'
  have e : ∑ j ∈ univ.erase i, |x' j - x j| = ∑ j ∈ univ.erase i, |x j - x' j| :=
    Finset.sum_congr rfl fun j _ => abs_sub_comm _ _
  rw [e] at h1
  rw [abs_le]
  rcases hs with rfl | rfl
  · constructor <;> linarith
  · constructor <;> linarith

/-- The unit cell `w + [0,1)^ι` meets `frontier S`. -/
def CellMeets (S : Set (ι → ℝ)) (w : ι → ℤ) : Prop :=
  ∃ x ∈ frontier S, ∀ j, (w j : ℝ) ≤ x j ∧ x j < w j + 1

/-- The cell meets `frontier S` at a point with a supporting functional of class `(i, s)`. -/
def CellClass (S : Set (ι → ℝ)) (i : ι) (s : ℝ) (w : ι → ℤ) : Prop :=
  ∃ x ∈ frontier S, (∀ j, (w j : ℝ) ≤ x j ∧ x j < w j + 1) ∧
    ∃ ν : ι → ℝ, (∀ y ∈ closure S, ip ν y ≤ ip ν x) ∧ 0 < s * ν i ∧ ∀ j, |ν j| ≤ s * ν i

lemma cellClass_close {S : Set (ι → ℝ)} {i : ι} {s : ℝ} (hs : s = 1 ∨ s = -1)
    {w w' : ι → ℤ} (hw : CellClass S i s w) (hw' : CellClass S i s w')
    (hb : ∀ j, j ≠ i → w j = w' j) :
    |w i - w' i| ≤ (Fintype.card ι : ℤ) + 1 := by
  obtain ⟨x, hx, hcx, ν, hν, ha, hd⟩ := hw
  obtain ⟨x', hx', hcx', ν', hν', ha', hd'⟩ := hw'
  have hc := coord_close (frontier_subset_closure hx) (frontier_subset_closure hx') hν hν' i s hs
    ha hd ha' hd'
  have hsum : ∑ j ∈ univ.erase i, |x j - x' j| ≤ (Fintype.card ι : ℝ) := by
    have h1 : ∑ j ∈ univ.erase i, |x j - x' j| ≤ (univ.erase i).card • (1 : ℝ) := by
      apply Finset.sum_le_card_nsmul
      intro j hj
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      have e : (w j : ℝ) = w' j := by rw [hb j hji]
      obtain ⟨a1, a2⟩ := hcx j
      obtain ⟨b1, b2⟩ := hcx' j
      rw [abs_le]; constructor <;> linarith
    rw [nsmul_eq_mul, mul_one] at h1
    have h2 : ((univ.erase i).card : ℝ) ≤ Fintype.card ι := by
      exact_mod_cast (Finset.card_erase_le).trans (le_of_eq Finset.card_univ)
    linarith
  have key : |((w i - w' i : ℤ) : ℝ)| ≤ (Fintype.card ι : ℝ) + 1 := by
    obtain ⟨a1, a2⟩ := hcx i
    obtain ⟨b1, b2⟩ := hcx' i
    rw [abs_le] at hc ⊢
    push_cast
    constructor <;> linarith [hc.1, hc.2]
  rw [← Int.cast_abs] at key
  exact_mod_cast key

/-- **Boundary cells of a convex set.** For convex `S ⊆ [-N, N]^ι`, the unit lattice cells meeting
`frontier S` are finitely many, at most `2n (2n+3) (2⌈N⌉ + 2)^(n-1)`, uniformly in `S`. -/
theorem card_cellMeets_le {S : Set (ι → ℝ)} (hS : Convex ℝ S) {N : ℝ}
    (hN : ∀ x ∈ S, ∀ i, |x i| ≤ N) :
    {w : ι → ℤ | CellMeets S w}.Finite ∧
    {w : ι → ℤ | CellMeets S w}.ncard ≤
      2 * Fintype.card ι * (2 * Fintype.card ι + 3) * (2 * ⌈N⌉₊ + 2) ^ (Fintype.card ι - 1) := by
  classical
  set n := Fintype.card ι with hn
  set M : ℕ := ⌈N⌉₊ with hM
  have hcl : ∀ x ∈ closure S, ∀ i, |x i| ≤ N := by
    intro x hx i
    have hc : IsClosed {y : ι → ℝ | |y i| ≤ N} :=
      isClosed_le ((continuous_apply i).abs) continuous_const
    exact hc.closure_subset_iff.2 (fun y hy => hN y hy i) hx
  have hNM : N ≤ (M : ℝ) := Nat.le_ceil N
  let B : Finset (ι → ℤ) := Fintype.piFinset fun _ => Icc (-(M : ℤ) - 1) M
  have hsub : ∀ w, CellMeets S w → w ∈ B := by
    rintro w ⟨x, hx, hc⟩
    rw [Fintype.mem_piFinset]
    intro j
    have h1 := hcl x (frontier_subset_closure hx) j
    rw [abs_le] at h1
    obtain ⟨a1, a2⟩ := hc j
    rw [Finset.mem_Icc]
    constructor
    · have : ((-(M : ℤ) - 1 : ℤ) : ℝ) < (w j : ℝ) := by push_cast; linarith
      exact_mod_cast this.le
    · have : (w j : ℝ) ≤ ((M : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
  let W := B.filter (CellMeets S)
  have hset : {w | CellMeets S w} = (W : Set (ι → ℤ)) :=
    Set.ext fun w => ⟨fun h => Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hsub w h, h⟩),
      fun h => (Finset.mem_filter.1 (Finset.mem_coe.1 h)).2⟩
  refine ⟨hset ▸ W.finite_toSet, ?_⟩
  rw [hset, Set.ncard_coe_finset]
  let P : Finset (ι × ℝ) := univ ×ˢ {1, -1}
  have hcover : W ⊆ P.biUnion fun p => W.filter (CellClass S p.1 p.2) := by
    intro w hw
    obtain ⟨x, hx, hc⟩ := (Finset.mem_filter.1 hw).2
    obtain ⟨ν, hν0, hν⟩ := exists_support hS hx
    obtain ⟨j0, hj0⟩ : ∃ j, ν j ≠ 0 := by
      by_contra h
      push_neg at h
      exact hν0 (funext h)
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image univ (fun j => |ν j|) ⟨j0, mem_univ _⟩
    have hpos : 0 < |ν i| := lt_of_lt_of_le (abs_pos.2 hj0) (hi j0 (mem_univ _))
    obtain ⟨s, hs, hsabs⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ s * ν i = |ν i| := by
      rcases le_or_gt 0 (ν i) with h | h
      · exact ⟨1, Or.inl rfl, by rw [one_mul, abs_of_nonneg h]⟩
      · exact ⟨-1, Or.inr rfl, by rw [abs_of_neg h]; ring⟩
    rw [Finset.mem_biUnion]
    refine ⟨(i, s), ?_, ?_⟩
    · rw [Finset.mem_product]
      refine ⟨mem_univ _, ?_⟩
      rcases hs with rfl | rfl <;> simp
    · rw [Finset.mem_filter]
      refine ⟨hw, x, hx, hc, ν, hν, ?_, ?_⟩
      · rw [hsabs]; exact hpos
      · intro j; rw [hsabs]; exact hi j (mem_univ _)
  have hclass : ∀ p ∈ P,
      (W.filter (CellClass S p.1 p.2)).card ≤ (2 * n + 3) * (2 * M + 2) ^ (n - 1) := by
    rintro ⟨i, s⟩ hp
    have hs : s = 1 ∨ s = -1 := by
      have := (Finset.mem_product.1 hp).2
      simpa using this
    let C := W.filter (CellClass S i s)
    let f : (ι → ℤ) → (ι → ℤ) := fun w => Function.update w i 0
    let T : Finset (ι → ℤ) :=
      Fintype.piFinset fun j => if j = i then ({0} : Finset ℤ) else Icc (-(M : ℤ) - 1) M
    have hf : ∀ w ∈ C, f w ∈ T := by
      intro w hw
      have hwB : w ∈ B := (Finset.mem_filter.1 (Finset.mem_filter.1 hw).1).1
      rw [Fintype.mem_piFinset] at hwB ⊢
      intro j
      by_cases hj : j = i
      · subst hj; simp [f]
      · simp only [f, Function.update_of_ne hj, if_neg hj]; exact hwB j
    have hbase : ∀ w w', f w = f w' → ∀ j, j ≠ i → w j = w' j := by
      intro w w' h j hj
      have := congrFun h j
      simpa [f, Function.update_of_ne hj] using this
    have hfib : ∀ b ∈ T, (C.filter fun w => f w = b).card ≤ 2 * n + 3 := by
      intro b _
      rcases (C.filter fun w => f w = b).eq_empty_or_nonempty with h | ⟨w0, hw0⟩
      · rw [h]; simp
      · have hw0' := Finset.mem_filter.1 hw0
        have hcl0 : CellClass S i s w0 := (Finset.mem_filter.1 hw0'.1).2
        calc (C.filter fun w => f w = b).card
            ≤ (Icc (w0 i - ((n : ℤ) + 1)) (w0 i + ((n : ℤ) + 1))).card := by
              refine Finset.card_le_card_of_injOn (fun w => w i) ?_ ?_
              · intro w hw
                have hw' := Finset.mem_filter.1 (Finset.mem_coe.1 hw)
                have hclw : CellClass S i s w := (Finset.mem_filter.1 hw'.1).2
                have hcl := cellClass_close hs hclw hcl0
                  (hbase w w0 (hw'.2.trans hw0'.2.symm))
                rw [abs_le] at hcl
                rw [Finset.mem_coe, Finset.mem_Icc]
                constructor <;> linarith [hcl.1, hcl.2]
              · intro w hw w' hw' he
                have h1 := Finset.mem_filter.1 (Finset.mem_coe.1 hw)
                have h2 := Finset.mem_filter.1 (Finset.mem_coe.1 hw')
                funext j
                by_cases hj : j = i
                · subst hj; exact he
                · exact hbase w w' (h1.2.trans h2.2.symm) j hj
          _ = 2 * n + 3 := by rw [Int.card_Icc]; omega
    have hT : T.card = (2 * M + 2) ^ (n - 1) := by
      rw [Fintype.card_piFinset]
      have hc : ∀ j, (if j = i then ({0} : Finset ℤ) else Icc (-(M : ℤ) - 1) M).card =
          if j = i then 1 else 2 * M + 2 := by
        intro j
        split_ifs
        · simp
        · rw [Int.card_Icc]; omega
      simp_rw [hc]
      rw [← Finset.mul_prod_erase univ _ (mem_univ i), if_pos rfl, one_mul,
        Finset.prod_congr rfl (fun j hj => if_neg (Finset.ne_of_mem_erase hj)),
        Finset.prod_const, Finset.card_erase_of_mem (mem_univ _), Finset.card_univ]
    have := Finset.card_le_mul_card_image_of_maps_to hf (2 * n + 3) hfib
    rw [hT] at this
    exact this
  have hP : P.card = n * 2 := by
    rw [Finset.card_product, Finset.card_univ, Finset.card_pair (by norm_num : (1 : ℝ) ≠ -1)]
  calc W.card ≤ (P.biUnion fun p => W.filter (CellClass S p.1 p.2)).card :=
        Finset.card_le_card hcover
    _ ≤ ∑ p ∈ P, (W.filter (CellClass S p.1 p.2)).card := Finset.card_biUnion_le
    _ ≤ P.card • ((2 * n + 3) * (2 * M + 2) ^ (n - 1)) := Finset.sum_le_card_nsmul _ _ _ hclass
    _ = 2 * n * (2 * n + 3) * (2 * M + 2) ^ (n - 1) := by rw [smul_eq_mul, hP]; ring

/-- **Davenport-type count for convex sets.** For convex `S ⊆ [-N, N]^ι`,
`|#(S ∩ ℤ^ι) − vol S| ≤ 2n (2n+3) (2⌈N⌉ + 2)^(n-1)`. -/
theorem abs_ncard_int_sub_volume_le {S : Set (ι → ℝ)} (hS : Convex ℝ S) {N : ℝ}
    (hN : ∀ x ∈ S, ∀ i, |x i| ≤ N) :
    |(({v : ι → ℤ | (fun i => (v i : ℝ)) ∈ S}.ncard : ℕ) : ℝ) - MeasureTheory.volume.real S| ≤
      ((2 * Fintype.card ι * (2 * Fintype.card ι + 3) * (2 * ⌈N⌉₊ + 2) ^ (Fintype.card ι - 1) :
        ℕ) : ℝ) := by
  classical
  let L : Submodule ℤ (ι → ℝ) := Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι))
  have memL : ∀ y : ι → ℝ, y ∈ (L : Set (ι → ℝ)) ↔ ∀ i, ∃ m : ℤ, (m : ℝ) = y i := by
    intro y
    rw [SetLike.mem_coe, (Pi.basisFun ℝ ι).mem_span_iff_repr_mem ℤ y]
    simp
  let F : Set (ι → ℝ) := Set.univ.pi fun _ => Set.Ico (0 : ℝ) 1
  have hF₀ : (0 : ι → ℝ) ∈ F := by simp [F]
  have hFpc : IsPreconnected F := (convex_pi fun _ _ => convex_Ico (0 : ℝ) 1).isPreconnected
  have hFb : Bornology.IsBounded F :=
    (Metric.isBounded_Icc (0 : ι → ℝ) 1).subset fun y hy =>
      ⟨fun j => (hy j (Set.mem_univ j)).1, fun j => (hy j (Set.mem_univ j)).2.le⟩
  have hFm : MeasurableSet F := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have floor_eq : ∀ (r : ℝ) (m : ℤ), 0 ≤ r - m → r - m < 1 → m = ⌊r⌋ := by
    intro r m h1 h2
    rw [eq_comm, Int.floor_eq_iff]
    constructor <;> linarith
  have hFu : ∀ x : ι → ℝ, ∀ w₁ ∈ (L : Set (ι → ℝ)), ∀ w₂ ∈ (L : Set (ι → ℝ)),
      x - w₁ ∈ F → x - w₂ ∈ F → w₁ = w₂ := by
    intro x w₁ h₁ w₂ h₂ hx₁ hx₂
    funext j
    obtain ⟨m1, hm1⟩ := (memL w₁).1 h₁ j
    obtain ⟨m2, hm2⟩ := (memL w₂).1 h₂ j
    have a := hx₁ j (Set.mem_univ j)
    have b := hx₂ j (Set.mem_univ j)
    simp only [Pi.sub_apply, Set.mem_Ico] at a b
    rw [← hm1] at a
    rw [← hm2] at b
    rw [← hm1, ← hm2, floor_eq (x j) m1 a.1 a.2, floor_eq (x j) m2 b.1 b.2]
  have hFe : ∀ x : ι → ℝ, ∃ w ∈ (L : Set (ι → ℝ)), x - w ∈ F := by
    intro x
    refine ⟨fun j => (⌊x j⌋ : ℝ), (memL _).2 fun j => ⟨⌊x j⌋, rfl⟩, fun j _ => ?_⟩
    simp only [Pi.sub_apply, Set.mem_Ico]
    constructor
    · linarith [Int.floor_le (x j)]
    · linarith [Int.lt_floor_add_one (x j)]
  have hXb : Bornology.IsBounded S :=
    (Metric.isBounded_Icc (fun _ : ι => -N) (fun _ => N)).subset fun y hy =>
      ⟨fun j => (abs_le.1 (hN y hy j)).1, fun j => (abs_le.1 (hN y hy j)).2⟩
  have hkey := TauCeti.abs_ncard_inter_mul_sub_measureReal_le (L := L)
    (μ := MeasureTheory.volume) hF₀ hFpc hFb hFm hFu hFe hXb
  have hvolF : MeasureTheory.volume.real F = 1 := by
    simp [F, MeasureTheory.measureReal_def, Real.volume_pi_Ico]
  rw [hvolF, mul_one, mul_one] at hkey
  let cst : (ι → ℤ) → (ι → ℝ) := fun v i => (v i : ℝ)
  have hinj : Function.Injective cst := fun v v' h => by
    funext i
    have e := congrFun h i
    simp only [cst] at e
    exact_mod_cast e
  have hcnt : S ∩ (L : Set (ι → ℝ)) = cst '' {v | cst v ∈ S} := by
    ext y
    constructor
    · rintro ⟨hy, hyL⟩
      refine ⟨fun i => ((memL y).1 hyL i).choose, ?_, ?_⟩
      · have : cst (fun i => ((memL y).1 hyL i).choose) = y :=
          funext fun i => ((memL y).1 hyL i).choose_spec
        show cst _ ∈ S
        rw [this]; exact hy
      · exact funext fun i => ((memL y).1 hyL i).choose_spec
    · rintro ⟨v, hv, rfl⟩
      exact ⟨hv, (memL _).2 fun i => ⟨v i, rfl⟩⟩
  have hbd : (frontier S + -F) ∩ (L : Set (ι → ℝ)) ⊆ cst '' {w | CellMeets S w} := by
    rintro y ⟨⟨x, hx, z, hz, rfl⟩, hyL⟩
    have hz' : -z ∈ F := by simpa using hz
    refine ⟨fun i => ((memL _).1 hyL i).choose, ⟨x, hx, fun j => ?_⟩, ?_⟩
    · have e := ((memL _).1 hyL j).choose_spec
      have a := hz' j (Set.mem_univ j)
      simp only [Pi.neg_apply, Set.mem_Ico] at a
      simp only [Pi.add_apply] at e
      constructor <;> linarith [a.1, a.2]
    · exact funext fun i => ((memL _).1 hyL i).choose_spec
  obtain ⟨hfin, hcard⟩ := card_cellMeets_le hS hN
  have h1 : ((frontier S + -F) ∩ (L : Set (ι → ℝ))).ncard ≤ {w | CellMeets S w}.ncard := by
    refine (Set.ncard_le_ncard hbd (hfin.image cst)).trans ?_
    rw [Set.ncard_image_of_injective _ hinj]
  rw [hcnt, Set.ncard_image_of_injective _ hinj] at hkey
  refine hkey.trans ?_
  exact_mod_cast h1.trans hcard


/-- **Coset version.** For convex `S ⊆ [-N, N]^ι`, `m ≥ 1` and `r` with `|r i| ≤ R`,
`|#{v ∈ ℤ^ι ∩ S : v ≡ r (mod m)} − vol S / m^n| ≤ 2n (2n+3) (2⌈(N+R)/m⌉ + 2)^(n-1)`. -/
theorem abs_ncard_coset_sub_volume_le {S : Set (ι → ℝ)} (hS : Convex ℝ S) {N : ℝ}
    (hN : ∀ x ∈ S, ∀ i, |x i| ≤ N) (m : ℕ) (hm : 0 < m) (r : ι → ℤ) {R : ℝ}
    (hR : ∀ i, |(r i : ℝ)| ≤ R) :
    |(({v : ι → ℤ | (fun i => (v i : ℝ)) ∈ S ∧ ∀ i, (m : ℤ) ∣ v i - r i}.ncard : ℕ) : ℝ) -
        MeasureTheory.volume.real S / (m : ℝ) ^ Fintype.card ι| ≤
      ((2 * Fintype.card ι * (2 * Fintype.card ι + 3) *
        (2 * ⌈(N + R) / m⌉₊ + 2) ^ (Fintype.card ι - 1) : ℕ) : ℝ) := by
  classical
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  let g : (ι → ℝ) → (ι → ℝ) := fun y i => (r i : ℝ) + m * y i
  let S' : Set (ι → ℝ) := g ⁻¹' S
  have hS' : Convex ℝ S' := by
    intro x hx y hy a b ha hb hab
    show g (a • x + b • y) ∈ S
    have e : g (a • x + b • y) = a • g x + b • g y := by
      funext i
      simp only [g, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (-(r i : ℝ)) * hab
    rw [e]
    exact hS hx hy ha hb hab
  have hN' : ∀ y ∈ S', ∀ i, |y i| ≤ (N + R) / m := by
    intro y hy i
    have h1 : |(r i : ℝ) + m * y i| ≤ N := hN _ hy i
    have h2 := hR i
    rw [le_div_iff₀ hm']
    have e1 : |y i| * m = |(m : ℝ) * y i| := by rw [abs_mul, abs_of_pos hm', mul_comm]
    have e2 : (m : ℝ) * y i = ((r i : ℝ) + m * y i) - r i := by ring
    rw [e1, e2]
    calc |((r i : ℝ) + m * y i) - r i| ≤ |(r i : ℝ) + m * y i| + |(r i : ℝ)| := abs_sub _ _
      _ ≤ N + R := add_le_add h1 h2
  have hkey := abs_ncard_int_sub_volume_le hS' hN'
  have hpre : S' = (fun y : ι → ℝ => (m : ℝ) • y) ⁻¹'
      ((fun z => (fun i => (r i : ℝ)) + z) ⁻¹' S) := rfl
  have hvol : MeasureTheory.volume.real S' =
      MeasureTheory.volume.real S / (m : ℝ) ^ Fintype.card ι := by
    rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def, hpre,
      MeasureTheory.Measure.addHaar_preimage_smul MeasureTheory.volume hm'.ne',
      MeasureTheory.measure_preimage_add, Module.finrank_fintype_fun_eq_card,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (by positivity),
      div_eq_inv_mul]
  let h : (ι → ℤ) → (ι → ℤ) := fun u i => r i + m * u i
  have hinj : Function.Injective h := by
    intro u u' e
    funext i
    have := congrFun e i
    simp only [h] at this
    have hmz : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
    exact mul_left_cancel₀ hmz (by linarith)
  have hset : {v : ι → ℤ | (fun i => (v i : ℝ)) ∈ S ∧ ∀ i, (m : ℤ) ∣ v i - r i} =
      h '' {u : ι → ℤ | (fun i => (u i : ℝ)) ∈ S'} := by
    ext v
    constructor
    · rintro ⟨hv, hd⟩
      choose u hu using hd
      have hvu : ∀ i, v i = r i + m * u i := fun i => by linarith [hu i]
      refine ⟨u, ?_, funext fun i => (hvu i).symm⟩
      show g (fun i => (u i : ℝ)) ∈ S
      have e : g (fun i => (u i : ℝ)) = fun i => (v i : ℝ) := by
        funext i
        simp only [g]
        rw [hvu i]
        push_cast
        ring
      rw [e]
      exact hv
    · rintro ⟨u, hu, rfl⟩
      refine ⟨?_, fun i => ⟨u i, by simp only [h]; ring⟩⟩
      have e : (fun i => ((h u i : ℤ) : ℝ)) = g (fun i => (u i : ℝ)) := by
        funext i
        simp only [h, g]
        push_cast
        ring
      rw [e]
      exact hu
  rw [hset, Set.ncard_image_of_injective _ hinj, ← hvol]
  exact hkey

open Classical in
/-- **Periodic version.** Let `A ⊆ ℤ^ι` be periodic modulo `m ≥ 1` and let `ρ` be the number of
its residues in `[0, m)^ι`. For convex `S ⊆ [-N, N]^ι`, counting in the box `[-⌊N⌋, ⌊N⌋]^ι`,
`|#{v ∈ S : A v} − ρ · vol S / m^n| ≤ ρ · 2n (2n+3) (2⌈(N+m)/m⌉ + 2)^(n-1)`. -/
theorem abs_card_periodic_sub_volume_le {S : Set (ι → ℝ)} (hS : Convex ℝ S) {N : ℝ}
    (hN : ∀ x ∈ S, ∀ i, |x i| ≤ N) (m : ℕ) (hm : 0 < m) (A : (ι → ℤ) → Prop)
    (hA : ∀ x y : ι → ℤ, (∀ i, x i ≡ y i [ZMOD m]) → (A x ↔ A y)) :
    |((((Fintype.piFinset fun _ : ι => Icc (-⌊N⌋) ⌊N⌋).filter
          fun v => (fun i => (v i : ℝ)) ∈ S ∧ A v).card : ℕ) : ℝ) -
        (((Fintype.piFinset fun _ : ι => Ico (0 : ℤ) m).filter A).card : ℝ) *
          (MeasureTheory.volume.real S / (m : ℝ) ^ Fintype.card ι)| ≤
      (((Fintype.piFinset fun _ : ι => Ico (0 : ℤ) m).filter A).card : ℝ) *
      ((2 * Fintype.card ι * (2 * Fintype.card ι + 3) *
        (2 * ⌈(N + m) / m⌉₊ + 2) ^ (Fintype.card ι - 1) : ℕ) : ℝ) := by
  set B : Finset (ι → ℤ) := Fintype.piFinset fun _ : ι => Icc (-⌊N⌋) ⌊N⌋ with hB
  set Rs : Finset (ι → ℤ) := (Fintype.piFinset fun _ : ι => Ico (0 : ℤ) m).filter A with hRs
  set E : ℕ := 2 * Fintype.card ι * (2 * Fintype.card ι + 3) *
    (2 * ⌈(N + m) / m⌉₊ + 2) ^ (Fintype.card ι - 1)
  have hmz : (0 : ℤ) < m := by exact_mod_cast hm
  -- integer points of `S` lie in the box
  have hinB : ∀ v : ι → ℤ, (fun i => (v i : ℝ)) ∈ S → v ∈ B := by
    intro v hv
    rw [hB, Fintype.mem_piFinset]
    intro i
    have h := hN _ hv i
    rw [abs_le] at h
    rw [Finset.mem_Icc]
    constructor
    · have : (-(N : ℝ)) ≤ (v i : ℝ) := h.1
      have h2 : -⌊N⌋ ≤ v i := by
        rw [neg_le]
        apply Int.le_floor.2
        push_cast
        linarith
      exact h2
    · exact Int.le_floor.2 h.2
  -- the coset of `r`, as a finset of the box
  let cos : (ι → ℤ) → Finset (ι → ℤ) := fun r =>
    B.filter fun v => (fun i => (v i : ℝ)) ∈ S ∧ ∀ i, (m : ℤ) ∣ v i - r i
  have hcos : ∀ r, ((cos r).card : ℝ) =
      (({v : ι → ℤ | (fun i => (v i : ℝ)) ∈ S ∧ ∀ i, (m : ℤ) ∣ v i - r i}.ncard : ℕ) : ℝ) := by
    intro r
    congr 1
    rw [← Set.ncard_coe_finset]
    congr 1
    ext v
    simp only [cos, Finset.coe_filter, Set.mem_setOf_eq]
    exact ⟨fun h => h.2, fun h => ⟨hinB v h.1, h⟩⟩
  have hres : ∀ v : ι → ℤ, ∃ r ∈ (Fintype.piFinset fun _ : ι => Ico (0 : ℤ) m),
      ∀ i, (m : ℤ) ∣ v i - r i := by
    intro v
    refine ⟨fun i => v i % m, ?_, fun i => ?_⟩
    · rw [Fintype.mem_piFinset]
      intro i
      exact Finset.mem_Ico.2 ⟨Int.emod_nonneg _ hmz.ne', Int.emod_lt_of_pos _ hmz⟩
    · exact ⟨v i / m, by show v i - v i % (m : ℤ) = (m : ℤ) * (v i / m); rw [Int.emod_def]; ring⟩
  have hunion : B.filter (fun v => (fun i => (v i : ℝ)) ∈ S ∧ A v) = Rs.biUnion cos := by
    ext v
    simp only [hRs, Finset.mem_filter, Finset.mem_biUnion, cos]
    constructor
    · rintro ⟨hvB, hvS, hvA⟩
      obtain ⟨r, hr, hd⟩ := hres v
      exact ⟨r, ⟨hr, (hA v r fun i => (Int.modEq_iff_dvd.2 (hd i)).symm).1 hvA⟩, hvB, hvS, hd⟩
    · rintro ⟨r, ⟨hr, hrA⟩, hvB, hvS, hd⟩
      exact ⟨hvB, hvS, (hA v r fun i => (Int.modEq_iff_dvd.2 (hd i)).symm).2 hrA⟩
  have hdisj : (Rs : Set (ι → ℤ)).PairwiseDisjoint cos := by
    intro r hr r' hr' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv hv'
    apply hne
    have hr1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hr)).1
    have hr2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hr')).1
    rw [Fintype.mem_piFinset] at hr1 hr2
    funext i
    have d1 := (Finset.mem_filter.1 hv).2.2 i
    have d2 := (Finset.mem_filter.1 hv').2.2 i
    have hc : r i ≡ r' i [ZMOD m] :=
      (Int.modEq_iff_dvd.2 d1).trans (Int.modEq_iff_dvd.2 d2).symm
    obtain ⟨a1, a2⟩ := Finset.mem_Ico.1 (hr1 i)
    obtain ⟨b1, b2⟩ := Finset.mem_Ico.1 (hr2 i)
    unfold Int.ModEq at hc
    rwa [Int.emod_eq_of_lt a1 a2, Int.emod_eq_of_lt b1 b2] at hc
  rw [hunion, Finset.card_biUnion hdisj]
  push_cast
  set V : ℝ := MeasureTheory.volume.real S / (m : ℝ) ^ Fintype.card ι
  calc |∑ r ∈ Rs, ((cos r).card : ℝ) - (Rs.card : ℝ) * V|
      = |∑ r ∈ Rs, (((cos r).card : ℝ) - V)| := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ r ∈ Rs, |((cos r).card : ℝ) - V| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ Rs, (E : ℝ) := by
        refine Finset.sum_le_sum fun r hr => ?_
        have hr1 := (Finset.mem_filter.1 hr).1
        rw [Fintype.mem_piFinset] at hr1
        rw [hcos r]
        have hb : ∀ i, |(r i : ℝ)| ≤ (m : ℝ) := by
          intro i
          obtain ⟨a1, a2⟩ := Finset.mem_Ico.1 (hr1 i)
          have a1' : (0 : ℝ) ≤ r i := by exact_mod_cast a1
          have a2' : (r i : ℝ) ≤ m := by exact_mod_cast a2.le
          rw [abs_of_nonneg a1']
          exact a2'
        exact abs_ncard_coset_sub_volume_le hS hN m hm r hb
    _ = (Rs.card : ℝ) * (E : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]

end ManinKP.Kai
