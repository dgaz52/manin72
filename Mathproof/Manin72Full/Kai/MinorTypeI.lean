module

public import Mathlib

@[expose] public section

/-! # K3 (KaiCor92U2 campaign): Type I exponential sums over lattice points in convex sets

Piece (b) of the Mitsui minor-arc bound, in coordinates. Everything here is unconditional.

* `eK t = exp(2πit)`, `distZ α = ‖α‖` (distance to the nearest integer), `ph θ v = ⟨θ, v⟩`.
* `norm_sum_range_eK_le`: the geometric series bound `|Σ_{k<L} e(c + kα)| ≤ 1/(2‖α‖)`.
* `norm_sum_ordConn_eK_le_cap`: the same over any finite order-connected `F ⊆ ℤ`, capped by `#F`.
* `norm_sum_eK_le_of_lineConvex`: for `B ⊆ [−R, R]^n` whose lines in direction `i` are intervals,
  `|Σ_{v∈B} e(⟨θ, v⟩)| ≤ (2R+1)^{n−1} · min(2R+1, 1/(2‖θ_i‖))`.
* `norm_sum_convex_eK_le`: the case `B = ℤ^n ∩ [−R, R]^n ∩ S`, `S ⊆ ℝ^n` convex (Mitsui/Kai's
  `Ω = a ∩ S` in a `ℤ`-basis of `a`).
* `ph_mulVec`: a sublattice `M ℤ^n` (e.g. `d·a` inside `a`, `M` the matrix of multiplication by
  `d` in the basis `β`) turns the phase `θ` into the dual phase `Mᵀθ`; with this, a Type I sum over
  `d·a ∩ S` is the sum above for the vector `Mᵀθ` over the convex set `M⁻¹S`.
-/

namespace ManinKP.Kai

open Complex Finset

/-- `e(t) = exp(2πit)`. -/
noncomputable def eK (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * t * Complex.I)

lemma eK_add (s t : ℝ) : eK (s + t) = eK s * eK t := by
  unfold eK; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma norm_eK (t : ℝ) : ‖eK t‖ = 1 := by
  unfold eK
  have : (2 * (Real.pi : ℂ) * (t : ℂ) * I) = ((2 * Real.pi * t : ℝ) : ℂ) * I := by push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

lemma eK_zero : eK 0 = 1 := by simp [eK]

lemma eK_int (k : ℤ) : eK k = 1 := by
  unfold eK
  have : (2 * (Real.pi : ℂ) * ((k : ℝ) : ℂ) * I) = k * (2 * Real.pi * I) := by push_cast; ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

lemma eK_sub_int (t : ℝ) (k : ℤ) : eK (t - k) = eK t := by
  rw [sub_eq_add_neg, eK_add, ← Int.cast_neg, eK_int, mul_one]

lemma eK_nat_mul (n : ℕ) (t : ℝ) : eK (n * t) = eK t ^ n := by
  induction n with
  | zero => simp [eK]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, eK_add, ih, pow_succ]

lemma conj_eK (t : ℝ) : (starRingEnd ℂ) (eK t) = eK (-t) := by
  unfold eK
  rw [← Complex.exp_conj]; congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]; push_cast; ring

/-- `‖α‖`: distance from `α` to the nearest integer. -/
noncomputable def distZ (α : ℝ) : ℝ := |α - round α|

lemma distZ_nonneg (α : ℝ) : 0 ≤ distZ α := abs_nonneg _

lemma distZ_le_half (α : ℝ) : distZ α ≤ 1 / 2 := abs_sub_round α

/-- The chord bound `|e(α) − 1| = 2|sin πα| ≥ 4‖α‖`. -/
lemma four_distZ_le_norm_eK_sub_one (α : ℝ) : 4 * distZ α ≤ ‖eK α - 1‖ := by
  have h1 : eK α = eK (α - round α) := (eK_sub_int α (round α)).symm
  have ht : |α - round α| ≤ 1 / 2 := abs_sub_round α
  set t := α - round α with ht_def
  have hform : eK t = Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ)) := by
    unfold eK; congr 1; push_cast; ring
  rw [h1, hform, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]
  have harg : 2 * Real.pi * t / 2 = Real.pi * t := by ring
  rw [harg, abs_mul, abs_two]
  have hsin : Real.sin (Real.pi * |t|) ≤ |Real.sin (Real.pi * t)| := by
    rcases abs_cases t with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; exact le_abs_self _
    · rw [h, mul_neg, Real.sin_neg]; exact neg_le_abs _
  have hjordan : 2 / Real.pi * (Real.pi * |t|) ≤ Real.sin (Real.pi * |t|) :=
    Real.mul_le_sin (by positivity) (by nlinarith [Real.pi_pos, abs_nonneg t])
  have hsimp : 2 / Real.pi * (Real.pi * |t|) = 2 * |t| := by
    field_simp
  show 4 * |t| ≤ 2 * |Real.sin (Real.pi * t)|
  linarith

/-- **Geometric series bound**: `|Σ_{k<L} e(c + kα)| ≤ 1/(2‖α‖)` when `α ∉ ℤ`. -/
theorem norm_sum_range_eK_le (L : ℕ) (α c : ℝ) (h : 0 < distZ α) :
    ‖∑ k ∈ range L, eK (c + k * α)‖ ≤ 1 / (2 * distZ α) := by
  have hch := four_distZ_le_norm_eK_sub_one α
  have hpos : 0 < ‖eK α - 1‖ := by linarith
  have hz : eK α ≠ 1 := by
    intro h1; rw [h1, sub_self, norm_zero] at hpos; exact lt_irrefl _ hpos
  have hsum : ∑ k ∈ range L, eK (c + k * α) = eK c * ((eK α ^ L - 1) / (eK α - 1)) := by
    rw [← geom_sum_eq hz, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [eK_add, eK_nat_mul]
  rw [hsum, norm_mul, norm_eK, one_mul, norm_div]
  have hnum : ‖eK α ^ L - 1‖ ≤ 2 := by
    calc ‖eK α ^ L - 1‖ ≤ ‖eK α ^ L‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, norm_eK, one_pow, norm_one]; norm_num
  rw [div_le_div_iff₀ hpos (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ 2 * distZ α)]

lemma norm_sum_eK_le_card {α : Type*} (s : Finset α) (f : α → ℝ) :
    ‖∑ x ∈ s, eK (f x)‖ ≤ s.card := by
  refine (norm_sum_le _ _).trans ?_
  simp [norm_eK]

/-- `cap L α = min(L, 1/(2‖α‖))`, read as `L` when `α ∈ ℤ`. -/
noncomputable def cap (L α : ℝ) : ℝ := if 0 < distZ α then min L (1 / (2 * distZ α)) else L

lemma cap_mono {L L' : ℝ} (h : L ≤ L') (α : ℝ) : cap L α ≤ cap L' α := by
  unfold cap; split_ifs
  · exact min_le_min_right _ h
  · exact h

lemma cap_le (L α : ℝ) : cap L α ≤ L := by
  unfold cap; split_ifs
  · exact min_le_left _ _
  · exact le_rfl

lemma cap_le_inv (L α : ℝ) (h : 0 < distZ α) : cap L α ≤ 1 / (2 * distZ α) := by
  unfold cap; rw [if_pos h]; exact min_le_right _ _

/-- A finite set of integers is order-connected. -/
def OrdConnZ (F : Finset ℤ) : Prop := ∀ x ∈ F, ∀ y ∈ F, ∀ z : ℤ, x ≤ z → z ≤ y → z ∈ F

/-- Geometric series bound over an interval of integers, with the trivial cap. -/
theorem norm_sum_ordConn_eK_le_cap (F : Finset ℤ) (hF : OrdConnZ F) (α c : ℝ) :
    ‖∑ k ∈ F, eK (c + k * α)‖ ≤ cap F.card α := by
  unfold cap
  split_ifs with h
  · refine le_min (norm_sum_eK_le_card _ _) ?_
    rcases F.eq_empty_or_nonempty with rfl | hne
    · simp only [sum_empty, norm_zero]; positivity
    set m := F.min' hne
    set M := F.max' hne
    have hFeq : F = (range (M - m + 1).toNat).image (fun k : ℕ => m + (k : ℤ)) := by
      ext z; simp only [mem_image, mem_range]; constructor
      · intro hz
        have h1 := F.min'_le z hz
        have h2 := F.le_max' z hz
        exact ⟨(z - m).toNat, by omega, by omega⟩
      · rintro ⟨k, hk, rfl⟩
        exact hF m (F.min'_mem hne) M (F.max'_mem hne) _ (by omega) (by omega)
    rw [hFeq, sum_image (by intro a _ b _ hab; simpa using hab)]
    have hre : ∀ k : ℕ, eK (c + (((m + (k : ℤ)) : ℤ) : ℝ) * α) =
        eK (c + (m : ℝ) * α + (k : ℝ) * α) := by
      intro k; congr 1; push_cast; ring
    simp only [hre]
    exact norm_sum_range_eK_le _ α _ h
  · exact norm_sum_eK_le_card _ _

/-! ## Lattice points: the line-convex bound -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The linear phase `⟨θ, v⟩` of a lattice point. -/
noncomputable def ph (θ : ι → ℝ) (v : ι → ℤ) : ℝ := ∑ j, θ j * (v j : ℝ)

lemma ph_update (θ : ι → ℝ) (w : ι → ℤ) (i : ι) (k : ℤ) :
    ph θ (Function.update w i k) = ph θ w + θ i * ((k : ℝ) - w i) := by
  unfold ph
  have : ∑ j, θ j * ((Function.update w i k j : ℤ) : ℝ) =
      ∑ j, (θ j * (w j : ℝ) + if j = i then θ i * ((k : ℝ) - w i) else 0) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = i
    · subst hj; simp only [Function.update_self, if_true]; ring
    · simp only [Function.update_of_ne hj, hj, if_false, add_zero]
  rw [this, Finset.sum_add_distrib]
  simp

/-- `B` meets every line in direction `i` in an interval. -/
def LineConvex (B : Finset (ι → ℤ)) (i : ι) : Prop :=
  ∀ v ∈ B, ∀ w ∈ B, (∀ j, j ≠ i → v j = w j) → ∀ k : ℤ, v i ≤ k → k ≤ w i →
    Function.update v i k ∈ B

lemma card_Icc_neg_real (R : ℤ) (hR : 0 ≤ R) : ((Finset.Icc (-R) R).card : ℝ) = 2 * R + 1 := by
  rw [Int.card_Icc]
  have : R + 1 - -R = 2 * R + 1 := by ring
  rw [this]
  have h2 : (((2 * R + 1).toNat : ℕ) : ℝ) = ((2 * R + 1 : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ 2 * R + 1 by omega)
  rw [h2]; push_cast; ring

lemma card_hyperplane_box (i : ι) (R : ℤ) (hR : 0 ≤ R) :
    ((Fintype.piFinset fun j : ι => if j = i then ({0} : Finset ℤ) else Finset.Icc (-R) R).card
      : ℝ) = (2 * R + 1) ^ (Fintype.card ι - 1) := by
  rw [Fintype.card_piFinset]; push_cast
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  rw [if_pos rfl, Finset.card_singleton, Nat.cast_one, mul_one]
  rw [Finset.prod_congr rfl (fun j hj => by rw [if_neg (Finset.ne_of_mem_erase hj)])]
  rw [Finset.prod_congr rfl (fun j _ => card_Icc_neg_real R hR), Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]

/-- **Type I bound over a line-convex set of lattice points.** If `B ⊆ [−R, R]^n` meets every
line in direction `i` in an interval, then
`|Σ_{v∈B} e(⟨θ, v⟩)| ≤ (2R+1)^{n−1} · min(2R+1, 1/(2‖θ_i‖))`. -/
theorem norm_sum_eK_le_of_lineConvex (B : Finset (ι → ℤ)) (i : ι) (hB : LineConvex B i)
    (R : ℤ) (hR : 0 ≤ R) (hbox : ∀ v ∈ B, ∀ j, |v j| ≤ R) (θ : ι → ℝ) :
    ‖∑ v ∈ B, eK (ph θ v)‖ ≤ (2 * R + 1) ^ (Fintype.card ι - 1) * cap (2 * R + 1) (θ i) := by
  set g : (ι → ℤ) → (ι → ℤ) := fun v => Function.update v i 0 with hg
  set T := B.image g
  rw [← Finset.sum_fiberwise_of_maps_to (g := g) (t := T) (fun v hv => mem_image_of_mem g hv)]
  have hfib : ∀ w ∈ T, ‖∑ v ∈ B with g v = w, eK (ph θ v)‖ ≤ cap (2 * R + 1) (θ i) := by
    intro w hw
    have hwi : w i = 0 := by
      obtain ⟨v, _, rfl⟩ := mem_image.mp hw; simp [hg]
    set Fv := B.filter (fun v => g v = w)
    have hrec : ∀ v ∈ Fv, v = Function.update w i (v i) := by
      intro v hv
      have hv' : g v = w := (mem_filter.mp hv).2
      rw [← hv', hg]; simp
    have hinj : Set.InjOn (fun v : ι → ℤ => v i) Fv := by
      intro v1 h1 v2 h2 heq
      rw [hrec v1 h1, hrec v2 h2]; simp only at heq; rw [heq]
    · have hsum : ∑ v ∈ Fv, eK (ph θ v) = ∑ k ∈ Fv.image (fun v => v i), eK (ph θ w + k * θ i) := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun v hv => ?_
        conv_lhs => rw [hrec v hv]
        rw [ph_update, hwi]; congr 1; push_cast; ring
      rw [hsum]
      have hconn : OrdConnZ (Fv.image fun v => v i) := by
        intro x hx y hy z hxz hzy
        obtain ⟨v1, hv1, rfl⟩ := mem_image.mp hx
        obtain ⟨v2, hv2, rfl⟩ := mem_image.mp hy
        have hv1B := (mem_filter.mp hv1).1
        have hv2B := (mem_filter.mp hv2).1
        have hagree : ∀ j, j ≠ i → v1 j = v2 j := by
          intro j hj
          rw [hrec v1 hv1, hrec v2 hv2]; simp [Function.update_of_ne hj]
        have hmem := hB v1 hv1B v2 hv2B hagree z hxz hzy
        refine mem_image.mpr ⟨Function.update v1 i z, mem_filter.mpr ⟨hmem, ?_⟩, by simp⟩
        have hg1 : g v1 = w := (mem_filter.mp hv1).2
        rw [← hg1, hg]; simp
      refine (norm_sum_ordConn_eK_le_cap _ hconn _ _).trans (cap_mono ?_ _)
      have hsub : (Fv.image fun v => v i) ⊆ Finset.Icc (-R) R := by
        intro k hk
        obtain ⟨v, hv, rfl⟩ := mem_image.mp hk
        have := hbox v (mem_filter.mp hv).1 i
        rw [Finset.mem_Icc]; constructor <;> linarith [abs_le.mp this]
      rw [← card_Icc_neg_real R hR]
      exact_mod_cast Finset.card_le_card hsub
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum hfib).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcapnn : 0 ≤ cap (2 * R + 1) (θ i) := by
    unfold cap; split_ifs
    · exact le_min (by have : (0 : ℝ) ≤ R := by exact_mod_cast hR
                       linarith) (by positivity)
    · have : (0 : ℝ) ≤ R := by exact_mod_cast hR
      linarith
  refine mul_le_mul_of_nonneg_right ?_ hcapnn
  have hTsub : T ⊆ Fintype.piFinset fun j : ι =>
      if j = i then ({0} : Finset ℤ) else Finset.Icc (-R) R := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hw
    rw [Fintype.mem_piFinset]; intro j
    by_cases hj : j = i
    · subst hj; simp [hg]
    · rw [if_neg hj]; simp only [hg, Function.update_of_ne hj]
      have := hbox v hv j
      rw [Finset.mem_Icc]; constructor <;> linarith [abs_le.mp this]
  rw [← card_hyperplane_box i R hR]
  exact_mod_cast Finset.card_le_card hTsub

/-- Lattice points of `[−R, R]^n` whose real image lies in `S`. -/
noncomputable def latticeIn (S : Set (ι → ℝ)) (R : ℤ) : Finset (ι → ℤ) := by
  classical
  exact (Fintype.piFinset fun _ : ι => Finset.Icc (-R) R).filter
    fun v => (fun j => (v j : ℝ)) ∈ S

lemma mem_latticeIn {S : Set (ι → ℝ)} {R : ℤ} {v : ι → ℤ} :
    v ∈ latticeIn S R ↔ (∀ j, |v j| ≤ R) ∧ (fun j => (v j : ℝ)) ∈ S := by
  classical
  unfold latticeIn
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  simp only [Finset.mem_Icc, abs_le]

lemma lineConvex_latticeIn {S : Set (ι → ℝ)} (hS : Convex ℝ S) (R : ℤ) (i : ι) :
    LineConvex (latticeIn S R) i := by
  intro v hv w hw hagree k hvk hkw
  rw [mem_latticeIn] at hv hw ⊢
  refine ⟨fun j => ?_, ?_⟩
  · by_cases hj : j = i
    · subst hj; simp only [Function.update_self]
      have h1 := abs_le.mp (hv.1 j); have h2 := abs_le.mp (hw.1 j)
      rw [abs_le]; constructor <;> linarith
    · rw [Function.update_of_ne hj]; exact hv.1 j
  · rcases eq_or_lt_of_le hvk with heq | hlt
    · subst heq; simpa using hv.2
    have hlt' : v i < w i := lt_of_lt_of_le hlt hkw
    have hd : (0 : ℝ) < (w i : ℝ) - v i := by
      have : ((v i : ℤ) : ℝ) < (w i : ℝ) := by exact_mod_cast hlt'
      linarith
    set a : ℝ := ((w i : ℝ) - k) / ((w i : ℝ) - v i)
    set b : ℝ := ((k : ℝ) - v i) / ((w i : ℝ) - v i)
    have ha : 0 ≤ a := div_nonneg (by have : ((k : ℤ) : ℝ) ≤ w i := by exact_mod_cast hkw
                                      linarith) hd.le
    have hb : 0 ≤ b := div_nonneg (by have : ((v i : ℤ) : ℝ) ≤ k := by exact_mod_cast hvk
                                      linarith) hd.le
    have hab : a + b = 1 := by
      simp only [a, b]; field_simp; ring
    have hcomb := hS hv.2 hw.2 ha hb hab
    convert hcomb using 1
    funext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hj : j = i
    · subst hj; simp only [Function.update_self, a, b]
      field_simp; ring
    · rw [Function.update_of_ne hj, hagree j hj]
      have : a * (w j : ℝ) + b * (w j : ℝ) = (a + b) * w j := by ring
      rw [this, hab, one_mul]

/-- **Type I bound over a convex set** (Mitsui/Kai's `Ω = a ∩ S` in `ℤ`-coordinates): for
`S ⊆ ℝ^n` convex and any direction `i`,
`|Σ_{v ∈ ℤ^n ∩ [−R,R]^n ∩ S} e(⟨θ, v⟩)| ≤ (2R+1)^{n−1} · min(2R+1, 1/(2‖θ_i‖))`. -/
theorem norm_sum_convex_eK_le {S : Set (ι → ℝ)} (hS : Convex ℝ S) (R : ℤ) (hR : 0 ≤ R)
    (θ : ι → ℝ) (i : ι) :
    ‖∑ v ∈ latticeIn S R, eK (ph θ v)‖ ≤
      (2 * R + 1) ^ (Fintype.card ι - 1) * cap (2 * R + 1) (θ i) :=
  norm_sum_eK_le_of_lineConvex _ i (lineConvex_latticeIn hS R i) R hR
    (fun v hv => (mem_latticeIn.mp hv).1) θ

/-- The same bound, minimised over the direction. -/
theorem norm_sum_convex_eK_le_inv {S : Set (ι → ℝ)} (hS : Convex ℝ S) (R : ℤ) (hR : 0 ≤ R)
    (θ : ι → ℝ) (i : ι) (hθ : 0 < distZ (θ i)) :
    ‖∑ v ∈ latticeIn S R, eK (ph θ v)‖ ≤
      (2 * R + 1) ^ (Fintype.card ι - 1) * (1 / (2 * distZ (θ i))) :=
  (norm_sum_convex_eK_le hS R hR θ i).trans
    (mul_le_mul_of_nonneg_left (cap_le_inv _ _ hθ) (by
      have : (0 : ℝ) ≤ R := by exact_mod_cast hR
      positivity))

/-! ## Sublattices: the dual phase -/

/-- **Dual phase.** For an integer matrix `M` (a sublattice `M ℤ^n`, e.g. `d·a ⊆ a` in a basis of
`a`), `⟨θ, M u⟩ = ⟨Mᵀθ, u⟩`. -/
lemma ph_mulVec (θ : ι → ℝ) (M : Matrix ι ι ℤ) (u : ι → ℤ) :
    ph θ (M.mulVec u) = ph (fun j => ∑ k, θ k * (M k j : ℝ)) u := by
  unfold ph Matrix.mulVec dotProduct
  push_cast
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

end ManinKP.Kai
