module

public import Mathproof.Manin72Full.DischargePrimeAP3Kai
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import Mathlib.NumberTheory.NumberField.Norm
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-! # K3: units and associates (port of P4f, DischargePrimeAP3PrimePow.lean v4.33, lines 76-312)

Verbatim port to Lean v4.36 of `place_le_canNorm`, `absNorm_span_le`, `abs_log_place_le`,
`norm_logEmbedding_le`, `unitExp`, `unitExp_bound`, `unitExp_eq_imp`, `card_fibre_span_le`,
moved to namespace `ManinKP.Kai`. Piece (d) of the minor-arc plan: generators of one principal
ideal inside a canonical-norm ball of radius R number at most |mu_K| (2 C log R + 1)^r. -/

namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField Module NumberField.InfinitePlace

variable {K : Type*} [Field K] [NumberField K]

lemma place_le_canNorm (w : InfinitePlace K) (x : K) : w x ≤ canNorm x := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact le_ciSup (f := fun σ : K →+* ℂ => ‖σ x‖) (Set.finite_range _).bddAbove w.embedding

lemma canNorm_nonneg (x : K) : 0 ≤ canNorm x :=
  Real.iSup_nonneg fun _ => norm_nonneg _

/-- `N(x) ≤ R^n` when `‖x‖_can ≤ R`. -/
lemma absNorm_span_le (x : 𝓞 K) (R : ℝ) (hx : canNorm (x : K) ≤ R) :
    (Ideal.absNorm (Ideal.span {x}) : ℝ) ≤ R ^ finrank ℚ K := by
  rw [Ideal.absNorm_span_singleton]
  have h1 : ((Algebra.norm ℤ x).natAbs : ℝ) = |Algebra.norm ℚ (x : K)| := by
    rw [Nat.cast_natAbs, ← Algebra.coe_norm_int]
    simp only [Rat.cast_abs, Int.cast_abs, Rat.cast_intCast]
  rw [h1, ← prod_eq_abs_norm, ← sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun w _ => by positivity) fun w _ =>
    pow_le_pow_left₀ (apply_nonneg _ _) ((place_le_canNorm w _).trans hx) _

end ManinKP.Kai

namespace ManinKP.Kai
open ManinKP.PrimeAP3

open NumberField Module NumberField.InfinitePlace NumberField.Units Finset
open NumberField.Units.dirichletUnitTheorem

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical

lemma mult_le_two (w : InfinitePlace K) : (mult w : ℝ) ≤ 2 := by
  unfold mult; split_ifs <;> norm_num

lemma one_le_abs_norm (x : 𝓞 K) (hx0 : x ≠ 0) : (1 : ℝ) ≤ |(Algebra.norm ℚ (x : K) : ℝ)| := by
  have hn : Algebra.norm ℤ x ≠ 0 := Algebra.norm_ne_zero_iff.2 hx0
  rw [← Algebra.coe_norm_int]
  have := Int.one_le_abs hn
  push_cast
  exact_mod_cast this

/-- `|log w(x)| ≤ n log R` for `x ≠ 0` integral with `‖x‖_can ≤ R`, `R ≥ 1`. -/
lemma abs_log_place_le (x : 𝓞 K) (hx0 : x ≠ 0) (R : ℝ) (hR : 1 ≤ R) (hx : canNorm (x : K) ≤ R)
    (w : InfinitePlace K) : |Real.log (w x)| ≤ finrank ℚ K * Real.log R := by
  classical
  have hx0' : (x : K) ≠ 0 := by exact_mod_cast hx0
  have hpos : ∀ w' : InfinitePlace K, 0 < w' (x : K) := fun w' => w'.pos_iff.2 hx0'
  have hlogR : 0 ≤ Real.log R := Real.log_nonneg hR
  have hle : ∀ w' : InfinitePlace K, Real.log (w' x) ≤ Real.log R := fun w' =>
    Real.log_le_log (hpos w') ((place_le_canNorm w' _).trans hx)
  have hn1 : (1 : ℝ) ≤ finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hsum : 0 ≤ ∑ w' : InfinitePlace K, (mult w' : ℝ) * Real.log (w' x) := by
    have : ∑ w' : InfinitePlace K, (mult w' : ℝ) * Real.log (w' x) =
        Real.log (∏ w' : InfinitePlace K, w' (x : K) ^ mult w') := by
      rw [Real.log_prod (fun w' _ => pow_ne_zero _ (hpos w').ne')]
      refine Finset.sum_congr rfl fun w' _ => ?_
      rw [Real.log_pow]
    rw [this, prod_eq_abs_norm]
    exact Real.log_nonneg (by rw [Rat.cast_abs]; exact one_le_abs_norm x hx0)
  have h2 : ∑ w' ∈ univ.erase w, (mult w' : ℝ) * Real.log (w' x) ≤
      (finrank ℚ K : ℝ) * Real.log R := by
    calc _ ≤ ∑ w' ∈ univ.erase w, (mult w' : ℝ) * Real.log R :=
          sum_le_sum fun w' _ => mul_le_mul_of_nonneg_left (hle w') (by positivity)
      _ ≤ ∑ w', (mult w' : ℝ) * Real.log R :=
          sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => by positivity)
      _ = _ := by rw [← Finset.sum_mul]; congr 1; exact_mod_cast sum_mult_eq
  rw [← Finset.add_sum_erase _ _ (mem_univ w)] at hsum
  have hm1 : (1 : ℝ) ≤ mult w := one_le_mult
  rw [abs_le]; constructor
  · have hlow : -((finrank ℚ K : ℝ) * Real.log R) ≤ (mult w : ℝ) * Real.log (w x) := by linarith
    rcases le_or_gt 0 (Real.log (w x)) with h | h
    · have : 0 ≤ (finrank ℚ K : ℝ) * Real.log R := by positivity
      linarith
    · have : (mult w : ℝ) * Real.log (w x) ≤ Real.log (w x) := by nlinarith
      linarith
  · have := hle w
    nlinarith

/-- The log-embedding of a unit relating two integral elements of canonical norm `≤ R`. -/
lemma norm_logEmbedding_le (x y : 𝓞 K) (hx0 : x ≠ 0) (u : (𝓞 K)ˣ) (hy : y = x * u) (R : ℝ)
    (hR : 1 ≤ R) (hx : canNorm (x : K) ≤ R) (hyR : canNorm (y : K) ≤ R) :
    ‖logEmbedding K (Additive.ofMul u)‖ ≤ 4 * finrank ℚ K * Real.log R := by
  have hy0 : y ≠ 0 := by rw [hy]; exact mul_ne_zero hx0 u.ne_zero
  have hlogR : 0 ≤ Real.log R := Real.log_nonneg hR
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun w => ?_
  rw [logEmbedding_component, Real.norm_eq_abs, abs_mul]
  have hx0' : (x : K) ≠ 0 := by exact_mod_cast hx0
  have hu0 : ((u : 𝓞 K) : K) ≠ 0 := by exact_mod_cast u.ne_zero
  have hlu : Real.log (w.val ((u : 𝓞 K) : K)) = Real.log (w.val y) - Real.log (w.val x) := by
    rw [hy]; push_cast
    rw [map_mul, Real.log_mul (w.val.pos_iff.2 hx0').ne' (w.val.pos_iff.2 hu0).ne']; ring
  rw [hlu]
  have h1 := abs_log_place_le x hx0 R hR hx w.val
  have h2 := abs_log_place_le y hy0 R hR hyR w.val
  have h3 : |Real.log (w.val y) - Real.log (w.val x)| ≤ 2 * (finrank ℚ K * Real.log R) := by
    calc _ ≤ |Real.log (w.val y)| + |Real.log (w.val x)| := abs_sub _ _
      _ ≤ _ := by linarith
  have hm : |(mult w.val : ℝ)| ≤ 2 := by
    rw [abs_of_nonneg (by positivity)]; exact mult_le_two _
  calc |(mult w.val : ℝ)| * |Real.log (w.val y) - Real.log (w.val x)|
      ≤ 2 * (2 * (finrank ℚ K * Real.log R)) :=
        mul_le_mul hm h3 (abs_nonneg _) (by norm_num)
    _ = _ := by ring

end ManinKP.Kai

namespace ManinKP.Kai
open ManinKP.PrimeAP3

open NumberField Module NumberField.InfinitePlace NumberField.Units Finset
open NumberField.Units.dirichletUnitTheorem

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical

lemma logEmbedding_mem_unitLattice (u : (𝓞 K)ˣ) :
    logEmbedding K (Additive.ofMul u) ∈ unitLattice K :=
  Submodule.mem_map_of_mem (f := (logEmbedding K).toIntLinearMap) Submodule.mem_top

/-- The integer exponent vector of a unit on the fundamental system (`basisUnitLattice`). -/
noncomputable def unitExp (u : (𝓞 K)ˣ) : Fin (rank K) → ℤ :=
  (basisUnitLattice K).repr ⟨logEmbedding K (Additive.ofMul u), logEmbedding_mem_unitLattice u⟩

/-- Exponents are bounded linearly by the log-embedding. -/
lemma unitExp_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : (𝓞 K)ˣ) (i : Fin (rank K)),
    |(unitExp u i : ℝ)| ≤ C * ‖logEmbedding K (Additive.ofMul u)‖ := by
  let B := (basisUnitLattice K).ofZLatticeBasis ℝ (unitLattice K)
  let L : Fin (rank K) → (logSpace K →L[ℝ] ℝ) :=
    fun i => LinearMap.toContinuousLinearMap (B.coord i)
  refine ⟨∑ i, ‖L i‖, by positivity, fun u i => ?_⟩
  have h1 : (unitExp u i : ℝ) = L i (logEmbedding K (Additive.ofMul u)) := by
    simp only [L, LinearMap.coe_toContinuousLinearMap', Basis.coord_apply, unitExp]
    have := Module.Basis.ofZLatticeBasis_repr_apply ℝ (unitLattice K) (basisUnitLattice K)
      ⟨logEmbedding K (Additive.ofMul u), logEmbedding_mem_unitLattice u⟩ i
    rw [← this]
  rw [h1, ← Real.norm_eq_abs]
  calc _ ≤ ‖L i‖ * ‖logEmbedding K (Additive.ofMul u)‖ := (L i).le_opNorm _
    _ ≤ _ := mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun j => ‖L j‖) (fun j _ => norm_nonneg _)
            (Finset.mem_univ i)) (norm_nonneg _)

lemma unitExp_eq_imp (u u' : (𝓞 K)ˣ) (h : unitExp u = unitExp u') : u * u'⁻¹ ∈ torsion K := by
  have h1 : logEmbedding K (Additive.ofMul u) = logEmbedding K (Additive.ofMul u') := by
    have := congrArg Subtype.val ((basisUnitLattice K).repr.injective (Finsupp.ext
      (fun i => congrFun h i)))
    exact this
  rw [← logEmbedding_eq_zero_iff, ofMul_mul, map_add, ofMul_inv, map_neg, h1, add_neg_cancel]

end ManinKP.Kai

namespace ManinKP.Kai
open ManinKP.PrimeAP3

open NumberField Module NumberField.InfinitePlace NumberField.Units Finset
open NumberField.Units.dirichletUnitTheorem

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical

/-- **Generators of a fixed principal ideal of bounded canonical norm** are at most
`|μ_K| (2 C log R + 1)^r`. -/
theorem card_fibre_span_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ (s : Finset (𝓞 K))
    (J : Ideal (𝓞 K)), J ≠ ⊥ → (∀ x ∈ s, canNorm (x : K) ≤ R) →
      ((s.filter fun x => Ideal.span {x} = J).card : ℝ) ≤
        Nat.card (torsion K) * (2 * C * Real.log R + 1) ^ rank K := by
  classical
  obtain ⟨C0, hC0, hb⟩ := unitExp_bound (K := K)
  refine ⟨4 * finrank ℚ K * C0, by positivity, fun R hR s J hJ hs => ?_⟩
  set F := s.filter fun x => Ideal.span {x} = J with hF
  have hlogR : 0 ≤ Real.log R := Real.log_nonneg hR
  rcases F.eq_empty_or_nonempty with hFe | ⟨x0, hx0⟩
  · rw [hFe, Finset.card_empty, Nat.cast_zero]; positivity
  obtain ⟨hx0s, hx0J⟩ := Finset.mem_filter.1 hx0
  have hx00 : x0 ≠ 0 := by
    rintro rfl; apply hJ; rw [← hx0J]; simp
  have hassoc : ∀ x ∈ F, Associated x0 x := fun x hx => by
    rw [← Ideal.span_singleton_eq_span_singleton, hx0J, (Finset.mem_filter.1 hx).2]
  let u : 𝓞 K → (𝓞 K)ˣ := fun x =>
    if h : Associated x0 x then Classical.choose h else 1
  have hu : ∀ x ∈ F, x = x0 * u x := fun x hx => by
    simp only [u, dif_pos (hassoc x hx)]
    exact (Classical.choose_spec (hassoc x hx)).symm
  set M : ℤ := ⌊C0 * (4 * finrank ℚ K * Real.log R)⌋ with hM
  have hM0 : 0 ≤ M := Int.floor_nonneg.2 (by positivity)
  let κ : 𝓞 K → (Fin (rank K) → ℤ) := fun x => unitExp (u x)
  have hκ : ∀ x ∈ F, κ x ∈ Fintype.piFinset fun _ => Finset.Icc (-M) M := by
    intro x hx
    rw [Fintype.mem_piFinset]
    intro i
    have hlog := norm_logEmbedding_le x0 x hx00 (u x) (hu x hx) R hR (hs x0 hx0s)
      (hs x (Finset.mem_filter.1 hx).1)
    have h1 : |(κ x i : ℝ)| ≤ C0 * (4 * finrank ℚ K * Real.log R) :=
      (hb (u x) i).trans (mul_le_mul_of_nonneg_left hlog hC0)
    rw [abs_le] at h1
    rw [Finset.mem_Icc]
    constructor
    · have : -(κ x i) ≤ M := Int.le_floor.2 (by push_cast; linarith)
      linarith
    · exact Int.le_floor.2 h1.2
  -- fibres of `κ` have at most `|μ_K|` elements
  have hfib : ∀ a ∈ F.image κ, (F.filter fun x => κ x = a).card ≤ Nat.card (torsion K) := by
    intro a _
    set G := F.filter fun x => κ x = a
    rcases G.eq_empty_or_nonempty with hGe | ⟨x1, hx1⟩
    · rw [hGe]; exact Nat.zero_le _
    haveI : Finite ((torsion K : Set (𝓞 K)ˣ)) := inferInstanceAs (Finite (torsion K))
    have hfin := Set.toFinite (torsion K : Set (𝓞 K)ˣ)
    calc G.card ≤ hfin.toFinset.card := by
          refine Finset.card_le_card_of_injOn (fun x => u x * (u x1)⁻¹) ?_ ?_
          · intro x hx
            simp only [Set.Finite.coe_toFinset, SetLike.mem_coe]
            obtain ⟨_, hxa⟩ := Finset.mem_filter.1 hx
            obtain ⟨_, hx1a⟩ := Finset.mem_filter.1 hx1
            exact unitExp_eq_imp _ _ (hxa.trans hx1a.symm)
          · intro x hx x' hx' hxx'
            simp only at hxx'
            have : u x = u x' := mul_right_cancel hxx'
            have hxF := (Finset.mem_filter.1 hx).1
            have hx'F := (Finset.mem_filter.1 hx').1
            rw [hu x hxF, hu x' hx'F, this]
      _ = Nat.card (torsion K) := (Nat.card_eq_card_finite_toFinset hfin).symm
  have hcard : F.card ≤ Nat.card (torsion K) * (F.image κ).card :=
    Finset.card_le_mul_card_image F _ hfib
  have himg : (F.image κ).card ≤ (Fintype.piFinset fun _ : Fin (rank K) => Finset.Icc (-M) M).card :=
    Finset.card_le_card fun a ha => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
      exact hκ x hx
  have hbox : ((Fintype.piFinset fun _ : Fin (rank K) => Finset.Icc (-M) M).card : ℝ) ≤
      (2 * (4 * finrank ℚ K * C0) * Real.log R + 1) ^ rank K := by
    rw [card_piFinset_Icc M hM0, Fintype.card_fin]
    apply pow_le_pow_left₀ (by positivity)
    have := Int.floor_le (C0 * (4 * finrank ℚ K * Real.log R))
    rw [← hM] at this
    nlinarith
  calc (F.card : ℝ) ≤ Nat.card (torsion K) * ((F.image κ).card : ℝ) := by exact_mod_cast hcard
    _ ≤ Nat.card (torsion K) * (2 * (4 * finrank ℚ K * C0) * Real.log R + 1) ^ rank K :=
        mul_le_mul_of_nonneg_left ((by exact_mod_cast himg : ((F.image κ).card : ℝ) ≤ _).trans hbox)
          (by positivity)


end ManinKP.Kai
