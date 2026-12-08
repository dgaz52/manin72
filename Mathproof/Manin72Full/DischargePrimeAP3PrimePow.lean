module

public import Mathproof.Manin72Full.DischargePrimeAP3Kai
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import Mathlib.NumberTheory.NumberField.Norm
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-! # Lane P4f, step (D2): proper prime powers are sparse

Kai's `Λ^a` (`vonMangoldtA`) and our `primeWeight` differ only at `x` with `(x) = a 𝔭^m`, `m ≥ 2`.
`card_primePow_le`: among integral `x` with `‖x‖_can ≤ R` (`R ≥ 2`), at most
`C R^{n/2} (log R)^{r+1}` satisfy `IsPrimePowGen I x`.

Proof (elementary, no analytic input):
* `absNorm_span_le`: `N(x) ≤ R^n` (product formula `prod_eq_abs_norm`);
* `card_primes_absNorm_eq_le`: at most `n` nonzero primes have a given norm `q` (their product is
  their intersection, which contains `q`, and `N((q)) = q^n`); hence `card_primes_absNorm_le`;
* so the ideals `I 𝔭^m` that occur number at most `n (√X + 1)(log₂ X + 1)` with `X = ⌊R^n⌋`;
* `card_fibre_span_le`: generators of one principal ideal with `‖x‖_can ≤ R` differ by units `u`
  with `‖log u‖ ≤ 4 n log R` (`norm_logEmbedding_le`, via `abs_log_place_le`), whose exponent
  vectors on the fundamental system are `O(log R)` (`unitExp_bound`, a continuous-linear
  coordinate bound for the `ℝ`-basis `ofZLatticeBasis` of the unit lattice), and units with equal
  exponents differ by torsion (`unitExp_eq_imp`): at most `|μ_K| (2 C log R + 1)^r`.
-/

namespace ManinKP.PrimeAP3

open NumberField Module NumberField.InfinitePlace

variable {K : Type*} [Field K] [NumberField K]

/-- At most `n` nonzero prime ideals have a given norm `q`. -/
theorem card_primes_absNorm_eq_le (q : ℕ) (T : Finset (Ideal (𝓞 K)))
    (hT : ∀ P ∈ T, P.IsPrime ∧ P ≠ ⊥ ∧ Ideal.absNorm P = q) : T.card ≤ finrank ℚ K := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | ⟨P0, hP0⟩
  · simp
  have hmax : ∀ P ∈ T, P.IsMaximal := fun P hP => (hT P hP).1.isMaximal (hT P hP).2.1
  have hq2 : 1 < q := by
    obtain ⟨h1, h2, h3⟩ := hT P0 hP0
    rw [← h3]
    have hne0 : Ideal.absNorm P0 ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
    have hne1 : Ideal.absNorm P0 ≠ 1 := by rw [Ne, Ideal.absNorm_eq_one_iff]; exact h1.ne_top
    omega
  have hcop : (T : Set (Ideal (𝓞 K))).Pairwise (Function.onFun IsCoprime fun P => P) := by
    intro P hP P' hP' hne
    exact Ideal.isCoprime_iff_sup_eq.2 ((hmax P hP).coprime_of_ne (hmax P' hP') hne)
  have hle : Ideal.span {(q : 𝓞 K)} ≤ ∏ P ∈ T, P := by
    rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime hcop]
    refine le_iInf₂ fun P hP => ?_
    rw [Ideal.span_le, Set.singleton_subset_iff]
    have := Ideal.absNorm_mem P
    rwa [(hT P hP).2.2] at this
  have hdvd := Ideal.absNorm_dvd_absNorm_of_le hle
  have hq : (q : 𝓞 K) = algebraMap ℤ (𝓞 K) (q : ℤ) := by simp
  rw [map_prod, Finset.prod_congr rfl fun P hP => (hT P hP).2.2, Finset.prod_const,
    Ideal.absNorm_span_singleton, hq, Algebra.norm_algebraMap, RingOfIntegers.rank,
    Int.natAbs_pow, Int.natAbs_natCast] at hdvd
  exact (Nat.pow_dvd_pow_iff_le_right hq2).1 hdvd

/-- At most `n (Y + 1)` nonzero prime ideals have norm `≤ Y`. -/
theorem card_primes_absNorm_le (Y : ℕ) (T : Finset (Ideal (𝓞 K)))
    (hT : ∀ P ∈ T, P.IsPrime ∧ P ≠ ⊥ ∧ Ideal.absNorm P ≤ Y) :
    T.card ≤ finrank ℚ K * (Y + 1) := by
  classical
  calc T.card ≤ finrank ℚ K * (T.image Ideal.absNorm).card :=
        Finset.card_le_mul_card_image T _ fun q _ =>
          card_primes_absNorm_eq_le q _ fun P hP => by
            obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hP
            exact ⟨(hT P h1).1, (hT P h1).2.1, h2⟩
    _ ≤ finrank ℚ K * (Finset.range (Y + 1)).card := by
        gcongr
        intro q hq
        obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hq
        exact Finset.mem_range.2 (Nat.lt_succ_of_le (hT P hP).2.2)
    _ = _ := by rw [Finset.card_range]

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

end ManinKP.PrimeAP3

namespace ManinKP.PrimeAP3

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

end ManinKP.PrimeAP3

namespace ManinKP.PrimeAP3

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

end ManinKP.PrimeAP3

namespace ManinKP.PrimeAP3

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

end ManinKP.PrimeAP3

namespace ManinKP.PrimeAP3

open NumberField Module NumberField.InfinitePlace NumberField.Units Finset
open NumberField.Units.dirichletUnitTheorem

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical

/-- `x` generates `I · 𝔭^m` with `𝔭` a nonzero prime and `m ≥ 2` (a proper prime power). -/
def IsPrimePowGen (I : Ideal (𝓞 K)) (x : 𝓞 K) : Prop :=
  ∃ P : Ideal (𝓞 K), P.IsPrime ∧ P ≠ ⊥ ∧ ∃ m : ℕ, 2 ≤ m ∧ Ideal.span {x} = I * P ^ m

lemma two_le_absNorm_prime {P : Ideal (𝓞 K)} (hP : P.IsPrime) (hP0 : P ≠ ⊥) :
    2 ≤ Ideal.absNorm P := by
  have hne0 : Ideal.absNorm P ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
  have hne1 : Ideal.absNorm P ≠ 1 := by rw [Ne, Ideal.absNorm_eq_one_iff]; exact hP.ne_top
  omega

/-- **(D2) Proper prime powers are sparse.** Among elements of canonical norm `≤ R`, at most
`C R^{n/2} (log R)^{r+1}` generate `I 𝔭^m` with `m ≥ 2`. -/
theorem card_primePow_le (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 2 ≤ R → ∀ s : Finset (𝓞 K), (∀ x ∈ s, canNorm (x : K) ≤ R) →
      ((s.filter (IsPrimePowGen I)).card : ℝ) ≤
        C * R ^ ((finrank ℚ K : ℝ) / 2) * Real.log R ^ (rank K + 1) := by
  classical
  obtain ⟨C1, hC1, hfib⟩ := card_fibre_span_le (K := K)
  set n : ℕ := finrank ℚ K with hn
  refine ⟨2 * n * (2 * n + 2) * Nat.card (torsion K) * (2 * C1 + 2) ^ rank K, by positivity,
    fun R hR s hs => ?_⟩
  have hR1 : 1 ≤ R := by linarith
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have hlogR2 : Real.log 2 ≤ Real.log R := Real.log_le_log (by norm_num) hR
  have hlogR : 0 ≤ Real.log R := by linarith
  set S := s.filter (IsPrimePowGen I) with hS
  set X : ℕ := ⌊R ^ n⌋₊ with hX
  -- choices
  let Pm : 𝓞 K → Ideal (𝓞 K) × ℕ := fun x =>
    if h : IsPrimePowGen I x then (Classical.choose h, Classical.choose (Classical.choose_spec h).2.2)
    else (⊥, 0)
  have hPm : ∀ x ∈ S, (Pm x).1.IsPrime ∧ (Pm x).1 ≠ ⊥ ∧ 2 ≤ (Pm x).2 ∧
      Ideal.span {x} = I * (Pm x).1 ^ (Pm x).2 := by
    intro x hx
    have h := (Finset.mem_filter.1 hx).2
    simp only [Pm, dif_pos h]
    obtain ⟨h1, h2, h3⟩ := Classical.choose_spec h
    exact ⟨h1, h2, Classical.choose_spec h3⟩
  have hnormx : ∀ x ∈ S, Ideal.absNorm (Ideal.span {x}) ≤ X := by
    intro x hx
    exact Nat.le_floor (absNorm_span_le x R ((hs x (Finset.mem_filter.1 hx).1)))
  have hpow : ∀ x ∈ S, Ideal.absNorm (Pm x).1 ^ (Pm x).2 ≤ X := by
    intro x hx
    obtain ⟨_, _, _, hspan⟩ := hPm x hx
    have := hnormx x hx
    rw [hspan, map_mul, map_pow] at this
    have hI1 : 1 ≤ Ideal.absNorm I := by
      have : Ideal.absNorm I ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
      omega
    calc _ ≤ Ideal.absNorm I * Ideal.absNorm (Pm x).1 ^ (Pm x).2 := Nat.le_mul_of_pos_left _ hI1
      _ ≤ X := this
  have hP2 : ∀ x ∈ S, Ideal.absNorm (Pm x).1 ≤ Nat.sqrt X := by
    intro x hx
    obtain ⟨h1, h2, hm, _⟩ := hPm x hx
    rw [Nat.le_sqrt']
    calc Ideal.absNorm (Pm x).1 ^ 2 ≤ Ideal.absNorm (Pm x).1 ^ (Pm x).2 :=
          Nat.pow_le_pow_right (by have := two_le_absNorm_prime h1 h2; omega) hm
      _ ≤ X := hpow x hx
  have hmlog : ∀ x ∈ S, (Pm x).2 ≤ Nat.log 2 X := by
    intro x hx
    obtain ⟨h1, h2, _, _⟩ := hPm x hx
    apply Nat.le_log_of_pow_le (by norm_num)
    calc 2 ^ (Pm x).2 ≤ Ideal.absNorm (Pm x).1 ^ (Pm x).2 :=
          Nat.pow_le_pow_left (two_le_absNorm_prime h1 h2) _
      _ ≤ X := hpow x hx
  -- the set of primes
  set T := S.image fun x => (Pm x).1 with hT
  have hTcard : T.card ≤ n * (Nat.sqrt X + 1) := by
    apply card_primes_absNorm_le
    intro P hP
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hP
    obtain ⟨h1, h2, _, _⟩ := hPm x hx
    exact ⟨h1, h2, hP2 x hx⟩
  have himg : (S.image fun x => Ideal.span {x}).card ≤ T.card * (Nat.log 2 X + 1) := by
    have h1 : (S.image fun x => Ideal.span {x}) ⊆
        (S.image Pm).image fun p => I * p.1 ^ p.2 := by
      intro J hJ
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hJ
      exact Finset.mem_image.2 ⟨Pm x, Finset.mem_image_of_mem _ hx, (hPm x hx).2.2.2.symm⟩
    have h2 : S.image Pm ⊆ T ×ˢ Finset.range (Nat.log 2 X + 1) := by
      intro p hp
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
      exact Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hx,
        Finset.mem_range.2 (Nat.lt_succ_of_le (hmlog x hx))⟩
    calc _ ≤ ((S.image Pm).image fun p => I * p.1 ^ p.2).card := Finset.card_le_card h1
      _ ≤ (S.image Pm).card := Finset.card_image_le
      _ ≤ (T ×ˢ Finset.range (Nat.log 2 X + 1)).card := Finset.card_le_card h2
      _ = _ := by rw [Finset.card_product, Finset.card_range]
  -- fibres
  have hfibS : ∀ J ∈ S.image (fun x => Ideal.span {x}),
      ((S.filter fun x => Ideal.span {x} = J).card : ℝ) ≤
        Nat.card (torsion K) * (2 * C1 * Real.log R + 1) ^ rank K := by
    intro J hJ
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hJ
    have hJ0 : Ideal.span {x} ≠ ⊥ := by
      obtain ⟨_, h2, _, hspan⟩ := hPm x hx
      rw [hspan]
      exact mul_ne_zero hI (pow_ne_zero _ h2)
    exact hfib R hR1 S _ hJ0 fun y hy => hs y (Finset.mem_filter.1 hy).1
  have hSsum : (S.card : ℝ) ≤ (S.image fun x => Ideal.span {x}).card *
      (Nat.card (torsion K) * (2 * C1 * Real.log R + 1) ^ rank K) := by
    rw [Finset.card_eq_sum_card_image (fun x => Ideal.span {x}) S]
    push_cast
    calc _ ≤ ∑ J ∈ S.image (fun x => Ideal.span {x}),
          (Nat.card (torsion K) * (2 * C1 * Real.log R + 1) ^ rank K : ℝ) :=
          Finset.sum_le_sum fun J hJ => by
            have := hfibS J hJ
            simpa [Finset.filter_filter] using this
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  -- real bounds
  have hXR : (X : ℝ) ≤ R ^ n := Nat.floor_le (by positivity)
  have hRn : (1 : ℝ) ≤ R ^ ((n : ℝ) / 2) := Real.one_le_rpow hR1 (by positivity)
  have hsqrt : (Nat.sqrt X : ℝ) ≤ R ^ ((n : ℝ) / 2) := by
    have h1 : ((Nat.sqrt X : ℕ) : ℝ) ^ 2 ≤ X := by exact_mod_cast Nat.sqrt_le' X
    have h2 : (R ^ ((n : ℝ) / 2)) ^ 2 = R ^ n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num
    nlinarith [sq_nonneg ((Nat.sqrt X : ℝ) - R ^ ((n : ℝ) / 2)), Real.rpow_nonneg (by linarith : (0:ℝ) ≤ R) ((n : ℝ) / 2)]
  have hlogX : (Nat.log 2 X : ℝ) ≤ 2 * n * Real.log R := by
    rcases Nat.eq_zero_or_pos X with hX0 | hX0
    · rw [hX0]; simp; positivity
    have h1 : 2 ^ Nat.log 2 X ≤ X := Nat.pow_log_le_self 2 hX0.ne'
    have h2 : (Nat.log 2 X : ℝ) * Real.log 2 ≤ n * Real.log R := by
      have h3 : Real.log ((2 : ℝ) ^ Nat.log 2 X) ≤ Real.log (R ^ n) :=
        Real.log_le_log (by positivity) ((by exact_mod_cast h1 : ((2 : ℝ) ^ Nat.log 2 X) ≤ X).trans hXR)
      rwa [Real.log_pow, Real.log_pow] at h3
    nlinarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Module.finrank_pos
  have hA : (T.card : ℝ) ≤ 2 * n * R ^ ((n : ℝ) / 2) := by
    have : (T.card : ℝ) ≤ n * ((Nat.sqrt X : ℝ) + 1) := by exact_mod_cast hTcard
    nlinarith
  have hB : ((Nat.log 2 X : ℝ) + 1) ≤ (2 * n + 2) * Real.log R := by nlinarith
  have hCf : (2 * C1 * Real.log R + 1) ^ rank K ≤ ((2 * C1 + 2) * Real.log R) ^ rank K :=
    pow_le_pow_left₀ (by positivity) (by nlinarith) _
  have hImg : ((S.image fun x => Ideal.span {x}).card : ℝ) ≤
      2 * n * R ^ ((n : ℝ) / 2) * ((2 * n + 2) * Real.log R) := by
    have : ((S.image fun x => Ideal.span {x}).card : ℝ) ≤ T.card * ((Nat.log 2 X : ℝ) + 1) := by
      exact_mod_cast himg
    refine this.trans (mul_le_mul hA hB (by positivity) (by positivity))
  calc (S.card : ℝ) ≤ _ := hSsum
    _ ≤ (2 * n * R ^ ((n : ℝ) / 2) * ((2 * n + 2) * Real.log R)) *
        (Nat.card (torsion K) * ((2 * C1 + 2) * Real.log R) ^ rank K) :=
        mul_le_mul hImg (mul_le_mul_of_nonneg_left hCf (by positivity)) (by positivity)
          (by positivity)
    _ = (2 * n * (2 * n + 2) * Nat.card (torsion K) * (2 * C1 + 2) ^ rank K) *
          R ^ ((n : ℝ) / 2) * Real.log R ^ (rank K + 1) := by rw [mul_pow, pow_succ]; ring

end ManinKP.PrimeAP3
