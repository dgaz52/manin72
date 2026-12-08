module

public import Mathproof.ManinKPAnalytic
public import Mathlib.NumberTheory.NumberField.House
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Archimedean forcing for relative Diophantine definitions

This variant of Poonen's Lemma 3.2 uses only degree plus one shifts. A
shift is good when every complex embedding is at distance at least one
from the shifted value. Each embedding can rule out at most one shift
because the shifts are even integers.
-/

namespace ManinKP

open NumberField
open scoped BigOperators NumberField
open Finset

variable {L : Type*} [Field L] [NumberField L]

noncomputable def relativeAbsNorm (a : 𝓞 L) : ℝ :=
  ‖Algebra.norm ℚ (a : L)‖

theorem relativeAbsNorm_mul (a b : 𝓞 L) :
    relativeAbsNorm (a * b) = relativeAbsNorm a * relativeAbsNorm b := by
  simp [relativeAbsNorm, norm_mul]

theorem relativeAbsNorm_pow (a : 𝓞 L) (d : ℕ) :
    relativeAbsNorm (a ^ d) = relativeAbsNorm a ^ d := by
  simp [relativeAbsNorm, norm_pow]

theorem one_le_relativeAbsNorm {a : 𝓞 L} (ha : a ≠ 0) :
    1 ≤ relativeAbsNorm a := by
  rw [relativeAbsNorm, ← Algebra.coe_norm_int, Int.norm_cast_rat, Int.norm_eq_abs,
    ← Int.cast_one, ← Int.cast_abs, Int.cast_le]
  exact Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr ha)

theorem relativeAbsNorm_eq_prod (a : 𝓞 L) :
    relativeAbsNorm a = ∏ φ : L →+* ℂ, ‖φ (a : L)‖ := by
  classical
  calc
    relativeAbsNorm a = ‖algebraMap ℚ ℂ (Algebra.norm ℚ (a : L))‖ := by
      rw [relativeAbsNorm, eq_ratCast, Complex.norm_ratCast, ← Real.norm_eq_abs, Rat.norm_cast_real]
    _ = ∏ φ : L →ₐ[ℚ] ℂ, ‖φ (a : L)‖ := by
      rw [Algebra.norm_eq_prod_embeddings ℚ ℂ, norm_prod]
    _ = _ := (Fintype.prod_equiv (RingHom.equivRatAlgHom L ℂ) (fun φ => ‖φ (a : L)‖)
      (fun φ => ‖φ (a : L)‖) (by intro φ; rfl)).symm

theorem exists_relative_good_shift (a : 𝓞 L) :
    ∃ j : Fin (Module.finrank ℚ L + 1), ∀ φ : L →+* ℂ,
      1 ≤ ‖φ (a : L) - (2 * j.val : ℕ)‖ := by
  classical
  by_contra! h
  choose φ hφ using h
  have hinj : Function.Injective φ := by
    intro i j he
    by_contra hne
    have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h)
    have hi := hφ i
    have hj := hφ j
    rw [← he] at hj
    have ht := norm_sub_le ((φ i) (a : L) - ((2 * j.val : ℕ) : ℂ))
      ((φ i) (a : L) - ((2 * i.val : ℕ) : ℂ))
    have hre : (φ i) (a : L) - ((2 * j.val : ℕ) : ℂ) -
        ((φ i) (a : L) - ((2 * i.val : ℕ) : ℂ)) =
        ((2 * i.val : ℕ) : ℂ) - ((2 * j.val : ℕ) : ℂ) := by ring
    rw [hre, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs] at ht
    simp only [Complex.ofReal_natCast] at ht
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have hz : ((2 * i.val : ℕ) : ℝ) + 2 ≤ ((2 * j.val : ℕ) : ℝ) := by
        exact_mod_cast (show 2 * i.val + 2 ≤ 2 * j.val by omega)
      rw [abs_of_nonpos (by linarith)] at ht
      linarith
    · have hz : ((2 * j.val : ℕ) : ℝ) + 2 ≤ ((2 * i.val : ℕ) : ℝ) := by
        exact_mod_cast (show 2 * j.val + 2 ≤ 2 * i.val by omega)
      rw [abs_of_nonneg (by linarith)] at ht
      linarith
  have hc := Fintype.card_le_of_injective φ hinj
  rw [Fintype.card_fin, NumberField.Embeddings.card] at hc
  omega

/-- Fixed integral polynomial used to bound the house of an algebraic integer
by a divisibility test. Its roots are the first `[L:ℚ]+1` even naturals. -/
noncomputable def relativeForcingValue (a : 𝓞 L) : 𝓞 L :=
  let d := Module.finrank ℚ L
  (((8 * d + 2 : ℕ) : 𝓞 L) * ∏ j : Fin (d + 1), (a - (2 * j.val : ℕ))) ^ d

/-- The forcing test is evaluation of a fixed unary polynomial over the
larger ring of integers. -/
noncomputable def relativeForcingPolynomial : MvPolynomial Unit (𝓞 L) :=
  let d := Module.finrank ℚ L
  (MvPolynomial.C ((8 * d + 2 : ℕ) : 𝓞 L) *
    ∏ j : Fin (d + 1), (MvPolynomial.X () - MvPolynomial.C ((2 * j.val : ℕ) : 𝓞 L))) ^ d

theorem eval_relativeForcingPolynomial (a : 𝓞 L) :
    MvPolynomial.eval (fun _ : Unit => a) relativeForcingPolynomial =
      relativeForcingValue a := by
  simp only [relativeForcingPolynomial, relativeForcingValue, map_pow, map_mul, map_prod,
    map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X]

theorem relativeForcingValue_ne_zero_iff (a : 𝓞 L) :
    relativeForcingValue a ≠ 0 ↔
      ∀ j : Fin (Module.finrank ℚ L + 1), a ≠ (2 * j.val : ℕ) := by
  classical
  have hd : Module.finrank ℚ L ≠ 0 := Module.finrank_pos.ne'
  simp only [relativeForcingValue, pow_ne_zero_iff hd, mul_ne_zero_iff, Nat.cast_ne_zero,
    Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies, sub_ne_zero]
  simp

theorem relativeAbsNorm_natCast (c : ℕ) :
    relativeAbsNorm (c : 𝓞 L) = (c : ℝ) ^ Module.finrank ℚ L := by
  simp only [relativeAbsNorm, map_natCast, Algebra.norm_natCast, norm_pow]
  rw [← Rat.norm_cast_real, Rat.cast_natCast, Real.norm_natCast]

/-- Away from its integer roots, the forcing polynomial has absolute norm
strictly larger than the norm of any difference of two conjugates. -/
theorem relativeForcingValue_norm_gt (a : 𝓞 L)
    (ha : ∀ j : Fin (Module.finrank ℚ L + 1), a ≠ (2 * j.val : ℕ)) :
    (2 * NumberField.house (a : L)) ^ Module.finrank ℚ L <
      relativeAbsNorm (relativeForcingValue a) := by
  classical
  let d := Module.finrank ℚ L
  let c : ℕ := 8 * d + 2
  let F : Fin (d + 1) → 𝓞 L := fun j => a - (2 * j.val : ℕ)
  let M : ℝ := NumberField.house (a : L)
  have hd : 0 < d := Module.finrank_pos
  have hM : 0 ≤ M := NumberField.house_nonneg _
  have hc₁ : (1 : ℝ) ≤ c := by
    exact_mod_cast (show 1 ≤ c by dsimp [c]; omega)
  have hc₂ : (c : ℝ) ≤ (c : ℝ) ^ d := by
    calc
      (c : ℝ) = (c : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (c : ℝ) ^ d := pow_le_pow_right₀ hc₁ hd
  have hF (j : Fin (d + 1)) : 1 ≤ relativeAbsNorm (F j) :=
    one_le_relativeAbsNorm (sub_ne_zero.mpr (ha j))
  have hProd (S : Finset (Fin (d + 1))) :
      relativeAbsNorm (∏ j ∈ S, F j) = ∏ j ∈ S, relativeAbsNorm (F j) := by
    induction S using Finset.induction_on with
    | empty => simp [relativeAbsNorm]
    | @insert i S hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi, relativeAbsNorm_mul, ih]
  have hbig : 2 * M < (c : ℝ) ^ d * ∏ j, relativeAbsNorm (F j) := by
    by_cases hcut : M ≤ 4 * d
    · have hc_gt : 2 * M < (c : ℝ) := by
        dsimp [c]
        push_cast
        linarith
      exact hc_gt.trans_le (hc₂.trans (le_mul_of_one_le_right (by positivity)
        (Finset.one_le_prod₀ (fun j _ => hF j))))
    · obtain ⟨j, hj⟩ := exists_relative_good_shift a
      obtain ⟨φ, _, hφ⟩ := Finset.exists_mem_eq_sup' (s := (univ : Finset (L →+* ℂ)))
        univ_nonempty (fun φ : L →+* ℂ => ‖φ (a : L)‖₊)
      have hφM : M = ‖φ (a : L)‖ := by
        simpa only [M, NumberField.house_eq_sup', coe_nnnorm] using congrArg ((↑) : NNReal → ℝ) hφ
      have hshift : ((2 * j.val : ℕ) : ℝ) ≤ 2 * d := by
        exact_mod_cast (show 2 * j.val ≤ 2 * d by omega)
      have hφlo : M / 2 ≤ ‖φ (F j : L)‖ := by
        have ht := norm_add_le (φ (a : L) - ((2 * j.val : ℕ) : ℂ)) ((2 * j.val : ℕ) : ℂ)
        rw [sub_add_cancel, ← hφM, Complex.norm_natCast] at ht
        have hh : φ (F j : L) = φ (a : L) - ((2 * j.val : ℕ) : ℂ) := by
          change φ (algebraMap (𝓞 L) L (a - (2 * j.val : ℕ))) = _
          simp only [map_sub, map_natCast]
        rw [hh]
        linarith [lt_of_not_ge hcut]
      have hnorm_lo : M / 2 ≤ relativeAbsNorm (F j) := by
        rw [relativeAbsNorm_eq_prod]
        refine hφlo.trans ?_
        rw [← Finset.prod_singleton (f := fun τ : L →+* ℂ => ‖τ (F j : L)‖) φ]
        refine Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _)
          (fun _ _ => norm_nonneg _) (fun τ _ _ => ?_)
        change 1 ≤ ‖τ (algebraMap (𝓞 L) L (a - (2 * j.val : ℕ)))‖
        simpa only [map_sub, map_natCast] using hj τ
      have hjProd : relativeAbsNorm (F j) ≤ ∏ i, relativeAbsNorm (F i) := by
        rw [← Finset.prod_singleton (f := fun i => relativeAbsNorm (F i)) j]
        exact Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _)
          (fun _ _ => norm_nonneg _) (fun i _ _ => hF i)
      have hpos : 0 < M := by linarith [lt_of_not_ge hcut, show (0 : ℝ) ≤ d by positivity]
      have hc_gt : (4 : ℝ) < c := by
        have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
        dsimp [c]
        push_cast
        linarith
      calc
        2 * M = 4 * (M / 2) := by ring
        _ < (c : ℝ) * (M / 2) := mul_lt_mul_of_pos_right hc_gt (by positivity)
        _ ≤ (c : ℝ) ^ d * ∏ j, relativeAbsNorm (F j) :=
          mul_le_mul hc₂ (hnorm_lo.trans hjProd) (by positivity) (by positivity)
  change (2 * M) ^ d < relativeAbsNorm (((c : 𝓞 L) * ∏ j, F j) ^ d)
  rw [relativeAbsNorm_pow, relativeAbsNorm_mul, relativeAbsNorm_natCast, hProd univ]
  exact pow_lt_pow_left₀ hbig (by positivity) hd.ne'

theorem norm_conjugate_difference_le {K : Type*} [Field K] [Algebra K L]
    (σ : L ≃ₐ[K] L) (a : 𝓞 L) :
    relativeAbsNorm (RingOfIntegers.mapRingHom σ.toRingEquiv.toRingHom a - a) ≤
      (2 * NumberField.house (a : L)) ^ Module.finrank ℚ L := by
  classical
  rw [relativeAbsNorm_eq_prod]
  have h (φ : L →+* ℂ) :
      ‖φ ((RingOfIntegers.mapRingHom σ.toRingEquiv.toRingHom a - a : 𝓞 L) : L)‖
        ≤ 2 * NumberField.house (a : L) := by
    simp only [map_sub, RingOfIntegers.mapRingHom_apply]
    have hφσ := NumberField.norm_embedding_le_house (a : L)
      (φ.comp σ.toRingEquiv.toRingHom)
    have hφ := NumberField.norm_embedding_le_house (a : L) φ
    have hsum := add_le_add hφσ hφ
    simp only [RingHom.comp_apply] at hsum
    rw [two_mul]
    exact (norm_sub_le _ _).trans hsum
  calc
    _ ≤ (∏ _φ : L →+* ℂ, 2 * NumberField.house (a : L)) :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun φ _ => h φ)
    _ = _ := by simp [NumberField.Embeddings.card]

/-- If the same large polynomial value divides every relative conjugate
difference, the algebraic integer lies in the smaller ring of integers.
The even-integer roots are already in the smaller ring. -/
theorem ringOfIntegers_mem_range_of_forcing_dvd {K : Type*} [Field K] [NumberField K]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] (a : 𝓞 L)
    (h : ∀ σ : L ≃ₐ[K] L, relativeForcingValue a ∣
      RingOfIntegers.mapRingHom σ.toRingEquiv.toRingHom a - a) :
    a ∈ Set.range (RingOfIntegers.mapRingHom (algebraMap K L)) := by
  classical
  by_cases ha : ∃ j : Fin (Module.finrank ℚ L + 1), a = (2 * j.val : ℕ)
  · obtain ⟨j, rfl⟩ := ha
    exact ⟨(2 * j.val : ℕ), map_natCast _ _⟩
  · push Not at ha
    rw [ringOfIntegers_mem_range_iff, IsGalois.mem_range_algebraMap_iff_fixed]
    intro σ
    by_contra hn
    let b := RingOfIntegers.mapRingHom σ.toRingEquiv.toRingHom a - a
    have hb : b ≠ 0 := by
      intro he
      exact hn (congrArg ((↑) : 𝓞 L → L) (sub_eq_zero.mp he))
    obtain ⟨r, hr⟩ := h σ
    change b = relativeForcingValue a * r at hr
    have hr₀ : r ≠ 0 := fun he => hb (by simp [hr, he])
    have hlo : relativeAbsNorm (relativeForcingValue a) ≤ relativeAbsNorm b := by
      rw [hr, relativeAbsNorm_mul]
      exact le_mul_of_one_le_right (norm_nonneg _) (one_le_relativeAbsNorm hr₀)
    exact (not_lt_of_ge (norm_conjugate_difference_le σ a)) (lt_of_lt_of_le
      (relativeForcingValue_norm_gt a ha) hlo)

/-- A congruence to an element of the smaller field forces integrality there
when its modulus is extended from the smaller ring, its denominator is
invertible modulo that modulus, and the forcing value divides the modulus. -/
theorem ringOfIntegers_mem_range_of_forcing_congruence {K : Type*} [Field K]
    [NumberField K] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (a n d : 𝓞 L) (hd : d ≠ 0)
    (hk : ∃ k : K, (n : L) / (d : L) = algebraMap K L k)
    (I : Ideal (𝓞 K))
    (hI : I.map (RingOfIntegers.mapRingHom (algebraMap K L)) ≤
      Ideal.span {relativeForcingValue a})
    (hcong : a * d - n ∈ I.map (RingOfIntegers.mapRingHom (algebraMap K L)))
    (hunit : ∃ v : 𝓞 L, 1 - d * v ∈ I.map (RingOfIntegers.mapRingHom (algebraMap K L))) :
    a ∈ Set.range (RingOfIntegers.mapRingHom (algebraMap K L)) := by
  classical
  let g := RingOfIntegers.mapRingHom (algebraMap K L)
  let J := I.map g
  refine ringOfIntegers_mem_range_of_forcing_dvd a fun σ => ?_
  let S := RingOfIntegers.mapRingHom σ.toRingEquiv.toRingHom
  have hSg : S.comp g = g := by
    ext x
    exact σ.commutes (x : K)
  have hmap {x : 𝓞 L} (hx : x ∈ J) : S x ∈ J := by
    have he := Ideal.mem_map_of_mem S hx
    rwa [show Ideal.map S J = J by simp only [J, Ideal.map_map, hSg]] at he
  obtain ⟨k, hk⟩ := hk
  have hdL : (d : L) ≠ 0 := fun he => hd (RingOfIntegers.ext (by simpa using he))
  have hn : (n : L) = algebraMap K L k * (d : L) := (div_eq_iff hdL).mp hk
  have hSn : σ (n : L) = algebraMap K L k * σ (d : L) := by
    rw [hn, map_mul, σ.commutes]
  have hcross : S n * d = n * S d := by
    apply RingOfIntegers.ext
    change σ (n : L) * (d : L) = (n : L) * σ (d : L)
    rw [hSn, hn]
    ring
  have hdiff : (S a - a) * (S d * d) ∈ J := by
    have hσ := hmap hcong
    have he := J.sub_mem (J.mul_mem_left d hσ) (J.mul_mem_left (S d) hcong)
    have heq : (S a - a) * (S d * d) = d * S (a * d - n) - S d * (a * d - n) := by
      simp only [map_sub, map_mul]
      linear_combination hcross
    rwa [heq]
  obtain ⟨v, hv⟩ := hunit
  have hSv : 1 - S d * S v ∈ J := by
    simpa only [map_sub, map_one, map_mul] using hmap hv
  have cancel {u w x : 𝓞 L} (hu : 1 - u * w ∈ J) (hx : x * u ∈ J) : x ∈ J := by
    have he := J.add_mem (J.mul_mem_left x hu) (J.mul_mem_left w hx)
    convert he using 1; ring
  have he := cancel hv (show ((S a - a) * S d) * d ∈ J by
    simpa only [mul_assoc] using hdiff)
  exact Ideal.mem_span_singleton.mp (hI (cancel hSv he))

/-- Polynomial witness form of the congruence criterion. The modulus is
specified by two generators in the smaller ring, and ideal memberships
are expressed as explicit linear combinations in the larger ring. -/
theorem ringOfIntegers_mem_range_of_forcing_two_generators {K : Type*} [Field K]
    [NumberField K] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (a n d : 𝓞 L) (hd : d ≠ 0)
    (hk : ∃ k : K, (n : L) / (d : L) = algebraMap K L k)
    (u v : 𝓞 K)
    (hu : relativeForcingValue a ∣ RingOfIntegers.mapRingHom (algebraMap K L) u)
    (hv : relativeForcingValue a ∣ RingOfIntegers.mapRingHom (algebraMap K L) v)
    (hcong : ∃ x y : 𝓞 L, x * RingOfIntegers.mapRingHom (algebraMap K L) u +
      y * RingOfIntegers.mapRingHom (algebraMap K L) v = a * d - n)
    (hunit : ∃ z x y : 𝓞 L, x * RingOfIntegers.mapRingHom (algebraMap K L) u +
      y * RingOfIntegers.mapRingHom (algebraMap K L) v = 1 - d * z) :
    a ∈ Set.range (RingOfIntegers.mapRingHom (algebraMap K L)) := by
  let g := RingOfIntegers.mapRingHom (algebraMap K L)
  have hmap : (Ideal.span {u, v}).map g = Ideal.span {g u, g v} := by
    rw [Ideal.map_span]
    simp only [Set.image_insert_eq, Set.image_singleton]
  refine ringOfIntegers_mem_range_of_forcing_congruence a n d hd hk
    (Ideal.span {u, v}) ?_ ?_ ?_
  · change (Ideal.span {u, v}).map g ≤ _
    rw [hmap]
    apply Ideal.span_le.mpr
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact Ideal.mem_span_singleton.mpr hu
    · obtain rfl := Set.mem_singleton_iff.mp hz
      exact Ideal.mem_span_singleton.mpr hv
  · change a * d - n ∈ (Ideal.span {u, v}).map g
    rw [hmap]
    exact Ideal.mem_span_pair.mpr hcong
  · obtain ⟨z, x, y, hz⟩ := hunit
    refine ⟨z, ?_⟩
    change 1 - d * z ∈ (Ideal.span {u, v}).map g
    rw [hmap]
    exact Ideal.mem_span_pair.mpr ⟨x, y, hz⟩

end ManinKP


