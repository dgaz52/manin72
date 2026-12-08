module

public import Mathproof.Manin72Full.TotallyRealPredicate
public import Mathproof.Manin72Full.TotallyRealPositivity
public import Mathproof.ManinKPAssemble

@[expose] public section

/-!
# `ℤ` is a finite polynomial system in `𝓞 K` for `K` with at most one complex place

Lane 1 of the Manin 7.2 grind. The Davis–Denef–Pheidas–Shlapentokh predicate (ported from
PaperLib, google-deepmind/formal-papers at 642cfe6, into `TotallyRealPell` and
`TotallyRealPredicate`) is compiled into the tree's `SystemDiophantine` syntax. The only
non-polynomial ingredient of the predicate is positivity at the real places away from one
place; it is expressed through Siegel's four-square theorem (`SiegelFourSquares`, CLASSICAL),
see `TotallyRealPositivity`.
-/

open scoped NumberField
open NumberField InfinitePlace

namespace Manin72Full

open Dioph

section

variable {K : Type} [Field K] [NumberField K]

theorem mem_range_intCast_of_eq_rat {x : 𝓞 K} {q : ℚ} (hq : (x : K) = algebraMap ℚ K q) :
    x ∈ Set.range (Int.cast : ℤ → 𝓞 K) := by
  have hq_int : IsIntegral ℤ q := by
    have hK_int : IsIntegral ℤ (algebraMap ℚ K q) := hq ▸ x.2
    exact isIntegral_algebraMap_iff.mp hK_int
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq_int
  refine ⟨n, ?_⟩
  apply IsFractionRing.injective (𝓞 K) K
  change ((n : 𝓞 K) : K) = (x : K)
  rw [hq, ← hn]
  simp

theorem integerImage_eq_univ_of_finrank_eq_one (hdim : Module.finrank ℚ K = 1) :
    ManinKP.integerImage (𝓞 K) = Set.univ := by
  ext x
  simp only [Set.mem_univ, iff_true]
  have hsurj : Function.Surjective (Algebra.linearMap ℚ K) := by
    have hinj : Function.Injective (Algebra.linearMap ℚ K) := (algebraMap ℚ K).injective
    have hrank : Module.finrank ℚ ℚ = Module.finrank ℚ K := by
      rw [Module.finrank_self, hdim]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mp hinj
  obtain ⟨q, hq⟩ := hsurj (x : K)
  exact mem_range_intCast_of_eq_rat hq.symm

theorem exists_infPlace_compl_isReal (hK : nrComplexPlaces K ≤ 1) :
    ∃ w₀ : InfinitePlace K, ∀ w : InfinitePlace K, w ≠ w₀ → w.IsReal := by
  classical
  by_cases h0 : nrComplexPlaces K = 0
  · obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace K))
    refine ⟨w₀, fun w _ => ?_⟩
    by_contra hnr
    have hc : w.IsComplex := not_isReal_iff_isComplex.mp hnr
    have hpos : 0 < nrComplexPlaces K := by
      rw [nrComplexPlaces]
      exact Fintype.card_pos_iff.mpr ⟨⟨w, hc⟩⟩
    omega
  · have hpos : 0 < Fintype.card {w : InfinitePlace K // w.IsComplex} := by
      have h1 : 0 < nrComplexPlaces K := by omega
      rwa [nrComplexPlaces] at h1
    obtain ⟨⟨w₀, hw₀⟩⟩ := Fintype.card_pos_iff.mp hpos
    refine ⟨w₀, fun w hne => ?_⟩
    by_contra hnr
    have hc : w.IsComplex := not_isReal_iff_isComplex.mp hnr
    have hcard : Fintype.card {v : InfinitePlace K // v.IsComplex} ≤ 1 := by
      rwa [nrComplexPlaces] at hK
    have hsub : Subsingleton {v : InfinitePlace K // v.IsComplex} :=
      Fintype.card_le_one_iff_subsingleton.mp hcard
    have heq : (⟨w, hc⟩ : {v : InfinitePlace K // v.IsComplex}) = ⟨w₀, hw₀⟩ :=
      Subsingleton.elim _ _
    exact hne (congrArg Subtype.val heq)

/-- Some place differs from `w₀` as soon as the degree is at least two and at most one place
is complex. -/
theorem exists_ne_place (hK : nrComplexPlaces K ≤ 1) (hr1 : 1 ≤ nrRealPlaces K)
    (hdeg : 2 ≤ Module.finrank ℚ K)
    (w₀ : InfinitePlace K) : ∃ w : InfinitePlace K, w ≠ w₀ := by
  classical
  by_contra h
  push_neg at h
  have hcard : Fintype.card (InfinitePlace K) ≤ 1 :=
    Fintype.card_le_one_iff.mpr fun a b => (h a).trans (h b).symm
  have h1 := card_add_two_mul_card_eq_rank K
  have h2 := card_eq_nrRealPlaces_add_nrComplexPlaces (K := K)
  omega

macro "polyfun" : tactic =>
  `(tactic| repeat' first
    | exact IsPolyFun.var _
    | exact IsPolyFun.const _
    | apply IsPolyFun.add
    | apply IsPolyFun.sub
    | apply IsPolyFun.mul
    | apply IsPolyFun.pow
    | apply IsPolyFun.neg)

variable (SiegelK : ∀ x : K, (∀ (w : InfinitePlace K) (hw : w.IsReal),
    0 < embedding_of_isReal hw x) → ∃ a b c d : K, x = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)

include SiegelK in
/-- The unified predicate is a finite polynomial system. -/
theorem diophPred_shlapentokh {w₀ : InfinitePlace K}
    (hreal : ∀ w : InfinitePlace K, w ≠ w₀ → w.IsReal) (hne : ∃ w : InfinitePlace K, w ≠ w₀) :
    DiophPred (fun v : Unit → 𝓞 K => Shlapentokh.ShlapentokhIntPred w₀ hreal (v ())) := by
  let B : 𝓞 K := (Shlapentokh.shlapentokhBound K : 𝓞 K)
  -- variables: z = inl (), b c x₁ y₁ X_L Y_L t₁ a t₂ t₃ u v t₄ t₅ = inr 0 .. inr 13
  have hQ : DiophPred (fun v : (Unit ⊕ Fin 14) → 𝓞 K =>
      v (.inl ()) ≠ 0 ∧
      (∀ (w : InfinitePlace K) (hw : w ≠ w₀),
        0 < embedding_of_isReal (hreal w hw) ((v (.inl ()) - 1 : 𝓞 K) : K)) ∧
      v (.inr 0) ≠ 0 ∧
      v (.inr 0) = v (.inl ()) * v (.inr 1) ∧
      (∀ (w : InfinitePlace K) (hw : w ≠ w₀),
        0 < embedding_of_isReal (hreal w hw)
          ((1 - B * v (.inl ()) ^ 2 * v (.inr 0) : 𝓞 K) : K)) ∧
      (∀ (w : InfinitePlace K) (hw : w ≠ w₀),
        0 < embedding_of_isReal (hreal w hw)
          ((1 + B * v (.inl ()) ^ 2 * v (.inr 0) : 𝓞 K) : K)) ∧
      v (.inr 2) ^ 2 - (v (.inr 0) ^ 2 - 1) * v (.inr 3) ^ 2 = 1 ∧
      v (.inr 3) ≠ 0 ∧ v (.inr 3) - 1 ≠ 0 ∧ v (.inr 3) + 1 ≠ 0 ∧
      (∀ (w : InfinitePlace K) (hw : w ≠ w₀),
        0 < embedding_of_isReal (hreal w hw) ((2 * v (.inr 3) - 1 : 𝓞 K) : K)) ∧
      v (.inr 4) ^ 2 - (v (.inr 0) ^ 2 - 1) * v (.inr 5) ^ 2 = 1 ∧
      v (.inr 5) ≠ 0 ∧
      v (.inr 5) = v (.inr 3) ^ 2 * v (.inr 6) ∧
      (∀ (w : InfinitePlace K) (hw : w ≠ w₀),
        0 < embedding_of_isReal (hreal w hw) ((2 * v (.inr 4) - 1 : 𝓞 K) : K)) ∧
      v (.inr 7) ≠ 0 ∧
      (∀ (w : InfinitePlace K) (hw : w ≠ w₀),
        0 < embedding_of_isReal (hreal w hw) ((1 - B * v (.inr 7) : 𝓞 K) : K)) ∧
      (∀ (w : InfinitePlace K) (hw : w ≠ w₀),
        0 < embedding_of_isReal (hreal w hw) ((1 + B * v (.inr 7) : 𝓞 K) : K)) ∧
      v (.inr 7) - v (.inr 0) = v (.inr 4) * v (.inr 8) ∧
      v (.inr 7) - 1 = v (.inr 3) * v (.inr 9) ∧
      v (.inr 10) ^ 2 - (v (.inr 7) ^ 2 - 1) * v (.inr 11) ^ 2 = 1 ∧
      v (.inr 11) - v (.inr 3) = v (.inr 4) * v (.inr 12) ∧
      v (.inr 11) - v (.inl ()) = v (.inr 3) * v (.inr 13)) := by
    refine (DiophPred.and ?_ (DiophPred.and ?_ (DiophPred.and ?_ (DiophPred.and ?_ (DiophPred.and ?_ (DiophPred.and ?_ (DiophPred.and ?_ (DiophPred.and ?_ (DiophPred.and ?_ (DiophPred.and ?_ (DiophPred.and ?_ (DiophPred.and ?_ (DiophPred.and ?_ (DiophPred.and ?_ (DiophPred.and ?_ (DiophPred.and ?_ (DiophPred.and ?_ (DiophPred.and ?_ (DiophPred.and ?_ (DiophPred.and ?_ (DiophPred.and ?_ (DiophPred.and ?_ ?_))))))))))))))))))))))
    all_goals first
      | (refine DiophPred.ne_zero (K := K) ?_; polyfun)
      | (refine DiophPred.pos_away SiegelK hreal hne ?_; polyfun)
      | (refine DiophPred.eq ?_ ?_ <;> polyfun)
  refine DiophPred.congr (fun v => ?_) (DiophPred.exists_ hQ)
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [Shlapentokh.shlapentokhIntPred_iff]
  constructor
  · rintro ⟨u, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
      h18, h19, h20, h21, h22, h23⟩
    exact ⟨u 0, u 1, u 2, u 3, u 4, u 5, u 6, u 7, u 8, u 9, u 10, u 11, u 12, u 13,
      h1, h2, h3, h4, fun w hw => ⟨h5 w hw, h6 w hw⟩, h7, h8, h9, h10, h11, h12, h13, h14, h15,
      h16, fun w hw => ⟨h17 w hw, h18 w hw⟩, h19, h20, h21, h22, h23⟩
  · rintro ⟨b, c, x₁, y₁, X_L, Y_L, t₁, a, t₂, t₃, u, v', t₄, t₅,
      h1, h2, h3, h4, h5, h7, h8, h9, h10, h11, h12, h13, h14, h15,
      h16, h17, h19, h20, h21, h22, h23⟩
    refine ⟨![b, c, x₁, y₁, X_L, Y_L, t₁, a, t₂, t₃, u, v', t₄, t₅], ?_⟩
    simp only [Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨h1, h2, h3, h4, fun w hw => (h5 w hw).1, fun w hw => (h5 w hw).2, h7, h8, h9, h10,
      h11, h12, h13, h14, h15, h16, fun w hw => (h17 w hw).1, fun w hw => (h17 w hw).2, h19,
      h20, h21, h22, h23⟩

include SiegelK in
/-- `ℤ` is a finite polynomial system in `𝓞 K` when `K` has at most one complex place and at
least one real place, assuming Siegel's theorem for `K`. -/
theorem systemDiophantine_integers_of_siegel (hK : nrComplexPlaces K ≤ 1)
    (hr1 : 1 ≤ nrRealPlaces K) :
    ManinKP.SystemDiophantine.{0,0} (ManinKP.integerImage (𝓞 K)) := by
  classical
  by_cases hdim : Module.finrank ℚ K = 1
  · rw [integerImage_eq_univ_of_finrank_eq_one hdim]
    have := (DiophPred.true_ (R := 𝓞 K) (α := Unit)).toSystem
    simpa using this
  have hdeg : 2 ≤ Module.finrank ℚ K := by
    have := Module.finrank_pos (R := ℚ) (M := K)
    omega
  obtain ⟨w₀, hreal⟩ := exists_infPlace_compl_isReal hK
  have hne := exists_ne_place hK hr1 hdeg w₀
  have hΨ := diophPred_shlapentokh SiegelK hreal hne
  let Ψ : 𝓞 K → Prop := Shlapentokh.ShlapentokhIntPred w₀ hreal
  have h1 : DiophPred (fun v : (Unit ⊕ Fin 1) → 𝓞 K => Ψ (v (.inr 0))) :=
    DiophPred.of_unary hΨ (IsPolyFun.var _)
  have h2 : DiophPred (fun v : (Unit ⊕ Fin 1) → 𝓞 K => Ψ (v (.inr 0) + 4 * v (.inl ()))) :=
    by refine DiophPred.of_unary hΨ ?_; polyfun
  have h := (DiophPred.exists_ (h1.and h2)).toSystem
  convert h using 1
  ext z
  simp only [Set.mem_setOf_eq, Sum.elim_inl, Sum.elim_inr]
  change z ∈ Set.range (Int.cast : ℤ → 𝓞 K) ↔ _
  constructor
  · rintro ⟨n, rfl⟩
    let t : ℕ := n.natAbs + 1
    have ht : 1 ≤ t := by omega
    have htn_nonneg : 0 ≤ (t : ℤ) + n := by
      have : -(n.natAbs : ℤ) ≤ n := by simpa using neg_abs_le n
      omega
    let t' : ℕ := ((t : ℤ) + n).toNat
    have ht'_eq : (t' : ℤ) = (t : ℤ) + n := Int.toNat_of_nonneg htn_nonneg
    have ht' : 1 ≤ t' := by
      have : (1 : ℤ) ≤ (t' : ℤ) := by
        rw [ht'_eq]
        have : -(n.natAbs : ℤ) ≤ n := by simpa using neg_abs_le n
        omega
      exact_mod_cast this
    refine ⟨![(((4 * t + 1 : ℕ) : ℤ) : 𝓞 K)], ?_, ?_⟩
    · exact Shlapentokh.shlapentokhIntPred_four_mul_add_one hdeg hr1 hreal ht
    · have hZ : ((4 * t' + 1 : ℕ) : ℤ) = ((4 * t + 1 : ℕ) : ℤ) + 4 * n := by
        push_cast
        linarith [ht'_eq]
      have hc : (((4 * t' + 1 : ℕ) : ℤ) : 𝓞 K) = (((4 * t + 1 : ℕ) : ℤ) : 𝓞 K) + 4 * (n : 𝓞 K) := by
        rw [hZ]
        push_cast
        ring
      simp only [Matrix.cons_val_fin_one]
      rw [← hc]
      exact Shlapentokh.shlapentokhIntPred_four_mul_add_one hdeg hr1 hreal ht'
  · rintro ⟨u, hu0, hu1⟩
    obtain ⟨m₁, hm₁⟩ := Shlapentokh.ShlapentokhIntPred.mem_range_intCast hdeg hr1 hreal hu0
    obtain ⟨m₂, hm₂⟩ := Shlapentokh.ShlapentokhIntPred.mem_range_intCast hdeg hr1 hreal hu1
    have h4z : (4 : 𝓞 K) * z = ((m₂ - m₁ : ℤ) : 𝓞 K) := by
      push_cast
      rw [hm₁, hm₂]
      ring
    have hz_rat : (z : K) = algebraMap ℚ K ((m₂ - m₁ : ℚ) / 4) := by
      have hK' := congrArg (algebraMap (𝓞 K) K) h4z
      have hK'' : (4 : K) * (z : K) = (m₂ : K) - (m₁ : K) := by
        simpa [map_mul, map_ofNat, map_intCast] using hK'
      have h4_ne : (4 : K) ≠ 0 := by norm_num
      rw [map_div₀, map_sub, map_intCast, map_intCast, map_ofNat]
      field_simp [h4_ne]
      linear_combination hK''
    exact mem_range_intCast_of_eq_rat hz_rat

end

end Manin72Full

namespace ManinKP

/-- Lane 1 deliverable, modulo the CLASSICAL four-square theorem of Siegel: `ℤ` is a finite
polynomial system in the ring of integers of every totally real number field. -/
theorem totallyRealIntegerSystems_of_siegel (hS : Manin72Full.SiegelFourSquares) :
    TotallyRealIntegerSystems := by
  intro K _ _ _
  have hc : NumberField.InfinitePlace.nrComplexPlaces K = 0 :=
    NumberField.IsTotallyReal.nrComplexPlaces_eq_zero K
  have hr : 1 ≤ NumberField.InfinitePlace.nrRealPlaces K := by
    have h1 := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
    have h2 := Module.finrank_pos (R := ℚ) (M := K)
    omega
  exact Manin72Full.systemDiophantine_integers_of_siegel (hS K) (by omega) hr

/-- Bonus: fields with at most one complex place and at least one real place. -/
theorem integerSystems_le_one_complex_of_siegel (hS : Manin72Full.SiegelFourSquares)
    (K : Type) [Field K] [NumberField K]
    (hK : NumberField.InfinitePlace.nrComplexPlaces K ≤ 1)
    (hr : 1 ≤ NumberField.InfinitePlace.nrRealPlaces K) :
    SystemDiophantine.{0,0} (integerImage (𝓞 K)) :=
  Manin72Full.systemDiophantine_integers_of_siegel (hS K) hK hr

end ManinKP

