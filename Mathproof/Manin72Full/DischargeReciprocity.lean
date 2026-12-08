module

public import Mathproof.Manin72Full.ZywinaSelmer

@[expose] public section

/-!
# Hilbert reciprocity bridge (lane P2)

`QuadraticReciprocityK` (conic form, `HilbertSolvable` over `K_v` and `w.Completion`) from the
norm-equation product formula `NormSymbolProductFormula`, which is TauCeti's
`hilbertSymbol_productFormula` + `hasFiniteMulSupport_hilbertSymbol_unitAtFinitePlace` with
`hilbertSymbol` unfolded (TauCeti: `hilbertSymbol a b = if ∃ x y, b = x^2 - a*y^2 then 1 else -1`).
-/

namespace ManinKP.DischargeReciprocity

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField

open Classical in
/-- The norm-equation Hilbert symbol (definitionally TauCeti's `hilbertSymbol` on units). -/
noncomputable def normSym {F : Type*} [Field F] (a b : F) : ℤˣ :=
  if ∃ x y : F, b = x ^ 2 - a * y ^ 2 then 1 else -1

theorem normSym_eq_one_iff {F : Type*} [Field F] (a b : F) :
    normSym a b = 1 ↔ ∃ x y : F, b = x ^ 2 - a * y ^ 2 := by
  classical
  unfold normSym
  split_ifs with h
  · simp [h]
  · simp only [h, iff_false]; decide

theorem normSym_ne_one {F : Type*} [Field F] {a b : F} (h : normSym a b ≠ 1) :
    normSym a b = -1 := by
  classical
  unfold normSym at h ⊢
  split_ifs at h ⊢ with h'
  · exact absurd rfl h
  · rfl

/-- The conic `aX² + bY² = Z²` has a nontrivial point iff `b` is a norm `x² - a y²`. -/
theorem hilbertSolvable_iff_exists {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) {a b : F}
    (ha : a ≠ 0) :
    ZywinaSelmer.HilbertSolvable F a b ↔ ∃ x y : F, b = x ^ 2 - a * y ^ 2 := by
  constructor
  · rintro ⟨X, Y, Z, hne, h⟩
    by_cases hY : Y = 0
    · subst hY
      have hX : X ≠ 0 := by
        rintro rfl
        have hZ : Z = 0 := by
          have : Z ^ 2 = 0 := by rw [← h]; ring
          exact pow_eq_zero_iff (two_ne_zero) |>.mp this
        rcases hne with h1 | h1 | h1
        · exact h1 rfl
        · exact h1 rfl
        · exact h1 hZ
      have has : a = (Z / X) ^ 2 := by
        field_simp
        linear_combination h
      set s := Z / X with hs
      have hs0 : s ≠ 0 := by
        rintro h0
        rw [h0] at has
        exact ha (by simpa using has)
      refine ⟨(b + 1) / 2, (b - 1) / (2 * s), ?_⟩
      rw [has]
      field_simp
      ring
    · refine ⟨Z / Y, X / Y, ?_⟩
      field_simp
      linear_combination h
  · rintro ⟨x, y, h⟩
    refine ⟨y, 1, x, Or.inr (Or.inl one_ne_zero), ?_⟩
    rw [h]; ring

theorem hilbertSolvable_ringEquiv {F L : Type*} [Field F] [Field L] (e : F ≃+* L) (a b : F) :
    ZywinaSelmer.HilbertSolvable F a b ↔ ZywinaSelmer.HilbertSolvable L (e a) (e b) := by
  constructor
  · rintro ⟨x, y, z, hne, h⟩
    refine ⟨e x, e y, e z, ?_, ?_⟩
    · rcases hne with h1 | h1 | h1
      · exact Or.inl ((map_ne_zero e).mpr h1)
      · exact Or.inr (Or.inl ((map_ne_zero e).mpr h1))
      · exact Or.inr (Or.inr ((map_ne_zero e).mpr h1))
    · have := congrArg e h
      simpa [map_add, map_mul, map_pow] using this
  · rintro ⟨x, y, z, hne, h⟩
    refine ⟨e.symm x, e.symm y, e.symm z, ?_, ?_⟩
    · rcases hne with h1 | h1 | h1
      · exact Or.inl ((map_ne_zero e.symm).mpr h1)
      · exact Or.inr (Or.inl ((map_ne_zero e.symm).mpr h1))
      · exact Or.inr (Or.inr ((map_ne_zero e.symm).mpr h1))
    · apply e.injective
      simpa [map_add, map_mul, map_pow] using h

theorem hilbertSolvable_of_isSquare_right {F : Type*} [Field F] (a : F) {b : F}
    (hb : IsSquare b) : ZywinaSelmer.HilbertSolvable F a b := by
  obtain ⟨r, hr⟩ := hb
  exact ⟨0, 1, r, Or.inr (Or.inl one_ne_zero), by rw [hr]; ring⟩

variable {K : Type} [Field K] [NumberField K]

theorem two_ne_zero_of_algebra {L : Type*} [Field L] [Algebra K L] : (2 : L) ≠ 0 := by
  have : (algebraMap K L) 2 ≠ 0 := (map_ne_zero _).mpr two_ne_zero
  rwa [map_ofNat] at this

lemma ringEquivReal_algebraMap' (w : InfinitePlace K) (hw : w.IsReal) (x : K) :
    InfinitePlace.Completion.ringEquivRealOfIsReal hw (algebraMap K w.Completion x) =
      InfinitePlace.embedding_of_isReal hw x := by
  rw [InfinitePlace.Completion.ringEquivRealOfIsReal_apply, InfinitePlace.Completion.algebraMap_apply]
  exact InfinitePlace.Completion.extensionEmbeddingOfIsReal_coe hw _

lemma isSquare_complexCompletion (w : InfinitePlace K) (hw : w.IsComplex) (u : w.Completion) :
    IsSquare u := by
  set e := InfinitePlace.Completion.ringEquivComplexOfIsComplex hw
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (e u) (by norm_num : 0 < 2)
  refine ⟨e.symm r, ?_⟩
  apply e.injective
  rw [map_mul, RingEquiv.apply_symm_apply, ← sq, hr]

open Classical in
/-- **Hilbert's product formula for the norm-equation symbol** (TauCeti
`TauCeti.hilbertSymbol_productFormula` + `hasFiniteMulSupport_hilbertSymbol_unitAtFinitePlace`,
with `hilbertSymbol` unfolded). -/
def NormSymbolProductFormula : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (a b : K), a ≠ 0 → b ≠ 0 →
    (Function.mulSupport fun v : HeightOneSpectrum (𝓞 K) =>
        normSym (algebraMap K (v.adicCompletion K) a) (algebraMap K (v.adicCompletion K) b)).Finite ∧
    (∏ᶠ v : HeightOneSpectrum (𝓞 K),
        normSym (algebraMap K (v.adicCompletion K) a) (algebraMap K (v.adicCompletion K) b)) *
      ∏ w : {w : InfinitePlace K // w.IsReal},
        normSym (InfinitePlace.embedding_of_isReal w.2 a) (InfinitePlace.embedding_of_isReal w.2 b)
      = 1

theorem neg_one_pow_eq_one_iff_even' (n : ℕ) : ((-1 : ℤˣ) ^ n = 1) ↔ Even n :=
  neg_one_pow_eq_one_iff_even (by decide)

open Classical in
/-- `QuadraticReciprocityK` from the norm-symbol product formula. -/
theorem quadraticReciprocityK_of_productFormula (H : NormSymbolProductFormula) :
    ZywinaSelmer.QuadraticReciprocityK := by
  intro K _ _ a b ha hb
  obtain ⟨hfin, hprod⟩ := H K a b ha hb
  set f : HeightOneSpectrum (𝓞 K) → ℤˣ := fun v =>
    normSym (algebraMap K (v.adicCompletion K) a) (algebraMap K (v.adicCompletion K) b) with hf
  have hloc : ∀ v : HeightOneSpectrum (𝓞 K),
      ZywinaSelmer.HilbertSolvable (v.adicCompletion K) (algebraMap K _ a) (algebraMap K _ b) ↔
        f v = 1 := by
    intro v
    rw [hf, normSym_eq_one_iff]
    exact hilbertSolvable_iff_exists (two_ne_zero_of_algebra (K := K))
      ((map_ne_zero _).mpr ha)
  -- infinite places
  set h : InfinitePlace K → ℤˣ := fun w =>
    if ZywinaSelmer.HilbertSolvable w.Completion (algebraMap K _ a) (algebraMap K _ b)
    then 1 else -1 with hh
  have hreal : ∀ w : {w : InfinitePlace K // w.IsReal},
      normSym (InfinitePlace.embedding_of_isReal w.2 a) (InfinitePlace.embedding_of_isReal w.2 b)
        = h w.1 := by
    intro w
    have e1 := hilbertSolvable_ringEquiv (InfinitePlace.Completion.ringEquivRealOfIsReal w.2)
      (algebraMap K w.1.Completion a) (algebraMap K w.1.Completion b)
    rw [ringEquivReal_algebraMap', ringEquivReal_algebraMap'] at e1
    have e2 : ZywinaSelmer.HilbertSolvable ℝ (InfinitePlace.embedding_of_isReal w.2 a)
        (InfinitePlace.embedding_of_isReal w.2 b) ↔
        normSym (InfinitePlace.embedding_of_isReal w.2 a)
          (InfinitePlace.embedding_of_isReal w.2 b) = 1 := by
      rw [normSym_eq_one_iff]
      exact hilbertSolvable_iff_exists (two_ne_zero : (2 : ℝ) ≠ 0) ((map_ne_zero _).mpr ha)
    have e1 := e1.trans e2
    rw [hh]
    dsimp only
    split_ifs with hs
    · exact e1.mp hs
    · exact normSym_ne_one (fun h1 => hs (e1.mpr h1))
  have hcplx : ∀ w : InfinitePlace K, ¬ w.IsReal → h w = 1 := by
    intro w hw
    rw [hh]; dsimp only
    rw [if_pos]
    exact hilbertSolvable_of_isSquare_right _
      (isSquare_complexCompletion w (InfinitePlace.not_isReal_iff_isComplex.mp hw) _)
  let Sf : Finset (HeightOneSpectrum (𝓞 K)) := hfin.toFinset
  let Si : Finset (InfinitePlace K) := Finset.univ.filter fun w =>
    ¬ ZywinaSelmer.HilbertSolvable w.Completion (algebraMap K _ a) (algebraMap K _ b)
  refine ⟨Sf, Si, fun v => ?_, fun w => ?_, ?_⟩
  · simp only [Sf, Set.Finite.mem_toFinset, Function.mem_mulSupport, ne_eq]
    rw [hloc v]
  · simp only [Si, Finset.mem_filter, Finset.mem_univ, true_and]
  · -- finite part
    have hF : (∏ᶠ v, f v) = (-1) ^ Sf.card := by
      rw [finprod_eq_prod_of_mulSupport_subset f (s := Sf) (by simp [Sf])]
      rw [← Finset.prod_const]
      refine Finset.prod_congr rfl fun v hv => ?_
      simp only [Sf, Set.Finite.mem_toFinset, Function.mem_mulSupport] at hv
      exact normSym_ne_one hv
    have hI : (∏ w : {w : InfinitePlace K // w.IsReal},
        normSym (InfinitePlace.embedding_of_isReal w.2 a)
          (InfinitePlace.embedding_of_isReal w.2 b)) = (-1) ^ Si.card := by
      rw [Fintype.prod_congr _ _ hreal]
      rw [← Finset.prod_subtype (Finset.univ.filter fun w : InfinitePlace K => w.IsReal)
        (fun w => by simp) (fun w => h w)]
      rw [Finset.prod_filter_of_ne (fun w _ hw => by
        by_contra hr; exact hw (hcplx w hr))]
      rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    rw [hF, hI, ← pow_add] at hprod
    exact (neg_one_pow_eq_one_iff_even' _).mp hprod

end ManinKP.DischargeReciprocity
