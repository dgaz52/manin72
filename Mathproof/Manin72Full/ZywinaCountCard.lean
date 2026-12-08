module

public import Mathproof.Manin72Full.ZywinaRegionsGood

@[expose] public section

/-! # Zywina Lemma 3.3: the count `|V_d| = 2^{|S₂|} ∏ |Φ_{d,v}| / 2^{|A|+#S∞}` (lane 16)

Zywina, *Rank one elliptic curves and rank stability*, arXiv 2505.16960, §3.2, Lemma 3.3 and the
paragraph after it. Namespace `ManinKP.ZywinaCount`.

* `card_sqCl_real`, `card_sqCl_complex`, `card_sqCl_infinitePlace`, `prod_card_sqCl_infinitePlace`:
  `|ℝ^×/□| = 2`, `|ℂ^×/□| = 1`.
* `exists_classGroup_trivial`: enlarging `S₀` by the prime factors of one ideal per class makes every
  `O_{K,T}` (`T ⊇ S₀`) a PID (finite class group + Stoll's `classGroupEquiv_stoll`).
* `card_selmerGroup_two`: if `Cl(O_{K,T})` is trivial, `|K(T,2)| = 2^{#S∞ + |T|}` (Dirichlet's
  `S`-unit theorem `finrank_sUnit_of_numberField`, `sUnitToSelmer_surjective`, and injectivity of
  `O_T^×/□ → K(T,2)`).
* `GammaSurj T A Φ`: Zywina's (3.8) (Lemma 3.2, second bullet), `gammaHom`, `card_selmer_mul_eq` (3.12).
* `prod_card_sqCl_finite`: `∏_{v∈A} |K_v^×/□| = 4^{|A|} 2^{[K:ℚ]}` from lane 13's
  `DyadicSquareClassCount` (used as is) and `card_sqCl_odd`.
* `lemma33Count_of_gammaSurj`: lane 13's `Lemma33Count A S2 (Vd (A ∪ S2) A Φ) Φ`.
* `exists_card_Vd`: `|V₁| = |V_D| = 2^{n+1}` (Lemma 3.3(ii) + `[π₁] ∈ V₁`).
-/

namespace ManinKP.ZywinaCount

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField ManinKP.ZywinaPhiHat

theorem card_sqCl_congr {F E : Type*} [Field F] [Field E] (e : F ≃+* E) :
    Nat.card (SqCl F) = Nat.card (SqCl E) :=
  Nat.card_congr (QuotientGroup.congrRangePowMonoidHom_stoll (Units.mapEquiv e.toMulEquiv) 2).toEquiv

theorem card_sqCl_real : Nat.card (SqCl ℝ) = 2 := by
  rw [Nat.card_eq_two_iff]
  refine ⟨1, QuotientGroup.mk (-1 : ℝˣ), ?_, ?_⟩
  · intro h
    have h' := (Units.modPow.mk_eq_one_iff_isSquare (u := (-1 : ℝˣ))).1 h.symm
    obtain ⟨r, hr⟩ := h'
    have : (0 : ℝ) ≤ r * r := mul_self_nonneg r
    simp at hr
    linarith
  · ext c
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    induction c using QuotientGroup.induction_on with
    | H u =>
      rcases lt_or_gt_of_ne u.ne_zero with h | h
      · right
        symm
        rw [Units.modPow.mk_eq_mk_iff_stoll]
        refine ⟨Units.mk0 (Real.sqrt (-(u : ℝ))) (by
          rw [Ne, Real.sqrt_eq_zero']; push_neg; linarith), ?_⟩
        ext
        simp only [Units.val_neg, Units.val_one, Units.val_mul, Units.val_pow_eq_pow_val,
          Units.val_mk0]
        rw [Real.sq_sqrt (by linarith)]
        ring
      · left
        refine ((Units.modPow.mk_eq_one_iff_isSquare (u := u)).2 ?_)
        exact ⟨Real.sqrt u, (Real.mul_self_sqrt h.le).symm⟩

theorem card_sqCl_complex : Nat.card (SqCl ℂ) = 1 := by
  have := Units.modPow.subsingleton_of_isAlgClosed ℂ (n := 2) two_ne_zero
  exact Nat.card_unique

variable {K : Type} [Field K] [NumberField K]

open Classical in
theorem card_sqCl_infinitePlace (w : InfinitePlace K) :
    Nat.card (SqCl w.Completion) = if w.IsReal then 2 else 1 := by
  split_ifs with h
  · rw [card_sqCl_congr (InfinitePlace.Completion.ringEquivRealOfIsReal h), card_sqCl_real]
  · rw [card_sqCl_congr (InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (InfinitePlace.not_isReal_iff_isComplex.1 h)), card_sqCl_complex]

end ManinKP.ZywinaCount

namespace ManinKP.ZywinaCount

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField ManinKP.ZywinaPhiHat
open scoped nonZeroDivisors

variable {K : Type} [Field K] [NumberField K]

/-- **Enlarging `S₀` so that `O_{K,T}` is a PID**: there is a finite set `S` of primes such that for
every finite `T ⊇ S` the class group of the ring of `T`-integers is trivial (the class group of `𝓞 K`
is finite; take the prime factors of one fractional ideal in each class). -/
theorem exists_classGroup_trivial :
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)), ∀ T : Finset (HeightOneSpectrum (𝓞 K)), S ⊆ T →
      Subsingleton (ClassGroup ((T : Set (HeightOneSpectrum (𝓞 K))).integer K)) := by
  classical
  have hI : ∀ c : ClassGroup (𝓞 K), ∃ I : (FractionalIdeal (𝓞 K)⁰ K)ˣ, ClassGroup.mk K I = c :=
    fun c => ClassGroup.induction (K := K) (fun I => ⟨I, rfl⟩) c
  choose I hIc using hI
  refine ⟨Finset.univ.biUnion fun c => (FractionalIdeal.toFinsupp (I c)).support, fun T hT => ?_⟩
  have htop : Subgroup.closure (HeightOneSpectrum.classGroupMk_stoll ''
      (T : Set (HeightOneSpectrum (𝓞 K)))) = ⊤ := by
    refine eq_top_iff.2 fun c _ => ?_
    rw [← hIc c]
    refine FractionalIdeal.mk_mem_closure_of_count_eq_zero fun v hv => ?_
    by_contra h
    apply hv
    apply hT
    rw [Finset.mem_biUnion]
    exact ⟨c, Finset.mem_univ _, Finsupp.mem_support_iff.2 (by
      rw [FractionalIdeal.toFinsupp_apply]; exact h)⟩
  have e := SInteger.classGroupEquiv_stoll K (T : Set (HeightOneSpectrum (𝓞 K)))
  rw [htop] at e
  have : Subsingleton (ClassGroup (𝓞 K) ⧸ (⊤ : Subgroup (ClassGroup (𝓞 K)))) :=
    QuotientGroup.subsingleton_quotient_top
  exact e.toEquiv.subsingleton

end ManinKP.ZywinaCount

namespace ManinKP.ZywinaCount

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField ManinKP.ZywinaPhiHat

variable {K : Type} [Field K] [NumberField K]

theorem val_eq_one_of_sq {v : HeightOneSpectrum (𝓞 K)} {w : K} (h : v.valuation K (w ^ 2) = 1) :
    v.valuation K w = 1 := by
  rw [map_pow] at h
  rcases pow_eq_one_iff.1 h with h | h
  · exact h
  · exact absurd h two_ne_zero

theorem sUnitModPowToSelmer_injective (S : Set (HeightOneSpectrum (𝓞 K))) :
    Function.Injective (sUnitModPowToSelmer K S 2) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  induction x using QuotientGroup.induction_on with
  | H x =>
    have h1 : (QuotientGroup.mk (x : Kˣ) : Units.modPow K 2) = 1 := congrArg Subtype.val hx
    obtain ⟨w, hw⟩ := (Units.modPow.mk_eq_one_iff_stoll 2).1 h1
    have hwS : w ∈ S.unit K := fun v hv => by
      apply val_eq_one_of_sq
      have := x.property v hv
      rw [← hw] at this
      simpa using this
    exact (QuotientGroup.eq_one_iff _).2 ⟨⟨w, hwS⟩, Subtype.ext (by simpa using hw)⟩

theorem card_sUnit_modPow_two (S : Set (HeightOneSpectrum (𝓞 K))) (hS : S.Finite) :
    Nat.card (S.unit K ⧸ (powMonoidHom 2 : S.unit K →* S.unit K).range) =
      2 ^ (Fintype.card (InfinitePlace K) + S.ncard) := by
  have hfg := fg_sUnit K S hS
  have e := S.unitEquivUnitsInteger K
  have : Group.FG (S.integer K)ˣ := Group.fg_of_surjective (f := e.toMonoidHom) e.surjective
  have h2 : ringChar (S.integer K) ≠ 2 := by
    rw [ringChar.eq_zero]; norm_num
  rw [Nat.card_congr (QuotientGroup.congrRangePowMonoidHom_stoll e 2).toEquiv]
  rw [show ((S.integer K)ˣ ⧸ (powMonoidHom 2 : (S.integer K)ˣ →* (S.integer K)ˣ).range) =
    Units.modPow (S.integer K) 2 from rfl, Units.card_modPow_two _ h2]
  have hr : Module.finrank ℤ (Additive (S.integer K)ˣ) = Module.finrank ℤ (Additive (S.unit K)) :=
    (MulEquiv.toAdditive e.symm).toIntLinearEquiv.finrank_eq
  rw [hr, finrank_sUnit_of_numberField K S hS, NumberField.Units.rank]
  have : 0 < Fintype.card (InfinitePlace K) := Fintype.card_pos
  congr 1
  omega

theorem card_selmerGroup_two (S : Set (HeightOneSpectrum (𝓞 K))) (hS : S.Finite)
    [Subsingleton (ClassGroup (S.integer K))] :
    Nat.card (selmerGroup (R := 𝓞 K) (K := K) (S := S) (n := 2)) =
      2 ^ (Fintype.card (InfinitePlace K) + S.ncard) := by
  rw [← card_sUnit_modPow_two S hS]
  refine (Nat.card_congr (Equiv.ofBijective _ ⟨sUnitModPowToSelmer_injective S, ?_⟩)).symm
  intro x
  obtain ⟨u, hu⟩ := sUnitToSelmer_surjective K S 2 x
  exact ⟨QuotientGroup.mk u, hu⟩

end ManinKP.ZywinaCount

namespace ManinKP.ZywinaCount

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField ManinKP.ZywinaPhiHat
  ManinKP.ZywinaRegions

variable {K : Type} [Field K] [NumberField K]

/-- **Zywina Lemma 3.2, second bullet** (surjectivity of `γ_d`, in the form (3.8)): every family of
local square classes on `A ∪ S∞` is hit by a class of `K(T,2)` modulo `Φ_{d,v}` (`v ∈ A`) and exactly
at the infinite places (`Φ_{d,w} = 1`). -/
def GammaSurj (T A : Finset (HeightOneSpectrum (𝓞 K)))
    (Φ : ∀ v : HeightOneSpectrum (𝓞 K), Subgroup (SqCl (v.adicCompletion K))) : Prop :=
  ∀ (x : ∀ v : HeightOneSpectrum (𝓞 K), SqCl (v.adicCompletion K))
    (y : ∀ w : InfinitePlace K, SqCl w.Completion),
    ∃ τ ∈ selmerGroup (R := 𝓞 K) (K := K) (S := (T : Set (HeightOneSpectrum (𝓞 K)))) (n := 2),
      (∀ v ∈ A, resSq (v.adicCompletion K) τ * (x v)⁻¹ ∈ Φ v) ∧
        ∀ w : InfinitePlace K, resSq w.Completion τ = y w

/-- The map `(τ, φ) ↦ ((res_v τ · φ_v⁻¹)_{v ∈ A}, (res_w τ)_w)` whose kernel is `V_d`. -/
noncomputable def gammaHom (T A : Finset (HeightOneSpectrum (𝓞 K)))
    (Φ : ∀ v : HeightOneSpectrum (𝓞 K), Subgroup (SqCl (v.adicCompletion K))) :
    (selmerGroup (R := 𝓞 K) (K := K) (S := (T : Set (HeightOneSpectrum (𝓞 K)))) (n := 2) ×
      ((v : A) → Φ v)) →*
      ((v : A) → SqCl ((v : HeightOneSpectrum (𝓞 K)).adicCompletion K)) ×
        ((w : InfinitePlace K) → SqCl w.Completion) where
  toFun z := (fun v => resSq _ (z.1 : SqCl K) * (z.2 v).1⁻¹,
    fun w => resSq _ (z.1 : SqCl K))
  map_one' := by
    refine Prod.ext (funext fun v => ?_) (funext fun w => ?_) <;> simp
  map_mul' a b := by
    refine Prod.ext (funext fun v => ?_) (funext fun w => ?_)
    · show resSq _ ((a.1 * b.1 : _) : SqCl K) * ((a.2 * b.2) v).1⁻¹ =
        (resSq _ (a.1 : SqCl K) * (a.2 v).1⁻¹) * (resSq _ (b.1 : SqCl K) * (b.2 v).1⁻¹)
      rw [Subgroup.coe_mul, map_mul, Pi.mul_apply, Subgroup.coe_mul, mul_inv]
      exact mul_mul_mul_comm _ _ _ _
    · simp

theorem gammaHom_surjective (T A : Finset (HeightOneSpectrum (𝓞 K)))
    (Φ : ∀ v : HeightOneSpectrum (𝓞 K), Subgroup (SqCl (v.adicCompletion K)))
    (h : GammaSurj T A Φ) : Function.Surjective (gammaHom T A Φ) := by
  classical
  rintro ⟨p, q⟩
  let x : ∀ v : HeightOneSpectrum (𝓞 K), SqCl (v.adicCompletion K) :=
    fun v => if hv : v ∈ A then p ⟨v, hv⟩ else 1
  obtain ⟨τ, hτ, hA, hw⟩ := h x q
  refine ⟨(⟨τ, hτ⟩, fun v => ⟨_, hA v v.2⟩), Prod.ext (funext fun v => ?_) (funext fun w => ?_)⟩
  · show resSq _ τ * (resSq _ τ * (x v)⁻¹)⁻¹ = p v
    rw [mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
    simp [x, v.2]
  · exact hw w

theorem card_ker_gammaHom (T A : Finset (HeightOneSpectrum (𝓞 K)))
    (Φ : ∀ v : HeightOneSpectrum (𝓞 K), Subgroup (SqCl (v.adicCompletion K))) :
    Nat.card (gammaHom T A Φ).ker = Nat.card (Vd T A Φ) := by
  refine Nat.card_congr
    { toFun := fun z => ⟨(z.1.1 : SqCl K), ?_⟩
      invFun := fun τ => ⟨(⟨τ.1, (Subgroup.mem_inf.1 τ.2).1⟩, fun v => ⟨resSq _ τ.1, ?_⟩), ?_⟩
      left_inv := ?_
      right_inv := fun τ => rfl }
  · obtain ⟨⟨τ, φ⟩, hz⟩ := z
    have hz' := (MonoidHom.mem_ker).1 hz
    have h1 := congrArg Prod.fst hz'
    have h2 := congrArg Prod.snd hz'
    refine Subgroup.mem_inf.2 ⟨τ.2, Subgroup.mem_inf.2 ⟨?_, ?_⟩⟩
    · refine Subgroup.mem_iInf.2 fun v => Subgroup.mem_iInf.2 fun hv => ?_
      have := congrFun h1 ⟨v, hv⟩
      change resSq _ (τ : SqCl K) * (φ ⟨v, hv⟩).1⁻¹ = 1 at this
      rw [mul_inv_eq_one] at this
      rw [Subgroup.mem_comap, this]
      exact (φ ⟨v, hv⟩).2
    · refine Subgroup.mem_iInf.2 fun w => ?_
      have := congrFun h2 w
      rw [Subgroup.mem_comap, Subgroup.mem_bot]
      exact this
  · have h := (Subgroup.mem_inf.1 (Subgroup.mem_inf.1 τ.2).2).1
    exact Subgroup.mem_comap.1 (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 h v) v.2)
  · rw [MonoidHom.mem_ker]
    refine Prod.ext (funext fun v => ?_) (funext fun w => ?_)
    · exact mul_inv_cancel _
    · have h := (Subgroup.mem_inf.1 (Subgroup.mem_inf.1 τ.2).2).2
      exact Subgroup.mem_bot.1 (Subgroup.mem_comap.1 (Subgroup.mem_iInf.1 h w))
  · rintro ⟨⟨τ, φ⟩, hz⟩
    have hz' := (MonoidHom.mem_ker).1 hz
    have h1 := congrArg Prod.fst hz'
    refine Subtype.ext (Prod.ext rfl (funext fun v => Subtype.ext ?_))
    have := congrFun h1 v
    change resSq _ (τ : SqCl K) * (φ v).1⁻¹ = 1 at this
    exact (mul_inv_eq_one.1 this)

/-- The counting identity behind (3.12): `|K(T,2)| · ∏_{v∈A} |Φ_v| = |V_d| · ∏_{v∈A} |K_v^×/□| ·
∏_w |K_w^×/□|`, given the surjectivity of `γ_d`. -/
theorem card_selmer_mul_eq (T A : Finset (HeightOneSpectrum (𝓞 K)))
    (Φ : ∀ v : HeightOneSpectrum (𝓞 K), Subgroup (SqCl (v.adicCompletion K)))
    (h : GammaSurj T A Φ) :
    Nat.card (selmerGroup (R := 𝓞 K) (K := K) (S := (T : Set (HeightOneSpectrum (𝓞 K))))
        (n := 2)) * ∏ v ∈ A, Nat.card (Φ v) =
      Nat.card (Vd T A Φ) * ((∏ v ∈ A, Nat.card (SqCl (v.adicCompletion K))) *
        ∏ w : InfinitePlace K, Nat.card (SqCl w.Completion)) := by
  have key := MonoidHom.card_ker_mul_card_range (gammaHom T A Φ)
  rw [MonoidHom.range_eq_top.2 (gammaHom_surjective T A Φ h), card_ker_gammaHom,
    Subgroup.card_top, Nat.card_prod, Nat.card_prod, Nat.card_pi, Nat.card_pi, Nat.card_pi] at key
  rw [← Finset.prod_coe_sort A, ← Finset.prod_coe_sort A (fun v => Nat.card (SqCl _))]
  exact key.symm

end ManinKP.ZywinaCount

namespace ManinKP.ZywinaCount

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField ManinKP.ZywinaPhiHat
  ManinKP.ZywinaRegions

variable {K : Type} [Field K] [NumberField K]

theorem prod_card_sqCl_infinitePlace :
    ∏ w : InfinitePlace K, Nat.card (SqCl w.Completion) = 2 ^ InfinitePlace.nrRealPlaces K := by
  classical
  rw [Finset.prod_congr rfl fun w _ => card_sqCl_infinitePlace w, Finset.prod_ite,
    Finset.prod_const, Finset.prod_const_one, mul_one, InfinitePlace.nrRealPlaces,
    Fintype.card_subtype]

/-- The local index product of Lemma 3.3 over the finite places of `A ⊇ {v | 2}`:
`∏_{v∈A} |K_v^×/□| = 4^{|A|} · 2^{[K:ℚ]}` (dyadic part = `DyadicSquareClassCount`, odd part =
lane 13's `card_sqCl_odd`). -/
theorem prod_card_sqCl_finite (hDy : DyadicSquareClassCount) (A : Finset (HeightOneSpectrum (𝓞 K)))
    (hdy : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ A) :
    ∏ v ∈ A, Nat.card (SqCl (v.adicCompletion K)) = 4 ^ A.card * 2 ^ Module.finrank ℚ K := by
  classical
  rw [← Finset.prod_filter_mul_prod_filter_not A (fun v => (2 : 𝓞 K) ∈ v.asIdeal)]
  have h1 := hDy K A hdy
  have h2 : ∏ v ∈ A.filter (fun v => ¬ (2 : 𝓞 K) ∈ v.asIdeal),
      Nat.card (SqCl (v.adicCompletion K)) = 4 ^ (A.filter (fun v => ¬ (2 : 𝓞 K) ∈ v.asIdeal)).card := by
    rw [Finset.prod_congr rfl fun v hv => card_sqCl_odd v (Finset.mem_filter.1 hv).2,
      Finset.prod_const]
  have h3 := Finset.card_filter_add_card_filter_not (s := A)
    (fun v : HeightOneSpectrum (𝓞 K) => (2 : 𝓞 K) ∈ v.asIdeal)
  convert congrArg₂ (· * ·) h1 h2 using 1
  rw [← h3, pow_add]
  ring

/-- **Zywina Lemma 3.3(i)** (lane 13's `Lemma33Count`) for `V_d = Vd T A Φ`, `T = A ∪ S₂`, from the
surjectivity of `γ_d` (Lemma 3.2), `O_{K,T}` a PID, the dyadic index count and `A ⊇ {v | 2}`. -/
theorem lemma33Count_of_gammaSurj [DecidableEq (HeightOneSpectrum (𝓞 K))] (hDy : DyadicSquareClassCount)
    (A S2 : Finset (HeightOneSpectrum (𝓞 K))) (hdisj : Disjoint A S2)
    (hdy : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ A)
    (Φ : ∀ v : HeightOneSpectrum (𝓞 K), Subgroup (SqCl (v.adicCompletion K)))
    [Subsingleton (ClassGroup (((A ∪ S2 : Finset _) : Set (HeightOneSpectrum (𝓞 K))).integer K))]
    (h : GammaSurj (A ∪ S2) A Φ) :
    Lemma33Count A S2 (Vd (A ∪ S2) A Φ) Φ := by
  have key := card_selmer_mul_eq (A ∪ S2) A Φ h
  rw [card_selmerGroup_two _ (Finset.finite_toSet _), Set.ncard_coe_finset,
    Finset.card_union_of_disjoint hdisj, prod_card_sqCl_finite hDy A hdy,
    prod_card_sqCl_infinitePlace, ← InfinitePlace.card_add_two_mul_card_eq_rank,
    InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces] at key
  unfold Lemma33Count
  rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
  generalize InfinitePlace.nrRealPlaces K = r at key ⊢
  generalize InfinitePlace.nrComplexPlaces K = s at key ⊢
  generalize ∏ v ∈ A, Nat.card (Φ v) = P at key ⊢
  generalize Nat.card (Vd (A ∪ S2) A Φ) = V at key ⊢
  generalize A.card = a at key ⊢
  generalize S2.card = b at key ⊢
  have h4 : (4 : ℕ) ^ a = 2 ^ a * 2 ^ a := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, mul_pow]
  rw [h4] at key
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 ^ (a + (r + s)) by positivity)
  calc 2 ^ (a + (r + s)) * (V * 2 ^ (a + (r + s)))
      = V * (2 ^ a * 2 ^ a * 2 ^ (r + 2 * s) * 2 ^ r) := by ring
    _ = 2 ^ (r + s + (a + b)) * P := key.symm
    _ = 2 ^ (a + (r + s)) * (2 ^ b * P) := by ring

end ManinKP.ZywinaCount

namespace ManinKP.ZywinaCount

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField ManinKP.ZywinaPhiHat
  ManinKP.ZywinaRegions

variable {K : Type} [Field K] [NumberField K]

theorem Vd_le_selmer (T A : Finset (HeightOneSpectrum (𝓞 K)))
    (Φ : ∀ v : HeightOneSpectrum (𝓞 K), Subgroup (SqCl (v.adicCompletion K))) :
    Vd T A Φ ≤ selmerGroup (R := 𝓞 K) (K := K) (S := (T : Set (HeightOneSpectrum (𝓞 K)))) (n := 2) :=
  inf_le_left

instance finite_Vd (T A : Finset (HeightOneSpectrum (𝓞 K)))
    (Φ : ∀ v : HeightOneSpectrum (𝓞 K), Subgroup (SqCl (v.adicCompletion K))) :
    Finite (Vd T A Φ) := by
  have := finite_selmerGroup_of_numberField_stoll K (T : Set (HeightOneSpectrum (𝓞 K))) 2
    (Finset.finite_toSet T)
  exact Finite.of_injective _ (Subgroup.inclusion_injective (Vd_le_selmer T A Φ))

theorem exists_card_eq_two_pow (V : Subgroup (SqCl K)) [Finite V] :
    ∃ k, Nat.card V = 2 ^ k := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp : IsPGroup 2 V := fun g => ⟨1, by
    rw [pow_one]; exact Subtype.ext (Units.modPow.pow_eq_one (g : SqCl K))⟩
  exact hp.exists_card_eq

/-- **`|V₁| = |V_D| = 2^{n+1}`** (Zywina, after Lemma 3.3): from Lemma 3.3(i) for both `d`, Lemma
3.1(f) (`∏ |Φ_{1,v}| = ∏ |Φ_{D,v}|`) and a nontrivial class (`[π₁]`) in `V₁`. This is the `hV` of lane
13's `h33_of_lemma33` and the `card V_d ≤ 2^(n+1)` of lane 14's `zywina_lemma34`, for both `d`. -/
theorem exists_card_Vd (A S2 : Finset (HeightOneSpectrum (𝓞 K))) (V₁ V_D : Subgroup (SqCl K))
    [Finite V₁]
    (Φ₁ Φ_D : ∀ v : HeightOneSpectrum (𝓞 K), Subgroup (SqCl (v.adicCompletion K)))
    (h₁ : Lemma33Count A S2 V₁ Φ₁) (h_D : Lemma33Count A S2 V_D Φ_D)
    (hf : ∏ v ∈ A, Nat.card (Φ₁ v) = ∏ v ∈ A, Nat.card (Φ_D v))
    (P : SqCl K) (hP1 : P ≠ 1) (hP : P ∈ V₁) :
    ∃ n : ℕ, Nat.card V₁ = 2 ^ (n + 1) ∧ Nat.card V_D = 2 ^ (n + 1) := by
  unfold Lemma33Count at h₁ h_D
  have heq : Nat.card V₁ = Nat.card V_D := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 ^ (A.card + Fintype.card (InfinitePlace K)) by
      positivity)
    rw [h₁, h_D, hf]
  obtain ⟨k, hk⟩ := exists_card_eq_two_pow V₁
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [pow_zero, Nat.card_eq_one_iff_unique] at hk
    have := hk.1.elim ⟨P, hP⟩ ⟨1, V₁.one_mem⟩
    exact hP1 (congrArg Subtype.val this)
  refine ⟨k - 1, ?_, ?_⟩
  · rw [hk, Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)]
  · rw [← heq, hk, Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)]

end ManinKP.ZywinaCount

