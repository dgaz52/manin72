module

public import Mathproof.Manin72Full.Kai.BoxFourierAvg

@[expose] public section

/-! # F5: from element sums over an `H`-fundamental set to orbit sums over ideals

* `subgroupTwisted_of_eval_one`: if every `h ∈ H` is `≡ 1 (mod q)` and `λ_T(h) = 1`, then
  `Φ λ_T` is `H`-invariant for every `q`-periodic `Φ`.
* `sum_fundamental_eq_orbit`: if the finite set `P ⊆ a ∖ 0` meets every `H`-orbit of nonzero
  `x ∈ a` with `N(x a⁻¹) ≤ X` exactly once, and `F` is `H`-invariant, then
  `Σ_{x ∈ P} Λ^a(x) F(x) = Σ_{N J ≤ X} Λ_K(J) · orbitVal a R F J`.
-/

namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField Module Finset NumberField.InfinitePlace

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma BoxFourier.exists_span_eq_mul {a : Ideal (𝓞 K)} {x : 𝓞 K} (hx : x ∈ a) :
    ∃ J : Ideal (𝓞 K), Ideal.span {x} = a * J := by
  have h : Ideal.span {x} ≤ a := by
    rw [Ideal.span_le, Set.singleton_subset_iff]; exact hx
  exact Ideal.dvd_iff_le.2 h

lemma BoxFourier.span_unit_mul (u : (𝓞 K)ˣ) (x : 𝓞 K) :
    Ideal.span {(u : 𝓞 K) * x} = Ideal.span {x} :=
  Ideal.span_singleton_mul_left_unit u.isUnit x

/-- If `H ≡ 1 (mod q)` and `λ_T` is trivial on `H`, then `Φ λ_T` is `H`-invariant. -/
theorem subgroupTwisted_of_eval_one {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) {q : ℕ}
    {Φ : (ι → ℤ) → ℂ} (hΦ : QPeriodic q Φ) {H : Subgroup (𝓞 K)ˣ} {T : InfType K}
    (hq : ∀ h : (𝓞 K)ˣ, h ∈ H → ∃ y : 𝓞 K, (h : 𝓞 K) = 1 + (q : ℤ) • y)
    (hT : ∀ h : (𝓞 K)ˣ, h ∈ H → T.eval ((h : 𝓞 K) : K) = 1) : SubgroupTwisted H β Φ T := by
  intro h hh x hx hx0
  obtain ⟨y, hy⟩ := hq h hh
  unfold heckeVal
  have e1 : (h : 𝓞 K) * x = x + (q : ℤ) • (y * x) := by
    rw [hy, add_mul, one_mul, smul_mul_assoc]
  have e2 : ((((h : 𝓞 K) * x : 𝓞 K)) : K) = ((h : 𝓞 K) : K) * (x : K) := map_mul _ _ _
  rw [e2, T.eval_mul _ _ (BoxFourier.unit_coe_ne_zero h) (RingOfIntegers.coe_ne_zero_iff.2 hx0),
    hT h hh, one_mul, e1, BoxFourier.resPart_add_zsmul β hΦ hx (a.mul_mem_left _ hx)]

/-- **Fundamental-set fold.** -/
theorem sum_fundamental_eq_orbit {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) {H : Subgroup (𝓞 K)ˣ}
    {R : Finset (𝓞 K)ˣ} (hR : IsUnitTransversal H R) (X : ℝ) (P : Finset (𝓞 K))
    (hP1 : ∀ x ∈ P, x ∈ a ∧ x ≠ 0 ∧ idealOf a x ∈ idealsUpTo K X)
    (hP2 : ∀ x : 𝓞 K, x ∈ a → x ≠ 0 → idealOf a x ∈ idealsUpTo K X →
      ∃! h : (𝓞 K)ˣ, h ∈ H ∧ (h : 𝓞 K) * x ∈ P)
    (F : 𝓞 K → ℂ)
    (hF : ∀ h : (𝓞 K)ˣ, h ∈ H → ∀ y : 𝓞 K, y ∈ a → y ≠ 0 → F ((h : 𝓞 K) * y) = F y) :
    ∑ x ∈ P, (vonMangoldtA a x : ℂ) * F x =
      ∑ J ∈ idealsUpTo K X, (vonMangoldtK J : ℂ) * orbitVal a R F J := by
  classical
  rw [sum_vonMangoldtA_fold ha P (fun x hx => BoxFourier.exists_span_eq_mul (hP1 x hx).1) F]
  have hsubset : P.image (idealOf a) ⊆ idealsUpTo K X :=
    Finset.image_subset_iff.2 (fun x hx => (hP1 x hx).2.2)
  have hinner : ∀ J ∈ P.image (idealOf a),
      ∑ x ∈ P.filter (fun x => Ideal.span {x} = a * J), F x = orbitVal a R F J := by
    intro J hJ
    obtain ⟨x0, hx0P, rfl⟩ := Finset.mem_image.1 hJ
    obtain ⟨hx0a, hx00, hx0X⟩ := hP1 x0 hx0P
    have hspan0 : Ideal.span {x0} = a * idealOf a x0 :=
      span_eq_idealOf (BoxFourier.exists_span_eq_mul hx0a).choose_spec
    rw [orbitVal_eq_of_span hR F hF (idealOf a x0) x0 hx00 hspan0]
    symm
    have hspanη : ∀ η : (𝓞 K)ˣ, Ideal.span {(η : 𝓞 K) * x0} = a * idealOf a x0 := fun η => by
      rw [BoxFourier.span_unit_mul]; exact hspan0
    have hη : ∀ η : (𝓞 K)ˣ, ∃! h : (𝓞 K)ˣ, h ∈ H ∧ (h : 𝓞 K) * ((η : 𝓞 K) * x0) ∈ P :=
      fun η => hP2 ((η : 𝓞 K) * x0) (a.mul_mem_left _ hx0a) (mul_ne_zero η.ne_zero hx00)
        (by rw [idealOf_eq ha (hspanη η)]; exact hx0X)
    choose τ hτ hτu using hη
    refine Finset.sum_bij (fun η _ => ((τ η : (𝓞 K)ˣ) : 𝓞 K) * ((η : 𝓞 K) * x0)) ?_ ?_ ?_ ?_
    · intro η _
      refine Finset.mem_filter.2 ⟨(hτ η).2, ?_⟩
      rw [BoxFourier.span_unit_mul]; exact hspanη η
    · intro η hηR η' hη'R he
      have he' : ((τ η * η : (𝓞 K)ˣ) : 𝓞 K) * x0 = ((τ η' * η' : (𝓞 K)ˣ) : 𝓞 K) * x0 := by
        rw [Units.val_mul, Units.val_mul, mul_assoc, mul_assoc]; exact he
      have he2 : τ η * η = τ η' * η' := Units.ext (mul_right_cancel₀ hx00 he')
      have h3 : η⁻¹ * η' ∈ H := by
        have h5 := H.mul_mem (hτ η).1 (H.inv_mem (hτ η').1)
        have e : τ η * (τ η')⁻¹ = η⁻¹ * η' := by
          rw [← div_eq_mul_inv, inv_mul_eq_div, div_eq_div_iff_mul_eq_mul]
          exact he2.trans (mul_comm _ _)
        rwa [e] at h5
      obtain ⟨ρ, _, hρu⟩ := hR η'
      have e1 := hρu η ⟨hηR, h3⟩
      have e2 := hρu η' ⟨hη'R, by rw [inv_mul_cancel]; exact H.one_mem⟩
      exact e1.trans e2.symm
    · intro x hx
      obtain ⟨hxP, hxs⟩ := Finset.mem_filter.1 hx
      obtain ⟨u, hu⟩ : Associated x0 x := by
        rw [← Ideal.span_singleton_eq_span_singleton]; exact hspan0.trans hxs.symm
      obtain ⟨η, ⟨hηR, hηH⟩, _⟩ := hR u
      have hx' : (((η⁻¹ * u : (𝓞 K)ˣ)) : 𝓞 K) * ((η : 𝓞 K) * x0) = x := by
        have hu' : η⁻¹ * u * η = u := by rw [mul_comm η⁻¹ u, inv_mul_cancel_right]
        rw [← mul_assoc, ← Units.val_mul, hu', mul_comm]; exact hu
      have hτη : η⁻¹ * u = τ η := hτu η (η⁻¹ * u) ⟨hηH, by rw [hx']; exact hxP⟩
      exact ⟨η, hηR, by rw [← hτη]; exact hx'⟩
    · intro η _
      exact (hF _ (hτ η).1 _ (a.mul_mem_left _ hx0a) (mul_ne_zero η.ne_zero hx00)).symm
  rw [Finset.sum_congr rfl (fun J hJ => by rw [hinner J hJ])]
  refine Finset.sum_subset hsubset (fun J hJ hJn => ?_)
  by_cases hJ0 : J = ⊥
  · subst hJ0
    simp [vonMangoldtK_bot]
  by_cases hPr : (a * J).IsPrincipal
  · exfalso
    have hgs : Ideal.span {@Submodule.IsPrincipal.generator _ _ _ _ _ (a * J) hPr} = a * J :=
      @Submodule.IsPrincipal.span_singleton_generator _ _ _ _ _ (a * J) hPr
    have hga : @Submodule.IsPrincipal.generator _ _ _ _ _ (a * J) hPr ∈ a :=
      Ideal.mul_le_left (I := a) (J := J)
        (@Submodule.IsPrincipal.generator_mem _ _ _ _ _ (a * J) hPr)
    have hg0 : @Submodule.IsPrincipal.generator _ _ _ _ _ (a * J) hPr ≠ 0 := by
      intro h0
      have hbot : a * J = ⊥ :=
        (@Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero _ _ _ _ _ (a * J) hPr).2 h0
      rcases mul_eq_zero.1 hbot with h | h
      · exact ha h
      · exact hJ0 h
    obtain ⟨h, ⟨_, hmem⟩, _⟩ := hP2 _ hga hg0 (by rw [idealOf_eq ha hgs]; exact hJ)
    apply hJn
    refine Finset.mem_image.2 ⟨_, hmem, ?_⟩
    exact idealOf_eq ha (by rw [BoxFourier.span_unit_mul]; exact hgs)
  · unfold orbitVal
    simp [dif_neg hPr]

end ManinKP.Kai
