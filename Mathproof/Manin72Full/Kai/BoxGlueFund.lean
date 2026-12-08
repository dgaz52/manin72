module

public import Mathproof.Manin72Full.Kai.BoxFourierFund

@[expose] public section

/-! # F8: `H`-fundamental finite sets exist, and sums over them do not depend on the choice

`sum_fundamental_eq_orbit` (F5) and `smooth_cell_sum` / `sharp_cell_sum` (F8) take a finite set
`P ⊆ a ∖ {0}` that meets every `H`-orbit of the nonzero `x ∈ a` with `N((x)/a) ≤ X` exactly once.

* `exists_fundamental_finset`: such a `P` exists for every transversal `R` of `𝓞_K^×/H`.
* `sum_fundamental_indep`: for `H`-invariant `F`, `Σ_{x ∈ P} Λ^a(x) F(x)` is the same for all
  such `P` (so a geometric choice of `P`, e.g. a normalised lift, may be used freely).
-/

namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField Module Finset NumberField.InfinitePlace

variable {K : Type*} [Field K] [NumberField K]

theorem exists_fundamental_finset {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) {H : Subgroup (𝓞 K)ˣ}
    {R : Finset (𝓞 K)ˣ} (hR : IsUnitTransversal H R) (X : ℝ) :
    ∃ P : Finset (𝓞 K),
      (∀ x ∈ P, x ∈ a ∧ x ≠ 0 ∧ idealOf a x ∈ idealsUpTo K X) ∧
      (∀ x : 𝓞 K, x ∈ a → x ≠ 0 → idealOf a x ∈ idealsUpTo K X →
        ∃! h : (𝓞 K)ˣ, h ∈ H ∧ (h : 𝓞 K) * x ∈ P) := by
  classical
  let g : Ideal (𝓞 K) → 𝓞 K := fun J =>
    if h : ∃ y : 𝓞 K, Ideal.span {y} = a * J then h.choose else 0
  have hg : ∀ J : Ideal (𝓞 K), (∃ y : 𝓞 K, Ideal.span {y} = a * J) →
      Ideal.span {g J} = a * J := by
    intro J h
    show Ideal.span {(if h : ∃ y : 𝓞 K, Ideal.span {y} = a * J then h.choose else 0)} = a * J
    rw [dif_pos h]
    exact h.choose_spec
  have hg0 : ∀ J : Ideal (𝓞 K), J ≠ ⊥ → (∃ y : 𝓞 K, Ideal.span {y} = a * J) → g J ≠ 0 := by
    intro J hJ h h0
    have h1 := hg J h
    rw [h0] at h1
    have h2 : a * J = ⊥ := h1.symm.trans (Ideal.span_singleton_eq_bot.2 rfl)
    rcases Ideal.mul_eq_bot.1 h2 with h3 | h3
    · exact ha h3
    · exact hJ h3
  have hspan : ∀ (η : (𝓞 K)ˣ) (J : Ideal (𝓞 K)), (∃ y : 𝓞 K, Ideal.span {y} = a * J) →
      Ideal.span {((η⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * g J} = a * J := fun η J h => by
    rw [BoxFourier.span_unit_mul, hg J h]
  refine ⟨((idealsUpTo K X).filter fun J => J ≠ ⊥ ∧ ∃ y : 𝓞 K, Ideal.span {y} = a * J).biUnion
    fun J => R.image fun η => ((η⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * g J, ?_, ?_⟩
  · intro x hx
    obtain ⟨J, hJ, hxJ⟩ := Finset.mem_biUnion.1 hx
    obtain ⟨hJX, hJ0, hJp⟩ := Finset.mem_filter.1 hJ
    obtain ⟨η, _, rfl⟩ := Finset.mem_image.1 hxJ
    have hs := hspan η J hJp
    refine ⟨?_, mul_ne_zero (Units.ne_zero _) (hg0 J hJ0 hJp), ?_⟩
    · have hmem : ((η⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * g J ∈ Ideal.span {((η⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * g J} :=
        Ideal.mem_span_singleton_self _
      rw [hs] at hmem
      exact (Ideal.mul_le_inf.trans inf_le_left : a * J ≤ a) hmem
    · rw [idealOf_eq ha hs]
      exact hJX
  · intro x hx hx0 hJX
    have hxJ : Ideal.span {x} = a * idealOf a x :=
      span_eq_idealOf (BoxFourier.exists_span_eq_mul hx).choose_spec
    have hJ0 : idealOf a x ≠ ⊥ := by
      intro h0
      rw [h0] at hxJ
      have : Ideal.span {x} = ⊥ := hxJ.trans (Ideal.mul_bot a)
      exact hx0 (Ideal.span_singleton_eq_bot.1 this)
    have hJp : ∃ y : 𝓞 K, Ideal.span {y} = a * idealOf a x := ⟨x, hxJ⟩
    have hJmem : idealOf a x ∈
        (idealsUpTo K X).filter fun J => J ≠ ⊥ ∧ ∃ y : 𝓞 K, Ideal.span {y} = a * J :=
      Finset.mem_filter.2 ⟨hJX, hJ0, hJp⟩
    have hass : Associated x (g (idealOf a x)) :=
      Ideal.span_singleton_eq_span_singleton.1 (hxJ.trans (hg _ hJp).symm)
    obtain ⟨u, hu⟩ := hass
    obtain ⟨η, ⟨hηR, hηH⟩, huniq⟩ := hR u
    have hkey : ∀ η' : (𝓞 K)ˣ, (((η'⁻¹ * u : (𝓞 K)ˣ)) : 𝓞 K) * x =
        ((η'⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * g (idealOf a x) := fun η' => by
      rw [Units.val_mul, ← hu]; ring
    refine ⟨η⁻¹ * u, ⟨hηH, ?_⟩, ?_⟩
    · rw [hkey η]
      exact Finset.mem_biUnion.2 ⟨_, hJmem, Finset.mem_image.2 ⟨η, hηR, rfl⟩⟩
    · rintro h' ⟨hh'H, hh'P⟩
      obtain ⟨J', hJ', hx'⟩ := Finset.mem_biUnion.1 hh'P
      obtain ⟨_, _, hJ'p⟩ := Finset.mem_filter.1 hJ'
      obtain ⟨η', hη'R, he⟩ := Finset.mem_image.1 hx'
      have hs1 : Ideal.span {(h' : 𝓞 K) * x} = a * idealOf a x := by
        rw [BoxFourier.span_unit_mul, hxJ]
      have hs2 : Ideal.span {(h' : 𝓞 K) * x} = a * J' := by
        rw [← he]; exact hspan η' J' hJ'p
      have hJJ : J' = idealOf a x := mul_left_cancel₀ ha (hs2.symm.trans hs1)
      rw [hJJ, ← hkey η'] at he
      have he' : η'⁻¹ * u = h' := Units.ext (mul_right_cancel₀ hx0 he)
      have hη' : η' = η := huniq η' ⟨hη'R, by rw [he']; exact hh'H⟩
      rw [← he', hη']

/-- Sums of `H`-invariant functions over `H`-fundamental sets do not depend on the set. -/
theorem sum_fundamental_indep {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) {H : Subgroup (𝓞 K)ˣ}
    {R : Finset (𝓞 K)ˣ} (hR : IsUnitTransversal H R) (X : ℝ) (P P' : Finset (𝓞 K))
    (hP1 : ∀ x ∈ P, x ∈ a ∧ x ≠ 0 ∧ idealOf a x ∈ idealsUpTo K X)
    (hP2 : ∀ x : 𝓞 K, x ∈ a → x ≠ 0 → idealOf a x ∈ idealsUpTo K X →
      ∃! h : (𝓞 K)ˣ, h ∈ H ∧ (h : 𝓞 K) * x ∈ P)
    (hP1' : ∀ x ∈ P', x ∈ a ∧ x ≠ 0 ∧ idealOf a x ∈ idealsUpTo K X)
    (hP2' : ∀ x : 𝓞 K, x ∈ a → x ≠ 0 → idealOf a x ∈ idealsUpTo K X →
      ∃! h : (𝓞 K)ˣ, h ∈ H ∧ (h : 𝓞 K) * x ∈ P')
    (F : 𝓞 K → ℂ)
    (hF : ∀ h : (𝓞 K)ˣ, h ∈ H → ∀ y : 𝓞 K, y ∈ a → y ≠ 0 → F ((h : 𝓞 K) * y) = F y) :
    ∑ x ∈ P, (vonMangoldtA a x : ℂ) * F x = ∑ x ∈ P', (vonMangoldtA a x : ℂ) * F x := by
  rw [sum_fundamental_eq_orbit ha hR X P hP1 hP2 F hF,
    sum_fundamental_eq_orbit ha hR X P' hP1' hP2' F hF]

end ManinKP.Kai
