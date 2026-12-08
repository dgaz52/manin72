module

public import Mathproof.Manin72Full.ZywinaSelmer
public import Mathproof.Manin72Full.ZywinaPhiHat

@[expose] public section

/-! # Lane 9 → lane 10 glue: `Nat.card (selPhi (zA a b d) (zB a b d)) = 2`

Zywina's Lemma 3.10 (`ManinKP.ZywinaSelmer.phiSelmer_eq`, `selmer_eq_of_data`) is stated for an
arbitrary subgroup `Sel ≤ Kˣ/Kˣ²`; here it is specialised to lane 10's
`ManinKP.ZywinaPhiHat.selPhi` and turned into the cardinality statement `h310₁`/`h310D` consumed
by `ManinKP.ZywinaPhiHat.phiHatSelmer_card`. -/

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField

namespace ManinKP.ZywinaSelmer

open ManinKP.ZywinaPhiHat

theorem card_eq_two_of_coe_eq_pair {G : Type*} [Group G] (H : Subgroup G) (g : G)
    (h : (H : Set G) = {1, g}) (hg : g ≠ 1) : Nat.card H = 2 := by
  have : Nat.card H = Nat.card ((H : Set G)) := rfl
  rw [this, h, Nat.card_coe_set_eq, Set.ncard_pair (Ne.symm hg)]

/-- **Zywina, Lemma 3.10, for lane 10's `selPhi`, from the data** (general `π₁` form, so that it
can be used with Zywina's exact `S₃` of Lemma 3.4, as `zywina_lemma39` requires). -/
theorem card_selPhi_eq_two_of_data {K : Type*} [Field K] [NumberField K] (a b d : K)
    (T : Set (HeightOneSpectrum (𝓞 K)))
    (q₁ q₂ p₀ : HeightOneSpectrum (𝓞 K)) (hq₁ : q₁ ∉ T) (hq₂ : q₂ ∉ T)
    (A g P : Units.modPow K 2)
    (hSel : selPhi (zA a b d) (zB a b d) ≤
      selmerGroup (R := 𝓞 K) (K := K) (S := T ∪ {q₁, q₂}) (n := 2))
    (hA : A ∈ selmerGroup (R := 𝓞 K) (K := K) (S := T ∪ {q₁, q₂}) (n := 2))
    (hA₁ : q₁.valuationOfNeZeroMod 2 A = Multiplicative.ofAdd 1)
    (hA₂ : q₂.valuationOfNeZeroMod 2 A = 1)
    (hg : g ∈ selPhi (zA a b d) (zB a b d))
    (hg₂ : q₂.valuationOfNeZeroMod 2 g = Multiplicative.ofAdd 1)
    (hT₀ : ∀ τ ∈ selmerGroup (R := 𝓞 K) (K := K) (S := T) (n := 2), locRes p₀ τ = 1)
    (hA₀ : locRes p₀ A ≠ 1) (hSel₀ : ∀ σ ∈ selPhi (zA a b d) (zB a b d), locRes p₀ σ = 1)
    (hkill : ∀ τ ∈ selmerGroup (R := 𝓞 K) (K := K) (S := T) (n := 2),
      τ ∈ selPhi (zA a b d) (zB a b d) → τ = 1 ∨ τ = P)
    (hP : P ∈ selPhi (zA a b d) (zB a b d) → P = 1) (hg1 : g ≠ 1) :
    Nat.card (selPhi (zA a b d) (zB a b d)) = 2 :=
  card_eq_two_of_coe_eq_pair _ g (selmer_eq_of_data T q₁ q₂ p₀ hq₁ hq₂ _ A g P hSel hA hA₁ hA₂
    hg hg₂ hT₀ hA₀ hSel₀ hkill hP) hg1

/-- **Zywina, Lemma 3.10, for lane 10's `selPhi`, from `MultiquadraticFrobenius`** (`π₁ = 1`
form: `p₀`, `S₃` chosen before `a, b, d`). -/
theorem card_selPhi_eq_two (hF : MultiquadraticFrobenius) {K : Type} [Field K] [NumberField K]
    (T F : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ (p₀ : HeightOneSpectrum (𝓞 K)) (S₃ : Finset (HeightOneSpectrum (𝓞 K))),
      p₀ ∉ F ∧ (∀ p ∈ S₃, p ∉ F) ∧
      ∀ (a b d : K) (A g : Units.modPow K 2) (q₁ q₂ : HeightOneSpectrum (𝓞 K)), q₁ ∉ T → q₂ ∉ T →
        selPhi (zA a b d) (zB a b d) ≤
          selmerGroup (R := 𝓞 K) (K := K) (S := (↑T ∪ {q₁, q₂} : Set _)) (n := 2) →
        A ∈ selmerGroup (R := 𝓞 K) (K := K) (S := (↑T ∪ {q₁, q₂} : Set _)) (n := 2) →
        q₁.valuationOfNeZeroMod 2 A = Multiplicative.ofAdd 1 →
        q₂.valuationOfNeZeroMod 2 A = 1 →
        g ∈ selPhi (zA a b d) (zB a b d) → q₂.valuationOfNeZeroMod 2 g = Multiplicative.ofAdd 1 →
        locRes p₀ A ≠ 1 → (∀ σ ∈ selPhi (zA a b d) (zB a b d), locRes p₀ σ = 1) →
        (∀ σ ∈ selPhi (zA a b d) (zB a b d), ∀ p ∈ S₃, locRes p σ = 1) → g ≠ 1 →
        Nat.card (selPhi (zA a b d) (zB a b d)) = 2 := by
  obtain ⟨p₀, S₃, h0, h3, h⟩ := phiSelmer_eq hF T F
  exact ⟨p₀, S₃, h0, h3, fun a b d A g q₁ q₂ hq₁ hq₂ hSel hA hA₁ hA₂ hg hg₂ hA₀ hSel₀ hSel₃ hg1 =>
    card_eq_two_of_coe_eq_pair _ g
      (h _ A g q₁ q₂ hq₁ hq₂ hSel hA hA₁ hA₂ hg hg₂ hA₀ hSel₀ hSel₃) hg1⟩

end ManinKP.ZywinaSelmer

