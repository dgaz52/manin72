module

public import Mathproof.Manin72Full.Kai.TypeIIIdealGen
public import Mathproof.Manin72Full.Kai.TypeIIIdealMoment

@[expose] public section

/-! # F2 (KaiCor92U2 campaign): Vaughan's Type II term as a bilinear sum over ideals

* `typeII_vaughan_swap`: for `x = pt β v ≠ 0` with `(x) = a · J(v)`,
  `Σ_v conv3 (J v) f g · e(⟨θ, v⟩) =
     Σ_{𝔪, 𝔢 ∈ I_X} (Σ_{𝔡 | 𝔪} f(𝔡)) g(𝔢) Σ_{v : (pt β v) = a𝔪𝔢} e(⟨θ, v⟩)`,
  whenever `N(J v) ≤ X` on the box. The right side is the left side of `typeII_ideal_sq_le`
  (after splitting `𝔪` by ideal class and dyadic range), with `A(𝔪) = Σ_{𝔡 | 𝔪} f(𝔡)`, `B = g`.
* `divisorSum_truncGt_eq_zero`: for `f = μ_{>U}`, `A(𝔪) = 0` when `N𝔪 ≤ U`.
-/

set_option linter.unusedSectionVars false

namespace ManinKP.Kai.TypeII

open ManinKP.PrimeAP3 NumberField Module Finset

open scoped Classical

variable {K : Type*} [Field K] [NumberField K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma absNorm_le_of_dvd {d c : Ideal (𝓞 K)} (hc : c ≠ ⊥) (h : d ∣ c) :
    (Ideal.absNorm d : ℝ) ≤ Ideal.absNorm c := by
  have hle : Ideal.absNorm d ≤ Ideal.absNorm c :=
    Nat.le_of_dvd (absNorm_pos hc) (map_dvd Ideal.absNorm h)
  exact_mod_cast hle

/-- Vaughan's coefficient `A(𝔪) = Σ_{𝔡 | 𝔪} μ_{>U}(𝔡)` vanishes for `N𝔪 ≤ U`. -/
lemma divisorSum_truncGt_eq_zero {U : ℝ} {𝔪 : Ideal (𝓞 K)} (h𝔪 : 𝔪 ≠ ⊥)
    (h : (Ideal.absNorm 𝔪 : ℝ) ≤ U) (f : Ideal (𝓞 K) → ℝ) :
    ∑ d ∈ idealDivs 𝔪, truncGt U f d = 0 := by
  refine sum_eq_zero fun d hd => ?_
  unfold truncGt
  rw [if_neg]
  rw [not_lt]
  exact (absNorm_le_of_dvd h𝔪 ((mem_idealDivs h𝔪).mp hd)).trans h

/-- **Vaughan's Type II term, sums swapped.** -/
theorem typeII_vaughan_swap {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a)
    (S : Set (ι → ℝ)) (R : ℤ) (Jf : (ι → ℤ) → Ideal (𝓞 K))
    (hJ : ∀ v ∈ latticeIn S R, pt β v ≠ 0 → Ideal.span {pt β v} = a * Jf v)
    {X : ℝ} (hX0 : 0 ≤ X)
    (hX : ∀ v ∈ latticeIn S R, pt β v ≠ 0 → (Ideal.absNorm (Jf v) : ℝ) ≤ X)
    (f g : Ideal (𝓞 K) → ℝ) (θ : ι → ℝ) :
    ∑ v ∈ (latticeIn S R).filter (fun v => pt β v ≠ 0),
        ((conv3 (Jf v) f g : ℝ) : ℂ) * eK (ph θ v) =
      ∑ 𝔪 ∈ idealsNormLe K X, ∑ 𝔢 ∈ idealsNormLe K X,
        ((∑ d ∈ idealDivs 𝔪, f d : ℝ) : ℂ) * ((g 𝔢 : ℝ) : ℂ) *
          ∑ v ∈ (latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢),
            eK (ph θ v) := by
  have ha0 : a ≠ 0 := ha
  -- pointwise
  have hpt : ∀ v ∈ latticeIn S R, pt β v ≠ 0 →
      conv3 (Jf v) f g = ∑ 𝔪 ∈ idealsNormLe K X, ∑ 𝔢 ∈ idealsNormLe K X,
        if Ideal.span {pt β v} = a * 𝔪 * 𝔢 then (∑ d ∈ idealDivs 𝔪, f d) * g 𝔢 else 0 := by
    intro v hv hv0
    have hJ0 : Jf v ≠ ⊥ := by
      intro h0
      have h1 := hJ v hv hv0
      rw [h0, Ideal.mul_bot, Ideal.span_singleton_eq_bot] at h1
      exact hv0 h1
    have hsub : idealDivs (Jf v) ⊆ idealsNormLe K X := by
      intro d hd
      have hd' := (mem_idealDivs hJ0).mp hd
      rw [mem_idealsNormLe hX0]
      exact ⟨ne_bot_of_dvd hJ0 hd', (absNorm_le_of_dvd hJ0 hd').trans (hX v hv hv0)⟩
    have hiff : ∀ 𝔪 𝔢 : Ideal (𝓞 K),
        𝔪 * 𝔢 = Jf v ↔ Ideal.span {pt β v} = a * 𝔪 * 𝔢 := by
      intro 𝔪 𝔢
      rw [hJ v hv hv0, mul_assoc]
      constructor
      · intro h; rw [h]
      · intro h; exact (mul_left_cancel₀ ha0 h).symm
    calc conv3 (Jf v) f g
        = ∑ 𝔪 ∈ idealDivs (Jf v), ∑ 𝔢 ∈ idealDivs (Jf v),
            if 𝔪 * 𝔢 = Jf v then (∑ d ∈ idealDivs 𝔪, f d) * g 𝔢 else 0 :=
          conv3_eq_sum_pairs hJ0 f g
      _ = ∑ 𝔪 ∈ idealsNormLe K X, ∑ 𝔢 ∈ idealDivs (Jf v),
            if 𝔪 * 𝔢 = Jf v then (∑ d ∈ idealDivs 𝔪, f d) * g 𝔢 else 0 :=
          sum_subset hsub fun 𝔪 _ hnot => sum_eq_zero fun 𝔢 _ =>
            if_neg fun h => hnot ((mem_idealDivs hJ0).mpr ⟨𝔢, h.symm⟩)
      _ = ∑ 𝔪 ∈ idealsNormLe K X, ∑ 𝔢 ∈ idealsNormLe K X,
            if 𝔪 * 𝔢 = Jf v then (∑ d ∈ idealDivs 𝔪, f d) * g 𝔢 else 0 :=
          sum_congr rfl fun 𝔪 _ => sum_subset hsub fun 𝔢 _ hnot =>
            if_neg fun h => hnot ((mem_idealDivs hJ0).mpr ⟨𝔪, by rw [← h, mul_comm]⟩)
      _ = _ := sum_congr rfl fun 𝔪 _ => sum_congr rfl fun 𝔢 _ => by
          rw [if_congr (hiff 𝔪 𝔢) rfl rfl]
  -- the generators of `a𝔪𝔢` are nonzero
  have hF : ∀ 𝔪 ∈ idealsNormLe K X, ∀ 𝔢 ∈ idealsNormLe K X,
      ∑ v ∈ (latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢), eK (ph θ v) =
        ∑ v ∈ (latticeIn S R).filter (fun v => pt β v ≠ 0),
          if Ideal.span {pt β v} = a * 𝔪 * 𝔢 then eK (ph θ v) else 0 := by
    intro 𝔪 h𝔪 𝔢 h𝔢
    have hm0 := ((mem_idealsNormLe hX0).mp h𝔪).1
    have he0 := ((mem_idealsNormLe hX0).mp h𝔢).1
    rw [← sum_filter, filter_filter]
    refine sum_congr ?_ (fun _ _ => rfl)
    ext v
    rw [mem_filter, mem_filter]
    constructor
    · rintro ⟨hv, hs⟩
      refine ⟨hv, ?_, hs⟩
      intro h0
      rw [h0, Ideal.span_singleton_eq_bot.mpr rfl] at hs
      exact mul_ne_zero (mul_ne_zero ha hm0) he0 hs.symm
    · rintro ⟨hv, _, hs⟩
      exact ⟨hv, hs⟩
  calc ∑ v ∈ (latticeIn S R).filter (fun v => pt β v ≠ 0),
        ((conv3 (Jf v) f g : ℝ) : ℂ) * eK (ph θ v)
      = ∑ v ∈ (latticeIn S R).filter (fun v => pt β v ≠ 0),
          ∑ 𝔪 ∈ idealsNormLe K X, ∑ 𝔢 ∈ idealsNormLe K X,
            if Ideal.span {pt β v} = a * 𝔪 * 𝔢 then
              ((∑ d ∈ idealDivs 𝔪, f d : ℝ) : ℂ) * ((g 𝔢 : ℝ) : ℂ) * eK (ph θ v) else 0 := by
        refine sum_congr rfl fun v hv => ?_
        obtain ⟨hvl, hv0⟩ := mem_filter.mp hv
        rw [hpt v hvl hv0, Complex.ofReal_sum, sum_mul]
        refine sum_congr rfl fun 𝔪 _ => ?_
        rw [Complex.ofReal_sum, sum_mul]
        refine sum_congr rfl fun 𝔢 _ => ?_
        split_ifs <;> simp
    _ = ∑ 𝔪 ∈ idealsNormLe K X, ∑ 𝔢 ∈ idealsNormLe K X,
          ∑ v ∈ (latticeIn S R).filter (fun v => pt β v ≠ 0),
            if Ideal.span {pt β v} = a * 𝔪 * 𝔢 then
              ((∑ d ∈ idealDivs 𝔪, f d : ℝ) : ℂ) * ((g 𝔢 : ℝ) : ℂ) * eK (ph θ v) else 0 := by
        rw [sum_comm]
        exact sum_congr rfl fun 𝔪 _ => sum_comm
    _ = _ := by
        refine sum_congr rfl fun 𝔪 h𝔪 => sum_congr rfl fun 𝔢 h𝔢 => ?_
        rw [hF 𝔪 h𝔪 𝔢 h𝔢, mul_sum]
        refine sum_congr rfl fun v _ => ?_
        split_ifs <;> simp

end ManinKP.Kai.TypeII
