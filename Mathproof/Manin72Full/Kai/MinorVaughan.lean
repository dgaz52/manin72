module

public import Mathproof.Manin72Full.Kai.MinorMobius

@[expose] public section

/-! # K3: Vaughan's identity over the ideals of `𝓞_K`

Piece (a). Unconditional. Notation: `Λ = vonMangoldtK`, `μ = mobiusK`, `N = Ideal.absNorm`,
`D(𝔠) = idealDivs 𝔠`. Triple convolutions `Σ_{𝔡𝔢𝔣 = 𝔠}` are written as
`Σ_{𝔡, 𝔢 ∈ D(𝔠), 𝔡𝔢 | 𝔠}` (the third factor `𝔣` is determined by cancellation).

* `sum_idealDivs_mobiusK_mul_dvd`: `Σ_{𝔡 : 𝔡𝔢 | 𝔠} μ(𝔡) = [𝔢 = 𝔠]` for `𝔢 | 𝔠`.
* `sum_idealDivs_vonMangoldtK_mul_dvd`: `Σ_{𝔢 : 𝔡𝔢 | 𝔠} Λ(𝔢) = log N𝔠 − log N𝔡` for `𝔡 | 𝔠`.
* `vaughan_identity_ideal`: for `𝔠 ≠ 0` and any `U, V`,
  `Λ(𝔠) = Λ_{≤V}(𝔠) + Σ_{𝔡|𝔠} μ_{≤U}(𝔡) (log N𝔠 − log N𝔡)
          − Σ_{𝔡𝔢|𝔠} μ_{≤U}(𝔡) Λ_{≤V}(𝔢) + Σ_{𝔡𝔢|𝔠} μ_{>U}(𝔡) Λ_{>V}(𝔢)`.
-/

namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField Finset

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical

/-- `{𝔡 ∈ D(𝔠) : 𝔡𝔢 | 𝔠} = D(𝔤)` when `𝔠 = 𝔢𝔤`. -/
lemma filter_mul_dvd_eq {c e g : Ideal (𝓞 K)} (hc : c ≠ ⊥) (hceg : c = e * g) :
    (idealDivs c).filter (fun d => d * e ∣ c) = idealDivs g := by
  have he : e ≠ ⊥ := by rintro rfl; exact hc (by rw [hceg]; simp)
  have hg : g ≠ ⊥ := by rintro rfl; exact hc (by rw [hceg]; simp)
  ext d
  rw [mem_filter, mem_idealDivs hc, mem_idealDivs hg, hceg, mul_comm d e,
    mul_dvd_mul_iff_left he]
  exact ⟨fun h => h.2, fun h => ⟨h.trans (dvd_mul_left g e), h⟩⟩

theorem sum_idealDivs_mobiusK_mul_dvd {c e : Ideal (𝓞 K)} (hc : c ≠ ⊥) (he : e ∣ c) :
    ∑ d ∈ idealDivs c, (if d * e ∣ c then mobiusK d else 0) = if e = c then 1 else 0 := by
  obtain ⟨g, hceg⟩ := he
  have he0 : e ≠ ⊥ := by rintro rfl; exact hc (by rw [hceg]; simp)
  have hg0 : g ≠ ⊥ := by rintro rfl; exact hc (by rw [hceg]; simp)
  rw [← sum_filter, filter_mul_dvd_eq hc hceg, sum_idealDivs_mobiusK g hg0]
  have hiff : g = ⊤ ↔ e = c := by
    constructor
    · rintro rfl; rw [hceg, Ideal.mul_top]
    · intro h
      have : e * g = e * 1 := by rw [mul_one, ← hceg, h]
      rw [mul_left_cancel₀ he0 this, Ideal.one_eq_top]
  by_cases h : g = ⊤
  · rw [if_pos h, if_pos (hiff.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]

theorem sum_idealDivs_vonMangoldtK_mul_dvd {c d : Ideal (𝓞 K)} (hc : c ≠ ⊥) (hd : d ∣ c) :
    ∑ e ∈ idealDivs c, (if d * e ∣ c then vonMangoldtK e else 0) =
      Real.log (Ideal.absNorm c) - Real.log (Ideal.absNorm d) := by
  obtain ⟨g, hcdg⟩ := hd
  have hd0 : d ≠ ⊥ := by rintro rfl; exact hc (by rw [hcdg]; simp)
  have hg0 : g ≠ ⊥ := by rintro rfl; exact hc (by rw [hcdg]; simp)
  have hfilt : (idealDivs c).filter (fun e => d * e ∣ c) = idealDivs g := by
    ext e
    rw [mem_filter, mem_idealDivs hc, mem_idealDivs hg0, hcdg, mul_dvd_mul_iff_left hd0]
    exact ⟨fun h => h.2, fun h => ⟨h.trans (dvd_mul_left g d), h⟩⟩
  rw [← sum_filter, hfilt, sum_idealDivs_vonMangoldtK g hg0, hcdg, map_mul, Nat.cast_mul,
    Real.log_mul (by exact_mod_cast (absNorm_pos hd0).ne')
      (by exact_mod_cast (absNorm_pos hg0).ne')]
  ring

/-- `f` truncated to `N𝔡 ≤ X`. -/
noncomputable def truncLe (X : ℝ) (f : Ideal (𝓞 K) → ℝ) (d : Ideal (𝓞 K)) : ℝ :=
  if (Ideal.absNorm d : ℝ) ≤ X then f d else 0

/-- `f` truncated to `N𝔡 > X`. -/
noncomputable def truncGt (X : ℝ) (f : Ideal (𝓞 K) → ℝ) (d : Ideal (𝓞 K)) : ℝ :=
  if X < (Ideal.absNorm d : ℝ) then f d else 0

lemma truncGt_eq (X : ℝ) (f : Ideal (𝓞 K) → ℝ) (d : Ideal (𝓞 K)) :
    truncGt X f d = f d - truncLe X f d := by
  unfold truncGt truncLe
  by_cases h : X < (Ideal.absNorm d : ℝ)
  · rw [if_pos h, if_neg (not_le.mpr h)]; ring
  · rw [if_neg h, if_pos (not_lt.mp h)]; ring

/-- The triple convolution `Σ_{𝔡𝔢𝔣 = 𝔠} f(𝔡) g(𝔢)`. -/
noncomputable def conv3 (c : Ideal (𝓞 K)) (f g : Ideal (𝓞 K) → ℝ) : ℝ :=
  ∑ d ∈ idealDivs c, ∑ e ∈ idealDivs c, if d * e ∣ c then f d * g e else 0

/-- **Vaughan's identity over the ideals of `𝓞_K`.** -/
theorem vaughan_identity_ideal (c : Ideal (𝓞 K)) (hc : c ≠ ⊥) (U V : ℝ) :
    vonMangoldtK c =
      truncLe V vonMangoldtK c
      + ∑ d ∈ idealDivs c, truncLe U mobiusK d *
          (Real.log (Ideal.absNorm c) - Real.log (Ideal.absNorm d))
      - conv3 c (truncLe U mobiusK) (truncLe V vonMangoldtK)
      + conv3 c (truncGt U mobiusK) (truncGt V vonMangoldtK) := by
  have hcc : c ∈ idealDivs c := (mem_idealDivs hc).mpr dvd_rfl
  -- pointwise expansion of the last convolution
  have hpt : ∀ d e : Ideal (𝓞 K),
      (if d * e ∣ c then truncGt U mobiusK d * truncGt V vonMangoldtK e else 0) =
        (if d * e ∣ c then mobiusK d else 0) * truncGt V vonMangoldtK e
        - truncLe U mobiusK d * (if d * e ∣ c then vonMangoldtK e else 0)
        + (if d * e ∣ c then truncLe U mobiusK d * truncLe V vonMangoldtK e else 0) := by
    intro d e
    rw [truncGt_eq U mobiusK, truncGt_eq V vonMangoldtK]
    split_ifs <;> ring
  have h1 : ∑ d ∈ idealDivs c, ∑ e ∈ idealDivs c,
      (if d * e ∣ c then mobiusK d else 0) * truncGt V vonMangoldtK e =
        truncGt V vonMangoldtK c := by
    rw [Finset.sum_comm]
    have : ∀ e ∈ idealDivs c, ∑ d ∈ idealDivs c,
        (if d * e ∣ c then mobiusK d else 0) * truncGt V vonMangoldtK e =
          if e = c then truncGt V vonMangoldtK e else 0 := by
      intro e he
      rw [← Finset.sum_mul, sum_idealDivs_mobiusK_mul_dvd hc ((mem_idealDivs hc).mp he)]
      split_ifs <;> ring
    rw [sum_congr rfl this, sum_ite_eq', if_pos hcc]
  have h2 : ∑ d ∈ idealDivs c, ∑ e ∈ idealDivs c,
      truncLe U mobiusK d * (if d * e ∣ c then vonMangoldtK e else 0) =
        ∑ d ∈ idealDivs c, truncLe U mobiusK d *
          (Real.log (Ideal.absNorm c) - Real.log (Ideal.absNorm d)) := by
    refine sum_congr rfl fun d hd => ?_
    rw [← Finset.mul_sum, sum_idealDivs_vonMangoldtK_mul_dvd hc ((mem_idealDivs hc).mp hd)]
  have hconv : conv3 c (truncGt U mobiusK) (truncGt V vonMangoldtK) =
      truncGt V vonMangoldtK c
      - ∑ d ∈ idealDivs c, truncLe U mobiusK d *
          (Real.log (Ideal.absNorm c) - Real.log (Ideal.absNorm d))
      + conv3 c (truncLe U mobiusK) (truncLe V vonMangoldtK) := by
    unfold conv3
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [h1, h2]
  rw [hconv, truncGt_eq V vonMangoldtK c]
  ring

end ManinKP.Kai
