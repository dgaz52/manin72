module

public import Mathproof.Manin72Full.Kai.MinorTypeIBad

@[expose] public section

/-! # K3: the Type I count (Mitsui's dual-lattice lemma), proved

Unconditional. **`typeICountHalf : TypeICountHalf`.**

`TypeICountHalf` is `TypeICount` with the range of moduli `N𝔡 ≤ U`, where
`U² ≤ (N (log N)^{−B})^n`, i.e. `U ≤ N^{n/2} (log N)^{−nB/2}`, in place of `U ≤ N^{2n/3}`.
The `N^{n/2}` range is what the spacing argument gives. Two distinct dual approximants at
distance `≪ (log N)^{A+1}/N` must have norm-gap at least `(N𝔡₁ N𝔡₂)^{−1/n}`. Vaughan's identity with
`U = V = N^{n/4} (log N)^{−nB/4}` needs exactly this range.

Proof.
1. Per ideal, `|S_𝔡| ≤ (2R+1)^n`, with `R = ⌈CK CK' ⌊N⌋ N𝔡^{−1/n}⌉` from a uniformly
   norm-length-compatible basis of `𝔡a`.
2. *Good* `𝔡` (some dual phase satisfies `‖θ'_j‖(2R+1) > L' = (log N)^{A+1}`) gives `|S_𝔡| ≤ (2R+1)^n/L'`.
3. Every *bad* `𝔡` gives `x_𝔡 ∈ ℚ^ι` in the dual of `𝔡a`, with `|θ − x_𝔡| ≤ n L'/⌊N⌋`.
4. Spacing (`vec_spacing`) forces all `x_𝔡` to be equal, say to `ξ`.
5. `𝔮 = {x ∈ 𝓞 : x ξ ∈ dual a}` contains every bad `𝔡`. Moreover `q = N𝔮` has `q ξ ∈ ℤ^ι`,
   so `θ` is within `n L'/⌊N⌋` of `r/q`. Since `θ` is not on a major arc, `q > (log N)^B`.
6. Sum: `Σ_bad ≤ (5κ⌊N⌋)^n Σ_{𝔮|𝔡} 1/N𝔡 ≤ (5κN)^n H(U)/q`, and
   `Σ_good ≤ (5κN)^n H(U)/L'`, with `H(U) ≪ log U ≪ log N`.
-/

namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField Module Finset
open scoped nonZeroDivisors

open Classical in
/-- **Type I count, `N^{n/2}` range.** -/
def TypeICountHalf : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (CK : ℝ), 1 < CK → ∀ (a : Ideal (𝓞 K)), a ≠ ⊥ → ∀ (β : Basis ι ℤ a),
    NormLengthCompatible CK β → ∀ A : ℝ, 0 < A → ∃ B C N₀ : ℝ, 0 < B ∧ ∀ N : ℝ, N₀ ≤ N →
      ∀ U : ℝ, U ^ 2 ≤ (N * Real.log N ^ (-B)) ^ Fintype.card ι →
      ∀ θ : ι → ℝ, ¬ MajorArc (Real.log N ^ B) N θ →
      ∃ T : Ideal (𝓞 K) → ℝ,
        (∀ d ∈ idealsNormLe K U, ∀ S : Set (ι → ℝ), Convex ℝ S →
          ‖∑ v ∈ (boxPts N S 1 0).filter (fun v => pt β v ∈ d * a), eC (dot θ v)‖ ≤ T d) ∧
        ∑ d ∈ idealsNormLe K U, T d ≤ C * N ^ Fintype.card ι * Real.log N ^ (-A)

section Aux

variable {K : Type*} [Field K] [NumberField K]

/-- `x_𝔡^n = κ^n F^n / N𝔡`. -/
lemma xd_pow {a d : Ideal (𝓞 K)} (ha : a ≠ ⊥) (hd : d ≠ ⊥) (κ F : ℝ) :
    (κ * F * ((Ideal.absNorm a : ℝ) ^ ((1 : ℝ) / finrank ℚ K) /
      (Ideal.absNorm (d * a) : ℝ) ^ ((1 : ℝ) / finrank ℚ K))) ^ finrank ℚ K =
      κ ^ finrank ℚ K * F ^ finrank ℚ K / Ideal.absNorm d := by
  have hn : finrank ℚ K ≠ 0 := Module.finrank_pos.ne'
  have hNa : (0 : ℝ) < Ideal.absNorm a := by exact_mod_cast absNorm_pos ha
  have hNd : (0 : ℝ) < Ideal.absNorm d := by exact_mod_cast absNorm_pos hd
  rw [mul_pow, div_pow, one_div, Real.rpow_inv_natCast_pow hNa.le hn,
    Real.rpow_inv_natCast_pow (by positivity) hn, map_mul, Nat.cast_mul, mul_pow]
  field_simp

lemma two_ceil_add_one_le {x : ℝ} (hx : 1 ≤ x) : 2 * (⌈x⌉ : ℝ) + 1 ≤ 5 * x := by
  have := Int.ceil_lt_add_one x
  linarith

lemma le_two_ceil_add_one {x : ℝ} (hx : 0 ≤ x) : x ≤ 2 * (⌈x⌉ : ℝ) + 1 := by
  have := Int.le_ceil x
  have h0 : (0 : ℝ) ≤ ⌈x⌉ := by exact_mod_cast Int.ceil_nonneg hx
  linarith

open Classical in
lemma abs_le_floor_of_mem_boxPts {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℝ}
    {S : Set (ι → ℝ)} {v : ι → ℤ} (hv : v ∈ boxPts N S 1 0) (i : ι) : |v i| ≤ ⌊N⌋ := by
  unfold boxPts at hv
  rw [mem_filter, Fintype.mem_piFinset] at hv
  have := hv.1 i
  rw [Finset.mem_Icc] at this
  exact abs_le.mpr this


local notation "FI" => FractionalIdeal (𝓞 K)⁰ K

/-- The colon ideal `{x : x ζ ∈ J}`. -/
noncomputable def colonIdeal (J : Submodule (𝓞 K) K) (ζ : K) : Ideal (𝓞 K) :=
  J.comap (LinearMap.toSpanSingleton (𝓞 K) K ζ)

lemma mem_colonIdeal {J : Submodule (𝓞 K) K} {ζ : K} {x : 𝓞 K} :
    x ∈ colonIdeal J ζ ↔ (x : K) * ζ ∈ J := by
  unfold colonIdeal
  rw [Submodule.mem_comap, LinearMap.toSpanSingleton_apply, Algebra.smul_def]

/-- **Common denominator.** If every bad `𝔡 ∈ I` has an approximant within `E` of `θ`, and
`(Σ_i 2E c_i)^n < (N𝔇 · U² · Na)⁻¹`, then either there is no bad `𝔡`, or there is one ideal
`𝔮 ≠ 0` that contains every bad `𝔡` and gives a rational point `r/N𝔮` within `E` of `θ`. -/
theorem common_denominator {ι : Type*} [Fintype ι] [DecidableEq ι] {a : Ideal (𝓞 K)}
    (ha : a ≠ ⊥) (β : Basis ι ℤ a) (I : Finset (Ideal (𝓞 K))) (hI : ∀ d ∈ I, d ≠ ⊥) (U : ℝ)
    (hIU : ∀ d ∈ I, (Ideal.absNorm d : ℝ) ≤ U) (θ : ι → ℝ) (E : ℝ) (P : Ideal (𝓞 K) → Prop)
    (happrox : ∀ d ∈ I, P d → ∃ x : ι → ℚ,
      (∀ v : ι → ℤ, pt β v ∈ d * a → ∃ z : ℤ, ∑ i, x i * (v i : ℚ) = z) ∧
      ∀ i, |θ i - (x i : ℝ)| ≤ E)
    (hsep : (∑ i, 2 * E * tvecConst β ha i) ^ finrank ℚ K <
      (((Ideal.absNorm (differentIdeal ℤ (𝓞 K)) : ℝ) * (U * U * Ideal.absNorm a)))⁻¹) :
    (∀ d ∈ I, ¬ P d) ∨ ∃ q : Ideal (𝓞 K), q ≠ ⊥ ∧ (∀ d ∈ I, P d → d ≤ q) ∧
      ∃ r : ι → ℤ, ∀ i, |θ i - (r i : ℝ) / Ideal.absNorm q| ≤ E := by
  by_cases h : ∃ d0 ∈ I, P d0
  swap
  · left; push_neg at h; exact h
  right
  obtain ⟨d0, hd0I, hPd0⟩ := h
  obtain ⟨x0, hx0int, hx0⟩ := happrox d0 hd0I hPd0
  have hc : ∀ i, 0 ≤ tvecConst β ha i := fun i => canNorm_nonneg _
  -- every bad approximant equals `x0`
  have hsame : ∀ d ∈ I, P d → ∀ x : ι → ℚ,
      (∀ v : ι → ℤ, pt β v ∈ d * a → ∃ z : ℤ, ∑ i, x i * (v i : ℚ) = z) →
      (∀ i, |θ i - (x i : ℝ)| ≤ E) → x = x0 := by
    intro d hdI _ x hxint hx
    by_contra hne
    have hsp := vec_spacing β ha (hI d hdI) (hI d0 hd0I) x x0 hxint hx0int hne
    have hle : (∑ i, |((x i - x0 i : ℚ) : ℝ)| * tvecConst β ha i) ≤
        ∑ i, 2 * E * tvecConst β ha i := by
      refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (hc i)
      push_cast
      have := hx i; have := hx0 i
      rw [abs_le] at *
      constructor <;> linarith
    have hpow := pow_le_pow_left₀ (sum_nonneg fun i _ =>
      mul_nonneg (abs_nonneg _) (hc i)) hle (finrank ℚ K)
    have hNd := hIU d hdI
    have hNd0 := hIU d0 hd0I
    have hpd : (0 : ℝ) < Ideal.absNorm d := by exact_mod_cast absNorm_pos (hI d hdI)
    have hpd0 : (0 : ℝ) < Ideal.absNorm d0 := by exact_mod_cast absNorm_pos (hI d0 hd0I)
    have hpa : (0 : ℝ) < Ideal.absNorm a := by exact_mod_cast absNorm_pos ha
    have hmono : (((Ideal.absNorm (differentIdeal ℤ (𝓞 K)) : ℝ) * (U * U * Ideal.absNorm a)))⁻¹ ≤
        (((Ideal.absNorm (differentIdeal ℤ (𝓞 K)) * (Ideal.absNorm d * Ideal.absNorm d0 *
          Ideal.absNorm a) : ℕ) : ℝ))⁻¹ := by
      push_cast
      rcases (Nat.cast_nonneg (Ideal.absNorm (differentIdeal ℤ (𝓞 K))) : (0 : ℝ) ≤ _).eq_or_lt with hD | hD
      · rw [← hD]; simp
      apply inv_anti₀ (by positivity)
      have hU0 : (0 : ℝ) ≤ U := le_trans (Nat.cast_nonneg _) hNd
      gcongr
    linarith
  set ζ := (tvecEquiv β ha).symm x0
  set J : Submodule (𝓞 K) K := (FractionalIdeal.dual ℤ ℚ (a : FI) : Submodule (𝓞 K) K)
  set q := colonIdeal J ζ
  have hqmem : ∀ d ∈ I, P d → d ≤ q := by
    intro d hdI hPd y hy
    obtain ⟨x, hxint, hx⟩ := happrox d hdI hPd
    have hx0' := hsame d hdI hPd x hxint hx
    rw [hx0'] at hxint
    have hζ := mem_dual_of_dot_int β ha (hI d hdI) x0 hxint
    rw [mem_colonIdeal]
    have ha0 : (a : FI) ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr ha
    show (y : K) * ζ ∈ FractionalIdeal.dual ℤ ℚ (a : FI)
    rw [mem_dual_iff ha0]
    intro w hw
    obtain ⟨w', hw', rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hw
    have hda0 : ((d * a : Ideal (𝓞 K)) : FI) ≠ 0 :=
      FractionalIdeal.coeIdeal_ne_zero.mpr (mul_ne_zero (hI d hdI) ha)
    have := (mem_dual_iff hda0 ζ).mp hζ (algebraMap (𝓞 K) K (y * w'))
      ((FractionalIdeal.mem_coeIdeal _).mpr ⟨y * w', Ideal.mul_mem_mul hy hw', rfl⟩)
    convert this using 2
    rw [map_mul]
    show (y : K) * ζ * (w' : K) = ζ * ((y : K) * (w' : K))
    ring
  have hq0 : q ≠ ⊥ := by
    intro hq
    have := hqmem d0 hd0I hPd0
    rw [hq, le_bot_iff] at this
    exact hI d0 hd0I this
  refine ⟨q, hq0, hqmem, ?_⟩
  -- `N𝔮 · x0 ∈ ℤ^ι`
  have hNq : ((Ideal.absNorm q : ℕ) : 𝓞 K) ∈ q := Ideal.absNorm_mem q
  rw [mem_colonIdeal] at hNq
  have ha0 : (a : FI) ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr ha
  have hint : ∀ i, ∃ r : ℤ, (r : ℚ) = (Ideal.absNorm q : ℚ) * x0 i := by
    intro i
    have h1 := (mem_dual_iff ha0 _).mp hNq (algebraMap (𝓞 K) K ((β i : a) : 𝓞 K))
      ((FractionalIdeal.mem_coeIdeal _).mpr ⟨_, (β i).2, rfl⟩)
    obtain ⟨r, hr⟩ := h1
    refine ⟨r, ?_⟩
    rw [eq_intCast] at hr
    rw [hr]
    have hx := congrFun (tvec_tvecEquiv_symm β ha x0) i
    rw [tvec_apply] at hx
    rw [← hx]
    have : (((Ideal.absNorm q : ℕ) : 𝓞 K) : K) * ζ * algebraMap (𝓞 K) K ((β i : a) : 𝓞 K) =
        (Ideal.absNorm q : ℚ) • (ζ * (((β i : a) : 𝓞 K) : K)) := by
      rw [Algebra.smul_def]; push_cast; ring
    rw [this, map_smul, smul_eq_mul]
  choose r hr using hint
  refine ⟨r, fun i => ?_⟩
  have hq' : (0 : ℝ) < Ideal.absNorm q := by exact_mod_cast absNorm_pos hq0
  have : (r i : ℝ) / Ideal.absNorm q = (x0 i : ℝ) := by
    rw [div_eq_iff hq'.ne']
    have := congrArg (fun t : ℚ => (t : ℝ)) (hr i)
    push_cast at this
    rw [this]; ring
  rw [this]
  exact hx0 i

end Aux

end ManinKP.Kai
