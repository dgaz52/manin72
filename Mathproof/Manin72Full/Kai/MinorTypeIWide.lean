module

public import Mathproof.Manin72Full.Kai.MinorTypeIMain
public import Mathproof.Manin72Full.Kai.TypeIIIdealFinal

@[expose] public section

/-! # F12: the Type I count in the range `U² ≤ N^n (log N)^c` — statement and the packing step

`TypeICountWide` is `TypeICountHalf` (K3) with the range of moduli widened by a log power:
`U² ≤ N^n (log N)^c` for an arbitrary fixed `c ≥ 0`, with `B = B(A, c)`.

In K3's range all bad ideals share ONE dual approximant. In the wide range there may be several,
but they are `s`-separated with `s ≍ 1/(N (log N)^c)` and all lie within `E ≍ (log N)^{A+1}/N` of
`θ`, so there are at most `(2E/s+1)^n`, a power of `log N`, of them (`card_le_of_separated`, F2).
Each approximant `x` has its own denominator ideal `𝔮_x` (`approx_denominator`), which contains
every bad `𝔡` with that approximant, and `N𝔮_x · x ∈ ℤ^n`.

* `approx_denominator`: the colon ideal of one approximant.
* `bad_harmonic_le`: `Σ_{bad 𝔡} 1/N𝔡 ≤ (2E/s+1)^n · Q⁻¹ · Σ_{N𝔢 ≤ U} 1/N𝔢`, where `Q` is a lower
  bound for the norm of any denominator ideal of a rational point within `E` of `θ`.
-/

namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField Module Finset
open scoped nonZeroDivisors

open Classical in
/-- **Type I count, range `U² ≤ N^n (log N)^c`.** -/
def TypeICountWide : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (CK : ℝ), 1 < CK → ∀ (a : Ideal (𝓞 K)), a ≠ ⊥ → ∀ (β : Basis ι ℤ a),
    NormLengthCompatible CK β → ∀ A : ℝ, 0 < A → ∀ c : ℝ, 0 ≤ c →
    ∃ B C N₀ : ℝ, 0 < B ∧ ∀ N : ℝ, N₀ ≤ N →
      ∀ U : ℝ, U ^ 2 ≤ N ^ Fintype.card ι * Real.log N ^ c →
      ∀ θ : ι → ℝ, ¬ MajorArc (Real.log N ^ B) N θ →
      ∃ T : Ideal (𝓞 K) → ℝ,
        (∀ d ∈ idealsNormLe K U, ∀ S : Set (ι → ℝ), Convex ℝ S →
          ‖∑ v ∈ (boxPts N S 1 0).filter (fun v => pt β v ∈ d * a), eC (dot θ v)‖ ≤ T d) ∧
        ∑ d ∈ idealsNormLe K U, T d ≤ C * N ^ Fintype.card ι * Real.log N ^ (-A)

section Wide

variable {K : Type*} [Field K] [NumberField K]

local notation "FI" => FractionalIdeal (𝓞 K)⁰ K

/-- **Denominator ideal of one approximant.** For `x0 ∈ ℚ^ι` there is an ideal `𝔮` containing
every `𝔡 ≠ 0` such that `x0` pairs integrally with `𝔡a`, and `N𝔮 · x0 ∈ ℤ^ι`. -/
theorem approx_denominator {ι : Type*} [Fintype ι] [DecidableEq ι] {a : Ideal (𝓞 K)}
    (ha : a ≠ ⊥) (β : Basis ι ℤ a) (x0 : ι → ℚ) :
    ∃ q : Ideal (𝓞 K),
      (∀ d : Ideal (𝓞 K), d ≠ ⊥ →
        (∀ v : ι → ℤ, pt β v ∈ d * a → ∃ z : ℤ, ∑ i, x0 i * (v i : ℚ) = z) → d ≤ q) ∧
      ∀ i, ∃ r : ℤ, (r : ℚ) = (Ideal.absNorm q : ℚ) * x0 i := by
  set ζ := (tvecEquiv β ha).symm x0
  set J : Submodule (𝓞 K) K := (FractionalIdeal.dual ℤ ℚ (a : FI) : Submodule (𝓞 K) K)
  set q := colonIdeal J ζ
  have ha0 : (a : FI) ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr ha
  refine ⟨q, ?_, ?_⟩
  · intro d hd0 hxint y hy
    have hζ := mem_dual_of_dot_int β ha hd0 x0 hxint
    rw [mem_colonIdeal]
    show (y : K) * ζ ∈ FractionalIdeal.dual ℤ ℚ (a : FI)
    rw [mem_dual_iff ha0]
    intro w hw
    obtain ⟨w', hw', rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hw
    have hda0 : ((d * a : Ideal (𝓞 K)) : FI) ≠ 0 :=
      FractionalIdeal.coeIdeal_ne_zero.mpr (mul_ne_zero hd0 ha)
    have := (mem_dual_iff hda0 ζ).mp hζ (algebraMap (𝓞 K) K (y * w'))
      ((FractionalIdeal.mem_coeIdeal _).mpr ⟨y * w', Ideal.mul_mem_mul hy hw', rfl⟩)
    convert this using 2
    rw [map_mul]
    show (y : K) * ζ * (w' : K) = ζ * ((y : K) * (w' : K))
    ring
  · have hNq : ((Ideal.absNorm q : ℕ) : 𝓞 K) ∈ q := Ideal.absNorm_mem q
    rw [mem_colonIdeal] at hNq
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

/-- **Harmonic sum over bad ideals, several approximants.** Suppose every `𝔡 ∈ Bd` has a dual
approximant within `E` of `θ`, distinct approximants are `s`-separated (`hsep`), and every
denominator ideal of a rational point within `E` of `θ` has norm `≥ Q`. Then
`Σ_{𝔡 ∈ Bd} 1/N𝔡 ≤ (2E/s+1)^n · Q⁻¹ · Σ_{N𝔢 ≤ U} 1/N𝔢`. -/
theorem bad_harmonic_le {ι : Type*} [Fintype ι] [DecidableEq ι] {a : Ideal (𝓞 K)}
    (ha : a ≠ ⊥) (β : Basis ι ℤ a) {U : ℝ} (hU : 0 ≤ U) (θ : ι → ℝ) {E s Q : ℝ}
    (hE : 0 ≤ E) (hs : 0 < s) (hQ : 0 < Q) (Bd : Finset (Ideal (𝓞 K)))
    (hBd : Bd ⊆ idealsNormLe K U)
    (happrox : ∀ d ∈ Bd, ∃ x : ι → ℚ,
      (∀ v : ι → ℤ, pt β v ∈ d * a → ∃ z : ℤ, ∑ i, x i * (v i : ℚ) = z) ∧
      ∀ i, |θ i - (x i : ℝ)| ≤ E)
    (hsep : (∑ i, s * tvecConst β ha i) ^ finrank ℚ K <
      (((Ideal.absNorm (differentIdeal ℤ (𝓞 K)) : ℝ) * (U * U * Ideal.absNorm a)))⁻¹)
    (hQle : ∀ q : Ideal (𝓞 K), q ≠ ⊥ →
      (∃ r : ι → ℤ, ∀ i, |θ i - (r i : ℝ) / Ideal.absNorm q| ≤ E) →
      Q ≤ Ideal.absNorm q) :
    ∑ d ∈ Bd, ((Ideal.absNorm d : ℝ))⁻¹ ≤ (2 * E / s + 1) ^ Fintype.card ι *
      (Q⁻¹ * ∑ e ∈ idealsNormLe K U, ((Ideal.absNorm e : ℝ))⁻¹) := by
  classical
  have hI : ∀ d ∈ Bd, d ≠ ⊥ ∧ (Ideal.absNorm d : ℝ) ≤ U := fun d hd =>
    ⟨(mem_idealsNormLe' (hBd hd)).1, (mem_idealsNormLe' (hBd hd)).2.1⟩
  have happ' : ∀ d : Ideal (𝓞 K), ∃ x : ι → ℚ, d ∈ Bd →
      (∀ v : ι → ℤ, pt β v ∈ d * a → ∃ z : ℤ, ∑ i, x i * (v i : ℚ) = z) ∧
      ∀ i, |θ i - (x i : ℝ)| ≤ E := by
    intro d
    by_cases h : d ∈ Bd
    · obtain ⟨x, hx⟩ := happrox d h
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose xa hxa using happ'
  let g : Ideal (𝓞 K) → ι → ℝ := fun d i => (xa d i : ℝ)
  have hginj : ∀ d d', g d = g d' → xa d = xa d' := by
    intro d d' h
    funext i
    have h2 : (xa d i : ℝ) = (xa d' i : ℝ) := congrFun h i
    exact_mod_cast h2
  have hc : ∀ i, 0 ≤ tvecConst β ha i := fun i => canNorm_nonneg _
  set H : ℝ := ∑ e ∈ idealsNormLe K U, ((Ideal.absNorm e : ℝ))⁻¹ with hH
  have hH0 : 0 ≤ H := sum_nonneg fun _ _ => by positivity
  have hcard : (((Bd.image g).card : ℕ) : ℝ) ≤ (2 * E / s + 1) ^ Fintype.card ι := by
    refine TypeII.card_le_of_separated θ hs hE (Bd.image g) ?_ ?_
    · intro x hx i
      obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
      rw [abs_sub_comm]
      exact (hxa d hd).2 i
    · intro x hx y hy hne
      obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
      obtain ⟨d', hd', rfl⟩ := mem_image.mp hy
      by_contra hno
      push_neg at hno
      have hne' : xa d ≠ xa d' := by
        intro h
        apply hne
        funext i
        show (xa d i : ℝ) = (xa d' i : ℝ)
        rw [h]
      have hsp := vec_spacing β ha (hI d hd).1 (hI d' hd').1 (xa d) (xa d') (hxa d hd).1
        (hxa d' hd').1 hne'
      have hle : (∑ i, |((xa d i - xa d' i : ℚ) : ℝ)| * tvecConst β ha i) ≤
          ∑ i, s * tvecConst β ha i := by
        refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (hc i)
        push_cast
        exact (hno i).le
      have hpow := pow_le_pow_left₀ (sum_nonneg fun i _ =>
        mul_nonneg (abs_nonneg _) (hc i)) hle (finrank ℚ K)
      have hNd := (hI d hd).2
      have hNd0 := (hI d' hd').2
      have hpd : (0 : ℝ) < Ideal.absNorm d := by exact_mod_cast absNorm_pos (hI d hd).1
      have hpd0 : (0 : ℝ) < Ideal.absNorm d' := by exact_mod_cast absNorm_pos (hI d' hd').1
      have hpa : (0 : ℝ) < Ideal.absNorm a := by exact_mod_cast absNorm_pos ha
      have hmono : (((Ideal.absNorm (differentIdeal ℤ (𝓞 K)) : ℝ) *
          (U * U * Ideal.absNorm a)))⁻¹ ≤
          (((Ideal.absNorm (differentIdeal ℤ (𝓞 K)) * (Ideal.absNorm d * Ideal.absNorm d' *
            Ideal.absNorm a) : ℕ) : ℝ))⁻¹ := by
        push_cast
        rcases (Nat.cast_nonneg (Ideal.absNorm (differentIdeal ℤ (𝓞 K))) :
          (0 : ℝ) ≤ _).eq_or_lt with hD | hD
        · rw [← hD]; simp
        apply inv_anti₀ (by positivity)
        gcongr
      linarith
  have hfib : ∀ y ∈ Bd.image g,
      ∑ d ∈ Bd.filter (fun d => g d = y), ((Ideal.absNorm d : ℝ))⁻¹ ≤ Q⁻¹ * H := by
    intro y hy
    obtain ⟨d0, hd0, rfl⟩ := mem_image.mp hy
    obtain ⟨q, hq, hr⟩ := approx_denominator ha β (xa d0)
    have hle : ∀ d ∈ Bd, g d = g d0 → d ≤ q := by
      intro d hd h
      refine hq d (hI d hd).1 ?_
      rw [← hginj d d0 h]
      exact (hxa d hd).1
    have hq0 : q ≠ ⊥ := by
      intro h
      have := hle d0 hd0 rfl
      rw [h, le_bot_iff] at this
      exact (hI d0 hd0).1 this
    choose r hr using hr
    have hq' : (0 : ℝ) < Ideal.absNorm q := by exact_mod_cast absNorm_pos hq0
    have hQq : Q ≤ Ideal.absNorm q := by
      refine hQle q hq0 ⟨r, fun i => ?_⟩
      have : (r i : ℝ) / Ideal.absNorm q = (xa d0 i : ℝ) := by
        rw [div_eq_iff hq'.ne']
        have := congrArg (fun t : ℚ => (t : ℝ)) (hr i)
        push_cast at this
        rw [this]; ring
      rw [this]
      exact (hxa d0 hd0).2 i
    calc ∑ d ∈ Bd.filter (fun d => g d = g d0), ((Ideal.absNorm d : ℝ))⁻¹
        ≤ ∑ d ∈ (idealsNormLe K U).filter (fun d => d ≤ q), ((Ideal.absNorm d : ℝ))⁻¹ := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro d hd
            rw [mem_filter] at hd ⊢
            exact ⟨hBd hd.1, hle d hd.1 hd.2⟩
          · intro d _ _
            positivity
      _ ≤ ((Ideal.absNorm q : ℝ))⁻¹ * H := sum_multiples_le hq0 hU
      _ ≤ Q⁻¹ * H := mul_le_mul_of_nonneg_right (inv_anti₀ hQ hQq) hH0
  have hQH : 0 ≤ Q⁻¹ * H := mul_nonneg (inv_pos.mpr hQ).le hH0
  calc ∑ d ∈ Bd, ((Ideal.absNorm d : ℝ))⁻¹
      = ∑ y ∈ Bd.image g, ∑ d ∈ Bd.filter (fun d => g d = y), ((Ideal.absNorm d : ℝ))⁻¹ :=
        (sum_fiberwise_of_maps_to (fun d hd => mem_image_of_mem g hd) _).symm
    _ ≤ ∑ _y ∈ Bd.image g, Q⁻¹ * H := sum_le_sum hfib
    _ = ((Bd.image g).card : ℝ) * (Q⁻¹ * H) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (2 * E / s + 1) ^ Fintype.card ι * (Q⁻¹ * H) :=
        mul_le_mul_of_nonneg_right hcard hQH

/-- `(log N)^k ≤ k^k N`. -/
lemma log_pow_le_mul (k : ℕ) (hk : 0 < k) {N : ℝ} (hN : 0 < N) (hl : 0 ≤ Real.log N) :
    Real.log N ^ k ≤ (k : ℝ) ^ k * N := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have e : (k : ℝ) * (Real.log N / k) = Real.log N := by field_simp
  have h1 : Real.log N / k ≤ Real.exp (Real.log N / k) := by
    linarith [Real.add_one_le_exp (Real.log N / k)]
  have h2 : (Real.log N / k) ^ k ≤ Real.exp (Real.log N / k) ^ k :=
    pow_le_pow_left₀ (by positivity) h1 k
  rw [← Real.exp_nat_mul, e, Real.exp_log hN] at h2
  calc Real.log N ^ k = (k : ℝ) ^ k * (Real.log N / k) ^ k := by rw [← mul_pow, e]
    _ ≤ (k : ℝ) ^ k * N := by gcongr

end Wide

end ManinKP.Kai
