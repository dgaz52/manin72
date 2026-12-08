module

public import Mathproof.Manin72Full.DischargePrimeAP3Transfer
public import Mathproof.Manin72Full.DischargePrimeAP3Trilinear
public import Mathproof.Manin72Full.DischargePrimeAP3PrimePow
public import Mathproof.Manin72Full.DischargePrimeAP3CramerBounds

@[expose] public section

/-! # Lane P4f-2: assembly of the circle-method core by transference

`circleMethodCore_of_kai : KaiCor92U2 → CramerTripleLower → CircleMethodCore`.

Route (no circle method): in `b`-coordinates take the boxes `A₁ = N u ± δN`, `A₂ = N v ± δN`,
`A₃ = N(u + 2v) ± 3δN` and the class-restricted weights `clsW … Λ^{I_j}` and
`clsW … Λ^{I_j}_{Cramér,Q}` with `Q = exp((log N')^{1/10})`, `N' = K' N`.
* Fourier modulus: an odd `M > 4 K_u N` separates `x + 2y = z` (`separated_of_odd`).
* Kai's Corollary 9.2 (`KaiCor92U2`, via `kai_phase_class`) bounds every Fourier coefficient
  of the difference by `C N'^n (log N')^{-A}` (`kai_FT_bound`); `tcount_transfer` turns this
  into `|T(Λ) − T(Cramér)| ≤ 3 η V B²`.
* `CramerTripleLower` (T4, a named hypothesis here) gives `T(Cramér) ≥ c₀ N^{2n} (log N)^{-C}`.
* If no admissible pair exists, every nonzero term of `T(Λ)` has a proper prime-power
  coordinate, so `T(Λ) ≤ 3 B³ V · #(prime powers) ≪ N^{3n/2} (log N)^{O(1)}`
  (`tcount_le_bad`, `card_primePow_coord`); `eventually_final` gives the contradiction.

No sorry, no new axioms.
-/

namespace ManinKP.PrimeAP3

open NumberField Module Finset

section Pointwise

variable {K : Type*} [Field K] [NumberField K]

lemma one_le_absNorm_of_ne_bot {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) : 1 ≤ Ideal.absNorm I := by
  have : Ideal.absNorm I ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
  omega

lemma vonMangoldtK_nonneg (c : Ideal (𝓞 K)) : 0 ≤ vonMangoldtK c := by
  unfold vonMangoldtK
  split_ifs with h
  · exact Real.log_natCast_nonneg _
  · exact le_rfl

lemma vonMangoldtA_nonneg (a : Ideal (𝓞 K)) (x : 𝓞 K) : 0 ≤ vonMangoldtA a x := by
  unfold vonMangoldtA
  split_ifs with h
  · exact vonMangoldtK_nonneg _
  · exact le_rfl

/-- Structure of the support of `Λ^a`: `(x) = a 𝔭^m` with `𝔭` a nonzero prime, `m ≥ 1`, and the
value is `log N𝔭`. -/
lemma vonMangoldtA_spec {a : Ideal (𝓞 K)} {x : 𝓞 K} (h : vonMangoldtA a x ≠ 0) :
    ∃ p : Ideal (𝓞 K), p.IsPrime ∧ p ≠ ⊥ ∧ ∃ m : ℕ, 1 ≤ m ∧ Ideal.span {x} = a * p ^ m ∧
      vonMangoldtA a x = Real.log (Ideal.absNorm p) := by
  unfold vonMangoldtA at h ⊢
  split_ifs at h ⊢ with hJ
  · unfold vonMangoldtK at h ⊢
    split_ifs at h ⊢ with hp
    · obtain ⟨h1, h2, m, hm, hJm⟩ := hp.choose_spec
      exact ⟨hp.choose, h1, h2, m, hm, by rw [← hJm]; exact hJ.choose_spec, rfl⟩
    · exact absurd rfl h
  · exact absurd rfl h

/-- If `Λ^a(x) ≠ 0` and `x` is not a proper prime-power generator, the prime weight is positive. -/
theorem primeWeight_pos_of_vonMangoldtA {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) {x : 𝓞 K}
    (h : vonMangoldtA a x ≠ 0) (hpp : ¬ IsPrimePowGen a x) : 0 < primeWeight a x := by
  obtain ⟨p, hp, hp0, m, hm, hspan, -⟩ := vonMangoldtA_spec h
  have hm1 : m = 1 := by
    by_contra hne
    exact hpp ⟨p, hp, hp0, m, by omega, hspan⟩
  subst hm1
  rw [pow_one] at hspan
  unfold primeWeight
  rw [if_pos ⟨p, hp, hp0, hspan⟩, hspan, map_mul]
  have hN : (1 : ℝ) ≤ Ideal.absNorm a := by exact_mod_cast one_le_absNorm_of_ne_bot ha
  have hP : (2 : ℝ) ≤ Ideal.absNorm p := by exact_mod_cast two_le_absNorm_prime hp hp0
  push_cast
  rw [mul_div_cancel_left₀ _ (by positivity)]
  exact Real.log_pos (by linarith)

/-- `Λ^a(x) ≤ log N(x)` for `a ≠ ⊥`. -/
theorem vonMangoldtA_le_log_norm {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (x : 𝓞 K) :
    vonMangoldtA a x ≤ Real.log (Ideal.absNorm (Ideal.span {x})) := by
  by_cases h : vonMangoldtA a x = 0
  · rw [h]; exact Real.log_natCast_nonneg _
  obtain ⟨p, hp, hp0, m, hm, hspan, heq⟩ := vonMangoldtA_spec h
  rw [heq, hspan, map_mul, map_pow]
  have h1 : 1 ≤ Ideal.absNorm a := one_le_absNorm_of_ne_bot ha
  have h2 : 1 ≤ Ideal.absNorm p := one_le_absNorm_of_ne_bot hp0
  apply Real.log_le_log (by exact_mod_cast h2)
  have : Ideal.absNorm p ≤ Ideal.absNorm a * Ideal.absNorm p ^ m := by
    calc Ideal.absNorm p = 1 * Ideal.absNorm p ^ 1 := by ring
      _ ≤ Ideal.absNorm a * Ideal.absNorm p ^ m :=
        Nat.mul_le_mul h1 (Nat.pow_le_pow_right h2 hm)
  exact_mod_cast this

end Pointwise

end ManinKP.PrimeAP3

namespace ManinKP.PrimeAP3

open NumberField Module Finset

section Coords

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The element of `𝓞 K` with `b`-coordinates `w`. -/
noncomputable def el (b : Basis ι ℤ (𝓞 K)) (w : ι → ℤ) : 𝓞 K := b.equivFun.symm w

lemma repr_el (b : Basis ι ℤ (𝓞 K)) (w : ι → ℤ) (i : ι) : b.repr (el b w) i = w i := by
  unfold el
  rw [← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

lemma el_injective (b : Basis ι ℤ (𝓞 K)) : Function.Injective (el b) :=
  b.equivFun.symm.injective

lemma el_add_two (b : Basis ι ℤ (𝓞 K)) (w₁ w₂ : ι → ℤ) :
    el b (w₁ + (2 : ℤ) • w₂) = el b w₁ + 2 * el b w₂ := by
  unfold el
  rw [map_add, map_zsmul, zsmul_eq_mul]
  push_cast; ring

/-- Triangle inequality for the canonical norm in `b`-coordinates. -/
lemma canNorm_el_le (b : Basis ι ℤ (𝓞 K)) (w : ι → ℤ) (R : ℝ) (hw : ∀ i, |(w i : ℝ)| ≤ R) :
    canNorm ((el b w : 𝓞 K) : K) ≤ (∑ i, canNorm ((b i : 𝓞 K) : K)) * R := by
  rw [canNorm_eq_norm]
  have he : ((el b w : 𝓞 K) : K) = ∑ i, (w i : K) * ((b i : 𝓞 K) : K) := by
    unfold el
    rw [Basis.equivFun_symm_apply]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [zsmul_eq_mul] <;> (try push_cast) <;> (try ring)
  refine (NumberField.canonicalEmbedding.norm_le_iff _ _).2 fun σ => ?_
  rw [he, map_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_mul, norm_mul, map_intCast, Complex.norm_intCast]
  have hσ : ‖σ ((b i : 𝓞 K) : K)‖ ≤ canNorm ((b i : 𝓞 K) : K) := by
    rw [canNorm_eq_norm]
    exact norm_le_pi_norm (canonicalEmbedding K ((b i : 𝓞 K) : K)) σ
  have := mul_le_mul hσ (hw i) (abs_nonneg _) (canNorm_nonneg _)
  linarith [mul_comm |(w i : ℝ)| ‖σ ((b i : 𝓞 K) : K)‖]

/-- Lower corner of the integer box `|w - c| ≤ r`. -/
noncomputable def lowB (c : ι → ℝ) (r : ℝ) (i : ι) : ℤ := ⌈c i - r⌉

/-- Upper (exclusive) corner of the integer box `|w - c| ≤ r`. -/
noncomputable def upB (c : ι → ℝ) (r : ℝ) (i : ι) : ℤ := ⌊c i + r⌋ + 1

/-- The integer points `w` with `|w i - c i| ≤ r` for all `i`. -/
noncomputable def ibox (c : ι → ℝ) (r : ℝ) : Finset (ι → ℤ) :=
  Fintype.piFinset fun i => Finset.Ico (lowB c r i) (upB c r i)

lemma mem_ibox (c : ι → ℝ) (r : ℝ) (w : ι → ℤ) :
    w ∈ ibox c r ↔ ∀ i, |(w i : ℝ) - c i| ≤ r := by
  unfold ibox lowB upB
  simp only [Fintype.mem_piFinset, Finset.mem_Ico]
  refine forall_congr' fun i => ?_
  rw [abs_le, Int.ceil_le, Int.lt_add_one_iff, Int.le_floor]
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩; constructor <;> linarith

lemma card_ibox_le (c : ι → ℝ) (r : ℝ) (hr : 0 ≤ r) :
    ((ibox c r).card : ℝ) ≤ (2 * r + 1) ^ Fintype.card ι := by
  unfold ibox
  rw [Fintype.card_piFinset]
  push_cast
  have : ∀ i, (((Finset.Ico (lowB c r i) (upB c r i)).card : ℕ) : ℝ) ≤ 2 * r + 1 := by
    intro i
    rw [Int.card_Ico]
    unfold lowB upB
    have h1 := Int.floor_le (c i + r)
    have h2 := Int.le_ceil (c i - r)
    rcases le_or_gt (⌊c i + r⌋ + 1 - ⌈c i - r⌉) 0 with h | h
    · rw [Int.toNat_of_nonpos h]; push_cast; linarith
    · have e : (((⌊c i + r⌋ + 1 - ⌈c i - r⌉).toNat : ℕ) : ℝ) =
          (((⌊c i + r⌋ + 1 - ⌈c i - r⌉ : ℤ)) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg h.le
      rw [e]; push_cast; linarith
  calc ∏ i : ι, (((Finset.Ico (lowB c r i) (upB c r i)).card : ℕ) : ℝ)
      ≤ ∏ _i : ι, (2 * r + 1) := Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => this i
    _ = _ := by rw [Finset.prod_const, Finset.card_univ]

end Coords

end ManinKP.PrimeAP3

namespace ManinKP.PrimeAP3

open NumberField Module Finset

section Fourier

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma lowB_le_upB (c : ι → ℝ) (r : ℝ) (hr : 0 ≤ r) (i : ι) : lowB c r i ≤ upB c r i := by
  unfold lowB upB
  have h1 := Int.ceil_lt_add_one (c i - r)
  have h2 := Int.lt_floor_add_one (c i + r)
  have : ((⌈c i - r⌉ : ℤ) : ℝ) < ((⌊c i + r⌋ + 2 : ℤ) : ℝ) := by push_cast; linarith
  have := Int.cast_lt.1 this
  omega

lemma boxIn_ibox (c : ι → ℝ) (r N : ℝ) (hr : 0 ≤ r) (hN : ∀ i, |c i| + r + 1 ≤ N) :
    BoxIn N (lowB c r) (upB c r) := by
  intro i
  have hc := abs_le.1 (le_refl |c i|)
  have hNi := hN i
  refine ⟨?_, lowB_le_upB c r hr i, ?_⟩
  · unfold lowB
    have := Int.le_ceil (c i - r)
    have := neg_abs_le (c i)
    linarith
  · unfold upB
    push_cast
    have := Int.floor_le (c i + r)
    have := le_abs_self (c i)
    linarith

lemma boxFinset_eq_map (b : Basis ι ℤ (𝓞 K)) (c : ι → ℝ) (r : ℝ) :
    boxFinset b (lowB c r) (upB c r) =
      (ibox c r).map b.equivFun.symm.toEquiv.toEmbedding := rfl

/-- The Fourier coefficient of a class-restricted coordinate function is Kai's twisted sum. -/
lemma FT_eq_kaiSum (b : Basis ι ℤ (𝓞 K)) (M : ℕ) (hM : 0 < M) (c : ι → ℝ) (r : ℝ)
    (P : 𝓞 K → Prop) [DecidablePred P] (G : 𝓞 K → ℝ) (k : ℤ) (ξ : ι → ℕ) :
    FT M (ibox c r) (fun w => if P (el b w) then G (el b w) else 0) k ξ =
      ∑ x ∈ (boxFinset b (lowB c r) (upB c r)).filter P,
        (G x : ℂ) * eC (∑ i, (k * ξ i / M : ℝ) * (b.repr x i : ℝ)) := by
  rw [boxFinset_eq_map, Finset.sum_filter, Finset.sum_map]
  unfold FT
  refine Finset.sum_congr rfl fun w _ => ?_
  have hel : (b.equivFun.symm.toEquiv.toEmbedding w : 𝓞 K) = el b w := rfl
  rw [hel]
  have hph : ((k : ℝ) * ph M ξ w) = ∑ i, (k * ξ i / M : ℝ) * (b.repr (el b w) i : ℝ) := by
    unfold ph
    simp only [repr_el]
    rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hph]
  by_cases hP : P (el b w) <;> simp [hP]

/-- An odd modulus exceeding `4R` separates `x + 2y = z` on `[-R, R]^ι`. -/
lemma separated_of_odd (M : ℕ) (hModd : Odd M) (R : ℝ) (hMR : 4 * R < M)
    (A₁ A₂ A₃ : Finset (ι → ℤ)) (hA : ∀ A ∈ ({A₁, A₂, A₃} : Set (Finset (ι → ℤ))),
      ∀ w ∈ A, ∀ i, |(w i : ℝ)| ≤ R) :
    Separated M A₁ A₂ A₃ ∧ SepMul M 1 A₁ ∧ SepMul M 2 A₂ ∧ SepMul M (-1) A₃ := by
  have hb : ∀ (d : ℤ), |(d : ℝ)| ≤ 4 * R → (M : ℤ) ∣ d → d = 0 := by
    intro d hd hdvd
    apply Int.eq_zero_of_abs_lt_dvd hdvd
    have : (|d| : ℝ) < M := by push_cast; linarith
    exact_mod_cast this
  have h1 := hA A₁ (by simp)
  have h2 := hA A₂ (by simp)
  have h3 := hA A₃ (by simp)
  have hcop : IsCoprime (M : ℤ) 2 := by
    obtain ⟨t, ht⟩ := hModd
    exact ⟨1, -(t : ℤ), by rw [ht]; push_cast; ring⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx y hy z hz hd
    funext i
    have := hb ((x + (2 : ℤ) • y - z) i) ?_ (hd i)
    · simpa [sub_eq_zero] using this
    · simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast
      have a1 := abs_le.1 (h1 x hx i); have a2 := abs_le.1 (h2 y hy i)
      have a3 := abs_le.1 (h3 z hz i)
      rw [abs_le]; constructor <;> linarith
  · intro x hx x' hx' hd
    funext i
    have := hb ((x - x') i) ?_ (by simpa using hd i)
    · simpa [sub_eq_zero] using this
    · simp only [Pi.sub_apply]; push_cast
      have a1 := abs_le.1 (h1 x hx i); have a2 := abs_le.1 (h1 x' hx' i)
      rw [abs_le]; constructor <;> linarith
  · intro x hx x' hx' hd
    funext i
    have hd' : (M : ℤ) ∣ (x - x') i := by
      have := hd i
      simp only [Pi.smul_apply, smul_eq_mul] at this
      exact hcop.dvd_of_dvd_mul_left this
    have := hb ((x - x') i) ?_ hd'
    · simpa [sub_eq_zero] using this
    · simp only [Pi.sub_apply]; push_cast
      have a1 := abs_le.1 (h2 x hx i); have a2 := abs_le.1 (h2 x' hx' i)
      rw [abs_le]; constructor <;> linarith
  · intro x hx x' hx' hd
    funext i
    have hd' : (M : ℤ) ∣ (x - x') i := by
      have := hd i
      simp only [Pi.smul_apply, smul_eq_mul, neg_one_mul, dvd_neg] at this
      exact this
    have := hb ((x - x') i) ?_ hd'
    · simpa [sub_eq_zero] using this
    · simp only [Pi.sub_apply]; push_cast
      have a1 := abs_le.1 (h3 x hx i); have a2 := abs_le.1 (h3 x' hx' i)
      rw [abs_le]; constructor <;> linarith

/-- `‖f‖₂ ≤ √#A · B` when `|f| ≤ B` on `A`. -/
lemma l2_le (A : Finset (ι → ℤ)) (f : (ι → ℤ) → ℝ) (B : ℝ) (hB : ∀ w ∈ A, |f w| ≤ B) :
    l2 A f ≤ Real.sqrt A.card * B := by
  have hB0 : ∀ w ∈ A, 0 ≤ B := fun w hw => (abs_nonneg _).trans (hB w hw)
  rcases A.eq_empty_or_nonempty with rfl | ⟨w0, hw0⟩
  · simp [l2]
  have hB0' := hB0 w0 hw0
  unfold l2
  rw [← Real.sqrt_sq hB0', ← Real.sqrt_mul (Nat.cast_nonneg _)]
  apply Real.sqrt_le_sqrt
  calc ∑ x ∈ A, f x ^ 2 ≤ ∑ _x ∈ A, B ^ 2 := Finset.sum_le_sum fun x hx => by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hB x hx) 2
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

end Fourier

end ManinKP.PrimeAP3

namespace ManinKP.PrimeAP3

open NumberField Module Finset

section Count

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `tcount` as a double sum when `A₃` contains every `x + 2y`. -/
lemma tcount_eq_double (A₁ A₂ A₃ : Finset (ι → ℤ)) (f₁ f₂ f₃ : (ι → ℤ) → ℝ)
    (h : ∀ x ∈ A₁, ∀ y ∈ A₂, x + (2 : ℤ) • y ∈ A₃) :
    tcount A₁ A₂ A₃ f₁ f₂ f₃ = ∑ x ∈ A₁, ∑ y ∈ A₂, f₁ x * f₂ y * f₃ (x + (2 : ℤ) • y) := by
  unfold tcount
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
  rw [Finset.sum_ite_eq A₃ (x + (2 : ℤ) • y), if_pos (h x hx y hy)]

/-- If every nonzero term has a "bad" coordinate, the count is bounded by the bad sets. -/
lemma tcount_le_bad (A₁ A₂ A₃ : Finset (ι → ℤ)) (f₁ f₂ f₃ : (ι → ℤ) → ℝ)
    (h : ∀ x ∈ A₁, ∀ y ∈ A₂, x + (2 : ℤ) • y ∈ A₃) (B : ℝ) (hB : 0 ≤ B)
    (hf₁ : ∀ x ∈ A₁, 0 ≤ f₁ x ∧ f₁ x ≤ B) (hf₂ : ∀ x ∈ A₂, 0 ≤ f₂ x ∧ f₂ x ≤ B)
    (hf₃ : ∀ x ∈ A₃, 0 ≤ f₃ x ∧ f₃ x ≤ B)
    (P₁ P₂ P₃ : (ι → ℤ) → Prop) [DecidablePred P₁] [DecidablePred P₂] [DecidablePred P₃]
    (hbad : ∀ x ∈ A₁, ∀ y ∈ A₂, f₁ x * f₂ y * f₃ (x + (2 : ℤ) • y) ≠ 0 →
      P₁ x ∨ P₂ y ∨ P₃ (x + (2 : ℤ) • y)) :
    tcount A₁ A₂ A₃ f₁ f₂ f₃ ≤
      B ^ 3 * (((A₁.filter P₁).card * A₂.card + A₁.card * (A₂.filter P₂).card +
        (A₃.filter P₃).card * A₂.card : ℕ) : ℝ) := by
  rw [tcount_eq_double A₁ A₂ A₃ f₁ f₂ f₃ h]
  have hpt : ∀ x ∈ A₁, ∀ y ∈ A₂, f₁ x * f₂ y * f₃ (x + (2 : ℤ) • y) ≤
      B ^ 3 * ((if P₁ x then 1 else 0) + (if P₂ y then 1 else 0) +
        (if P₃ (x + (2 : ℤ) • y) then 1 else 0)) := by
    intro x hx y hy
    by_cases h0 : f₁ x * f₂ y * f₃ (x + (2 : ℤ) • y) = 0
    · rw [h0]; positivity
    have hle : f₁ x * f₂ y * f₃ (x + (2 : ℤ) • y) ≤ B ^ 3 := by
      have h3 := h x hx y hy
      have := mul_le_mul (mul_le_mul (hf₁ x hx).2 (hf₂ y hy).2 (hf₂ y hy).1 hB) (hf₃ _ h3).2
        (hf₃ _ h3).1
        (by positivity)
      linarith [show B * B * B = B ^ 3 by ring]
    have h1 : (1 : ℝ) ≤ (if P₁ x then 1 else 0) + (if P₂ y then 1 else 0) +
        (if P₃ (x + (2 : ℤ) • y) then 1 else 0) := by
      rcases hbad x hx y hy h0 with h | h | h <;> simp only [h, if_true] <;> split_ifs <;> norm_num
    nlinarith [pow_nonneg hB 3]
  calc ∑ x ∈ A₁, ∑ y ∈ A₂, f₁ x * f₂ y * f₃ (x + (2 : ℤ) • y)
      ≤ ∑ x ∈ A₁, ∑ y ∈ A₂, B ^ 3 * ((if P₁ x then 1 else 0) + (if P₂ y then 1 else 0) +
        (if P₃ (x + (2 : ℤ) • y) then (1 : ℝ) else 0)) :=
        Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => hpt x hx y hy
    _ = B ^ 3 * (∑ x ∈ A₁, ∑ y ∈ A₂, (if P₁ x then (1 : ℝ) else 0) +
          ∑ x ∈ A₁, ∑ y ∈ A₂, (if P₂ y then (1 : ℝ) else 0) +
          ∑ y ∈ A₂, ∑ x ∈ A₁, (if P₃ (x + (2 : ℤ) • y) then (1 : ℝ) else 0)) := by
        rw [Finset.sum_comm (s := A₂) (t := A₁)
          (f := fun y x => if P₃ (x + (2 : ℤ) • y) then (1 : ℝ) else 0)]
        simp only [← Finset.sum_add_distrib]
        simp only [Finset.mul_sum]
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hB 3)
        push_cast
        have e1 : ∑ x ∈ A₁, ∑ y ∈ A₂, (if P₁ x then (1 : ℝ) else 0) =
            ((A₁.filter P₁).card : ℝ) * A₂.card := by
          simp only [Finset.sum_const, nsmul_eq_mul, Finset.sum_boole]
          rw [← Finset.mul_sum, Finset.sum_boole, mul_comm]
        have e2 : ∑ x ∈ A₁, ∑ y ∈ A₂, (if P₂ y then (1 : ℝ) else 0) =
            (A₁.card : ℝ) * (A₂.filter P₂).card := by
          rw [Finset.sum_const, Finset.sum_boole, nsmul_eq_mul]
        have e3 : ∑ y ∈ A₂, ∑ x ∈ A₁, (if P₃ (x + (2 : ℤ) • y) then (1 : ℝ) else 0) ≤
            ((A₃.filter P₃).card : ℝ) * A₂.card := by
          rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_le_sum fun y hy => ?_
          rw [Finset.sum_boole]
          have : ((A₁.filter fun x => P₃ (x + (2 : ℤ) • y)).card : ℝ) ≤ (A₃.filter P₃).card := by
            exact_mod_cast Finset.card_le_card_of_injOn (fun x => x + (2 : ℤ) • y)
              (fun x hx => by
                obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
                exact Finset.mem_filter.2 ⟨h x hx1 y hy, hx2⟩)
              (fun x _ x' _ hxx' => by simpa using hxx')
          simpa using this
        linarith

end Count

end ManinKP.PrimeAP3

namespace ManinKP.PrimeAP3

open NumberField Module Finset

section Weights

variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]

open Classical in
/-- Class-restricted coordinate weight `w ↦ 1_{InClass}(el w) · F(el w)`. -/
noncomputable def clsW (b : Basis ι ℤ (𝓞 K)) (I 𝔮 : Ideal (𝓞 K)) (c : 𝓞 K) (F : 𝓞 K → ℝ)
    (w : ι → ℤ) : ℝ :=
  if InClass I 𝔮 c (el b w) then F (el b w) else 0

lemma clsW_sub (b : Basis ι ℤ (𝓞 K)) (I 𝔮 : Ideal (𝓞 K)) (c : 𝓞 K) (F G : 𝓞 K → ℝ) :
    (fun w => clsW b I 𝔮 c F w - clsW b I 𝔮 c G w) =
      fun w => open Classical in
        if InClass I 𝔮 c (el b w) then (F (el b w) - G (el b w)) else 0 := by
  funext w; unfold clsW; split_ifs <;> ring

/-- **Kai's bound for every Fourier coefficient of a class-restricted coordinate box.** -/
theorem kai_FT_bound (hK : KaiCor92U2) (b : Basis ι ℤ (𝓞 K)) (I 𝔪 : Ideal (𝓞 K))
    (hI : I ≠ ⊥) (h𝔪 : 𝔪 ≠ ⊥) (A : ℝ) (hA : 1 < A) :
    ∃ C₀ C N₀ : ℝ, 0 < C₀ ∧ 0 ≤ C ∧ ∀ Nb N' : ℝ, 0 ≤ Nb → C₀ * Nb ≤ N' → N₀ ≤ N' →
      ∀ Q : ℝ, Real.exp (Real.log N' ^ ((1 : ℝ) / 100)) < Q →
        Q < Real.exp (Real.log N' ^ ((1 : ℝ) / 3)) →
      ∀ (c : 𝓞 K) (cen : ι → ℝ) (r : ℝ), 0 ≤ r → (∀ i, |cen i| + r + 1 ≤ Nb) →
      ∀ (M : ℕ), 0 < M → ∀ (k : ℤ) (ξ : ι → ℕ),
        ‖FT M (ibox cen r)
            (fun w => clsW b I 𝔪 c (vonMangoldtA I) w - clsW b I 𝔪 c (cramerA Q I) w) k ξ‖ ≤
          C * N' ^ Fintype.card ι * Real.log N' ^ (-A) := by
  classical
  obtain ⟨C₀, C, N₀, hC₀, hC, hmain⟩ := kai_phase_class hK b I 𝔪 hI h𝔪 A hA
  refine ⟨C₀, C, N₀, hC₀, hC, fun Nb N' hNb hNN' hN₀ Q hQ1 hQ2 c cen r hr hcen M hM k ξ => ?_⟩
  rw [clsW_sub, FT_eq_kaiSum b M hM cen r (InClass I 𝔪 c)
    (fun x => vonMangoldtA I x - cramerA Q I x) k ξ]
  exact hmain Nb N' hNb hNN' hN₀ Q hQ1 hQ2 c (lowB cen r) (upB cen r)
    (boxIn_ibox cen r Nb hr hcen) (fun i => (k * ξ i / M : ℝ))

open Classical in
/-- Proper prime powers in a coordinate box. -/
theorem card_primePow_coord (b : Basis ι ℤ (𝓞 K)) (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 2 ≤ (∑ i, canNorm ((b i : 𝓞 K) : K)) * R →
      ∀ A : Finset (ι → ℤ), (∀ w ∈ A, ∀ i, |(w i : ℝ)| ≤ R) →
      ((A.filter fun w => IsPrimePowGen I (el b w)).card : ℝ) ≤
        C * ((∑ i, canNorm ((b i : 𝓞 K) : K)) * R) ^ ((finrank ℚ K : ℝ) / 2) *
          Real.log ((∑ i, canNorm ((b i : 𝓞 K) : K)) * R) ^ (NumberField.Units.rank K + 1) := by
  classical
  obtain ⟨C, hC, h⟩ := card_primePow_le I hI
  refine ⟨C, hC, fun R hR A hA => ?_⟩
  have himg := h _ hR (A.image (el b)) (fun x hx => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hx
    exact canNorm_el_le b w R (hA w hw))
  refine le_trans ?_ himg
  rw [Finset.filter_image]
  rw [Finset.card_image_of_injective _ (el_injective b)]

/-- `0 ≤ Λ^I(x) ≤ n log(Cb R)` on a coordinate box of radius `R`. -/
lemma clsW_vonMangoldt_bound (b : Basis ι ℤ (𝓞 K)) (I 𝔮 : Ideal (𝓞 K)) (hI : I ≠ ⊥) (c : 𝓞 K)
    (R : ℝ) (hR : 1 ≤ (∑ i, canNorm ((b i : 𝓞 K) : K)) * R) (w : ι → ℤ)
    (hw : ∀ i, |(w i : ℝ)| ≤ R) :
    0 ≤ clsW b I 𝔮 c (vonMangoldtA I) w ∧
      clsW b I 𝔮 c (vonMangoldtA I) w ≤
        finrank ℚ K * Real.log ((∑ i, canNorm ((b i : 𝓞 K) : K)) * R) := by
  have hlog0 : 0 ≤ Real.log ((∑ i, canNorm ((b i : 𝓞 K) : K)) * R) := Real.log_nonneg hR
  unfold clsW
  split_ifs
  · refine ⟨vonMangoldtA_nonneg _ _, (vonMangoldtA_le_log_norm hI _).trans ?_⟩
    have hN := absNorm_span_le (el b w) _ (canNorm_el_le b w R hw)
    rcases Nat.eq_zero_or_pos (Ideal.absNorm (Ideal.span {el b w})) with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]; positivity
    · rw [← Real.log_pow]
      exact Real.log_le_log (by exact_mod_cast h0) hN
  · exact ⟨le_rfl, by positivity⟩

lemma clsW_cramer_bound (b : Basis ι ℤ (𝓞 K)) (hn : 1 ≤ Fintype.card ι) (I 𝔮 : Ideal (𝓞 K))
    (c : 𝓞 K) (K₀ : ℕ) (Q : ℝ) (hQ : Q ≤ 2 ^ K₀) (w : ι → ℤ) :
    0 ≤ clsW b I 𝔮 c (cramerA Q I) w ∧
      clsW b I 𝔮 c (cramerA Q I) w ≤ (dedekindZeta_residue K)⁻¹ *
        (((2 * Fintype.card ι : ℝ) ^ Fintype.card ι) ^ (2 * Fintype.card ι) *
          Real.exp (Fintype.card ι * (8 * (1 + Real.log K₀)))) := by
  have hres := dedekindZeta_residue_pos K
  unfold clsW
  split_ifs
  · exact ⟨cramerA_nonneg _ _ _, cramerA_le b hn K₀ Q hQ _ _⟩
  · exact ⟨le_rfl, by positivity⟩

end Weights

end ManinKP.PrimeAP3

namespace ManinKP.PrimeAP3

open NumberField Module Finset Filter

section Asymp

/-- `K₁ (log N)^e / N^{n/2} + K₂ / log N → 0`. -/
lemma eventually_small (n : ℕ) (hn : 1 ≤ n) (K₁ K₂ c₀ e : ℝ) (hc₀ : 0 < c₀) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      K₁ * (Real.log N ^ e / N ^ ((n : ℝ) / 2)) + K₂ / Real.log N < c₀ := by
  have h1 : Tendsto (fun N : ℝ => Real.log N ^ e / N ^ ((n : ℝ) / 2)) atTop (nhds 0) :=
    (isLittleO_log_rpow_rpow_atTop e (by positivity : (0 : ℝ) < (n : ℝ) / 2)).tendsto_div_nhds_zero
  have h2 : Tendsto (fun N : ℝ => (Real.log N)⁻¹) atTop (nhds 0) :=
    Real.tendsto_log_atTop.inv_tendsto_atTop
  have h3 : Tendsto (fun N : ℝ => K₁ * (Real.log N ^ e / N ^ ((n : ℝ) / 2)) + K₂ / Real.log N)
      atTop (nhds 0) := by
    have := (h1.const_mul K₁).add (h2.const_mul K₂)
    simpa [div_eq_mul_inv] using this
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (h3.eventually (gt_mem_nhds hc₀))
  exact ⟨N₀, hN₀⟩

lemma one_lt_log_eventually : ∀ N : ℝ, Real.exp 2 ≤ N → 1 < Real.log N := by
  intro N hN
  have := Real.log_le_log (Real.exp_pos 2) hN
  rw [Real.log_exp] at this; linarith

/-- The final comparison of the main term with the two error terms. -/
lemma eventually_final (n : ℕ) (hn : 1 ≤ n) (K₁ K₂ c₀ C' : ℝ) (e : ℕ) (hc₀ : 0 < c₀) :
    ∃ N₀ : ℝ, 1 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N →
      K₁ * (N ^ ((n : ℝ) / 2) * N ^ n) * Real.log N ^ e +
          K₂ * N ^ (2 * n) * Real.log N ^ (-C' - 1) <
        c₀ * N ^ (2 * n) * Real.log N ^ (-C') := by
  obtain ⟨N₀, hN₀⟩ := eventually_small n hn K₁ K₂ c₀ ((e : ℝ) + C') hc₀
  refine ⟨max N₀ (Real.exp 2), le_trans (by linarith [Real.add_one_le_exp (2 : ℝ)]) (le_max_right _ _),
    fun N hN => ?_⟩
  have hS := hN₀ N (le_trans (le_max_left _ _) hN)
  have hL := one_lt_log_eventually N (le_trans (le_max_right _ _) hN)
  have hNpos : 0 < N := lt_of_lt_of_le (Real.exp_pos 2) (le_trans (le_max_right _ _) hN)
  set L := Real.log N with hLdef
  have hLpos : 0 < L := by linarith
  have hP : 0 < N ^ (2 * n) * L ^ (-C') := by positivity
  have hsq : N ^ (2 * n) = (N ^ ((n : ℝ) / 2) * N ^ n) * N ^ ((n : ℝ) / 2) := by
    rw [mul_comm (N ^ ((n : ℝ) / 2) * N ^ n), ← mul_assoc, ← Real.rpow_add hNpos,
      add_halves, Real.rpow_natCast, ← pow_add]
    ring_nf
  have hLe : L ^ ((e : ℝ) + C') = L ^ e * L ^ C' := by
    rw [Real.rpow_add hLpos, Real.rpow_natCast]
  have hLn : L ^ (-C') = (L ^ C')⁻¹ := Real.rpow_neg hLpos.le _
  have hL1 : L ^ (-C' - 1) = (L ^ C')⁻¹ / L := by
    rw [Real.rpow_sub hLpos, Real.rpow_one, hLn]
  have key : K₁ * (N ^ ((n : ℝ) / 2) * N ^ n) * L ^ e + K₂ * N ^ (2 * n) * L ^ (-C' - 1) =
      (N ^ (2 * n) * L ^ (-C')) *
        (K₁ * (L ^ ((e : ℝ) + C') / N ^ ((n : ℝ) / 2)) + K₂ / L) := by
    have ha : 0 < N ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos hNpos _
    have hl : 0 < L ^ C' := Real.rpow_pos_of_pos hLpos _
    rw [hL1, hLe, hLn, hsq]
    field_simp
  rw [key]
  calc _ < (N ^ (2 * n) * L ^ (-C')) * c₀ := mul_lt_mul_of_pos_left hS hP
    _ = _ := by ring

end Asymp

end ManinKP.PrimeAP3

namespace ManinKP.PrimeAP3

open NumberField Module Finset Filter

/-- **(T4) The Cramér-model count of the pattern `x, y, x + 2y`**: in the boxes around `N u`,
`N v` (half-width `δ N`) and the prescribed classes, the Cramér-weighted count is at least
`c₀ N^{2n} (log N)^{-C}` for `2 ≤ Q ≤ exp((log N)^{1/2})`. (Brun's pure sieve with odd
Bonferroni truncation, lattice-point counts in boxes, local densities via CRT.) -/
def CramerTripleLower : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℤ (𝓞 K)) (D 𝔪 : Ideal (𝓞 K)) (k : ℕ) (I 𝔪c : Fin 3 → Ideal (𝓞 K))
    (c : Fin 3 → 𝓞 K), D ≠ ⊥ → 𝔪 ≠ ⊥ →
    (∀ j, I j ≠ ⊥ ∧ D * 𝔪 ^ k ≤ I j ∧ 𝔪 ^ k * I j ≤ D) →
    (∀ j, 𝔪c j ≤ 𝔪 ∧ 𝔪 ^ k ≤ 𝔪c j) →
    (∀ j, c j ∈ I j ∧ IsGenerator (I j) (𝔪c j) (c j)) →
    (∀ x y : 𝓞 K, InClass (I 0) (𝔪c 0) (c 0) x → InClass (I 1) (𝔪c 1) (c 1) y →
      InClass (I 2) (𝔪c 2) (c 2) (x + 2 * y)) →
    ∀ (u v : ι → ℝ) (δ : ℝ), 0 < δ → ∃ c₀ C N₀ : ℝ, 0 < c₀ ∧ ∀ N : ℝ, N₀ ≤ N →
      ∀ Q : ℝ, 2 ≤ Q → Q ≤ Real.exp (Real.log N ^ ((1 : ℝ) / 2)) →
      c₀ * N ^ (2 * Fintype.card ι) * Real.log N ^ (-C) ≤
        tcount (ibox (N • u) (δ * N)) (ibox (N • v) (δ * N))
          (ibox (N • (u + (2 : ℝ) • v)) (3 * δ * N))
          (clsW b (I 0) (𝔪c 0) (c 0) (cramerA Q (I 0)))
          (clsW b (I 1) (𝔪c 1) (c 1) (cramerA Q (I 1)))
          (clsW b (I 2) (𝔪c 2) (c 2) (cramerA Q (I 2)))

end ManinKP.PrimeAP3

namespace ManinKP.PrimeAP3

open NumberField Module Finset Filter

section Geometry

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma abs_le_of_mem_ibox {cen : ι → ℝ} {r : ℝ} {w : ι → ℤ} (hw : w ∈ ibox cen r) (R : ℝ)
    (hR : ∀ i, |cen i| + r + 1 ≤ R) (i : ι) : |(w i : ℝ)| ≤ R := by
  have h := (mem_ibox cen r w).1 hw i
  have := abs_sub_abs_le_abs_sub (w i : ℝ) (cen i)
  linarith [hR i]

lemma add_two_mem_ibox (N δ : ℝ) (u v : ι → ℝ) (x y : ι → ℤ) (hx : x ∈ ibox (N • u) (δ * N))
    (hy : y ∈ ibox (N • v) (δ * N)) :
    x + (2 : ℤ) • y ∈ ibox (N • (u + (2 : ℝ) • v)) (3 * δ * N) := by
  rw [mem_ibox] at *
  intro i
  have h1 := hx i; have h2 := hy i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
  push_cast
  have : (x i : ℝ) + 2 * y i - N * (u i + 2 * v i) = ((x i : ℝ) - N * u i) + 2 * ((y i : ℝ) - N * v i) := by
    ring
  rw [this]
  calc _ ≤ |(x i : ℝ) - N * u i| + |2 * ((y i : ℝ) - N * v i)| := abs_add_le _ _
    _ ≤ δ * N + 2 * (δ * N) := by
        rw [abs_mul, abs_two]; linarith
    _ = 3 * δ * N := by ring

/-- The coordinate radius bounding all three boxes. -/
noncomputable def radK (u v : ι → ℝ) (δ : ℝ) : ℝ := ∑ i, (|u i| + 2 * |v i|) + 3 * δ + 1

lemma radK_bounds (u v : ι → ℝ) (δ N : ℝ) (hδ : 0 < δ) (hN : 1 ≤ N) (i : ι) :
    |(N • u) i| + δ * N + 1 ≤ radK u v δ * N ∧ |(N • v) i| + δ * N + 1 ≤ radK u v δ * N ∧
      |(N • (u + (2 : ℝ) • v)) i| + 3 * δ * N + 1 ≤ radK u v δ * N := by
  have hS : |u i| + 2 * |v i| ≤ ∑ j, (|u j| + 2 * |v j|) :=
    Finset.single_le_sum (f := fun j => |u j| + 2 * |v j|) (fun j _ => by positivity)
      (Finset.mem_univ i)
  have hN0 : 0 ≤ N := by linarith
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, abs_mul, abs_of_nonneg hN0]
  unfold radK
  have hv := abs_nonneg (v i); have hu := abs_nonneg (u i)
  have h2 : |u i + 2 * v i| ≤ |u i| + 2 * |v i| := by
    calc _ ≤ |u i| + |2 * v i| := abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_two]
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

lemma one_le_radK (u v : ι → ℝ) (δ : ℝ) (hδ : 0 < δ) : 1 ≤ radK u v δ := by
  unfold radK
  have : 0 ≤ ∑ i, (|u i| + 2 * |v i|) := Finset.sum_nonneg fun i _ => by positivity
  linarith

end Geometry

section Qfacts

lemma rpow_tenth_facts (L' L : ℝ) (hL'1 : 1 < L') (hLL' : L ≤ L') (hL'2 : L' ≤ 2 * L)
    (hL2 : 2 ≤ L) :
    L' ^ ((1 : ℝ) / 100) < L' ^ ((1 : ℝ) / 10) ∧ L' ^ ((1 : ℝ) / 10) < L' ^ ((1 : ℝ) / 3) ∧
      1 ≤ L' ^ ((1 : ℝ) / 10) ∧ L' ^ ((1 : ℝ) / 10) ≤ L ^ ((1 : ℝ) / 2) ∧
      L' ^ ((1 : ℝ) / 10) ≤ L' := by
  have hL0 : 0 < L := by linarith
  refine ⟨Real.rpow_lt_rpow_of_exponent_lt hL'1 (by norm_num),
    Real.rpow_lt_rpow_of_exponent_lt hL'1 (by norm_num),
    Real.one_le_rpow hL'1.le (by norm_num), ?_, ?_⟩
  · calc L' ^ ((1 : ℝ) / 10) ≤ (L * L) ^ ((1 : ℝ) / 10) :=
          Real.rpow_le_rpow (by linarith) (by nlinarith) (by norm_num)
      _ = L ^ ((1 : ℝ) / 5) := by
          rw [← sq, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num
      _ ≤ L ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  · calc L' ^ ((1 : ℝ) / 10) ≤ L' ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hL'1.le (by norm_num)
      _ = L' := Real.rpow_one _

end Qfacts

end ManinKP.PrimeAP3
namespace ManinKP.PrimeAP3

open NumberField Module Finset Filter

section Main

lemma canNorm_basis_sum_pos {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : Basis ι ℤ (𝓞 K)) (hn : 1 ≤ Fintype.card ι) :
    0 < ∑ i, canNorm ((b i : 𝓞 K) : K) := by
  obtain ⟨i⟩ : Nonempty ι := Fintype.card_pos_iff.1 hn
  have hpos : 0 < canNorm ((b i : 𝓞 K) : K) := by
    obtain ⟨w⟩ : Nonempty (InfinitePlace K) := inferInstance
    have h1 := place_le_canNorm w ((b i : 𝓞 K) : K)
    have h2 : ((b i : 𝓞 K) : K) ≠ 0 := by
      have := b.ne_zero i
      exact_mod_cast this
    exact lt_of_lt_of_le (w.pos_iff.2 h2) h1
  exact lt_of_lt_of_le hpos (Finset.single_le_sum (f := fun j => canNorm ((b j : 𝓞 K) : K))
    (fun j _ => canNorm_nonneg _) (Finset.mem_univ i))

set_option maxHeartbeats 1600000 in
/-- **Assembly: Kai's corollary + the Cramér count ⇒ the circle-method core.** -/
theorem circleMethodCore_of_kai (hK : KaiCor92U2) (hT4 : CramerTripleLower) :
    CircleMethodCore := by
  intro K _ _ ι _ _ b D 𝔪 k I 𝔪c c hD h𝔪 hI h𝔪c hc hcls u v δ hδ
  classical
  set n := Fintype.card ι with hn_def
  have hfin : finrank ℚ K = n := finrank_eq_card b
  have hn : 1 ≤ n := by rw [← hfin]; exact Module.finrank_pos
  have hIne : ∀ j, I j ≠ ⊥ := fun j => (hI j).1
  have h𝔪cne : ∀ j, 𝔪c j ≠ ⊥ := by
    intro j h0
    have := (h𝔪c j).2
    rw [h0, le_bot_iff] at this
    exact pow_ne_zero k h𝔪 this
  obtain ⟨c₀, C, N₁, hc₀, hT⟩ := hT4 K b D 𝔪 k I 𝔪c c hD h𝔪 hI h𝔪c hc hcls u v δ hδ
  set C' := max C 0 with hC'
  set A : ℝ := C' + 16 * n + 2 with hAdef
  have hA : 1 < A := by
    have : 0 ≤ C' := le_max_right _ _
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [hAdef]; linarith
  obtain ⟨C₀0, C0, N₀0, hC₀0, hC0, hk0⟩ := kai_FT_bound hK b (I 0) (𝔪c 0) (hIne 0) (h𝔪cne 0) A hA
  obtain ⟨C₀1, C1, N₀1, hC₀1, hC1, hk1⟩ := kai_FT_bound hK b (I 1) (𝔪c 1) (hIne 1) (h𝔪cne 1) A hA
  obtain ⟨C₀2, C2, N₀2, hC₀2, hC2, hk2⟩ := kai_FT_bound hK b (I 2) (𝔪c 2) (hIne 2) (h𝔪cne 2) A hA
  obtain ⟨Cp0, hCp0, hp0⟩ := card_primePow_coord b (I 0) (hIne 0)
  obtain ⟨Cp1, hCp1, hp1⟩ := card_primePow_coord b (I 1) (hIne 1)
  obtain ⟨Cp2, hCp2, hp2⟩ := card_primePow_coord b (I 2) (hIne 2)
  -- constants
  set Cb := ∑ i, canNorm ((b i : 𝓞 K) : K) with hCbdef
  have hCb : 0 < Cb := canNorm_basis_sum_pos b hn
  set Ku := radK u v δ with hKudef
  have hKu : 1 ≤ Ku := one_le_radK u v δ hδ
  set K' := (C₀0 + C₀1 + C₀2) * Ku + 1 with hK'def
  have hK' : 1 ≤ K' := by have : 0 ≤ (C₀0 + C₀1 + C₀2) * Ku := by positivity
                          linarith
  set Cs := C0 + C1 + C2 with hCsdef
  set Cp := Cp0 + Cp1 + Cp2 with hCpdef
  set r := NumberField.Units.rank K with hrdef
  set Xg := (dedekindZeta_residue K)⁻¹ * ((2 * (n : ℝ)) ^ n) ^ (2 * n) with hXg
  have hres := dedekindZeta_residue_pos K
  have hXg0 : 0 ≤ Xg := by positivity
  set KB := 2 * (n : ℝ) + Xg * Real.exp (8 * n) * 6 ^ (8 * n) with hKB
  set Kv := 6 * δ + 1 with hKv
  have hCs0 : 0 ≤ Cs := by rw [hCsdef]; linarith
  have hCpnn : 0 ≤ Cp := by rw [hCpdef]; linarith
  have hK'0 : 0 < K' := by linarith
  have hKu0 : 0 < Ku := by linarith
  have hKv0 : 0 < Kv := by rw [hKv]; linarith
  have hKBnn : 0 ≤ KB := by rw [hKB]; positivity
  set K₁ := 3 * KB ^ 3 * (Cp * (Cb * Ku) ^ ((n : ℝ) / 2) * 2 ^ (r + 1)) * Kv ^ n with hK₁
  set K₂ := 3 * (Cs * K' ^ n) * Kv ^ n * KB ^ 2 with hK₂
  obtain ⟨Nf, hNf1, hNf⟩ := eventually_final n hn K₁ K₂ c₀ C' (24 * n + r + 1) hc₀
  refine ⟨max (max (max Nf N₁) (max (|N₀0| + |N₀1| + |N₀2|) (Real.exp 2)))
    (max (K' + Cb * Ku) (Real.exp (|Real.log (Cb * Ku)| + 2))), fun N hN => ?_⟩
  have hNf' : Nf ≤ N := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_max_left _ _)) hN
  have hN₁ : N₁ ≤ N := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_max_left _ _)) hN
  have hNk : |N₀0| + |N₀1| + |N₀2| ≤ N := le_trans (le_trans (le_trans (le_max_left _ _)
    (le_max_right _ _)) (le_max_left _ _)) hN
  have hNe : Real.exp 2 ≤ N := le_trans (le_trans (le_trans (le_max_right _ _)
    (le_max_right _ _)) (le_max_left _ _)) hN
  have hNK' : K' + Cb * Ku ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNlog : Real.exp (|Real.log (Cb * Ku)| + 2) ≤ N :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hN1 : 1 ≤ N := le_trans hNf1 hNf'
  have hN0 : 0 < N := by linarith
  set L := Real.log N with hLdef
  have hL2 : 2 ≤ L := by
    have := Real.log_le_log (Real.exp_pos 2) hNe; rwa [Real.log_exp] at this
  have hLlog : |Real.log (Cb * Ku)| + 2 ≤ L := by
    have := Real.log_le_log (Real.exp_pos _) hNlog; rwa [Real.log_exp] at this
  -- the Kai scale
  set N' := K' * N with hN'def
  set L' := Real.log N' with hL'def
  have hLL' : L ≤ L' := Real.log_le_log hN0 (le_mul_of_one_le_left hN0.le hK')
  have hL'2 : L' ≤ 2 * L := by
    rw [hL'def, Real.log_mul (by linarith) hN0.ne', two_mul]
    have : Real.log K' ≤ L := Real.log_le_log (by linarith) (by have := mul_pos hCb (by linarith : (0:ℝ) < Ku); linarith)
    linarith
  have hL'1 : 1 < L' := by linarith
  obtain ⟨hQa, hQb, hQc, hQd, hQe⟩ := rpow_tenth_facts L' L hL'1 hLL' hL'2 hL2
  set Q := Real.exp (L' ^ ((1 : ℝ) / 10)) with hQdef
  have hQ1 : Real.exp (Real.log N' ^ ((1 : ℝ) / 100)) < Q := Real.exp_lt_exp.2 hQa
  have hQ2 : Q < Real.exp (Real.log N' ^ ((1 : ℝ) / 3)) := Real.exp_lt_exp.2 hQb
  have hQ2' : 2 ≤ Q := by
    have : Real.exp 1 ≤ Q := Real.exp_le_exp.2 hQc
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hQ3 : Q ≤ Real.exp (Real.log N ^ ((1 : ℝ) / 2)) := Real.exp_le_exp.2 hQd
  set K₀ : ℕ := ⌈2 * L' ^ ((1 : ℝ) / 10)⌉₊ with hK₀def
  have hK₀pos : 0 < K₀ := Nat.ceil_pos.2 (by positivity)
  have hQK : Q ≤ 2 ^ K₀ := by
    have hl2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    have h2K : (2 : ℝ) ^ K₀ = Real.exp (K₀ * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [h2K]
    apply Real.exp_le_exp.2
    have hc := Nat.le_ceil (2 * L' ^ ((1 : ℝ) / 10))
    rw [← hK₀def] at hc
    have := mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg K₀ : (0:ℝ) ≤ K₀); linarith
  have hK₀L : (K₀ : ℝ) ≤ 6 * L := by
    have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 2 * L' ^ ((1 : ℝ) / 10))
    rw [← hK₀def] at this
    linarith
  -- boxes
  set A₁ := ibox (N • u) (δ * N) with hA₁
  set A₂ := ibox (N • v) (δ * N) with hA₂
  set A₃ := ibox (N • (u + (2 : ℝ) • v)) (3 * δ * N) with hA₃
  have hRb := radK_bounds u v δ N hδ hN1
  have hc1 : ∀ i, |(N • u) i| + δ * N + 1 ≤ Ku * N := fun i => (hRb i).1
  have hc2 : ∀ i, |(N • v) i| + δ * N + 1 ≤ Ku * N := fun i => (hRb i).2.1
  have hc3 : ∀ i, |(N • (u + (2 : ℝ) • v)) i| + 3 * δ * N + 1 ≤ Ku * N := fun i => (hRb i).2.2
  have hco1 : ∀ w ∈ A₁, ∀ i, |(w i : ℝ)| ≤ Ku * N := fun w hw => abs_le_of_mem_ibox hw _ hc1
  have hco2 : ∀ w ∈ A₂, ∀ i, |(w i : ℝ)| ≤ Ku * N := fun w hw => abs_le_of_mem_ibox hw _ hc2
  have hco3 : ∀ w ∈ A₃, ∀ i, |(w i : ℝ)| ≤ Ku * N := fun w hw => abs_le_of_mem_ibox hw _ hc3
  have hsum : ∀ x ∈ A₁, ∀ y ∈ A₂, x + (2 : ℤ) • y ∈ A₃ := fun x hx y hy =>
    add_two_mem_ibox N δ u v x y hx hy
  -- Fourier modulus
  set M : ℕ := 2 * ⌈4 * (Ku * N)⌉₊ + 1 with hMdef
  have hModd : Odd M := ⟨_, rfl⟩
  have hMR : 4 * (Ku * N) < M := by
    have := Nat.le_ceil (4 * (Ku * N)); rw [hMdef]; push_cast; linarith
  have hM : 0 < M := by omega
  obtain ⟨hsep, hs1, hs2, hs3⟩ := separated_of_odd M hModd (Ku * N) hMR A₁ A₂ A₃ (by
    intro A hA w hw
    rcases hA with rfl | rfl | rfl
    · exact hco1 w hw
    · exact hco2 w hw
    · exact hco3 w hw)
  -- the weights
  have hCbKuN : 2 ≤ Cb * (Ku * N) := by
    have h1 : Real.log 2 < Real.log (Cb * (Ku * N)) := by
      rw [← mul_assoc, Real.log_mul (by positivity) hN0.ne']
      have := neg_abs_le (Real.log (Cb * Ku))
      have : Real.log 2 < 1 := by
        have := Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ) < 2) (by norm_num); linarith
      linarith
    exact (Real.log_lt_log_iff (by norm_num) (by positivity)).1 h1 |>.le
  have hlogCKN : Real.log (Cb * (Ku * N)) ≤ 2 * L := by
    rw [← mul_assoc, Real.log_mul (by positivity) hN0.ne']
    have := le_abs_self (Real.log (Cb * Ku)); linarith
  have hlogCKN0 : 0 ≤ Real.log (Cb * (Ku * N)) := Real.log_nonneg (by linarith)
  set B := max ((finrank ℚ K : ℝ) * Real.log (Cb * (Ku * N)))
    ((dedekindZeta_residue K)⁻¹ * (((2 * Fintype.card ι : ℝ) ^ Fintype.card ι) ^
      (2 * Fintype.card ι) * Real.exp (Fintype.card ι * (8 * (1 + Real.log K₀))))) with hBdef
  have hB0 : 0 ≤ B := le_trans (by positivity) (le_max_left _ _)
  have hfw : ∀ j : Fin 3, ∀ w, (∀ i, |(w i : ℝ)| ≤ Ku * N) →
      0 ≤ clsW b (I j) (𝔪c j) (c j) (vonMangoldtA (I j)) w ∧
        clsW b (I j) (𝔪c j) (c j) (vonMangoldtA (I j)) w ≤ B := by
    intro j w hw
    have := clsW_vonMangoldt_bound b (I j) (𝔪c j) (hIne j) (c j) (Ku * N) (by linarith) w hw
    exact ⟨this.1, this.2.trans (le_max_left _ _)⟩
  have hgw : ∀ j : Fin 3, ∀ w, 0 ≤ clsW b (I j) (𝔪c j) (c j) (cramerA Q (I j)) w ∧
      clsW b (I j) (𝔪c j) (c j) (cramerA Q (I j)) w ≤ B := by
    intro j w
    have := clsW_cramer_bound b hn (I j) (𝔪c j) (c j) K₀ Q hQK w
    exact ⟨this.1, this.2.trans (le_max_right _ _)⟩
  -- transference
  set η := Cs * N' ^ n * L' ^ (-A) with hηdef
  have hη0 : 0 ≤ η := by
    have : 0 ≤ Cs := by positivity
    have : 0 < L' := by linarith
    positivity
  have hKuN0 : 0 ≤ Ku * N := by positivity
  have hN'ge : ∀ C₀j : ℝ, 0 ≤ C₀j → C₀j ≤ C₀0 + C₀1 + C₀2 → C₀j * (Ku * N) ≤ N' := by
    intro C₀j h0 hle
    rw [hN'def, hK'def]
    have := mul_le_mul_of_nonneg_right hle (mul_nonneg hKu0.le hN0.le); linarith
  have hN₀' : ∀ x : ℝ, |x| ≤ |N₀0| + |N₀1| + |N₀2| → x ≤ N' := by
    intro x hx
    have := le_abs_self x
    rw [hN'def]; have := le_mul_of_one_le_left hN0.le hK'; linarith
  have hCle : ∀ Cj : ℝ, 0 ≤ Cj → Cj ≤ Cs → Cj * N' ^ n * L' ^ (-A) ≤ η := by
    intro Cj h0 hle
    have : 0 ≤ N' ^ n * L' ^ (-A) := by
      have : 0 < L' := by linarith
      have : 0 ≤ N' := by positivity
      positivity
    rw [hηdef, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right hle this
  have hη1 : ∀ ξ ∈ grid ι M, ‖FT M A₁ (fun x => clsW b (I 0) (𝔪c 0) (c 0) (vonMangoldtA (I 0)) x -
      clsW b (I 0) (𝔪c 0) (c 0) (cramerA Q (I 0)) x) 1 ξ‖ ≤ η := fun ξ _ =>
    (hk0 (Ku * N) N' hKuN0 (hN'ge C₀0 hC₀0.le (by linarith)) (hN₀' N₀0 (by
      have := abs_nonneg N₀1; have := abs_nonneg N₀2; linarith)) Q hQ1 hQ2 (c 0) (N • u) (δ * N)
      (by positivity) hc1 M hM 1 ξ).trans (hCle C0 hC0 (by linarith))
  have hη2 : ∀ ξ ∈ grid ι M, ‖FT M A₂ (fun x => clsW b (I 1) (𝔪c 1) (c 1) (vonMangoldtA (I 1)) x -
      clsW b (I 1) (𝔪c 1) (c 1) (cramerA Q (I 1)) x) 2 ξ‖ ≤ η := fun ξ _ =>
    (hk1 (Ku * N) N' hKuN0 (hN'ge C₀1 hC₀1.le (by linarith)) (hN₀' N₀1 (by
      have := abs_nonneg N₀0; have := abs_nonneg N₀2; linarith)) Q hQ1 hQ2 (c 1) (N • v) (δ * N)
      (by positivity) hc2 M hM 2 ξ).trans (hCle C1 hC1 (by linarith))
  have hη3 : ∀ ξ ∈ grid ι M, ‖FT M A₃ (fun x => clsW b (I 2) (𝔪c 2) (c 2) (vonMangoldtA (I 2)) x -
      clsW b (I 2) (𝔪c 2) (c 2) (cramerA Q (I 2)) x) (-1) ξ‖ ≤ η := fun ξ _ =>
    (hk2 (Ku * N) N' hKuN0 (hN'ge C₀2 hC₀2.le (by linarith)) (hN₀' N₀2 (by
      have := abs_nonneg N₀0; have := abs_nonneg N₀1; linarith)) Q hQ1 hQ2 (c 2)
      (N • (u + (2 : ℝ) • v)) (3 * δ * N) (by positivity) hc3 M hM (-1) ξ).trans
      (hCle C2 hC2 (by linarith))
  have htr := tcount_transfer M hM A₁ A₂ A₃ _ _ _ _ _ _ hsep hs1 hs2 hs3 η η η hη0 hη0 hη0
    hη1 hη2 hη3
  -- `L²` norms
  set V := (6 * δ * N + 1) ^ n with hVdef
  have hcard : ∀ A ∈ ({A₁, A₂, A₃} : Set (Finset (ι → ℤ))), (A.card : ℝ) ≤ V := by
    intro A hA
    rcases hA with rfl | rfl | rfl
    · exact (card_ibox_le _ _ (by positivity)).trans
        (pow_le_pow_left₀ (by have := mul_nonneg hδ.le hN0.le; linarith) (by have := mul_nonneg hδ.le hN0.le; linarith) n)
    · exact (card_ibox_le _ _ (by positivity)).trans
        (pow_le_pow_left₀ (by have := mul_nonneg hδ.le hN0.le; linarith) (by have := mul_nonneg hδ.le hN0.le; linarith) n)
    · exact (card_ibox_le _ _ (by positivity)).trans
        (pow_le_pow_left₀ (by have := mul_nonneg hδ.le hN0.le; linarith) (by have := mul_nonneg hδ.le hN0.le; linarith) n)
  have hl2 : ∀ (A : Finset (ι → ℤ)) (F : (ι → ℤ) → ℝ), (A.card : ℝ) ≤ V →
      (∀ w ∈ A, 0 ≤ F w ∧ F w ≤ B) → l2 A F ≤ Real.sqrt V * B := by
    intro A F hAV hF
    refine (l2_le A F B fun w hw => ?_).trans ?_
    · rw [abs_of_nonneg (hF w hw).1]; exact (hF w hw).2
    · exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hAV) hB0
  have hsV : Real.sqrt V * B * (Real.sqrt V * B) = V * B ^ 2 := by
    have : 0 ≤ V := by positivity
    rw [show Real.sqrt V * B * (Real.sqrt V * B) = (Real.sqrt V * Real.sqrt V) * B ^ 2 by ring,
      Real.mul_self_sqrt this]
  have hprod : ∀ (X Y : ℝ), 0 ≤ X → 0 ≤ Y → X ≤ Real.sqrt V * B → Y ≤ Real.sqrt V * B →
      X * Y ≤ V * B ^ 2 := by
    intro X Y hX hY hXb hYb
    rw [← hsV]; exact mul_le_mul hXb hYb hY (by positivity)
  have hA1V := hcard A₁ (by simp)
  have hA2V := hcard A₂ (by simp)
  have hA3V := hcard A₃ (by simp)
  have hE1 : |tcount A₁ A₂ A₃ (clsW b (I 0) (𝔪c 0) (c 0) (vonMangoldtA (I 0)))
      (clsW b (I 1) (𝔪c 1) (c 1) (vonMangoldtA (I 1)))
      (clsW b (I 2) (𝔪c 2) (c 2) (vonMangoldtA (I 2))) -
      tcount A₁ A₂ A₃ (clsW b (I 0) (𝔪c 0) (c 0) (cramerA Q (I 0)))
      (clsW b (I 1) (𝔪c 1) (c 1) (cramerA Q (I 1)))
      (clsW b (I 2) (𝔪c 2) (c 2) (cramerA Q (I 2)))| ≤ 3 * η * (V * B ^ 2) := by
    refine htr.trans ?_
    have f2 := hl2 A₂ _ hA2V fun w hw => hfw 1 w (hco2 w hw)
    have f3 := hl2 A₃ _ hA3V fun w hw => hfw 2 w (hco3 w hw)
    have g1 := hl2 A₁ _ hA1V fun w _ => hgw 0 w
    have g2 := hl2 A₂ _ hA2V fun w _ => hgw 1 w
    have p1 := hprod _ _ (l2_nonneg _ _) (l2_nonneg _ _) f2 f3
    have p2 := hprod _ _ (l2_nonneg _ _) (l2_nonneg _ _) g1 f3
    have p3 := hprod _ _ (l2_nonneg _ _) (l2_nonneg _ _) g1 g2
    linarith [mul_le_mul_of_nonneg_left p1 hη0, mul_le_mul_of_nonneg_left p2 hη0,
      mul_le_mul_of_nonneg_left p3 hη0]
  -- the Cramér count
  have hT4N := hT N hN₁ Q hQ2' hQ3
  -- suppose no good pair
  by_contra hno
  have hne_spec : ∀ (j : Fin 3) (w : ι → ℤ),
      clsW b (I j) (𝔪c j) (c j) (vonMangoldtA (I j)) w ≠ 0 →
      InClass (I j) (𝔪c j) (c j) (el b w) ∧ vonMangoldtA (I j) (el b w) ≠ 0 := by
    intro j w h
    unfold clsW at h
    split_ifs at h with hcl
    · exact ⟨hcl, h⟩
    · exact absurd rfl h
  have hbad : ∀ x ∈ A₁, ∀ y ∈ A₂,
      clsW b (I 0) (𝔪c 0) (c 0) (vonMangoldtA (I 0)) x *
        clsW b (I 1) (𝔪c 1) (c 1) (vonMangoldtA (I 1)) y *
        clsW b (I 2) (𝔪c 2) (c 2) (vonMangoldtA (I 2)) (x + (2 : ℤ) • y) ≠ 0 →
      IsPrimePowGen (I 0) (el b x) ∨ IsPrimePowGen (I 1) (el b y) ∨
        IsPrimePowGen (I 2) (el b (x + (2 : ℤ) • y)) := by
    intro x hx y hy hne
    by_contra hcon
    push_neg at hcon
    obtain ⟨hn0, hn1, hn2⟩ := hcon
    have h012 := mul_ne_zero_iff.1 hne
    have h01 := mul_ne_zero_iff.1 h012.1
    obtain ⟨cl0, v0⟩ := hne_spec 0 x h01.1
    obtain ⟨cl1, v1⟩ := hne_spec 1 y h01.2
    obtain ⟨cl2, v2⟩ := hne_spec 2 _ h012.2
    apply hno
    refine ⟨el b x, el b y, fun i => ?_, fun i => ?_, cl0, cl1, ?_, ?_, ?_, ?_⟩
    · rw [repr_el]
      have := (mem_ibox _ _ x).1 hx i
      simpa [Pi.smul_apply, smul_eq_mul] using this
    · rw [repr_el]
      have := (mem_ibox _ _ y).1 hy i
      simpa [Pi.smul_apply, smul_eq_mul] using this
    · rw [← el_add_two]; exact cl2
    · exact primeWeight_pos_of_vonMangoldtA (hIne 0) v0 hn0
    · exact primeWeight_pos_of_vonMangoldtA (hIne 1) v1 hn1
    · rw [← el_add_two]; exact primeWeight_pos_of_vonMangoldtA (hIne 2) v2 hn2
  have hTf := tcount_le_bad A₁ A₂ A₃ _ _ _ hsum B hB0
    (fun w hw => hfw 0 w (hco1 w hw)) (fun w hw => hfw 1 w (hco2 w hw))
    (fun w hw => hfw 2 w (hco3 w hw))
    (fun w => IsPrimePowGen (I 0) (el b w)) (fun w => IsPrimePowGen (I 1) (el b w))
    (fun w => IsPrimePowGen (I 2) (el b w)) hbad
  -- prime-power counts
  set Vpp := Cp * (Cb * (Ku * N)) ^ ((n : ℝ) / 2) * Real.log (Cb * (Ku * N)) ^ (r + 1)
    with hVppdef
  have hpp : ∀ (A : Finset (ι → ℤ)) (j : Fin 3), (∀ w ∈ A, ∀ i, |(w i : ℝ)| ≤ Ku * N) →
      ((A.filter fun w => IsPrimePowGen (I j) (el b w)).card : ℝ) ≤ Vpp := by
    intro A j hA
    have hle : ∀ Cj : ℝ, 0 ≤ Cj → Cj ≤ Cp →
        Cj * (Cb * (Ku * N)) ^ ((finrank ℚ K : ℝ) / 2) * Real.log (Cb * (Ku * N)) ^ (r + 1) ≤
          Vpp := by
      intro Cj h0 hle
      rw [hfin, hVppdef]
      have : 0 ≤ (Cb * (Ku * N)) ^ ((n : ℝ) / 2) * Real.log (Cb * (Ku * N)) ^ (r + 1) := by
        positivity
      rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right hle this
    fin_cases j
    · exact (hp0 (Ku * N) hCbKuN A hA).trans (hle Cp0 hCp0 (by linarith))
    · exact (hp1 (Ku * N) hCbKuN A hA).trans (hle Cp1 hCp1 (by linarith))
    · exact (hp2 (Ku * N) hCbKuN A hA).trans (hle Cp2 hCp2 (by linarith))
  have hE2 : tcount A₁ A₂ A₃ (clsW b (I 0) (𝔪c 0) (c 0) (vonMangoldtA (I 0)))
      (clsW b (I 1) (𝔪c 1) (c 1) (vonMangoldtA (I 1)))
      (clsW b (I 2) (𝔪c 2) (c 2) (vonMangoldtA (I 2))) ≤ B ^ 3 * (3 * (Vpp * V)) := by
    refine hTf.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hB0 3))
    have q1 := hpp A₁ 0 hco1
    have q2 := hpp A₂ 1 hco2
    have q3 := hpp A₃ 2 hco3
    have hV0 : 0 ≤ Vpp := le_trans (Nat.cast_nonneg _) q1
    push_cast
    have := mul_le_mul q1 hA2V (Nat.cast_nonneg _) hV0
    have := mul_le_mul hA1V q2 (Nat.cast_nonneg _) (by positivity)
    have := mul_le_mul q3 hA2V (Nat.cast_nonneg _) hV0
    linarith
  -- explicit bounds in `N` and `L = log N`
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hLpos : 0 < L := by linarith
  have hKB0 : 2 * (n : ℝ) ≤ KB := by
    rw [hKB]; have : 0 ≤ Xg * Real.exp (8 * n) * 6 ^ (8 * n) := by positivity
    linarith
  have hBle : B ≤ KB * L ^ (8 * n) := by
    have hL8 : L ≤ L ^ (8 * n) := le_self_pow₀ hL1 (by omega)
    apply max_le
    · rw [hfin]
      have : (n : ℝ) * Real.log (Cb * (Ku * N)) ≤ 2 * n * L := by
        have := mul_le_mul_of_nonneg_left hlogCKN (Nat.cast_nonneg n); linarith
      have h2 : 2 * (n : ℝ) * L ≤ 2 * n * L ^ (8 * n) :=
        mul_le_mul_of_nonneg_left hL8 (by positivity)
      have h3 : 2 * (n : ℝ) * L ^ (8 * n) ≤ KB * L ^ (8 * n) :=
        mul_le_mul_of_nonneg_right hKB0 (by positivity)
      linarith
    · have hK₀r : (0 : ℝ) < K₀ := by exact_mod_cast hK₀pos
      have hexp : Real.exp ((n : ℝ) * (8 * (1 + Real.log K₀))) =
          Real.exp (8 * n) * (K₀ : ℝ) ^ (8 * n) := by
        rw [show (n : ℝ) * (8 * (1 + Real.log K₀)) = 8 * n + ((8 * n : ℕ) : ℝ) * Real.log K₀ by
          push_cast; ring, Real.exp_add, Real.exp_nat_mul, Real.exp_log hK₀r]
      have hK6 : (K₀ : ℝ) ^ (8 * n) ≤ 6 ^ (8 * n) * L ^ (8 * n) := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hK₀L _
      have hXe : (dedekindZeta_residue K)⁻¹ * (((2 * (n : ℝ)) ^ n) ^ (2 * n) *
          Real.exp ((n : ℝ) * (8 * (1 + Real.log K₀)))) =
          Xg * Real.exp (8 * n) * (K₀ : ℝ) ^ (8 * n) := by
        rw [hexp, hXg]; ring
      rw [hXe]
      have : Xg * Real.exp (8 * n) * (K₀ : ℝ) ^ (8 * n) ≤
          Xg * Real.exp (8 * n) * 6 ^ (8 * n) * L ^ (8 * n) := by
        rw [mul_assoc (Xg * Real.exp (8 * n)) (6 ^ (8 * n))]
        exact mul_le_mul_of_nonneg_left hK6 (by positivity)
      have h2 : Xg * Real.exp (8 * n) * 6 ^ (8 * n) * L ^ (8 * n) ≤ KB * L ^ (8 * n) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [hKB]; have : (0 : ℝ) ≤ 2 * n := by positivity
        linarith
      linarith
  have hηle : η ≤ Cs * K' ^ n * N ^ n * L ^ (-A) := by
    rw [hηdef, hN'def, mul_pow]
    have hr : L' ^ (-A) ≤ L ^ (-A) := Real.rpow_le_rpow_of_nonpos hLpos hLL' (by linarith)
    have : 0 ≤ Cs * (K' ^ n * N ^ n) := by positivity
    calc Cs * (K' ^ n * N ^ n) * L' ^ (-A) ≤ Cs * (K' ^ n * N ^ n) * L ^ (-A) :=
          mul_le_mul_of_nonneg_left hr this
      _ = _ := by ring
  have hVle : V ≤ Kv ^ n * N ^ n := by
    rw [hVdef, hKv, ← mul_pow]
    exact pow_le_pow_left₀ (by have := mul_nonneg hδ.le hN0.le; linarith) (by linarith) n
  have hVpple : Vpp ≤ Cp * (Cb * Ku) ^ ((n : ℝ) / 2) * N ^ ((n : ℝ) / 2) *
      (2 ^ (r + 1) * L ^ (r + 1)) := by
    rw [hVppdef, show Cb * (Ku * N) = (Cb * Ku) * N by ring,
      Real.mul_rpow (by positivity) hN0.le, ← mul_pow]
    have hlog' : Real.log (Cb * Ku * N) ≤ 2 * L := by
      rw [show Cb * Ku * N = Cb * (Ku * N) by ring]; exact hlogCKN
    have hlog0' : 0 ≤ Real.log (Cb * Ku * N) := by
      rw [show Cb * Ku * N = Cb * (Ku * N) by ring]; exact hlogCKN0
    have := pow_le_pow_left₀ hlog0' hlog' (r + 1)
    have h0 : 0 ≤ Cp * ((Cb * Ku) ^ ((n : ℝ) / 2) * N ^ ((n : ℝ) / 2)) := by positivity
    calc Cp * ((Cb * Ku) ^ ((n : ℝ) / 2) * N ^ ((n : ℝ) / 2)) * Real.log (Cb * Ku * N) ^ (r + 1)
        ≤ Cp * ((Cb * Ku) ^ ((n : ℝ) / 2) * N ^ ((n : ℝ) / 2)) * (2 * L) ^ (r + 1) :=
          mul_le_mul_of_nonneg_left this h0
      _ = _ := by ring
  have hVpp0 : 0 ≤ Vpp := by rw [hVppdef]; positivity
  have hE2' : B ^ 3 * (3 * (Vpp * V)) ≤
      K₁ * (N ^ ((n : ℝ) / 2) * N ^ n) * L ^ (24 * n + r + 1) := by
    calc B ^ 3 * (3 * (Vpp * V)) ≤ (KB * L ^ (8 * n)) ^ 3 *
          (3 * ((Cp * (Cb * Ku) ^ ((n : ℝ) / 2) * N ^ ((n : ℝ) / 2) *
            (2 ^ (r + 1) * L ^ (r + 1))) * (Kv ^ n * N ^ n))) := by
          have hV0 : 0 ≤ V := by rw [hVdef]; positivity
          have h1 := pow_le_pow_left₀ hB0 hBle 3
          have h2 : Vpp * V ≤ (Cp * (Cb * Ku) ^ ((n : ℝ) / 2) * N ^ ((n : ℝ) / 2) *
              (2 ^ (r + 1) * L ^ (r + 1))) * (Kv ^ n * N ^ n) :=
            mul_le_mul hVpple hVle hV0 (le_trans hVpp0 hVpple)
          have h3 : 0 ≤ Vpp * V := mul_nonneg hVpp0 hV0
          exact mul_le_mul h1 (by linarith) (by linarith) (by positivity)
      _ = _ := by rw [hK₁]; ring
  have hE1' : 3 * η * (V * B ^ 2) ≤ K₂ * N ^ (2 * n) * L ^ (-C' - 1) := by
    have hLA : L ^ (-A) * L ^ (16 * n) ≤ L ^ (-C' - 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hLpos]
      apply Real.rpow_le_rpow_of_exponent_le hL1
      rw [hAdef]; push_cast; linarith
    calc 3 * η * (V * B ^ 2) ≤ 3 * (Cs * K' ^ n * N ^ n * L ^ (-A)) *
          ((Kv ^ n * N ^ n) * (KB * L ^ (8 * n)) ^ 2) := by
          have hV0 : 0 ≤ V := by rw [hVdef]; positivity
          have : 0 ≤ Cs := by positivity
          have h1 := pow_le_pow_left₀ hB0 hBle 2
          have h2 : V * B ^ 2 ≤ (Kv ^ n * N ^ n) * (KB * L ^ (8 * n)) ^ 2 :=
            mul_le_mul hVle h1 (by positivity) (by positivity)
          have h3 : 3 * η ≤ 3 * (Cs * K' ^ n * N ^ n * L ^ (-A)) := by linarith
          exact mul_le_mul h3 h2 (by positivity) (by positivity)
      _ = K₂ * N ^ (2 * n) * (L ^ (-A) * L ^ (16 * n)) := by rw [hK₂]; ring
      _ ≤ K₂ * N ^ (2 * n) * L ^ (-C' - 1) := by
          apply mul_le_mul_of_nonneg_left hLA; rw [hK₂]; positivity
  have hCC : c₀ * N ^ (2 * n) * L ^ (-C') ≤ c₀ * N ^ (2 * n) * L ^ (-C) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by have := le_max_left C 0; linarith)
  have hfin' := hNf N hNf'
  have habs := le_abs_self (tcount A₁ A₂ A₃ (clsW b (I 0) (𝔪c 0) (c 0) (cramerA Q (I 0)))
      (clsW b (I 1) (𝔪c 1) (c 1) (cramerA Q (I 1)))
      (clsW b (I 2) (𝔪c 2) (c 2) (cramerA Q (I 2))) -
    tcount A₁ A₂ A₃ (clsW b (I 0) (𝔪c 0) (c 0) (vonMangoldtA (I 0)))
      (clsW b (I 1) (𝔪c 1) (c 1) (vonMangoldtA (I 1)))
      (clsW b (I 2) (𝔪c 2) (c 2) (vonMangoldtA (I 2))))
  rw [abs_sub_comm] at habs
  linarith

end Main

end ManinKP.PrimeAP3
