module

public import Mathproof.Manin72Full.Kai.BoxDetectChar

@[expose] public section

/-! # F5 (step 3, algebraic half): unit-orbit averaging of a finite character combination

Let `H ≤ 𝓞_K^×` be a subgroup with a finite transversal `R` (`IsUnitTransversal`), `Φ` a
`q`-periodic function of the `β`-coordinates, and `T` an infinity type such that `Φ λ_T` is
`H`-invariant (`SubgroupTwisted`). The orbit average

  `unitAvg β R Φ T (v) = Σ_{η ∈ R} λ_T(η) Φ(η · pt β v)`

is `q`-periodic, bounded by `#R · sup|Φ|`, and `unitAvg · λ_T` is invariant under **all** units
(`unitTwisted_unitAvg`), with `(unitAvg λ_T)(x) = Σ_{η ∈ R} (Φ λ_T)(η x)` (`heckeVal_unitAvg`).

Consequently a detector `D(x) = Φ(x) · Σ_{T ∈ 𝒯} c_T λ_T(x)` (a finite combination of characters
of `K_ℝ^×/H`, times a residue condition) summed over the `R`-orbit of a generator of `aJ`
(`orbitVal`) and then against `Λ_K` over `N J ≤ X` is exactly `Σ_T c_T · heckeSum` of the
averaged characters (`sum_heckeSum_unitAvg`); `HeckePrimeSumError` then gives
`detector_heckeSum_error`, with loss `#R · Σ|c_T|`.
-/

namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField Module Finset NumberField.InfinitePlace

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma BoxFourier.unit_coe_ne_zero (η : (𝓞 K)ˣ) : ((η : 𝓞 K) : K) ≠ 0 :=
  RingOfIntegers.coe_ne_zero_iff.2 η.ne_zero

lemma BoxFourier.resPart_of_mem {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (Φ : (ι → ℤ) → ℂ) {x : 𝓞 K}
    (hx : x ∈ a) : resPart β Φ x = Φ (fun i => β.repr ⟨x, hx⟩ i) := by
  unfold resPart; simp only [dif_pos hx]

lemma BoxFourier.pt_repr {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) {x : 𝓞 K} (hx : x ∈ a) :
    pt β (fun i => β.repr ⟨x, hx⟩ i) = x := by
  have h : β.equivFun.symm (fun i => β.repr ⟨x, hx⟩ i) = ⟨x, hx⟩ := by
    have h0 : (fun i => β.repr ⟨x, hx⟩ i) = β.equivFun ⟨x, hx⟩ := rfl
    rw [h0, LinearEquiv.symm_apply_apply]
  unfold pt; rw [h]

lemma BoxFourier.pt_add_zsmul {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (v w : ι → ℤ) (m : ℤ) :
    pt β (v + m • w) = pt β v + m • pt β w := by
  unfold pt
  rw [map_add, map_smul]
  rfl

lemma BoxFourier.resPart_add_zsmul {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) {q : ℕ} {Φ : (ι → ℤ) → ℂ}
    (hΦ : QPeriodic q Φ) {x y : 𝓞 K} (hx : x ∈ a) (hy : y ∈ a) :
    resPart β Φ (x + (q : ℤ) • y) = resPart β Φ x := by
  have hy' : (q : ℤ) • y ∈ a := zsmul_mem hy _
  have hxy : x + (q : ℤ) • y ∈ a := add_mem hx hy'
  rw [BoxFourier.resPart_of_mem β Φ hxy, BoxFourier.resPart_of_mem β Φ hx]
  have h1 : (⟨x + (q : ℤ) • y, hxy⟩ : a) = ⟨x, hx⟩ + (q : ℤ) • (⟨y, hy⟩ : a) := Subtype.ext rfl
  have h2 : (fun i => β.repr ⟨x + (q : ℤ) • y, hxy⟩ i) =
      (fun i => β.repr ⟨x, hx⟩ i) + (q : ℤ) • (fun i => β.repr ⟨y, hy⟩ i) := by
    funext i
    rw [h1, map_add, map_smul]
    simp
  rw [h2]; exact hΦ _ _

lemma BoxFourier.norm_resPart_le {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) {Φ : (ι → ℤ) → ℂ}
    (hΦ : ∀ v, ‖Φ v‖ ≤ 1) (x : 𝓞 K) : ‖resPart β Φ x‖ ≤ 1 := by
  unfold resPart; split_ifs
  · exact hΦ _
  · simp

/-- `H`-invariance of `ψ = Φ λ_T` on nonzero elements of `a` (`UnitTwisted` restricted to `H`). -/
def SubgroupTwisted {a : Ideal (𝓞 K)} (H : Subgroup (𝓞 K)ˣ) (β : Basis ι ℤ a)
    (Φ : (ι → ℤ) → ℂ) (T : InfType K) : Prop :=
  ∀ h : (𝓞 K)ˣ, h ∈ H → ∀ x : 𝓞 K, x ∈ a → x ≠ 0 →
    heckeVal β Φ T ((h : 𝓞 K) * x) = heckeVal β Φ T x

/-- `R` is a finite set of representatives of `𝓞_K^× / H`. -/
def IsUnitTransversal (H : Subgroup (𝓞 K)ˣ) (R : Finset (𝓞 K)ˣ) : Prop :=
  ∀ u : (𝓞 K)ˣ, ∃! η : (𝓞 K)ˣ, η ∈ R ∧ η⁻¹ * u ∈ H

/-- The orbit average `Σ_{η ∈ R} λ_T(η) Φ(η · x)` as a function of the `β`-coordinates of `x`. -/
noncomputable def unitAvg {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (R : Finset (𝓞 K)ˣ)
    (Φ : (ι → ℤ) → ℂ) (T : InfType K) : (ι → ℤ) → ℂ :=
  fun v => ∑ η ∈ R, T.eval ((η : 𝓞 K) : K) * resPart β Φ ((η : 𝓞 K) * pt β v)

theorem qPeriodic_unitAvg {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (R : Finset (𝓞 K)ˣ) {q : ℕ}
    {Φ : (ι → ℤ) → ℂ} (hΦ : QPeriodic q Φ) (T : InfType K) :
    QPeriodic q (unitAvg β R Φ T) := by
  intro v w
  unfold unitAvg
  refine Finset.sum_congr rfl fun η _ => ?_
  have h : (η : 𝓞 K) * pt β (v + (q : ℤ) • w) =
      (η : 𝓞 K) * pt β v + (q : ℤ) • ((η : 𝓞 K) * pt β w) := by
    rw [BoxFourier.pt_add_zsmul, mul_add, mul_smul_comm]
  rw [h, BoxFourier.resPart_add_zsmul β hΦ (a.mul_mem_left _ (pt_mem β v)) (a.mul_mem_left _ (pt_mem β w))]

theorem norm_unitAvg_le {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (R : Finset (𝓞 K)ˣ)
    {Φ : (ι → ℤ) → ℂ} (hΦ : ∀ v, ‖Φ v‖ ≤ 1) (T : InfType K) (v : ι → ℤ) :
    ‖unitAvg β R Φ T v‖ ≤ (R.card : ℝ) := by
  unfold unitAvg
  calc ‖∑ η ∈ R, T.eval ((η : 𝓞 K) : K) * resPart β Φ ((η : 𝓞 K) * pt β v)‖
      ≤ ∑ η ∈ R, ‖T.eval ((η : 𝓞 K) : K) * resPart β Φ ((η : 𝓞 K) * pt β v)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ η ∈ R, (1 : ℝ) := Finset.sum_le_sum fun η _ => by
        rw [norm_mul, T.norm_eval _ (BoxFourier.unit_coe_ne_zero η), one_mul]
        exact BoxFourier.norm_resPart_le β hΦ _
    _ = (R.card : ℝ) := by simp

/-- `(unitAvg · λ_T)(x) = Σ_{η ∈ R} (Φ λ_T)(η x)`. -/
theorem heckeVal_unitAvg {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (R : Finset (𝓞 K)ˣ)
    (Φ : (ι → ℤ) → ℂ) (T : InfType K) {x : 𝓞 K} (hx : x ∈ a) (hx0 : x ≠ 0) :
    heckeVal β (unitAvg β R Φ T) T x = ∑ η ∈ R, heckeVal β Φ T ((η : 𝓞 K) * x) := by
  unfold heckeVal
  rw [BoxFourier.resPart_of_mem β _ hx]
  show (∑ η ∈ R, T.eval ((η : 𝓞 K) : K) *
      resPart β Φ ((η : 𝓞 K) * pt β (fun i => β.repr ⟨x, hx⟩ i))) * T.eval (x : K) = _
  rw [BoxFourier.pt_repr β hx, Finset.sum_mul]
  refine Finset.sum_congr rfl fun η _ => ?_
  have hx0' : (x : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 hx0
  have hc : ((((η : 𝓞 K) * x : 𝓞 K)) : K) = ((η : 𝓞 K) : K) * (x : K) := map_mul _ _ _
  rw [hc, T.eval_mul _ _ (BoxFourier.unit_coe_ne_zero η) hx0']; ring

/-- Summing an `H`-invariant function over a transversal gives a unit-invariant function. -/
theorem sum_transversal_mul {a : Ideal (𝓞 K)} {H : Subgroup (𝓞 K)ˣ} {R : Finset (𝓞 K)ˣ}
    (hR : IsUnitTransversal H R) (f : 𝓞 K → ℂ)
    (hf : ∀ h : (𝓞 K)ˣ, h ∈ H → ∀ y : 𝓞 K, y ∈ a → y ≠ 0 → f ((h : 𝓞 K) * y) = f y)
    (ε : (𝓞 K)ˣ) {x : 𝓞 K} (hx : x ∈ a) (hx0 : x ≠ 0) :
    ∑ η ∈ R, f ((η : 𝓞 K) * ((ε : 𝓞 K) * x)) = ∑ η ∈ R, f ((η : 𝓞 K) * x) := by
  classical
  choose σ hσ hσu using hR
  have key : ∀ η ∈ R, f ((η : 𝓞 K) * ((ε : 𝓞 K) * x)) =
      f (((σ (η * ε) : (𝓞 K)ˣ) : 𝓞 K) * x) := by
    intro η _
    have h1 := (hσ (η * ε)).2
    have h2 := hf _ h1 (((σ (η * ε) : (𝓞 K)ˣ) : 𝓞 K) * x) (a.mul_mem_left _ hx)
      (mul_ne_zero (Units.ne_zero _) hx0)
    have h3 : ((((σ (η * ε))⁻¹ * (η * ε) : (𝓞 K)ˣ)) : 𝓞 K) * ((σ (η * ε) : (𝓞 K)ˣ) : 𝓞 K) =
        (η : 𝓞 K) * (ε : 𝓞 K) := by
      rw [← Units.val_mul, ← Units.val_mul]
      congr 1
      rw [mul_comm, mul_inv_cancel_left]
    have h4 : (η : 𝓞 K) * ((ε : 𝓞 K) * x) =
        ((((σ (η * ε))⁻¹ * (η * ε) : (𝓞 K)ˣ)) : 𝓞 K) * (((σ (η * ε) : (𝓞 K)ˣ) : 𝓞 K) * x) := by
      linear_combination (-x) * h3
    rw [h4]; exact h2
  rw [Finset.sum_congr rfl key]
  have hinj : Set.InjOn (fun η => σ (η * ε)) (R : Set (𝓞 K)ˣ) := by
    intro η hη η' hη' he
    have he' : σ (η * ε) = σ (η' * ε) := he
    have h1 := (hσ (η * ε)).2
    have h2 := (hσ (η' * ε)).2
    rw [← he'] at h2
    have h3 : η⁻¹ * η' ∈ H := by
      have h5 := H.mul_mem (H.inv_mem h1) h2
      have e : ((σ (η * ε))⁻¹ * (η * ε))⁻¹ * ((σ (η * ε))⁻¹ * (η' * ε)) = η⁻¹ * η' := by
        rw [inv_mul_eq_div, mul_div_mul_left_eq_div, mul_div_mul_right_eq_div, inv_mul_eq_div]
      rwa [e] at h5
    have e1 := hσu η' η ⟨hη, h3⟩
    have e2 := hσu η' η' ⟨hη', by rw [inv_mul_cancel]; exact H.one_mem⟩
    exact e1.trans e2.symm
  have himg : R.image (fun η => σ (η * ε)) = R :=
    Finset.eq_of_subset_of_card_le
      (fun ρ hρ => by
        obtain ⟨η, _, rfl⟩ := Finset.mem_image.1 hρ
        exact (hσ _).1)
      (by rw [Finset.card_image_of_injOn hinj])
  have hs := Finset.sum_image (f := fun ρ : (𝓞 K)ˣ => f ((ρ : 𝓞 K) * x))
    (s := R) (g := fun η => σ (η * ε)) (fun x hx y hy h => hinj hx hy h)
  rw [himg] at hs
  exact hs.symm

/-- The orbit average is twisted-invariant under the full unit group. -/
theorem unitTwisted_unitAvg {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) {H : Subgroup (𝓞 K)ˣ}
    {R : Finset (𝓞 K)ˣ} (hR : IsUnitTransversal H R) {Φ : (ι → ℤ) → ℂ} {T : InfType K}
    (hT : SubgroupTwisted H β Φ T) : UnitTwisted β (unitAvg β R Φ T) T := by
  intro ε x hx hx0
  rw [heckeVal_unitAvg β R Φ T (a.mul_mem_left _ hx) (mul_ne_zero ε.ne_zero hx0),
    heckeVal_unitAvg β R Φ T hx hx0]
  exact sum_transversal_mul hR (heckeVal β Φ T) hT ε hx hx0

open Classical in
/-- `Σ_{η ∈ R} f(η · x_J)` for the chosen generator `x_J` of `aJ` (`0` if `aJ` is not
principal). -/
noncomputable def orbitVal (a : Ideal (𝓞 K)) (R : Finset (𝓞 K)ˣ) (f : 𝓞 K → ℂ)
    (J : Ideal (𝓞 K)) : ℂ :=
  if h : (a * J).IsPrincipal then
    ∑ η ∈ R, f ((η : 𝓞 K) * @Submodule.IsPrincipal.generator _ _ _ _ _ (a * J) h)
  else 0

/-- For `H`-invariant `f`, `orbitVal` may be computed at any generator of `aJ`. -/
theorem orbitVal_eq_of_span {a : Ideal (𝓞 K)} {H : Subgroup (𝓞 K)ˣ} {R : Finset (𝓞 K)ˣ}
    (hR : IsUnitTransversal H R) (f : 𝓞 K → ℂ)
    (hf : ∀ h : (𝓞 K)ˣ, h ∈ H → ∀ y : 𝓞 K, y ∈ a → y ≠ 0 → f ((h : 𝓞 K) * y) = f y)
    (J : Ideal (𝓞 K)) (x : 𝓞 K) (hx0 : x ≠ 0) (hx : Ideal.span {x} = a * J) :
    orbitVal a R f J = ∑ η ∈ R, f ((η : 𝓞 K) * x) := by
  have hP : (a * J).IsPrincipal := ⟨⟨x, hx.symm⟩⟩
  unfold orbitVal
  rw [dif_pos hP]
  have hgspan := @Submodule.IsPrincipal.span_singleton_generator _ _ _ _ _ (a * J) hP
  obtain ⟨u, hu⟩ : Associated x (@Submodule.IsPrincipal.generator _ _ _ _ _ (a * J) hP) := by
    rw [← Ideal.span_singleton_eq_span_singleton]; exact hx.trans hgspan.symm
  have hxa : x ∈ a := by
    have h1 : x ∈ a * J := hx ▸ Ideal.mem_span_singleton_self x
    exact Ideal.mul_le_left (I := a) (J := J) h1
  rw [← hu, mul_comm x (u : 𝓞 K)]
  exact sum_transversal_mul hR f hf u hxa hx0

lemma BoxFourier.resPart_smul {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (m : ℂ) (Φ : (ι → ℤ) → ℂ) (x : 𝓞 K) :
    resPart β (fun v => m * Φ v) x = m * resPart β Φ x := by
  unfold resPart; split_ifs <;> simp

lemma BoxFourier.heckeVal_smul {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (m : ℂ) (Φ : (ι → ℤ) → ℂ)
    (T : InfType K) (x : 𝓞 K) :
    heckeVal β (fun v => m * Φ v) T x = m * heckeVal β Φ T x := by
  unfold heckeVal; rw [BoxFourier.resPart_smul]; ring

lemma BoxFourier.idealVal_smul {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (m : ℂ) (Φ : (ι → ℤ) → ℂ)
    (T : InfType K) (J : Ideal (𝓞 K)) :
    idealVal β (fun v => m * Φ v) T J = m * idealVal β Φ T J := by
  unfold idealVal; split_ifs
  · exact BoxFourier.heckeVal_smul β m Φ T _
  · simp

lemma BoxFourier.heckeSum_smul {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (m : ℂ) (Φ : (ι → ℤ) → ℂ)
    (T : InfType K) (X : ℝ) :
    heckeSum β (fun v => m * Φ v) T X = m * heckeSum β Φ T X := by
  unfold heckeSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [BoxFourier.idealVal_smul]; ring

lemma BoxFourier.genAvg_smul {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) (m : ℂ) (Φ : (ι → ℤ) → ℂ) :
    genAvg β q (fun v => m * Φ v) = m * genAvg β q Φ := by
  unfold genAvg
  rw [← Finset.mul_sum, mul_div_assoc]

lemma BoxFourier.heckeMain_smul {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) (m : ℂ) (Φ : (ι → ℤ) → ℂ)
    (T : InfType K) (X : ℝ) :
    heckeMain β q (fun v => m * Φ v) T X = m * heckeMain β q Φ T X := by
  unfold heckeMain
  split_ifs with h
  · rw [BoxFourier.genAvg_smul]; ring
  · simp

/-- **Detector identity.** For a finite indexed family `(T_k, c_k)_{k ∈ s}`,
`Σ_k c_k · heckeSum(unitAvg Φ T_k, T_k)` is the `Λ_K`-sum over `N J ≤ X` of the detector
`Φ(x) Σ_k c_k λ_{T_k}(x)` summed over the `R`-orbit of the generator of `aJ`. -/
theorem sum_heckeSum_unitAvg {κ : Type*} {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a)
    (R : Finset (𝓞 K)ˣ) (Φ : (ι → ℤ) → ℂ) (s : Finset κ) (Tf : κ → InfType K) (c : κ → ℂ)
    (X : ℝ) :
    ∑ k ∈ s, c k * heckeSum β (unitAvg β R Φ (Tf k)) (Tf k) X =
      ∑ J ∈ idealsUpTo K X, (vonMangoldtK J : ℂ) *
        orbitVal a R (fun x => resPart β Φ x * ∑ k ∈ s, c k * (Tf k).eval (x : K)) J := by
  unfold heckeSum
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ => ?_
  by_cases hJ : J = ⊥
  · subst hJ
    simp [vonMangoldtK_bot]
  by_cases hP : (a * J).IsPrincipal
  · have hg : @Submodule.IsPrincipal.generator _ _ _ _ _ (a * J) hP ∈ a :=
      Ideal.mul_le_left (I := a) (J := J)
        (@Submodule.IsPrincipal.generator_mem _ _ _ _ _ (a * J) hP)
    have hg0 : @Submodule.IsPrincipal.generator _ _ _ _ _ (a * J) hP ≠ 0 := by
      intro h0
      have hbot : a * J = ⊥ :=
        (@Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero _ _ _ _ _ (a * J) hP).2 h0
      rcases mul_eq_zero.1 hbot with h | h
      · exact ha h
      · exact hJ h
    unfold idealVal orbitVal
    simp only [dif_pos hP]
    simp only [heckeVal_unitAvg β R Φ _ hg hg0]
    unfold heckeVal
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun η _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  · unfold idealVal orbitVal
    simp [dif_neg hP]

/-- **Step 3/4 core: a detector sum from `HeckePrimeSumError`.** Uniformly in the subgroup `H`,
its transversal `R`, the `q`-periodic `|Φ| ≤ 1` and the finite indexed family `(T_k, c_k)_{k ∈ s}`
of infinity types of size `≤ (log X)^B` with `Φ λ_{T_k}` `H`-invariant, the `Λ_K`-sum of the
`R`-orbit detector equals `Σ_k c_k · heckeMain(unitAvg Φ T_k, T_k)` up to
`C · #R · Σ|c_k| · X (log X)^{-A}`. -/
theorem detector_heckeSum_error (hH : HeckePrimeSumError)
    (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (a : Ideal (𝓞 K)) (ha : a ≠ ⊥) (β : Basis ι ℤ a) (A B : ℝ) (hA : 1 < A) (hB : 0 < B) :
    ∃ C X₀ : ℝ, 0 ≤ C ∧ ∀ X : ℝ, X₀ ≤ X → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ (H : Subgroup (𝓞 K)ˣ) (R : Finset (𝓞 K)ˣ), IsUnitTransversal H R →
      ∀ Φ : (ι → ℤ) → ℂ, QPeriodic q Φ → (∀ v, ‖Φ v‖ ≤ 1) →
      ∀ (κ : Type) (s : Finset κ) (Tf : κ → InfType K) (c : κ → ℂ),
        (∀ k ∈ s, (Tf k).size ≤ Real.log X ^ B ∧ SubgroupTwisted H β Φ (Tf k)) →
        ‖∑ J ∈ idealsUpTo K X, (vonMangoldtK J : ℂ) *
            orbitVal a R (fun x => resPart β Φ x * ∑ k ∈ s, c k * (Tf k).eval (x : K)) J -
          ∑ k ∈ s, c k * heckeMain β q (unitAvg β R Φ (Tf k)) (Tf k) X‖ ≤
          C * (R.card : ℝ) * (∑ k ∈ s, ‖c k‖) * X * Real.log X ^ (-A) := by
  obtain ⟨C, X₀, h⟩ := hH K a ha β A B hA hB
  refine ⟨max C 0, max X₀ 1, le_max_right _ _,
    fun X hX q hq hqB H R hR Φ hΦ hΦ1 κ s Tf c hT => ?_⟩
  have hX0 : X₀ ≤ X := le_trans (le_max_left _ _) hX
  have hX1 : (1 : ℝ) ≤ X := le_trans (le_max_right _ _) hX
  have hlog : 0 ≤ Real.log X := Real.log_nonneg hX1
  have hE : 0 ≤ X * Real.log X ^ (-A) :=
    mul_nonneg (by linarith) (Real.rpow_nonneg hlog _)
  have hRpos : 0 < (R.card : ℝ) := by
    obtain ⟨η, ⟨hη, _⟩, _⟩ := hR 1
    exact_mod_cast Finset.card_pos.2 ⟨η, hη⟩
  have each : ∀ T : InfType K, T.size ≤ Real.log X ^ B → SubgroupTwisted H β Φ T →
      ‖heckeSum β (unitAvg β R Φ T) T X - heckeMain β q (unitAvg β R Φ T) T X‖ ≤
        (R.card : ℝ) * (C * X * Real.log X ^ (-A)) := by
    intro T hTs hTt
    have hm : ‖(((R.card : ℝ) : ℂ))⁻¹‖ = (R.card : ℝ)⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hRpos.le]
    have hb := h X hX0 q hq hqB (fun v => (((R.card : ℝ) : ℂ))⁻¹ * unitAvg β R Φ T v) T
      (fun v w => by
        show (((R.card : ℝ) : ℂ))⁻¹ * _ = (((R.card : ℝ) : ℂ))⁻¹ * _
        rw [qPeriodic_unitAvg β R hΦ T v w])
      (fun v => by
        rw [norm_mul, hm, inv_mul_le_iff₀ hRpos, mul_one]
        exact norm_unitAvg_le β R hΦ1 T v)
      (fun ε x hx hx0 => by
        rw [BoxFourier.heckeVal_smul, BoxFourier.heckeVal_smul,
          unitTwisted_unitAvg β hR hTt ε x hx hx0])
      hTs
    rw [BoxFourier.heckeSum_smul, BoxFourier.heckeMain_smul, ← mul_sub, norm_mul, hm,
      inv_mul_le_iff₀ hRpos] at hb
    exact hb
  have hC : C * X * Real.log X ^ (-A) ≤ max C 0 * (X * Real.log X ^ (-A)) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hE
  rw [← sum_heckeSum_unitAvg ha β R Φ s Tf c X, ← Finset.sum_sub_distrib]
  calc ‖∑ k ∈ s, (c k * heckeSum β (unitAvg β R Φ (Tf k)) (Tf k) X -
          c k * heckeMain β q (unitAvg β R Φ (Tf k)) (Tf k) X)‖
      ≤ ∑ k ∈ s, ‖c k * heckeSum β (unitAvg β R Φ (Tf k)) (Tf k) X -
          c k * heckeMain β q (unitAvg β R Φ (Tf k)) (Tf k) X‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ s, ‖c k‖ * ((R.card : ℝ) * (max C 0 * (X * Real.log X ^ (-A)))) :=
        Finset.sum_le_sum fun k hk => by
          rw [← mul_sub, norm_mul]
          exact mul_le_mul_of_nonneg_left
            ((each (Tf k) (hT k hk).1 (hT k hk).2).trans
              (mul_le_mul_of_nonneg_left hC hRpos.le)) (norm_nonneg _)
    _ = max C 0 * (R.card : ℝ) * (∑ k ∈ s, ‖c k‖) * X * Real.log X ^ (-A) := by
        rw [← Finset.sum_mul]; ring

end ManinKP.Kai
