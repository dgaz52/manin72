module

public import Mathproof.Manin72Full.Kai.TypeIIIdealSup

@[expose] public section

/-! # F2 (KaiCor92U2 campaign): Type II reduced to Type I sums over sublattices `𝔣 a`

After Cauchy–Schwarz the inner sum of the Type II estimate is, for `w = z − z' ∈ c`,
`Σ_{y ∈ b ∩ box ∩ convex} e(⟨θ, y w / g⟩)`. If `(w) = c 𝔣`, then `y ↦ y w / g` is a bijection
`b → 𝔣 a`, linear in coordinates, so this is a Type I sum over the sublattice `𝔣 a` of `a` and a
convex set.

* `exists_coordInverse`: the inverse change of variables up to the integer `N(w)`: a `ℤ`-linear
  `ψ` with `ψ(m(y, w)) = N(w) · y`.
* `sum_latticeIn_eq_typeI`: for every convex `C ⊆ ℝ^κ` there is a convex `S'' ⊆ ℝ^ι` with
  `Σ_{y ∈ ℤ^κ ∩ [−R₁,R₁]^κ ∩ C} e(⟨θ, m(y,w)⟩) = Σ_{v ∈ ℤ^ι ∩ [−R',R']^ι ∩ S'', pt β v ∈ 𝔣a} e(⟨θ, v⟩)`.
* `typeII_ideal_sq_le_typeI`: **Type II from Type I.** If `T(𝔣)` bounds the Type I sum over `𝔣 a`
  uniformly over convex sets, then
  `|Σ_{𝔪∈M} Σ_{𝔢∈E} A(𝔪) B(𝔢) Σ_{x ∈ a ∩ S ∩ box, (x) = a𝔪𝔢} e(⟨θ, x⟩)|²
     ≤ (Σ_M |A|²) (W Σ_E |B|²) ((2R₁+1)^{#κ} + W₂ Σ_{𝔣 ∈ F} T(𝔣))`.
  `Σ_{𝔣} T(𝔣)` is K3's `TypeICount` sum in its sup-over-convex-sets form.
-/

set_option linter.unusedSectionVars false

namespace ManinKP.Kai.TypeII

open ManinKP.PrimeAP3 NumberField Module Finset

open scoped Classical

variable {K : Type*} [Field K] [NumberField K]
variable {κ μ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
  [Fintype ι] [DecidableEq ι]

lemma pt_zero {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) : pt β 0 = 0 := by
  unfold pt
  rw [map_zero]
  rfl

lemma card_boxZ (R : ℤ) (hR : 0 ≤ R) :
    ((boxZ R : Finset (κ → ℤ)).card : ℝ) = (2 * R + 1) ^ Fintype.card κ := by
  unfold boxZ
  rw [Fintype.card_piFinset, Nat.cast_prod, Finset.prod_const, Finset.card_univ,
    card_Icc_neg_real R hR]

/-- The trivial bound for a lattice sum in a box. -/
lemma norm_sum_latticeIn_le (C : Set (κ → ℝ)) (R : ℤ) (hR : 0 ≤ R) (f : (κ → ℤ) → ℝ) :
    ‖∑ y ∈ latticeIn C R, eK (f y)‖ ≤ (2 * R + 1) ^ Fintype.card κ := by
  refine (norm_sum_eK_le_card _ _).trans ?_
  have hsub : latticeIn C R ⊆ (boxZ R : Finset (κ → ℤ)) :=
    fun y hy => mem_boxZ.mpr (mem_latticeIn.mp hy).1
  calc ((latticeIn C R).card : ℝ) ≤ ((boxZ R : Finset (κ → ℤ)).card : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ = (2 * R + 1) ^ Fintype.card κ := card_boxZ R hR

lemma mul3_c {M : Type*} [CommMonoid M] (G F A : M) : G * (F * A) = (G * A) * F := by
  simp only [mul_comm, mul_left_comm, mul_assoc]

section CoV

variable {a b c : Ideal (𝓞 K)} {g : 𝓞 K}

/-- **The inverse change of variables**, up to the integer `N(w)`. -/
theorem exists_coordInverse (hbc : b * c = Ideal.span {g} * a) (γ : Basis κ ℤ b)
    (δ : Basis μ ℤ c) (β : Basis ι ℤ a) (m : (κ → ℤ) →ₗ[ℤ] (μ → ℤ) →ₗ[ℤ] (ι → ℤ))
    (hm : ∀ y z, g * pt β (m y z) = pt γ y * pt δ z) {w : μ → ℤ} (hw : pt δ w ≠ 0) :
    ∃ (ψ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) (Nw : ℤ), Nw ≠ 0 ∧ ∀ y, ψ (m y w) = Nw • y := by
  have hI : ((Ideal.absNorm (Ideal.span {pt δ w}) : ℕ) : 𝓞 K) ∈ Ideal.span {pt δ w} :=
    Ideal.absNorm_mem _
  obtain ⟨w', hw'⟩ := Ideal.mem_span_singleton'.mp hI
  have hN0 : Ideal.absNorm (Ideal.span {pt δ w}) ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]; exact hw
  have hmem : ∀ x : a, g * (x : 𝓞 K) * w' ∈ b := by
    intro x
    have h1 : g * (x : 𝓞 K) ∈ Ideal.span {g} * a :=
      Ideal.mul_mem_mul (Ideal.mem_span_singleton_self g) x.2
    rw [← hbc] at h1
    have hle : b * c ≤ b := Ideal.mul_le_left
    exact b.mul_mem_right w' (hle h1)
  let φ : a →ₗ[ℤ] b :=
    { toFun := fun x => ⟨g * (x : 𝓞 K) * w', hmem x⟩
      map_add' := fun x x' => Subtype.ext (by
        show g * ((x + x' : a) : 𝓞 K) * w' = g * (x : 𝓞 K) * w' + g * (x' : 𝓞 K) * w'
        rw [show ((x + x' : a) : 𝓞 K) = (x : 𝓞 K) + x' from rfl]
        ring)
      map_smul' := fun n x => Subtype.ext (by
        show g * ((n • x : a) : 𝓞 K) * w' = n • (g * (x : 𝓞 K) * w')
        rw [show ((n • x : a) : 𝓞 K) = n • (x : 𝓞 K) from rfl, mul_smul_comm, smul_mul_assoc]) }
  refine ⟨γ.equivFun.toLinearMap ∘ₗ φ ∘ₗ β.equivFun.symm.toLinearMap,
    ((Ideal.absNorm (Ideal.span {pt δ w}) : ℕ) : ℤ), by exact_mod_cast hN0, fun y => ?_⟩
  have h1 : φ (β.equivFun.symm (m y w)) =
      ((Ideal.absNorm (Ideal.span {pt δ w}) : ℕ) : ℤ) • γ.equivFun.symm y := by
    refine Subtype.ext ?_
    show g * pt β (m y w) * w' =
      ((Ideal.absNorm (Ideal.span {pt δ w}) : ℕ) : ℤ) • pt γ y
    rw [hm, zsmul_eq_mul, Int.cast_natCast, ← hw']
    ring
  show γ.equivFun (φ (β.equivFun.symm (m y w))) = _
  rw [h1, map_zsmul, LinearEquiv.apply_symm_apply]

/-- The convex set of `x ∈ ℝ^ι` whose image under `ψ / N` lies in `C ∩ [−R₁, R₁]^κ`. -/
def covSet (ψ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) (Nw : ℤ) (C : Set (κ → ℝ)) (R₁ : ℤ) : Set (ι → ℝ) :=
  {x | ∃ u ∈ Sbox C R₁, ∀ k, ∑ i, x i * ((ψ (Pi.single i 1) k : ℤ) : ℝ) = Nw * u k}

lemma mem_covSet {ψ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)} {Nw : ℤ} {C : Set (κ → ℝ)} {R₁ : ℤ}
    {x : ι → ℝ} : x ∈ covSet ψ Nw C R₁ ↔
      ∃ u ∈ Sbox C R₁, ∀ k, ∑ i, x i * ((ψ (Pi.single i 1) k : ℤ) : ℝ) = Nw * u k :=
  Iff.rfl

lemma convex_covSet (ψ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) (Nw : ℤ) {C : Set (κ → ℝ)}
    (hC : Convex ℝ C) (R₁ : ℤ) : Convex ℝ (covSet ψ Nw C R₁) := by
  rintro x ⟨u, hu, hxu⟩ x' ⟨u', hu', hxu'⟩ p q hp hq hpq
  refine ⟨p • u + q • u', (convex_Sbox hC R₁) hu hu' hp hq hpq, fun k => ?_⟩
  have e : ∑ i, (p • x + q • x') i * ((ψ (Pi.single i 1) k : ℤ) : ℝ) =
      p * ∑ i, x i * ((ψ (Pi.single i 1) k : ℤ) : ℝ) +
        q * ∑ i, x' i * ((ψ (Pi.single i 1) k : ℤ) : ℝ) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e, hxu k, hxu' k]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma sum_cast_mul_single (ψ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) (v : ι → ℤ) (k : κ) :
    ∑ i, (v i : ℝ) * ((ψ (Pi.single i 1) k : ℤ) : ℝ) = ((ψ v k : ℤ) : ℝ) := by
  have h : ψ v = ∑ i, v i • ψ (Pi.single i 1) := by
    conv_lhs => rw [pi_eq_sum_single v]
    simp only [map_sum, map_smul]
  rw [h]
  simp [Finset.sum_apply]

/-- **Change of variables `y ↦ y w / g`**: the inner sum of the Type II estimate is a Type I sum
over the sublattice `𝔣 a`, `(w) = c 𝔣`, and a convex set. -/
theorem sum_latticeIn_eq_typeI (hg0 : g ≠ 0) (hbc : b * c = Ideal.span {g} * a)
    (γ : Basis κ ℤ b) (δ : Basis μ ℤ c) (β : Basis ι ℤ a)
    (m : (κ → ℤ) →ₗ[ℤ] (μ → ℤ) →ₗ[ℤ] (ι → ℤ))
    (hm : ∀ y z, g * pt β (m y z) = pt γ y * pt δ z) {w : μ → ℤ} (hw : pt δ w ≠ 0)
    {𝔣 : Ideal (𝓞 K)} (h𝔣 : Ideal.span {pt δ w} = c * 𝔣) {C : Set (κ → ℝ)} (hC : Convex ℝ C)
    (R₁ R' : ℤ)
    (hR' : ∀ y ∈ (boxZ R₁ : Finset (κ → ℤ)), m y w ∈ (boxZ R' : Finset (ι → ℤ)))
    (θ : ι → ℝ) :
    ∃ S'' : Set (ι → ℝ), Convex ℝ S'' ∧
      ∑ y ∈ latticeIn C R₁, eK (ph θ (m y w)) =
        ∑ v ∈ (latticeIn S'' R').filter (fun v => pt β v ∈ 𝔣 * a), eK (ph θ v) := by
  obtain ⟨ψ, Nw, hNw, hψ⟩ := exists_coordInverse hbc γ δ β m hm hw
  have hNwr : (Nw : ℝ) ≠ 0 := by exact_mod_cast hNw
  have e : Ideal.span {g} * (𝔣 * a) = b * Ideal.span {pt δ w} := by
    calc Ideal.span {g} * (𝔣 * a) = (Ideal.span {g} * a) * 𝔣 := mul3_c _ _ _
      _ = (b * c) * 𝔣 := by rw [hbc]
      _ = b * (c * 𝔣) := mul_assoc _ _ _
      _ = b * Ideal.span {pt δ w} := by rw [h𝔣]
  refine ⟨covSet ψ Nw C R₁, convex_covSet ψ Nw hC R₁, ?_⟩
  refine sum_nbij (fun y => m y w) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro y hy
    have hy' := mem_latticeIn.mp hy
    rw [mem_filter, mem_latticeIn]
    refine ⟨⟨mem_boxZ.mp (hR' y (mem_boxZ.mpr hy'.1)), ?_⟩, ?_⟩
    · refine mem_covSet.mpr ⟨fun k => (y k : ℝ), mem_Sbox_cast.mpr hy, fun k => ?_⟩
      have h1 := sum_cast_mul_single ψ (m y w) k
      rw [hψ] at h1
      exact h1.trans (by simp)
    · have h1 : pt γ y * pt δ w ∈ b * Ideal.span {pt δ w} :=
        Ideal.mul_mem_mul (pt_mem γ y) (Ideal.mem_span_singleton_self _)
      rw [← hm, ← e] at h1
      obtain ⟨t, ht, hte⟩ := Ideal.mem_span_singleton_mul.mp h1
      have htv : t = pt β (m y w) := mul_left_cancel₀ hg0 hte
      rwa [htv] at ht
  · intro y _ y' _ h
    have h' : m y w = m y' w := h
    have h1 : pt γ y * pt δ w = pt γ y' * pt δ w := by rw [← hm, ← hm, h']
    exact pt_injective γ (mul_right_cancel₀ hw h1)
  · intro v hv
    rw [mem_coe, mem_filter, mem_latticeIn] at hv
    obtain ⟨⟨_, hvS⟩, hvI⟩ := hv
    obtain ⟨u, hu, hvu⟩ := mem_covSet.mp hvS
    have hmem : g * pt β v ∈ b * Ideal.span {pt δ w} := by
      have h1 : g * pt β v ∈ Ideal.span {g} * (𝔣 * a) :=
        Ideal.mul_mem_mul (Ideal.mem_span_singleton_self g) hvI
      rwa [e] at h1
    obtain ⟨y0, hy0b, hy0e⟩ := Ideal.mem_mul_span_singleton.mp hmem
    obtain ⟨y, hy⟩ := exists_pt_eq γ hy0b
    have hmy : m y w = v := by
      apply pt_injective β
      apply mul_left_cancel₀ hg0
      rw [hm, hy, hy0e]
    refine ⟨y, ?_, hmy⟩
    have hψv : ψ v = Nw • y := by rw [← hmy, hψ]
    have hyu : ∀ k, u k = (y k : ℝ) := by
      intro k
      have h1 := sum_cast_mul_single ψ v k
      rw [hψv] at h1
      have h2 : (Nw : ℝ) * u k = (Nw : ℝ) * (y k : ℝ) := by
        rw [← hvu k]
        exact h1.trans (by simp)
      exact mul_left_cancel₀ hNwr h2
    have hucast : u = fun k => (y k : ℝ) := funext hyu
    rw [hucast] at hu
    exact mem_coe.mpr (mem_Sbox_cast.mp hu)

end CoV

/-- The Type I weight attached to `w`: the trivial bound `P` when `w = 0` or `w` is outside the
box, and `Σ_{𝔣 ∈ F, (w) = c𝔣} T(𝔣)` otherwise. -/
noncomputable def GwT {c : Ideal (𝓞 K)} (δ : Basis μ ℤ c) (R₂ : ℤ)
    (F : Finset (Ideal (𝓞 K))) (T : Ideal (𝓞 K) → ℝ) (P : ℝ) (w : μ → ℤ) : ℝ :=
  if pt δ w = 0 ∨ w ∉ (boxZ (2 * R₂) : Finset (μ → ℤ)) then P
  else ∑ 𝔣 ∈ F.filter (fun 𝔣 => Ideal.span {pt δ w} = c * 𝔣), T 𝔣

/-- **Type II from Type I, over the ideals of `𝓞_K`.** -/
theorem typeII_ideal_sq_le_typeI {a b c : Ideal (𝓞 K)} {g : 𝓞 K} (hg0 : g ≠ 0)
    (hbc : b * c = Ideal.span {g} * a) (hb : b ≠ ⊥) (hc : c ≠ ⊥)
    (γ : Basis κ ℤ b) (δ : Basis μ ℤ c) (β : Basis ι ℤ a)
    (m : (κ → ℤ) →ₗ[ℤ] (μ → ℤ) →ₗ[ℤ] (ι → ℤ))
    (hm : ∀ y z, g * pt β (m y z) = pt γ y * pt δ z)
    (M E : Finset (Ideal (𝓞 K))) (hM0 : ∀ 𝔪 ∈ M, 𝔪 ≠ ⊥) (G : Ideal (𝓞 K) → κ → ℤ)
    (hG : ∀ 𝔪 ∈ M, Ideal.span {pt γ (G 𝔪)} = 𝔪 * b)
    (A B : Ideal (𝓞 K) → ℂ) {S : Set (ι → ℝ)} (hS : Convex ℝ S) (R R₁ R₂ : ℤ) (hR₁ : 0 ≤ R₁)
    (hGbox : ∀ 𝔪 ∈ M, G 𝔪 ∈ (boxZ R₁ : Finset (κ → ℤ)))
    (hzbox : ∀ 𝔪 ∈ M, ∀ z : μ → ℤ, m (G 𝔪) z ∈ (boxZ R : Finset (ι → ℤ)) →
      z ∈ (boxZ R₂ : Finset (μ → ℤ)))
    (W : ℝ) (hW : ∀ 𝔢 ∈ E,
      (((boxZ R₂).filter fun z : μ → ℤ => Ideal.span {pt δ z} = c * 𝔢).card : ℝ) ≤ W)
    (θ : ι → ℝ) (R' : ℤ)
    (hR' : ∀ y ∈ (boxZ R₁ : Finset (κ → ℤ)), ∀ w ∈ (boxZ (2 * R₂) : Finset (μ → ℤ)),
      m y w ∈ (boxZ R' : Finset (ι → ℤ)))
    (T : Ideal (𝓞 K) → ℝ)
    (hT : ∀ 𝔣 : Ideal (𝓞 K), 𝔣 ≠ ⊥ → ∀ S'' : Set (ι → ℝ), Convex ℝ S'' →
      ‖∑ v ∈ (latticeIn S'' R').filter (fun v => pt β v ∈ 𝔣 * a), eK (ph θ v)‖ ≤ T 𝔣)
    (F : Finset (Ideal (𝓞 K))) (hF0 : ∀ 𝔣 ∈ F, 𝔣 ≠ ⊥)
    (hF : ∀ w ∈ (boxZ (2 * R₂) : Finset (μ → ℤ)), pt δ w ≠ 0 →
      ∀ 𝔣 : Ideal (𝓞 K), Ideal.span {pt δ w} = c * 𝔣 → 𝔣 ∈ F)
    (W₂ : ℝ) (hW₂ : ∀ 𝔣 ∈ F,
      (((boxZ (2 * R₂)).filter fun z : μ → ℤ => Ideal.span {pt δ z} = c * 𝔣).card : ℝ) ≤ W₂) :
    ‖∑ 𝔪 ∈ M, ∑ 𝔢 ∈ E, A 𝔪 * B 𝔢 *
        ∑ v ∈ (latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢),
          eK (ph θ v)‖ ^ 2 ≤
      (∑ 𝔪 ∈ M, ‖A 𝔪‖ ^ 2) * (W * ∑ 𝔢 ∈ E, ‖B 𝔢‖ ^ 2) *
        ((2 * R₁ + 1) ^ Fintype.card κ + W₂ * ∑ 𝔣 ∈ F, T 𝔣) := by
  have hRr : (0 : ℝ) ≤ R₁ := by exact_mod_cast hR₁
  set P : ℝ := (2 * (R₁ : ℝ) + 1) ^ Fintype.card κ with hP
  have hP0 : 0 ≤ P := pow_nonneg (by linarith) _
  have hT0 : ∀ 𝔣 ∈ F, 0 ≤ T 𝔣 := fun 𝔣 h =>
    (norm_nonneg _).trans (hT 𝔣 (hF0 𝔣 h) ∅ convex_empty)
  have hin : ∀ w, ∀ C : Set (κ → ℝ), Convex ℝ C →
      ‖∑ y ∈ latticeIn C R₁, eK (ph θ (m y w))‖ ≤ GwT δ R₂ F T P w := by
    intro w C hC
    unfold GwT
    split_ifs with h
    · exact norm_sum_latticeIn_le C R₁ hR₁ _
    · obtain ⟨hw0, hwbox'⟩ := not_or.mp h
      have hwbox : w ∈ (boxZ (2 * R₂) : Finset (μ → ℤ)) := not_not.mp hwbox'
      have hle : Ideal.span {pt δ w} ≤ c :=
        (Ideal.span_singleton_le_iff_mem c).mpr (pt_mem δ w)
      obtain ⟨𝔣, h𝔣⟩ := Ideal.dvd_iff_le.mpr hle
      have h𝔣F := hF w hwbox hw0 𝔣 h𝔣
      obtain ⟨S'', hS'', heq⟩ := sum_latticeIn_eq_typeI hg0 hbc γ δ β m hm hw0 h𝔣 hC R₁ R'
        (fun y hy => hR' y hy w hwbox) θ
      rw [heq]
      refine (hT 𝔣 (hF0 𝔣 h𝔣F) S'' hS'').trans ?_
      exact single_le_sum (f := T) (fun 𝔣' h' => hT0 𝔣' (mem_filter.mp h').1)
        (mem_filter.mpr ⟨h𝔣F, h𝔣⟩)
  have hmain := typeII_ideal_sq_le_gen hg0 hbc hb hc γ δ β m hm M E hM0 G hG A B hS R R₁ R₂
    hGbox hzbox W hW θ (GwT δ R₂ F T P) hin
  have hWB : 0 ≤ W * ∑ 𝔢 ∈ E, ‖B 𝔢‖ ^ 2 := by
    rcases E.eq_empty_or_nonempty with hE | ⟨𝔢, h𝔢⟩
    · rw [hE, sum_empty, mul_zero]
    · exact mul_nonneg ((Nat.cast_nonneg _).trans (hW 𝔢 h𝔢))
        (sum_nonneg fun _ _ => by positivity)
  have hAnn : 0 ≤ ∑ 𝔪 ∈ M, ‖A 𝔪‖ ^ 2 := sum_nonneg fun _ _ => by positivity
  refine hmain.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hAnn hWB))
  -- the sum of the weights
  have hpt : ∀ w ∈ (boxZ (2 * R₂) : Finset (μ → ℤ)), GwT δ R₂ F T P w ≤
      (if pt δ w = 0 then P else 0) +
        ∑ 𝔣 ∈ F, if Ideal.span {pt δ w} = c * 𝔣 then T 𝔣 else 0 := by
    intro w hw
    have hsum0 : 0 ≤ ∑ 𝔣 ∈ F, if Ideal.span {pt δ w} = c * 𝔣 then T 𝔣 else 0 :=
      sum_nonneg fun 𝔣 h => by
        split_ifs
        · exact hT0 𝔣 h
        · exact le_rfl
    unfold GwT
    by_cases h0 : pt δ w = 0
    · rw [if_pos (Or.inl h0), if_pos h0]
      linarith
    · have hne : ¬(pt δ w = 0 ∨ w ∉ (boxZ (2 * R₂) : Finset (μ → ℤ))) := by
        rintro (h | h)
        · exact h0 h
        · exact h hw
      rw [if_neg hne, if_neg h0, zero_add, sum_filter]
  have h1 : ∑ w ∈ (boxZ (2 * R₂) : Finset (μ → ℤ)), (if pt δ w = 0 then P else 0) ≤ P := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hcard : (((boxZ (2 * R₂) : Finset (μ → ℤ)).filter (fun w => pt δ w = 0)).card : ℝ) ≤ 1 := card_filter_le_one (boxZ (2 * R₂) : Finset (μ → ℤ)) 0
      (fun w => pt δ w = 0) _ (fun w hw => pt_injective δ ((pt_zero δ).trans hw.symm))
    calc _ ≤ 1 * P := mul_le_mul_of_nonneg_right hcard hP0
      _ = P := one_mul P
  have h2 : ∑ 𝔣 ∈ F, ∑ w ∈ (boxZ (2 * R₂) : Finset (μ → ℤ)),
      (if Ideal.span {pt δ w} = c * 𝔣 then T 𝔣 else 0) ≤ W₂ * ∑ 𝔣 ∈ F, T 𝔣 := by
    rw [mul_sum]
    refine sum_le_sum fun 𝔣 h𝔣 => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hW₂ 𝔣 h𝔣) (hT0 𝔣 h𝔣)
  calc ∑ w ∈ (boxZ (2 * R₂) : Finset (μ → ℤ)), GwT δ R₂ F T P w
      ≤ ∑ w ∈ (boxZ (2 * R₂) : Finset (μ → ℤ)), ((if pt δ w = 0 then P else 0) +
          ∑ 𝔣 ∈ F, if Ideal.span {pt δ w} = c * 𝔣 then T 𝔣 else 0) := sum_le_sum hpt
    _ = ∑ w ∈ (boxZ (2 * R₂) : Finset (μ → ℤ)), (if pt δ w = 0 then P else 0) +
          ∑ 𝔣 ∈ F, ∑ w ∈ (boxZ (2 * R₂) : Finset (μ → ℤ)),
            (if Ideal.span {pt δ w} = c * 𝔣 then T 𝔣 else 0) := by
        rw [sum_add_distrib, sum_comm]
    _ ≤ P + W₂ * ∑ 𝔣 ∈ F, T 𝔣 := add_le_add h1 h2

end ManinKP.Kai.TypeII
