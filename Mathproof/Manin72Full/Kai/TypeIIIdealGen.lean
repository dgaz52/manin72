module

public import Mathproof.Manin72Full.Kai.TypeIIIdeal
public import Mathproof.Manin72Full.Kai.Interface

@[expose] public section

/-! # F2 (KaiCor92U2 campaign): Type II sums over ideals, passage to generators

Setting: `a, b, c` nonzero ideals of `𝓞_K` and `g ≠ 0` with `b c = (g) a`. (For an ideal class
`C`, take `b` integral with `𝔪 b` principal for all `𝔪 ∈ C`, `b b' = (g)`, and `c = a b'`.)
`γ, δ, β` are `ℤ`-bases of `b, c, a`.

* `exists_mulDivCoord`: the `ℤ`-bilinear map `m(y, z) = y z / g`, `b × c → a`, in coordinates:
  `g · pt β (m y z) = pt γ y · pt δ z`.
* `sum_generators_eq`: if `(y) = 𝔪 b`, the map `z ↦ y z / g` is a bijection from the generators
  `z` of `c 𝔢` onto the generators `x` of `a 𝔪 𝔢`.
* `typeII_ideal_sq_le`: **the Type II estimate over ideals.** For finite sets `M, E` of ideals,
  coefficients `A` on `M` and `B` on `E`, a choice `G 𝔪` of a generator of `𝔪 b` in the box
  `[−R₁, R₁]^κ`, and `S` convex,
  `|Σ_{𝔪∈M} Σ_{𝔢∈E} A(𝔪) B(𝔢) Σ_{x ∈ a ∩ S ∩ [−R,R]^ι, (x) = a𝔪𝔢} e(⟨θ, x⟩)|²
     ≤ (Σ_M |A|²) (W Σ_E |B|²) (2R₁+1)^{#κ−1} Σ_{w ∈ [−2R₂, 2R₂]^μ} g(w)`,
  where `W` bounds the number of generators of `c 𝔢` in the box `[−R₂, R₂]^μ`
  (`card_fibre_span_le`), the box `R₂` contains every `z` with `G(𝔪) z / g ∈ [−R, R]^ι`, and
  `g(w) ≥ min_k cap(2R₁+1, ⟨θ, γ_k w / g⟩)` is the Type I weight of the dual phase.
-/

set_option linter.unusedSectionVars false

namespace ManinKP.Kai.TypeII

open ManinKP.PrimeAP3 NumberField Module Finset

open scoped Classical

variable {K : Type*} [Field K] [NumberField K]
variable {κ μ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
  [Fintype ι] [DecidableEq ι]

/-! ## Coordinates -/

lemma pt_mem {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (v : ι → ℤ) : pt β v ∈ a :=
  (β.equivFun.symm v).2

lemma pt_injective {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) : Function.Injective (pt β) :=
  fun _ _ h => β.equivFun.symm.injective (Subtype.ext h)

lemma exists_pt_eq {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) {x : 𝓞 K} (hx : x ∈ a) :
    ∃ v, pt β v = x :=
  ⟨β.equivFun ⟨x, hx⟩, by unfold pt; rw [LinearEquiv.symm_apply_apply]⟩

/-- `S ∩ [−R, R]^ι`. -/
def Sbox (S : Set (ι → ℝ)) (R : ℤ) : Set (ι → ℝ) := S ∩ {u | ∀ j, |u j| ≤ (R : ℝ)}

lemma convex_Sbox {S : Set (ι → ℝ)} (hS : Convex ℝ S) (R : ℤ) : Convex ℝ (Sbox S R) := by
  refine hS.inter ?_
  intro u hu v hv p q hp hq hpq j
  have huj : |u j| ≤ (R : ℝ) := hu j
  have hvj : |v j| ≤ (R : ℝ) := hv j
  show |p * u j + q * v j| ≤ (R : ℝ)
  calc |p * u j + q * v j| ≤ |p * u j| + |q * v j| := abs_add_le _ _
    _ = p * |u j| + q * |v j| := by rw [abs_mul, abs_mul, abs_of_nonneg hp, abs_of_nonneg hq]
    _ ≤ p * R + q * R :=
        add_le_add (mul_le_mul_of_nonneg_left huj hp) (mul_le_mul_of_nonneg_left hvj hq)
    _ = R := by rw [← add_mul, hpq, one_mul]

lemma mem_Sbox_cast {S : Set (ι → ℝ)} {R : ℤ} {v : ι → ℤ} :
    (fun i => ((v i : ℤ) : ℝ)) ∈ Sbox S R ↔ v ∈ latticeIn S R := by
  rw [mem_latticeIn]
  unfold Sbox
  rw [Set.mem_inter_iff]
  show _ ∧ (∀ j, |((v j : ℤ) : ℝ)| ≤ (R : ℝ)) ↔ _
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun j => ?_, h1⟩
    have h2j : |((v j : ℤ) : ℝ)| ≤ (R : ℝ) := h2 j
    exact_mod_cast h2j
  · rintro ⟨h1, h2⟩
    refine ⟨h2, fun j => ?_⟩
    show |((v j : ℤ) : ℝ)| ≤ (R : ℝ)
    exact_mod_cast h1 j

/-! ## The bilinear map `(y, z) ↦ y z / g` -/

section MulDiv

variable {a b c : Ideal (𝓞 K)} {g : 𝓞 K}

lemma exists_mulDiv (h : b * c ≤ Ideal.span {g} * a) (y : b) (z : c) :
    ∃ t : a, g * (t : 𝓞 K) = y * z := by
  have hmem : (y : 𝓞 K) * z ∈ Ideal.span {g} * a := h (Ideal.mul_mem_mul y.2 z.2)
  obtain ⟨t, ht, e⟩ := Ideal.mem_span_singleton_mul.mp hmem
  exact ⟨⟨t, ht⟩, e⟩

noncomputable def mulDivFun (h : b * c ≤ Ideal.span {g} * a) (y : b) (z : c) : a :=
  (exists_mulDiv h y z).choose

lemma mulDivFun_spec (h : b * c ≤ Ideal.span {g} * a) (y : b) (z : c) :
    g * (mulDivFun h y z : 𝓞 K) = y * z :=
  (exists_mulDiv h y z).choose_spec

/-- `(y, z) ↦ y z / g` as a `ℤ`-bilinear map `b × c → a`. -/
noncomputable def mulDiv (hg : g ≠ 0) (h : b * c ≤ Ideal.span {g} * a) : b →ₗ[ℤ] c →ₗ[ℤ] a :=
  LinearMap.mk₂ ℤ (mulDivFun h)
    (fun y y' z => Subtype.ext (mul_left_cancel₀ hg (by
      have e1 : ((y + y' : b) : 𝓞 K) = (y : 𝓞 K) + y' := rfl
      have e2 : ((mulDivFun h y z + mulDivFun h y' z : a) : 𝓞 K) =
          (mulDivFun h y z : 𝓞 K) + mulDivFun h y' z := rfl
      rw [mulDivFun_spec, e1, e2, mul_add g, mulDivFun_spec, mulDivFun_spec, add_mul])))
    (fun n y z => Subtype.ext (mul_left_cancel₀ hg (by
      have e1 : ((n • y : b) : 𝓞 K) = n • (y : 𝓞 K) := rfl
      have e2 : ((n • mulDivFun h y z : a) : 𝓞 K) = n • (mulDivFun h y z : 𝓞 K) := rfl
      rw [mulDivFun_spec, e1, e2, mul_smul_comm n g, mulDivFun_spec, smul_mul_assoc])))
    (fun y z z' => Subtype.ext (mul_left_cancel₀ hg (by
      have e1 : ((z + z' : c) : 𝓞 K) = (z : 𝓞 K) + z' := rfl
      have e2 : ((mulDivFun h y z + mulDivFun h y z' : a) : 𝓞 K) =
          (mulDivFun h y z : 𝓞 K) + mulDivFun h y z' := rfl
      rw [mulDivFun_spec, e1, e2, mul_add g, mulDivFun_spec, mulDivFun_spec, mul_add])))
    (fun n y z => Subtype.ext (mul_left_cancel₀ hg (by
      have e1 : ((n • z : c) : 𝓞 K) = n • (z : 𝓞 K) := rfl
      have e2 : ((n • mulDivFun h y z : a) : 𝓞 K) = n • (mulDivFun h y z : 𝓞 K) := rfl
      rw [mulDivFun_spec, e1, e2, mul_smul_comm n g, mulDivFun_spec, mul_smul_comm])))

/-- The map `mulDiv` in coordinates. -/
noncomputable def mulDivCoord (hg : g ≠ 0) (h : b * c ≤ Ideal.span {g} * a) (γ : Basis κ ℤ b)
    (δ : Basis μ ℤ c) (β : Basis ι ℤ a) : (κ → ℤ) →ₗ[ℤ] (μ → ℤ) →ₗ[ℤ] (ι → ℤ) :=
  ((mulDiv hg h).compl₁₂ γ.equivFun.symm.toLinearMap δ.equivFun.symm.toLinearMap).compr₂
    β.equivFun.toLinearMap

lemma mulDivCoord_spec (hg : g ≠ 0) (h : b * c ≤ Ideal.span {g} * a) (γ : Basis κ ℤ b)
    (δ : Basis μ ℤ c) (β : Basis ι ℤ a) (y : κ → ℤ) (z : μ → ℤ) :
    g * pt β (mulDivCoord hg h γ δ β y z) = pt γ y * pt δ z := by
  have e : mulDivCoord hg h γ δ β y z =
      β.equivFun (mulDivFun h (γ.equivFun.symm y) (δ.equivFun.symm z)) := rfl
  unfold pt
  rw [e, LinearEquiv.symm_apply_apply]
  exact mulDivFun_spec h _ _

/-- **The coordinate bilinear map of `(y, z) ↦ y z / g`.** -/
theorem exists_mulDivCoord (hg : g ≠ 0) (h : b * c ≤ Ideal.span {g} * a) (γ : Basis κ ℤ b)
    (δ : Basis μ ℤ c) (β : Basis ι ℤ a) :
    ∃ m : (κ → ℤ) →ₗ[ℤ] (μ → ℤ) →ₗ[ℤ] (ι → ℤ),
      ∀ y z, g * pt β (m y z) = pt γ y * pt δ z :=
  ⟨mulDivCoord hg h γ δ β, mulDivCoord_spec hg h γ δ β⟩

end MulDiv

/-! ## Generators -/

lemma mul4_a {M : Type*} [CommMonoid M] (m b c e : M) : m * b * (c * e) = (b * c) * m * e := by
  simp only [mul_comm, mul_left_comm, mul_assoc]

lemma mul4_b {M : Type*} [CommMonoid M] (g a m e : M) : g * (a * m * e) = g * a * m * e := by
  simp only [mul_assoc]

section Generators

variable {a b c : Ideal (𝓞 K)} {g : 𝓞 K}

lemma span_mulDiv (hg0 : g ≠ 0) (hbc : b * c = Ideal.span {g} * a) (γ : Basis κ ℤ b)
    (δ : Basis μ ℤ c) (β : Basis ι ℤ a) (m : (κ → ℤ) →ₗ[ℤ] (μ → ℤ) →ₗ[ℤ] (ι → ℤ))
    (hm : ∀ y z, g * pt β (m y z) = pt γ y * pt δ z) {𝔪 𝔢 : Ideal (𝓞 K)} {y : κ → ℤ}
    {z : μ → ℤ} (hy : Ideal.span {pt γ y} = 𝔪 * b) (hz : Ideal.span {pt δ z} = c * 𝔢) :
    Ideal.span {pt β (m y z)} = a * 𝔪 * 𝔢 := by
  have hgne : (Ideal.span {g} : Ideal (𝓞 K)) ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact hg0
  refine mul_left_cancel₀ hgne ?_
  rw [Ideal.span_singleton_mul_span_singleton, hm, ← Ideal.span_singleton_mul_span_singleton,
    hy, hz]
  calc 𝔪 * b * (c * 𝔢) = (b * c) * 𝔪 * 𝔢 := mul4_a _ _ _ _
    _ = Ideal.span {g} * (a * 𝔪 * 𝔢) := by rw [hbc, mul4_b]

/-- The kernel `1[y z / g ∈ S ∩ box] · e(⟨θ, y z / g⟩)`. -/
noncomputable def kern (m : (κ → ℤ) →ₗ[ℤ] (μ → ℤ) →ₗ[ℤ] (ι → ℤ)) (S : Set (ι → ℝ)) (R : ℤ)
    (θ : ι → ℝ) (y : κ → ℤ) (z : μ → ℤ) : ℂ :=
  if (fun i => ((m y z i : ℤ) : ℝ)) ∈ Sbox S R then eK (ph θ (m y z)) else 0

/-- **Generators of `a𝔪𝔢` versus generators of `c𝔢`**, for a fixed generator `y` of `𝔪 b`. -/
theorem sum_generators_eq (hg0 : g ≠ 0) (hbc : b * c = Ideal.span {g} * a) (γ : Basis κ ℤ b)
    (δ : Basis μ ℤ c) (β : Basis ι ℤ a) (m : (κ → ℤ) →ₗ[ℤ] (μ → ℤ) →ₗ[ℤ] (ι → ℤ))
    (hm : ∀ y z, g * pt β (m y z) = pt γ y * pt δ z) {𝔪 𝔢 : Ideal (𝓞 K)} {y : κ → ℤ}
    (hy : Ideal.span {pt γ y} = 𝔪 * b) (hy0 : pt γ y ≠ 0) (S : Set (ι → ℝ)) (R R₂ : ℤ)
    (hzbox : ∀ z : μ → ℤ, m y z ∈ (boxZ R : Finset (ι → ℤ)) → z ∈ (boxZ R₂ : Finset (μ → ℤ)))
    (θ : ι → ℝ) :
    ∑ v ∈ (latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢), eK (ph θ v) =
      ∑ z ∈ (boxZ R₂).filter (fun z : μ → ℤ => Ideal.span {pt δ z} = c * 𝔢),
        kern m S R θ y z := by
  unfold kern
  rw [← sum_filter]
  symm
  refine sum_nbij (fun z => m y z) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro z hz
    rw [mem_filter, mem_filter] at hz
    rw [mem_filter]
    exact ⟨mem_Sbox_cast.mp hz.2, span_mulDiv hg0 hbc γ δ β m hm hy hz.1.2⟩
  · intro z _ z' _ h
    have h' : m y z = m y z' := h
    have h1 : pt γ y * pt δ z = pt γ y * pt δ z' := by
      rw [← hm y z, ← hm y z', h']
    exact pt_injective δ (mul_left_cancel₀ hy0 h1)
  · intro v hv
    rw [mem_coe, mem_filter] at hv
    obtain ⟨hvS, hvspan⟩ := hv
    have hspan : Ideal.span {g * pt β v} = Ideal.span {pt γ y} * (c * 𝔢) := by
      rw [← Ideal.span_singleton_mul_span_singleton, hvspan, hy]
      calc Ideal.span {g} * (a * 𝔪 * 𝔢) = (Ideal.span {g} * a) * 𝔪 * 𝔢 := mul4_b _ _ _ _
        _ = 𝔪 * b * (c * 𝔢) := by rw [← hbc, mul4_a]
    have hmem : g * pt β v ∈ Ideal.span {pt γ y} * (c * 𝔢) := by
      rw [← hspan]; exact Ideal.mem_span_singleton_self _
    obtain ⟨z0, hz0, hz0e⟩ := Ideal.mem_span_singleton_mul.mp hmem
    have hle : c * 𝔢 ≤ c := Ideal.mul_le_left
    have hz0c : z0 ∈ c := hle hz0
    obtain ⟨z, hz⟩ := exists_pt_eq δ hz0c
    have hmz : m y z = v := by
      apply pt_injective β
      apply mul_left_cancel₀ hg0
      rw [hm, hz, hz0e]
    have hyne : (Ideal.span {pt γ y} : Ideal (𝓞 K)) ≠ 0 := by
      rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact hy0
    have hzspan : Ideal.span {pt δ z} = c * 𝔢 := by
      refine mul_left_cancel₀ hyne ?_
      rw [Ideal.span_singleton_mul_span_singleton, hz, hz0e, hspan]
    refine ⟨z, ?_, hmz⟩
    rw [mem_coe, mem_filter, mem_filter]
    refine ⟨⟨hzbox z ?_, hzspan⟩, ?_⟩
    · rw [hmz]; exact mem_boxZ.mpr (mem_latticeIn.mp hvS).1
    · rw [hmz]; exact mem_Sbox_cast.mpr hvS

end Generators

/-! ## Regrouping coefficient sums along a relation -/

/-- `Σ_{x ∈ s, P z x} B x`. -/
noncomputable def relSum {α β : Type*} (s : Finset α) (P : β → α → Prop) (B : α → ℂ) (z : β) : ℂ :=
  ∑ x ∈ s.filter (P z), B x

lemma relSum_swap {α β : Type*} (s : Finset α) (t : Finset β) (P : β → α → Prop) (B : α → ℂ)
    (H : β → ℂ) :
    ∑ x ∈ s, B x * ∑ z ∈ t.filter (fun z => P z x), H z = ∑ z ∈ t, relSum s P B z * H z := by
  unfold relSum
  simp_rw [sum_filter, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

lemma norm_sq_relSum_le {α β : Type*} (s : Finset α) (t : Finset β) (P : β → α → Prop)
    (B : α → ℂ) (huniq : ∀ z ∈ t, ∀ x ∈ s, ∀ x' ∈ s, P z x → P z x' → x = x') :
    ∑ z ∈ t, ‖relSum s P B z‖ ^ 2 ≤
      ∑ x ∈ s, ‖B x‖ ^ 2 * ((t.filter (fun z => P z x)).card : ℝ) := by
  have h1 : ∀ z ∈ t, ‖relSum s P B z‖ ^ 2 ≤ ∑ x ∈ s.filter (P z), ‖B x‖ ^ 2 := by
    intro z hz
    unfold relSum
    rcases (s.filter (P z)).eq_empty_or_nonempty with he | ⟨x0, hx0⟩
    · rw [he]; simp
    · have hs : s.filter (P z) = {x0} := by
        refine eq_singleton_iff_unique_mem.mpr ⟨hx0, fun x hx => ?_⟩
        rw [mem_filter] at hx hx0
        exact huniq z hz x hx.1 x0 hx0.1 hx.2 hx0.2
      rw [hs, sum_singleton, sum_singleton]
  refine (sum_le_sum h1).trans (le_of_eq ?_)
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

lemma sum_filter_eq_single {β : Type*} (t : Finset β) (y0 : β) (h : y0 ∈ t) (H : β → ℂ) :
    ∑ y ∈ t.filter (fun y => y0 = y), H y = H y0 := by
  have hs : t.filter (fun y => y0 = y) = {y0} := by
    ext y
    rw [mem_filter, mem_singleton]
    exact ⟨fun hy => hy.2.symm, fun e => ⟨e ▸ h, e.symm⟩⟩
  rw [hs, sum_singleton]

lemma card_filter_le_one {β : Type*} (t : Finset β) (y0 : β) (P : β → Prop) (inst : DecidablePred P)
    (hP : ∀ y, P y → y0 = y) : ((@Finset.filter β P inst t).card : ℝ) ≤ 1 := by
  have h : (@Finset.filter β P inst t).card ≤ 1 := Finset.card_le_one.mpr fun y hy y' hy' => by
    rw [← hP y ((@Finset.mem_filter β P inst t y).mp hy).2,
      ← hP y' ((@Finset.mem_filter β P inst t y').mp hy').2]
  exact_mod_cast h

/-! ## The Type II estimate over ideals -/

/-- **Type II estimate over the ideals of `𝓞_K`** (one ideal class of `𝔪`). -/
theorem typeII_ideal_sq_le {a b c : Ideal (𝓞 K)} {g : 𝓞 K} (hg0 : g ≠ 0)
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
    (θ : ι → ℝ) (gg : (μ → ℤ) → ℝ)
    (hgg : ∀ w, ∃ k, cap (2 * R₁ + 1) (dualPhase m θ w k) ≤ gg w) :
    ‖∑ 𝔪 ∈ M, ∑ 𝔢 ∈ E, A 𝔪 * B 𝔢 *
        ∑ v ∈ (latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢),
          eK (ph θ v)‖ ^ 2 ≤
      (∑ 𝔪 ∈ M, ‖A 𝔪‖ ^ 2) * (W * ∑ 𝔢 ∈ E, ‖B 𝔢‖ ^ 2) *
        ((2 * R₁ + 1) ^ (Fintype.card κ - 1) * ∑ w ∈ boxZ (2 * R₂), gg w) := by
  have hRr : (0 : ℝ) ≤ R₁ := by exact_mod_cast hR₁
  have hL : (0 : ℝ) ≤ 2 * R₁ + 1 := by linarith
  have hggnn : ∀ w, 0 ≤ gg w := fun w => by
    obtain ⟨k, hk⟩ := hgg w
    exact (cap_nonneg hL _).trans hk
  set PM : (κ → ℤ) → Ideal (𝓞 K) → Prop := fun y 𝔪 => G 𝔪 = y with hPM
  set PE : (μ → ℤ) → Ideal (𝓞 K) → Prop := fun z 𝔢 => Ideal.span {pt δ z} = c * 𝔢 with hPE
  -- the exact identity
  have hT : ∑ 𝔪 ∈ M, ∑ 𝔢 ∈ E, A 𝔪 * B 𝔢 *
        ∑ v ∈ (latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢), eK (ph θ v) =
      ∑ y ∈ boxZ R₁, relSum M PM A y * ∑ z ∈ boxZ R₂, relSum E PE B z * kern m S R θ y z := by
    rw [← relSum_swap M (boxZ R₁) PM A
      (fun y => ∑ z ∈ boxZ R₂, relSum E PE B z * kern m S R θ y z)]
    refine sum_congr rfl fun 𝔪 h𝔪 => ?_
    have hy0 : pt γ (G 𝔪) ≠ 0 := by
      intro h0
      have h1 := hG 𝔪 h𝔪
      rw [h0, Ideal.span_singleton_eq_bot.mpr rfl] at h1
      exact mul_ne_zero (hM0 𝔪 h𝔪) hb h1.symm
    rw [sum_filter_eq_single (boxZ R₁) (G 𝔪) (hGbox 𝔪 h𝔪)
      (fun y => ∑ z ∈ boxZ R₂, relSum E PE B z * kern m S R θ y z)]
    rw [← relSum_swap E (boxZ R₂) PE B (fun z => kern m S R θ (G 𝔪) z), mul_sum]
    refine sum_congr rfl fun 𝔢 _ => ?_
    rw [sum_generators_eq hg0 hbc γ δ β m hm (hG 𝔪 h𝔪) hy0 S R R₂ (hzbox 𝔪 h𝔪) θ, mul_assoc]
    rfl
  rw [hT]
  have hcore := typeII_coord_sq_le_box m (convex_Sbox hS R) R₁ hR₁ R₂ (boxZ R₂) (Subset.refl _)
    (relSum M PM A) (relSum E PE B) θ gg hgg
  refine le_trans hcore ?_
  have hA : ∑ y ∈ boxZ R₁, ‖relSum M PM A y‖ ^ 2 ≤ ∑ 𝔪 ∈ M, ‖A 𝔪‖ ^ 2 := by
    refine (norm_sq_relSum_le M (boxZ R₁) PM A ?_).trans ?_
    · intro y _ 𝔪 h𝔪 𝔪' h𝔪' h1 h2
      have h1' : G 𝔪 = y := h1
      have h2' : G 𝔪' = y := h2
      have e : 𝔪 * b = 𝔪' * b := by rw [← hG 𝔪 h𝔪, ← hG 𝔪' h𝔪', h1', h2']
      exact mul_right_cancel₀ (show b ≠ 0 from hb) e
    · refine sum_le_sum fun 𝔪 _ => ?_
      refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans (le_of_eq (mul_one _))
      exact card_filter_le_one (boxZ R₁) (G 𝔪) _ _ (fun y hy => hy)
  have hB : ∑ z ∈ boxZ R₂, ‖relSum E PE B z‖ ^ 2 ≤ W * ∑ 𝔢 ∈ E, ‖B 𝔢‖ ^ 2 := by
    refine (norm_sq_relSum_le E (boxZ R₂) PE B ?_).trans ?_
    · intro z _ 𝔢 _ 𝔢' _ h1 h2
      have h1' : Ideal.span {pt δ z} = c * 𝔢 := h1
      have h2' : Ideal.span {pt δ z} = c * 𝔢' := h2
      exact mul_left_cancel₀ (show c ≠ 0 from hc) (h1'.symm.trans h2')
    · rw [mul_sum]
      refine sum_le_sum fun 𝔢 h𝔢 => ?_
      rw [mul_comm W]
      exact mul_le_mul_of_nonneg_left (hW 𝔢 h𝔢) (by positivity)
  have hBnn : 0 ≤ ∑ z ∈ boxZ R₂, ‖relSum E PE B z‖ ^ 2 := sum_nonneg fun _ _ => by positivity
  have hAnn : 0 ≤ ∑ 𝔪 ∈ M, ‖A 𝔪‖ ^ 2 := sum_nonneg fun _ _ => by positivity
  have hFnn : 0 ≤ (2 * (R₁ : ℝ) + 1) ^ (Fintype.card κ - 1) * ∑ w ∈ boxZ (2 * R₂), gg w :=
    mul_nonneg (pow_nonneg hL _) (sum_nonneg fun w _ => hggnn w)
  exact mul_le_mul (mul_le_mul hA hB hBnn hAnn) le_rfl hFnn
    (mul_nonneg hAnn (hBnn.trans hB))

end ManinKP.Kai.TypeII
