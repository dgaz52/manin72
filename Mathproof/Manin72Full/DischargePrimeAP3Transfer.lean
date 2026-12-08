module

public import Mathproof.Manin72Full.DischargePrimeAP3NormLength

@[expose] public section

/-! # Lane P4f, step (T3): Kai Cor. 9.2 gives a uniform phase bound on boxes and classes

For a nonzero ideal `I` with `β = Ideal.selfBasis b I`, every box `[l,u) ⊆ [−N,N]^n` (in
`b`-coordinates) is the set of lattice points of a convex set `boxPre` in `β`-coordinates inside
the cube `[±N']^n_I`, `N' ≥ C₀ N` (`canNorm_le_coord`, D3). The phase `⟨θ, b(x)⟩ + ⟨ξ, β(x)⟩/M`
is additive on `𝓞 K` (`mixPhase`, via the `ℚ`-linear extension `coordExt`). So
`norm_cubeA_twist_pow_four_le` + `KaiCor92U2` bound every twisted sum, `norm_sum_congr_le` passes to
one residue class mod `M` in `β`-coordinates (`kai_phase_residue`), and a class mod `I𝔪` is a union
of at most `N(𝔪)^n` of these (`inClass_congr`, `kai_phase_class`).
-/

namespace ManinKP.PrimeAP3

open NumberField Module Finset

section Coord

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Real fourth roots are nonnegative (also for negative bases, where `rpow` is `exp · cos(π/4)`). -/
lemma rpow_quarter_nonneg (q : ℝ) : 0 ≤ q ^ ((1 : ℝ) / 4) := by
  rcases le_or_gt 0 q with hq | hq
  · exact Real.rpow_nonneg hq _
  · rw [Real.rpow_def_of_neg hq]
    apply mul_nonneg (Real.exp_pos _).le
    rw [show (1 : ℝ) / 4 * Real.pi = Real.pi / 4 by ring, Real.cos_pi_div_four]
    positivity

/-- Integer coordinates of a natural residue vector. -/
def zc {κ : Type*} (r : κ → ℕ) : κ → ℤ := fun j => (r j : ℤ)

/-- The element of `a ⊆ 𝓞 K` with `β`-coordinates `v`. -/
noncomputable def ofCoord {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (v : ι → ℤ) : 𝓞 K :=
  ((β.equivFun.symm v : a) : 𝓞 K)

lemma ofCoord_mem {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (v : ι → ℤ) : ofCoord β v ∈ a :=
  (β.equivFun.symm v).2

lemma repr_ofCoord {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (v : ι → ℤ) (j : ι) :
    β.repr ⟨ofCoord β v, ofCoord_mem β v⟩ j = v j := by
  have h : (⟨ofCoord β v, ofCoord_mem β v⟩ : a) = β.equivFun.symm v := rfl
  rw [h, ← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

lemma ofCoord_injective {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) : Function.Injective (ofCoord β) := by
  intro v w h
  funext j
  have h' : (⟨ofCoord β v, ofCoord_mem β v⟩ : a) = ⟨ofCoord β w, ofCoord_mem β w⟩ :=
    Subtype.ext h
  rw [← repr_ofCoord β v j, ← repr_ofCoord β w j, h']

lemma ofCoord_repr {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (x : a) :
    ofCoord β (fun j => β.repr x j) = x := by
  unfold ofCoord
  have : (fun j => β.repr x j) = β.equivFun x := by funext j; rw [Basis.equivFun_apply]
  rw [this, LinearEquiv.symm_apply_apply]

/-- `b`-coordinates of `ofCoord β v` are linear in `v`. -/
lemma brepr_ofCoord (b : Basis ι ℤ (𝓞 K)) {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (v : ι → ℤ)
    (i : ι) : b.repr (ofCoord β v) i = ∑ j, v j * b.repr ((β j : a) : 𝓞 K) i := by
  unfold ofCoord
  rw [Basis.equivFun_symm_apply, Submodule.coe_sum, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Submodule.coe_smul_of_tower, map_zsmul, Finsupp.smul_apply, smul_eq_mul]

/-- `ℚ`-linear extension of a `β`-coordinate to `𝓞 K`: `x ↦ β.repr (m x) / m`, `m = N(a)`. -/
noncomputable def coordExt {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (j : ι) : 𝓞 K →+ ℝ where
  toFun x := ((β.repr ⟨(Ideal.absNorm a : 𝓞 K) * x,
      Ideal.mul_mem_right x a (Ideal.absNorm_mem a)⟩ j : ℤ) : ℝ) / Ideal.absNorm a
  map_zero' := by
    have : (⟨(Ideal.absNorm a : 𝓞 K) * 0, Ideal.mul_mem_right 0 a (Ideal.absNorm_mem a)⟩ : a) = 0 :=
      Subtype.ext (mul_zero _)
    rw [this]; simp
  map_add' x y := by
    have : (⟨(Ideal.absNorm a : 𝓞 K) * (x + y), Ideal.mul_mem_right (x + y) a (Ideal.absNorm_mem a)⟩ : a) =
        ⟨(Ideal.absNorm a : 𝓞 K) * x, Ideal.mul_mem_right x a (Ideal.absNorm_mem a)⟩ +
          ⟨(Ideal.absNorm a : 𝓞 K) * y, Ideal.mul_mem_right y a (Ideal.absNorm_mem a)⟩ :=
      Subtype.ext (mul_add _ _ _)
    rw [this, map_add, Finsupp.add_apply, Int.cast_add, add_div]

lemma coordExt_of_mem {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) (j : ι) (x : a) :
    coordExt β j x = β.repr x j := by
  have hm : (Ideal.absNorm a : ℝ) ≠ 0 := by
    have : Ideal.absNorm a ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
    exact_mod_cast this
  have h : (⟨(Ideal.absNorm a : 𝓞 K) * x, Ideal.mul_mem_right (x : 𝓞 K) a (Ideal.absNorm_mem a)⟩ : a) =
      ((Ideal.absNorm a : ℕ) : ℤ) • x := Subtype.ext (by simp)
  show ((β.repr _ j : ℤ) : ℝ) / Ideal.absNorm a = _
  rw [h, map_zsmul, Finsupp.smul_apply, smul_eq_mul, Int.cast_mul]
  push_cast
  field_simp

/-- The combined additive phase `⟨θ, b(x)⟩ + ⟨ξ, β(x)⟩ / M` on `𝓞 K`. -/
noncomputable def mixPhase (b : Basis ι ℤ (𝓞 K)) (θ : ι → ℝ) {a : Ideal (𝓞 K)} (β : Basis ι ℤ a)
    (M : ℕ) (ξ : ι → ℕ) : 𝓞 K →+ ℝ where
  toFun x := ∑ i, θ i * (b.repr x i : ℝ) + (∑ j, (ξ j : ℝ) * coordExt β j x) / M
  map_zero' := by simp
  map_add' x y := by
    simp only [map_add, Finsupp.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib, add_div]
    ring

lemma mixPhase_ofCoord (b : Basis ι ℤ (𝓞 K)) (θ : ι → ℝ) {a : Ideal (𝓞 K)} (ha : a ≠ ⊥)
    (β : Basis ι ℤ a) (M : ℕ) (ξ : ι → ℕ) (v : ι → ℤ) :
    mixPhase b θ β M ξ (ofCoord β v) =
      ∑ i, θ i * (b.repr (ofCoord β v) i : ℝ) + ph M ξ v := by
  show ∑ i, θ i * (b.repr (ofCoord β v) i : ℝ) +
      (∑ j, (ξ j : ℝ) * coordExt β j (ofCoord β v)) / M = _
  congr 1
  unfold ph
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have := coordExt_of_mem ha β j ⟨ofCoord β v, ofCoord_mem β v⟩
  rw [repr_ofCoord] at this
  rw [this]

/-- Preimage of a closed coordinate box under a linear map, cut by a cube: convex. -/
lemma convex_boxPre (T : ι → ι → ℝ) (lo hi : ι → ℝ) (R : ℝ) :
    Convex ℝ {w : ι → ℝ | (∀ i, lo i ≤ ∑ j, w j * T j i ∧ ∑ j, w j * T j i ≤ hi i) ∧
      ∀ j, |w j| ≤ R} := by
  intro w hw w' hw' s t hs ht hst
  simp only [Set.mem_setOf_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hw hw' ⊢
  have hlin : ∀ i, ∑ j, (s * w j + t * w' j) * T j i =
      s * ∑ j, w j * T j i + t * ∑ j, w' j * T j i := by
    intro i
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rw [hlin]
    obtain ⟨h1, h2⟩ := hw.1 i
    obtain ⟨h3, h4⟩ := hw'.1 i
    have e : lo i = s * lo i + t * lo i := by rw [← add_mul, hst, one_mul]
    have e' : hi i = s * hi i + t * hi i := by rw [← add_mul, hst, one_mul]
    constructor
    · rw [e]; exact add_le_add (mul_le_mul_of_nonneg_left h1 hs) (mul_le_mul_of_nonneg_left h3 ht)
    · rw [e']; exact add_le_add (mul_le_mul_of_nonneg_left h2 hs) (mul_le_mul_of_nonneg_left h4 ht)
  · calc |s * w j + t * w' j| ≤ |s * w j| + |t * w' j| := abs_add_le _ _
      _ = s * |w j| + t * |w' j| := by rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
      _ ≤ s * R + t * R := add_le_add (mul_le_mul_of_nonneg_left (hw.2 j) hs)
          (mul_le_mul_of_nonneg_left (hw'.2 j) ht)
      _ = R := by rw [← add_mul, hst, one_mul]

/-- Canonical norm from `b`-coordinates. -/
lemma canNorm_le_coord (b : Basis ι ℤ (𝓞 K)) (x : 𝓞 K) (N : ℝ)
    (hx : ∀ i, |(b.repr x i : ℝ)| ≤ N) :
    canNorm (x : K) ≤ (∑ i, ‖canonicalEmbedding K ((b i : 𝓞 K) : K)‖) * N := by
  have h : canonicalEmbedding K (x : K) =
      ∑ i, ((b.repr x i : ℤ) : ℂ) • canonicalEmbedding K ((b i : 𝓞 K) : K) := by
    let f : 𝓞 K →+ ((K →+* ℂ) → ℂ) :=
      (canonicalEmbedding K).toAddMonoidHom.comp (algebraMap (𝓞 K) K).toAddMonoidHom
    have hf : ∀ y : 𝓞 K, f y = canonicalEmbedding K (y : K) := fun _ => rfl
    rw [← hf]
    conv_lhs => rw [← b.sum_repr x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, hf, Int.cast_smul_eq_zsmul]
  rw [canNorm_eq_norm, h, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, mul_comm, Complex.norm_intCast]
  exact mul_le_mul_of_nonneg_left (hx i) (norm_nonneg _)

end Coord

end ManinKP.PrimeAP3

namespace ManinKP.PrimeAP3

open NumberField Module Finset

section Main

variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The convex set of Kai's corollary attached to a box: `β`-coordinates `w` whose image in
`b`-coordinates lies in `[l, u − 1]`, cut by the cube `[−R, R]^ι`. -/
def boxPre (b : Basis ι ℤ (𝓞 K)) {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (l u : ι → ℤ) (R : ℝ) :
    Set (ι → ℝ) :=
  {w | (∀ i, (l i : ℝ) ≤ ∑ j, w j * (b.repr ((β j : a) : 𝓞 K) i : ℝ) ∧
      ∑ j, w j * (b.repr ((β j : a) : 𝓞 K) i : ℝ) ≤ (u i : ℝ) - 1) ∧ ∀ j, |w j| ≤ R}

lemma mem_boxPre_iff (b : Basis ι ℤ (𝓞 K)) {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (l u : ι → ℤ)
    (R : ℝ) (v : ι → ℤ) (hv : ∀ j, |(v j : ℝ)| ≤ R) :
    (fun j => (v j : ℝ)) ∈ boxPre b β l u R ↔ InBox b l u (ofCoord β v) := by
  have hb : ∀ i, (b.repr (ofCoord β v) i : ℝ) =
      ∑ j, (v j : ℝ) * (b.repr ((β j : a) : 𝓞 K) i : ℝ) := by
    intro i; rw [brepr_ofCoord]; push_cast; rfl
  simp only [boxPre, Set.mem_setOf_eq, InBox]
  constructor
  · rintro ⟨h, _⟩ i
    obtain ⟨h1, h2⟩ := h i
    rw [← hb] at h1 h2
    exact ⟨by exact_mod_cast h1, by
      have : (b.repr (ofCoord β v) i : ℝ) < u i := by linarith
      exact_mod_cast this⟩
  · intro h
    refine ⟨fun i => ?_, hv⟩
    rw [← hb]
    obtain ⟨h1, h2⟩ := h i
    have h2' : b.repr (ofCoord β v) i ≤ u i - 1 := by omega
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2'⟩

open Classical in
/-- **(T3a) Kai's corollary → uniform phase bound on one residue class.** For a nonzero ideal
`I` with `β = Ideal.selfBasis b I`, uniformly in boxes `[l,u) ⊆ [−N,N]^n`, phases `θ`, moduli
`M` and residues `r` (in `β`-coordinates):
`‖Σ_{x ∈ box ∩ I, β(x) ≡ r (M)} (Λ^I − Λ^I_{Cramér,Q})(x) e(⟨θ, b(x)⟩)‖ ≤ C N'^n (log N')^{−A}`
for every cube size `N' ≥ C₀ N` and `Q` in Kai's range for `N'`. -/
theorem kai_phase_residue (hK : KaiCor92U2) (b : Basis ι ℤ (𝓞 K)) (I : Ideal (𝓞 K))
    (hI : I ≠ ⊥) (A : ℝ) (hA : 1 < A) :
    ∃ C₀ C N₀ : ℝ, 0 < C₀ ∧ 0 ≤ C ∧ ∀ N N' : ℝ, 0 ≤ N → C₀ * N ≤ N' → N₀ ≤ N' →
      ∀ Q : ℝ, Real.exp (Real.log N' ^ ((1 : ℝ) / 100)) < Q →
        Q < Real.exp (Real.log N' ^ ((1 : ℝ) / 3)) →
      ∀ l u : ι → ℤ, BoxIn N l u → ∀ (θ : ι → ℝ) (M : ℕ), 0 < M → ∀ r : ι → ℤ,
        ‖∑ x ∈ (boxFinset b l u).filter (fun x => ∃ h : x ∈ I,
            ∀ j, (M : ℤ) ∣ (Ideal.selfBasis b I hI).repr ⟨x, h⟩ j - r j),
          ((vonMangoldtA I x - cramerA Q I x : ℝ) : ℂ) * eC (∑ i, θ i * (b.repr x i : ℝ))‖ ≤
        C * N' ^ Fintype.card ι * Real.log N' ^ (-A) := by
  set β := Ideal.selfBasis b I hI with hβ
  obtain ⟨CK, hCK, hNL⟩ := exists_normLengthCompatible hI β
  obtain ⟨C1, hC1, h1⟩ := basisSupNorm_le_canNorm hI β
  set C2 := ∑ i, ‖canonicalEmbedding K ((b i : 𝓞 K) : K)‖ with hC2
  have hC2n : 0 ≤ C2 := by positivity
  obtain ⟨CKai, NKai, hKai⟩ := hK K CK hCK I hI β hNL A hA
  set n := Fintype.card ι
  refine ⟨C1 * C2 + 1, 5 ^ n * max CKai 0, max NKai 1, by positivity, by positivity,
    fun N N' hN hNN' hN'0 Q hQ1 hQ2 l u hbox θ M hM r => ?_⟩
  have hN'1 : 1 ≤ N' := le_trans (le_max_right _ _) hN'0
  have hN'K : NKai ≤ N' := le_trans (le_max_left _ _) hN'0
  set k : ℤ := ⌊N'⌋ with hk
  set Bset := Fintype.piFinset fun _ : ι => Finset.Icc (-k) k with hBset
  -- coordinates of box points are in the cube
  have hcoord : ∀ x ∈ boxFinset b l u, ∀ h : x ∈ I, ∀ j, |(β.repr ⟨x, h⟩ j : ℝ)| ≤ N' := by
    intro x hx h j
    rw [mem_boxFinset] at hx
    have hb : ∀ i, |(b.repr x i : ℝ)| ≤ N := by
      intro i
      obtain ⟨h1', h2'⟩ := hx i
      obtain ⟨h3, h4, h5⟩ := hbox i
      rw [abs_le]; constructor
      · have : (l i : ℝ) ≤ b.repr x i := by exact_mod_cast h1'
        linarith
      · have : (b.repr x i : ℝ) < u i := by exact_mod_cast h2'
        linarith
    have hcn := canNorm_le_coord b x N hb
    calc |(β.repr ⟨x, h⟩ j : ℝ)| ≤ basisSupNorm β ⟨x, h⟩ := abs_repr_le_basisSupNorm β _ j
      _ ≤ C1 * canNorm ((x : 𝓞 K) : K) := h1 ⟨x, h⟩
      _ ≤ C1 * (C2 * N) := mul_le_mul_of_nonneg_left hcn hC1
      _ ≤ (C1 * C2 + 1) * N := by nlinarith
      _ ≤ N' := hNN'
  have hint : ∀ z : ℤ, |(z : ℝ)| ≤ N' → z ∈ Finset.Icc (-k) k := by
    intro z hz
    rw [abs_le] at hz
    rw [Finset.mem_Icc]
    constructor
    · have : -z ≤ k := Int.le_floor.2 (by push_cast; linarith)
      linarith
    · exact Int.le_floor.2 hz.2
  have hcube : ∀ v ∈ Bset, ∀ j, |(v j : ℝ)| ≤ N' := by
    intro v hv j
    have hv' := Fintype.mem_piFinset.1 hv j
    rw [Finset.mem_Icc] at hv'
    have h1' : ((-k : ℤ) : ℝ) ≤ v j := by exact_mod_cast hv'.1
    have h2' : (v j : ℝ) ≤ k := by exact_mod_cast hv'.2
    have h3 : (k : ℝ) ≤ N' := Int.floor_le N'
    rw [abs_le]; push_cast at h1'; constructor <;> linarith
  set G : 𝓞 K → ℂ := fun x =>
    ((vonMangoldtA I x - cramerA Q I x : ℝ) : ℂ) * eC (∑ i, θ i * (b.repr x i : ℝ)) with hG
  set F : (ι → ℤ) → ℂ := fun v => if InBox b l u (ofCoord β v) then G (ofCoord β v) else 0
    with hF
  -- Claim 1: the class sum is a coordinate sum
  have claim1 : ∑ x ∈ (boxFinset b l u).filter (fun x => ∃ h : x ∈ I,
        ∀ j, (M : ℤ) ∣ β.repr ⟨x, h⟩ j - r j), G x =
      ∑ v ∈ Bset.filter (fun v => ∀ j, (M : ℤ) ∣ v j - r j), F v := by
    rw [hF]
    simp only
    rw [← Finset.sum_filter]
    rw [← Finset.sum_image (f := G) (g := ofCoord β)
      (fun v _ w _ h => ofCoord_injective β h)]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext x
    simp only [Finset.mem_filter, Finset.mem_image, mem_boxFinset]
    constructor
    · rintro ⟨hxb, h, hr⟩
      refine ⟨fun j => β.repr ⟨x, h⟩ j, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · exact Fintype.mem_piFinset.2 fun j =>
          hint _ (hcoord x ((mem_boxFinset b l u x).2 hxb) h j)
      · exact hr
      · rw [ofCoord_repr]; exact hxb
      · exact ofCoord_repr β ⟨x, h⟩
    · rintro ⟨v, ⟨⟨_, hr⟩, hvb⟩, rfl⟩
      refine ⟨hvb, ofCoord_mem β v, ?_⟩
      intro j
      rw [repr_ofCoord]; exact hr j
  -- Claim 2: each twisted coordinate sum is a twisted sum of Kai's function on the cube
  set S := boxPre b β l u N' with hS
  have claim2 : ∀ ξ : ι → ℕ, ∑ v ∈ Bset, F v * eC (ph M ξ v) =
      ∑ x ∈ cubeA β N', kaiDiff Q β S x * eC (mixPhase b θ β M ξ x) := by
    intro ξ
    have hcA : cubeA β N' = Bset.image (ofCoord β) := rfl
    rw [hcA, Finset.sum_image (fun v _ w _ h => ofCoord_injective β h)]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hmem := mem_boxPre_iff b β l u N' v (hcube v hv)
    simp only [kaiDiff, dif_pos (ofCoord_mem β v)]
    have hrep : (fun i => (β.repr ⟨ofCoord β v, ofCoord_mem β v⟩ i : ℝ)) = fun j => (v j : ℝ) := by
      funext j; rw [repr_ofCoord]
    rw [hrep, mixPhase_ofCoord b θ hI β M ξ v, eC_add, hF]
    simp only
    by_cases hin : InBox b l u (ofCoord β v)
    · rw [if_pos (hmem.2 hin), if_pos hin, hG]; ring
    · rw [if_neg (fun h => hin (hmem.1 h)), if_neg hin]; ring
  -- Claim 3: Kai + the U² bound
  have hSconv : Convex ℝ S := convex_boxPre _ _ _ N'
  have hSsub : S ⊆ {v | ∀ i, |v i| ≤ N'} := fun w hw => hw.2
  have hU := hKai N' hN'K Q hQ1 hQ2 S hSconv hSsub
  have hU0 : 0 ≤ gowersU2 (cubeA β N') (kaiDiff Q β S) := by
    unfold gowersU2; exact rpow_quarter_nonneg _
  set L := Real.log N' ^ (-A) with hL
  have hL0 : 0 ≤ L := by
    rw [hL]; exact Real.rpow_nonneg (Real.log_nonneg hN'1) _
  have hE : ∀ ξ ∈ grid ι M, ‖∑ v ∈ Bset, F v * eC (ph M ξ v)‖ ≤
      5 ^ n * max CKai 0 * N' ^ n * L := by
    intro ξ _
    rw [claim2 ξ]
    have h4 := norm_cubeA_twist_pow_four_le β N' (by linarith) (kaiDiff Q β S)
      (mixPhase b θ β M ξ)
    have hUle : gowersU2 (cubeA β N') (kaiDiff Q β S) ≤ max CKai 0 * L :=
      hU.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hL0)
    have hcub : (4 * N' + 1) ^ n * (2 * N' + 1) ^ (3 * n) ≤ (5 * N') ^ (4 * n) := by
      have e1 : (4 * N' + 1) ^ n ≤ (5 * N') ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
      have e2 : (2 * N' + 1) ^ (3 * n) ≤ (5 * N') ^ (3 * n) :=
        pow_le_pow_left₀ (by linarith) (by linarith) _
      calc _ ≤ (5 * N') ^ n * (5 * N') ^ (3 * n) := mul_le_mul e1 e2 (by positivity) (by positivity)
        _ = _ := by rw [← pow_add]; ring_nf
    have hfin : ‖∑ x ∈ cubeA β N', kaiDiff Q β S x * eC (mixPhase b θ β M ξ x)‖ ^ 4 ≤
        (5 ^ n * max CKai 0 * N' ^ n * L) ^ 4 := by
      calc _ ≤ _ := h4
        _ ≤ (5 * N') ^ (4 * n) * (max CKai 0 * L) ^ 4 :=
            mul_le_mul hcub (pow_le_pow_left₀ hU0 hUle 4) (by positivity) (by positivity)
        _ = _ := by ring
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hfin
  rw [claim1]
  exact norm_sum_congr_le M hM Bset F r _ hE

end Main

end ManinKP.PrimeAP3

namespace ManinKP.PrimeAP3

open NumberField Module Finset

section Class

variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Points of `a` whose `β`-coordinates agree mod `N(𝔪)` lie in the same class mod `a𝔪`. -/
lemma inClass_congr {a 𝔪 : Ideal (𝓞 K)} (β : Basis ι ℤ a) (c : 𝓞 K) (x y : a)
    (h : ∀ j, ((Ideal.absNorm 𝔪 : ℕ) : ℤ) ∣ β.repr x j - β.repr y j) :
    InClass a 𝔪 c x ↔ InClass a 𝔪 c y := by
  have hxy : (x : 𝓞 K) - y ∈ a * 𝔪 := by
    choose z hz using h
    have e : x - y = ((Ideal.absNorm 𝔪 : ℕ) : ℤ) • β.equivFun.symm z := by
      apply β.equivFun.injective
      funext j
      rw [map_sub, map_zsmul, LinearEquiv.apply_symm_apply, Pi.sub_apply, Pi.smul_apply,
        Basis.equivFun_apply, Basis.equivFun_apply, hz j, smul_eq_mul]
    have e' : (x : 𝓞 K) - y = (β.equivFun.symm z : 𝓞 K) * (Ideal.absNorm 𝔪 : 𝓞 K) := by
      rw [← Submodule.coe_sub, e, Submodule.coe_smul_of_tower, zsmul_eq_mul, mul_comm]; push_cast; ring
    rw [e']
    exact Ideal.mul_mem_mul (β.equivFun.symm z).2 (Ideal.absNorm_mem 𝔪)
  unfold InClass
  constructor
  · rintro ⟨_, h2⟩
    refine ⟨y.2, ?_⟩
    have : (y : 𝓞 K) - c = ((x : 𝓞 K) - c) - ((x : 𝓞 K) - y) := by ring
    rw [this]; exact Ideal.sub_mem _ h2 hxy
  · rintro ⟨_, h2⟩
    refine ⟨x.2, ?_⟩
    have : (x : 𝓞 K) - c = ((y : 𝓞 K) - c) + ((x : 𝓞 K) - y) := by ring
    rw [this]; exact Ideal.add_mem _ h2 hxy

open Classical in
/-- **(T3) Kai's corollary → uniform phase bound on a class `x ≡ c (mod I𝔪)`.** -/
theorem kai_phase_class (hK : KaiCor92U2) (b : Basis ι ℤ (𝓞 K)) (I 𝔪 : Ideal (𝓞 K))
    (hI : I ≠ ⊥) (h𝔪 : 𝔪 ≠ ⊥) (A : ℝ) (hA : 1 < A) :
    ∃ C₀ C N₀ : ℝ, 0 < C₀ ∧ 0 ≤ C ∧ ∀ N N' : ℝ, 0 ≤ N → C₀ * N ≤ N' → N₀ ≤ N' →
      ∀ Q : ℝ, Real.exp (Real.log N' ^ ((1 : ℝ) / 100)) < Q →
        Q < Real.exp (Real.log N' ^ ((1 : ℝ) / 3)) →
      ∀ (c : 𝓞 K) (l u : ι → ℤ), BoxIn N l u → ∀ θ : ι → ℝ,
        ‖∑ x ∈ (boxFinset b l u).filter (InClass I 𝔪 c),
          ((vonMangoldtA I x - cramerA Q I x : ℝ) : ℂ) * eC (∑ i, θ i * (b.repr x i : ℝ))‖ ≤
        C * N' ^ Fintype.card ι * Real.log N' ^ (-A) := by
  obtain ⟨C₀, C, N₀, hC₀, hC, hmain⟩ := kai_phase_residue hK b I hI A hA
  set M : ℕ := Ideal.absNorm 𝔪 with hMdef
  have hM : 0 < M := by
    have : Ideal.absNorm 𝔪 ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
    omega
  refine ⟨C₀, (M : ℝ) ^ Fintype.card ι * C, max N₀ 1, hC₀, by positivity,
    fun N N' hN hNN' hN'00 Q hQ1 hQ2 c l u hbox θ => ?_⟩
  have hN'0 : N₀ ≤ N' := le_trans (le_max_left _ _) hN'00
  have hN'1 : 1 ≤ N' := le_trans (le_max_right _ _) hN'00
  set β := Ideal.selfBasis b I hI with hβ
  set G : 𝓞 K → ℂ := fun x =>
    ((vonMangoldtA I x - cramerA Q I x : ℝ) : ℂ) * eC (∑ i, θ i * (b.repr x i : ℝ)) with hG
  -- residue of a point of `I`
  let res : 𝓞 K → (ι → ℤ) := fun x =>
    if h : x ∈ I then fun j => β.repr ⟨x, h⟩ j % (M : ℤ) else 0
  set R := ((grid ι M).image zc).filter fun r => InClass I 𝔪 c (ofCoord β r) with hR
  have hMz : (0 : ℤ) < M := by exact_mod_cast hM
  have hres_dvd : ∀ x (h : x ∈ I), ∀ j, (M : ℤ) ∣ β.repr ⟨x, h⟩ j - res x j := by
    intro x h j
    simp only [res, dif_pos h]
    exact ⟨β.repr ⟨x, h⟩ j / (M : ℤ), by rw [Int.emod_def]; ring⟩
  have hres_grid : ∀ x, x ∈ I → res x ∈ (grid ι M).image zc := by
    intro x h
    refine Finset.mem_image.2 ⟨fun j => (res x j).toNat, ?_, ?_⟩
    · refine Fintype.mem_piFinset.2 fun j => Finset.mem_range.2 ?_
      simp only [res, dif_pos h]
      have := Int.emod_lt_of_pos (β.repr ⟨x, h⟩ j) hMz
      have h0 := Int.emod_nonneg (β.repr ⟨x, h⟩ j) hMz.ne'
      omega
    · funext j
      simp only [zc, res, dif_pos h]
      exact Int.toNat_of_nonneg (Int.emod_nonneg _ hMz.ne')
  -- uniqueness of the residue on the grid
  have huniq : ∀ r ∈ (grid ι M).image zc, ∀ r' ∈ (grid ι M).image zc,
      (∀ j, (M : ℤ) ∣ r j - r' j) → r = r' := by
    intro r hr r' hr' h
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hr
    obtain ⟨s', hs', rfl⟩ := Finset.mem_image.1 hr'
    funext j
    have h1 := Finset.mem_range.1 (Fintype.mem_piFinset.1 hs j)
    have h2 := Finset.mem_range.1 (Fintype.mem_piFinset.1 hs' j)
    have h3 := h j
    simp only [zc] at h3 ⊢
    have := Int.eq_of_sub_eq_zero (Int.eq_zero_of_abs_lt_dvd h3 (by
      rw [abs_lt]; constructor <;> omega))
    exact this
  -- decomposition into residue classes
  have hdecomp : ∑ x ∈ (boxFinset b l u).filter (InClass I 𝔪 c), G x =
      ∑ r ∈ R, ∑ x ∈ (boxFinset b l u).filter (fun x => ∃ h : x ∈ I,
        ∀ j, (M : ℤ) ∣ β.repr ⟨x, h⟩ j - r j), G x := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := res) (t := R)]
    · refine Finset.sum_congr rfl fun r hr => Finset.sum_congr ?_ fun _ _ => rfl
      obtain ⟨hrg, hrc⟩ := Finset.mem_filter.1 hr
      ext x
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hxb, hxc⟩, hxr⟩
        refine ⟨hxb, hxc.1, fun j => ?_⟩
        rw [← hxr]; exact hres_dvd x hxc.1 j
      · rintro ⟨hxb, h, hxr⟩
        have hrr : res x = r := huniq _ (hres_grid x h) _ hrg fun j => by
          have h1 := hres_dvd x h j
          have h2 := hxr j
          have : res x j - r j = (β.repr ⟨x, h⟩ j - r j) - (β.repr ⟨x, h⟩ j - res x j) := by ring
          rw [this]; exact dvd_sub h2 h1
        refine ⟨⟨hxb, ?_⟩, hrr⟩
        have hcong := inClass_congr (𝔪 := 𝔪) β c ⟨x, h⟩ ⟨ofCoord β r, ofCoord_mem β r⟩
          (fun j => by rw [repr_ofCoord]; exact hxr j)
        exact hcong.2 hrc
    · intro x hx
      obtain ⟨_, hxc⟩ := Finset.mem_filter.1 hx
      refine Finset.mem_filter.2 ⟨hres_grid x hxc.1, ?_⟩
      have hcong := inClass_congr (𝔪 := 𝔪) β c ⟨x, hxc.1⟩ ⟨ofCoord β (res x), ofCoord_mem β _⟩
        (fun j => by rw [repr_ofCoord]; exact hres_dvd x hxc.1 j)
      exact hcong.1 hxc
  rw [hdecomp]
  have hRcard : (R.card : ℝ) ≤ (M : ℝ) ^ Fintype.card ι := by
    have : R.card ≤ (grid ι M).card :=
      (Finset.card_filter_le _ _).trans Finset.card_image_le
    rw [card_grid] at this
    exact_mod_cast this
  calc ‖∑ r ∈ R, _‖ ≤ ∑ r ∈ R, C * N' ^ Fintype.card ι * Real.log N' ^ (-A) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ =>
          hmain N N' hN hNN' hN'0 Q hQ1 hQ2 l u hbox θ M hM r)
    _ = R.card * (C * N' ^ Fintype.card ι * Real.log N' ^ (-A)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (M : ℝ) ^ Fintype.card ι * (C * N' ^ Fintype.card ι * Real.log N' ^ (-A)) := by
        apply mul_le_mul_of_nonneg_right hRcard
        have : 0 ≤ Real.log N' ^ (-A) := Real.rpow_nonneg (Real.log_nonneg hN'1) _
        have : 0 ≤ N' := by linarith
        positivity
    _ = _ := by ring

end Class

end ManinKP.PrimeAP3
