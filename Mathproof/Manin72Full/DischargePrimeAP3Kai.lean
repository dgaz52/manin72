module

public import Mathproof.Manin72Full.DischargePrimeAP3Hyp

@[expose] public section

/-! # Lane P4e: Kai's `U²` statement (Corollary 9.2, `s = 1`) and the `U²` → linear-phase bound

Coordinator decision (P4e): `MitsuiMinorArc` is no longer a hypothesis. It is replaced by the
literal statement of a published theorem, from which the minor-arc bound is to be derived.

* `gowersU2` is Kai's Definition 2.1 (subset version, `s = 1`, arXiv 2306.16983 p. 6–7): for a
  finite subset `A` of an abelian group, `‖f‖_{U²(A)}⁴` is the average over `(x, h₁, h₂)` with
  `x, x+h₁, x+h₂, x+h₁+h₂ ∈ A` of `f(x) f̄(x+h₁) f̄(x+h₂) f(x+h₁+h₂)`. We parametrise by
  `(x, y, z) = (x, x+h₁, x+h₂)`, so `x+h₁+h₂ = y+z−x`.
* `KaiCor92U2` is Kai's Corollary 9.2 with `s = 1`, verbatim up to the specialisations listed in
  its docstring.
* PROVED here: `quadSum_eq_sum_normSq` (the `U²` sum is the additive energy `Σ_s |r(s)|²`),
  `quadSum_twist` (linear phases do not change it), and `norm_sum_twist_pow_four_le`:
  `‖Σ_{x∈A} f(x) e(φ(x))‖⁴ ≤ #(A+A) · #quads(A) · ‖f‖⁴_{U²(A)}` for every additive `φ : G → ℝ`.
  This is the `U²` half of the minor-arc derivation; it is uniform in the phase.

Why Corollary 9.2 and not Theorem 9.1 (measured, see LEDGER "P4e"): Theorem 9.1 is stated for
`Λ^a_{Siegel,Q}`, whose definition (Kai Def. 6.2) uses the `Q`-Siegel Hecke character `χ_Siegel`
and its real zero `β_Siegel` (Kai Thm 6.1): Hecke characters modulo `q` (characters of the
idèle class group `C_K(q)`), their L-functions and their zero-free regions. Mathlib v4.33 has no
ray class groups, no Hecke characters and no Hecke L-functions (grep of `Mathlib/` for
`Hecke`/`RayClass`/`Grossencharacter`: only `HeckeRing`, which is Hecke operators). Corollary 9.2
is Theorem 9.1 combined with Kai's Proposition 7.2 and replaces the Siegel model by the Cramér
model `Λ^a_{Cramér,Q}` (Kai Def. 5.1), which is elementary. It has no congruence class, but
for `U²` and linear phases the class is recovered by finite Fourier expansion (`orthN`).
-/

namespace ManinKP.PrimeAP3

open NumberField Module Finset ComplexConjugate

section U2

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Unnormalised `U²` sum over additive quadruples in `A` (Kai Def. 2.1, `s = 1`):
`Σ_{x,y,z ∈ A, y+z−x ∈ A} f(x) f̄(y) f̄(z) f(y+z−x)`. -/
noncomputable def quadSum (A : Finset G) (f : G → ℂ) : ℂ :=
  ∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ A,
    if y + z - x ∈ A then f x * conj (f y) * conj (f z) * f (y + z - x) else 0

/-- Number of `(x, h₁, h₂)` with all four points `x + ω·h` in `A`. -/
noncomputable def quadCount (A : Finset G) : ℕ :=
  ((A ×ˢ A ×ˢ A).filter fun p => p.2.1 + p.2.2 - p.1 ∈ A).card

/-- **Kai's Gowers `U²` norm on a finite subset** (Def. 2.1, `s = 1`). -/
noncomputable def gowersU2 (A : Finset G) (f : G → ℂ) : ℝ :=
  ((quadSum A f).re / quadCount A) ^ ((1 : ℝ) / 4)

/-- The sumset `A + A`. -/
noncomputable def sumset (A : Finset G) : Finset G := (A ×ˢ A).image fun p => p.1 + p.2

/-- Representation function `r(s) = Σ_{a+d=s} f(a) f(d)`. -/
noncomputable def repf (A : Finset G) (f : G → ℂ) (s : G) : ℂ :=
  ∑ p ∈ (A ×ˢ A).filter (fun p => p.1 + p.2 = s), f p.1 * f p.2

lemma sum_repf (A : Finset G) (f : G → ℂ) :
    ∑ s ∈ sumset A, repf A f s = (∑ x ∈ A, f x) ^ 2 := by
  unfold repf sumset
  rw [Finset.sum_fiberwise_of_maps_to (g := fun p : G × G => p.1 + p.2)
    (fun p hp => Finset.mem_image_of_mem _ hp), sq, Finset.sum_mul_sum, Finset.sum_product]

lemma repf_mul_conj (A : Finset G) (f : G → ℂ) (s : G) :
    repf A f s * conj (repf A f s) =
      ∑ p ∈ (A ×ˢ A).filter (fun p => p.1 + p.2 = s),
        ∑ q ∈ (A ×ˢ A).filter (fun q => q.1 + q.2 = s),
          f p.1 * f p.2 * (conj (f q.1) * conj (f q.2)) := by
  unfold repf
  rw [map_sum, Finset.sum_mul_sum]
  simp only [map_mul]

/-- **The `U²` sum is the additive energy** `Σ_s |r(s)|²`. -/
theorem quadSum_eq_sum_normSq (A : Finset G) (f : G → ℂ) :
    quadSum A f = ∑ s ∈ sumset A, ((‖repf A f s‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : ∀ s, ((‖repf A f s‖ ^ 2 : ℝ) : ℂ) = repf A f s * conj (repf A f s) := by
    intro s; rw [Complex.mul_conj']; push_cast; rfl
  simp_rw [h1, repf_mul_conj]
  -- collapse the fibres over `s`
  have h2 : ∑ s ∈ sumset A, ∑ p ∈ (A ×ˢ A).filter (fun p => p.1 + p.2 = s),
        ∑ q ∈ (A ×ˢ A).filter (fun q => q.1 + q.2 = s),
          f p.1 * f p.2 * (conj (f q.1) * conj (f q.2)) =
      ∑ p ∈ A ×ˢ A, ∑ q ∈ (A ×ˢ A).filter (fun q => q.1 + q.2 = p.1 + p.2),
          f p.1 * f p.2 * (conj (f q.1) * conj (f q.2)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : G × G => p.1 + p.2)
      (t := sumset A) (fun p hp => Finset.mem_image_of_mem _ hp)]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.1 hp).2]
  rw [h2]
  unfold quadSum
  symm; rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ => ?_
  -- Σ_w Σ_{(y,z), y+z = x+w} = Σ_y Σ_z [y+z−x ∈ A]
  simp_rw [Finset.sum_filter, Finset.sum_product]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  have h3 : ∀ w, (y + z = x + w) ↔ (w = y + z - x) := by
    intro w; constructor <;> intro h
    · rw [h]; abel
    · rw [h]; abel
  simp_rw [h3]
  rw [Finset.sum_ite_eq']
  split_ifs <;> ring

lemma quadSum_re_eq (A : Finset G) (f : G → ℂ) :
    (quadSum A f).re = ∑ s ∈ sumset A, ‖repf A f s‖ ^ 2 := by
  rw [quadSum_eq_sum_normSq, ← Complex.ofReal_sum, Complex.ofReal_re]

lemma quadSum_re_nonneg (A : Finset G) (f : G → ℂ) : 0 ≤ (quadSum A f).re := by
  rw [quadSum_re_eq]; positivity

lemma quadCount_le (A : Finset G) : quadCount A ≤ A.card ^ 3 := by
  unfold quadCount
  calc _ ≤ (A ×ˢ A ×ˢ A).card := Finset.card_filter_le _ _
    _ = _ := by simp [Finset.card_product]; ring

/-- **Linear phases do not change the `U²` sum.** -/
theorem quadSum_twist (A : Finset G) (f : G → ℂ) (φ : G →+ ℝ) :
    quadSum A (fun x => f x * eC (φ x)) = quadSum A f := by
  unfold quadSum
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun z _ => ?_
  split_ifs with h
  · rw [map_mul, map_mul, conj_eC, conj_eC]
    have e : eC (φ x) * eC (-φ y) * eC (-φ z) * eC (φ (y + z - x)) = 1 := by
      rw [← eC_add, ← eC_add, ← eC_add, map_sub, map_add]
      have : φ x + -φ y + -φ z + (φ y + φ z - φ x) = 0 := by ring
      rw [this, eC_zero]
    linear_combination (f x * conj (f y) * conj (f z) * f (y + z - x)) * e
  · rfl

/-- **`U²` controls every linear phase.** For `φ : G → ℝ` additive:
`‖Σ_{x∈A} f(x) e(φ(x))‖⁴ ≤ #(A+A) · Re quadSum(f)`. -/
theorem norm_sum_twist_pow_four_le_quadSum (A : Finset G) (f : G → ℂ) (φ : G →+ ℝ) :
    ‖∑ x ∈ A, f x * eC (φ x)‖ ^ 4 ≤ (sumset A).card * (quadSum A f).re := by
  set g : G → ℂ := fun x => f x * eC (φ x)
  rw [← quadSum_twist A f φ, quadSum_re_eq]
  have h1 : ‖∑ x ∈ A, g x‖ ^ 4 = ‖∑ s ∈ sumset A, repf A g s‖ ^ 2 := by
    rw [sum_repf, norm_pow]; ring
  rw [h1]
  calc ‖∑ s ∈ sumset A, repf A g s‖ ^ 2 ≤ (∑ s ∈ sumset A, ‖repf A g s‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ _ := sq_sum_le_card_mul_sum_sq

/-- **`U²` → linear-phase bound, in Kai's normalisation.**
`‖Σ_{x∈A} f(x) e(φ(x))‖⁴ ≤ #(A+A) · #quads(A) · ‖f‖⁴_{U²(A)}`. -/
theorem norm_sum_twist_pow_four_le (A : Finset G) (f : G → ℂ) (φ : G →+ ℝ) :
    ‖∑ x ∈ A, f x * eC (φ x)‖ ^ 4 ≤
      (sumset A).card * (quadCount A * gowersU2 A f ^ 4) := by
  refine (norm_sum_twist_pow_four_le_quadSum A f φ).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases Nat.eq_zero_or_pos (quadCount A) with h0 | hpos
  · -- no quadruples: then `A` is empty (`(x,x,x)` is a quadruple), so the sum vanishes
    have hA : A = ∅ := by
      by_contra hne
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 hne
      have : (x, x, x) ∈ (A ×ˢ A ×ˢ A).filter fun p => p.2.1 + p.2.2 - p.1 ∈ A := by
        simp only [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hx, hx, hx⟩, by simpa using hx⟩
      unfold quadCount at h0
      rw [Finset.card_eq_zero] at h0
      rw [h0] at this; simp at this
    subst hA; simp only [quadSum, Finset.sum_empty, Complex.zero_re]; positivity
  · have hq : (0 : ℝ) < quadCount A := by exact_mod_cast hpos
    unfold gowersU2
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg (quadSum_re_nonneg A f) hq.le)]
    norm_num
    rw [mul_div_cancel₀ _ hq.ne']

end U2

section Congruence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma card_grid (M : ℕ) : (grid ι M).card = M ^ Fintype.card ι := by
  simp [grid, Fintype.card_piFinset]

/-- **A congruence class costs nothing against a uniform phase bound.** If every twist
`Σ_{x∈B} F(x) e(⟨ξ, x⟩/M)` (`ξ` on the grid mod `M`) is at most `E`, then so is the sum over the
class `x ≡ r (mod M)`. With `ph M ξ x + ⟨θ, x⟩` this turns a class sum into twisted full sums. -/
theorem norm_sum_congr_le (M : ℕ) (hM : 0 < M) (B : Finset (ι → ℤ)) (F : (ι → ℤ) → ℂ)
    (r : ι → ℤ) (E : ℝ) (hE : ∀ ξ ∈ grid ι M, ‖∑ x ∈ B, F x * eC (ph M ξ x)‖ ≤ E) :
    ‖∑ x ∈ B.filter (fun x => ∀ i, (M : ℤ) ∣ x i - r i), F x‖ ≤ E := by
  have hMn : (0 : ℝ) < (M : ℝ) ^ Fintype.card ι := by positivity
  have key : (∑ x ∈ B.filter (fun x => ∀ i, (M : ℤ) ∣ x i - r i), F x) =
      ((M : ℂ) ^ Fintype.card ι)⁻¹ *
        ∑ ξ ∈ grid ι M, eC (-ph M ξ r) * ∑ x ∈ B, F x * eC (ph M ξ x) := by
    rw [Finset.sum_filter]
    have h1 : ∀ x : ι → ℤ, (if ∀ i, (M : ℤ) ∣ x i - r i then F x else 0) =
        ((M : ℂ) ^ Fintype.card ι)⁻¹ * ∑ ξ ∈ grid ι M, eC (-ph M ξ r) * (F x * eC (ph M ξ x)) := by
      intro x
      have ho := orthN M hM (x - r)
      have h2 : ∀ ξ ∈ grid ι M, eC (-ph M ξ r) * (F x * eC (ph M ξ x)) =
          F x * eC (ph M ξ (x - r)) := by
        intro ξ _
        rw [ph_sub, sub_eq_add_neg, eC_add]; ring
      rw [Finset.sum_congr rfl h2, ← Finset.mul_sum, ho]
      have hM0 : ((M : ℂ) ^ Fintype.card ι) ≠ 0 := by
        have : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
        exact pow_ne_zero _ this
      simp only [Pi.sub_apply]
      split_ifs with h
      · field_simp
      · simp
    simp_rw [h1, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [Finset.mul_sum]
  rw [key, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  calc ((M : ℝ) ^ Fintype.card ι)⁻¹ *
        ‖∑ ξ ∈ grid ι M, eC (-ph M ξ r) * ∑ x ∈ B, F x * eC (ph M ξ x)‖
      ≤ ((M : ℝ) ^ Fintype.card ι)⁻¹ * ∑ ξ ∈ grid ι M, E := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ξ hξ => ?_)
        rw [norm_mul, norm_eC, one_mul]; exact hE ξ hξ
    _ = E := by
        rw [Finset.sum_const, card_grid, nsmul_eq_mul]; push_cast
        field_simp

end Congruence

/-! ## Kai's objects (arXiv 2306.16983) and Corollary 9.2 with `s = 1` -/

section Kai

variable {K : Type*} [Field K] [NumberField K]

/-- Kai §5: the von Mangoldt function on nonzero ideals, `Λ_K(𝔠) = log N𝔭` if `𝔠 = 𝔭^m`
(`𝔭` a nonzero prime, `m ≥ 1`), else `0`; `Λ_K((0)) = 0`. -/
noncomputable def vonMangoldtK (c : Ideal (𝓞 K)) : ℝ :=
  open Classical in
  if h : ∃ p : Ideal (𝓞 K), p.IsPrime ∧ p ≠ ⊥ ∧ ∃ m : ℕ, 1 ≤ m ∧ c = p ^ m then
    Real.log (Ideal.absNorm h.choose) else 0

/-- Kai §5: `Λ^a_K(x) = Λ_K(x a⁻¹)` for `x ∈ a` (here `a` integral, so `x a⁻¹` is the integral
ideal `J` with `(x) = a J`). -/
noncomputable def vonMangoldtA (a : Ideal (𝓞 K)) (x : 𝓞 K) : ℝ :=
  open Classical in
  if h : ∃ J : Ideal (𝓞 K), Ideal.span {x} = a * J then vonMangoldtK h.choose else 0

/-- Kai §1.2.2: `P(Q) = ∏_{0 < p < Q} p`. -/
noncomputable def primorialLt (Q : ℝ) : ℕ :=
  ∏ p ∈ (Finset.range ⌈Q⌉₊).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < Q), p

/-- Kai Definition 5.1: the Cramér model on `a`,
`Λ^a_{Cramér,Q}(x) = (res_{s=1} ζ_K)⁻¹ · P(Q)^n / φ_K(P(Q))` if `x 𝓞_K + P(Q) a = a`, else `0`. -/
noncomputable def cramerA (Q : ℝ) (a : Ideal (𝓞 K)) (x : 𝓞 K) : ℝ :=
  open Classical in
  if Ideal.span {x} ⊔ Ideal.span {((primorialLt Q : ℕ) : 𝓞 K)} * a = a then
    (dedekindZeta_residue K)⁻¹ * ((primorialLt Q : ℝ) ^ finrank ℚ K /
      (phiK (Ideal.span {((primorialLt Q : ℕ) : 𝓞 K)}) : ℝ))
  else 0

/-- Kai §3: the canonical norm `‖x‖_can = max_σ |σ(x)|` over the embeddings `σ : K → ℂ`. -/
noncomputable def canNorm (x : K) : ℝ := ⨆ σ : K →+* ℂ, ‖σ x‖

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The `ℓ^∞` norm attached to a `ℤ`-basis `β` of `a`. -/
noncomputable def basisSupNorm {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (x : a) : ℝ :=
  ⨆ i, |(β.repr x i : ℝ)|

/-- Kai Definition 3.2 / (3.1): `β` is norm-length compatible with coefficient `CK`:
`CK⁻¹ N(a)^{1/n} ‖x‖_β ≤ ‖x‖_can ≤ CK N(a)^{1/n} ‖x‖_β` on `a`. -/
def NormLengthCompatible (CK : ℝ) {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) : Prop :=
  ∀ x : a,
    CK⁻¹ * (Ideal.absNorm a : ℝ) ^ ((1 : ℝ) / finrank ℚ K) * basisSupNorm β x ≤
        canNorm ((x : 𝓞 K) : K) ∧
      canNorm ((x : 𝓞 K) : K) ≤
        CK * (Ideal.absNorm a : ℝ) ^ ((1 : ℝ) / finrank ℚ K) * basisSupNorm β x

open Classical in
/-- Kai §1.2.4: the cube `[±N]^n_a = a ∩ [−N, N]^n` in `β`-coordinates, as a subset of `𝓞 K`. -/
noncomputable def cubeA {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (N : ℝ) : Finset (𝓞 K) :=
  (Fintype.piFinset fun _ : ι => Finset.Icc (-⌊N⌋) ⌊N⌋).image
    fun v => ((β.equivFun.symm v : a) : 𝓞 K)

/-- The function of Kai Corollary 9.2: `1_Ω · (Λ^a_K − Λ^a_{Cramér,Q})`, where
`Ω = {x ∈ a : β-coordinates of x ∈ S}`. -/
noncomputable def kaiDiff (Q : ℝ) {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (S : Set (ι → ℝ))
    (x : 𝓞 K) : ℂ :=
  open Classical in
  if h : x ∈ a then
    (if (fun i => (β.repr ⟨x, h⟩ i : ℝ)) ∈ S then
      ((vonMangoldtA a x - cramerA Q a x : ℝ) : ℂ) else 0)
  else 0

end Kai

open Classical in
/-- **Kai, Corollary 9.2, with `s = 1`** (W. Kai, *Linear patterns of prime elements in number
fields*, arXiv 2306.16983v5, §9, p. 37: "Under the same setting as in Theorem 9.1, for any positive
numbers `N ≫_{s,K} 1`, `A > 1` and convex set `Ω ⊆ [±N]^n_a`, we have
`‖1_Ω · (Λ^a_K − Λ^a_{Cramér,Q})‖_{U^{s+1}([±N]^n_a)} ≪_A (log N)^{−A}`"; proof: Theorem 9.1 +
Proposition 7.2). The setting of Theorem 9.1: `a` a nonzero fractional ideal with a norm-length
compatible basis (Def. 3.2), `exp((log N)^{1/100}) < Q < exp((log N)^{1/3})` (§1.2.2).

Objects, all as in Kai: `Λ^a_K` = `vonMangoldtA` (§5), `Λ^a_{Cramér,Q}` = `cramerA` (Def. 5.1),
`‖·‖_{U²(A)}` = `gowersU2` (Def. 2.1, subset version), `[±N]^n_a` = `cubeA` (§1.2.4), norm-length
compatibility = `NormLengthCompatible` (Def. 3.2, (3.1)), `‖·‖_can` = `canNorm` (§3).
`Ω = a ∩ S` with `S ⊆ [−N, N]^n` convex in `a ⊗ ℝ` (coordinates).

Specialisations, each implied by Kai's statement:
* `a` integral. Kai allows fractional `a`; every fractional ideal is `y⁻¹ a'` with `a'` integral
  and `Λ^{y a}(y x) = Λ^a(x)`, so this loses nothing, but it is the weaker Prop as written.
* `C, N₀` may depend on `a`, `β` and `CK` (Kai: on `s, K` and the fixed `CK` only).
* `CK > 1` is arbitrary. Kai fixes one `CK` from Prop. 3.1; for a smaller coefficient the class
  of bases shrinks, and Prop. 3.1 and the whole paper go through for any larger fixed one.
No Siegel character appears: Corollary 9.2 is the Cramér-model form. -/
def KaiCor92U2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (CK : ℝ), 1 < CK → ∀ (a : Ideal (𝓞 K)), a ≠ ⊥ → ∀ (β : Basis ι ℤ a),
    NormLengthCompatible CK β → ∀ A : ℝ, 1 < A → ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ Q : ℝ,
      Real.exp (Real.log N ^ ((1 : ℝ) / 100)) < Q → Q < Real.exp (Real.log N ^ ((1 : ℝ) / 3)) →
      ∀ S : Set (ι → ℝ), Convex ℝ S → S ⊆ {v | ∀ i, |v i| ≤ N} →
        gowersU2 (cubeA β N) (kaiDiff Q β S) ≤ C * Real.log N ^ (-A)

/-! ## The `U²` → linear-phase bound on Kai's cube -/

section Cube

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma card_Icc_neg (k : ℤ) (hk : 0 ≤ k) : ((Finset.Icc (-k) k).card : ℝ) = 2 * k + 1 := by
  rw [Int.card_Icc]
  have : k + 1 - -k = 2 * k + 1 := by ring
  rw [this]
  have h2 : (((2 * k + 1).toNat : ℕ) : ℝ) = ((2 * k + 1 : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ 2 * k + 1 by omega)
  rw [h2]; push_cast; ring

lemma card_piFinset_Icc (k : ℤ) (hk : 0 ≤ k) :
    ((Fintype.piFinset fun _ : ι => Finset.Icc (-k) k).card : ℝ) = (2 * k + 1) ^ Fintype.card ι := by
  rw [Fintype.card_piFinset]; push_cast
  rw [Finset.prod_congr rfl fun _ _ => card_Icc_neg k hk, Finset.prod_const, Finset.card_univ]

open Classical

lemma sumset_cubeA_subset {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (N : ℝ) :
    sumset (cubeA β N) ⊆ (Fintype.piFinset fun _ : ι => Finset.Icc (-(2 * ⌊N⌋)) (2 * ⌊N⌋)).image
      fun v => ((β.equivFun.symm v : a) : 𝓞 K) := by
  intro s hs
  unfold sumset cubeA at hs
  simp only [Finset.mem_image, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc,
    Prod.exists] at hs
  obtain ⟨x, y, ⟨⟨v, hv, rfl⟩, ⟨w, hw, rfl⟩⟩, rfl⟩ := hs
  simp only [Finset.mem_image, Fintype.mem_piFinset, Finset.mem_Icc]
  refine ⟨v + w, fun i => ⟨by simp only [Pi.add_apply]; linarith [(hv i).1, (hw i).1],
    by simp only [Pi.add_apply]; linarith [(hv i).2, (hw i).2]⟩, ?_⟩
  rw [map_add]; rfl

lemma card_sumset_cubeA_le {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (N : ℝ) (hN : 0 ≤ N) :
    ((sumset (cubeA β N)).card : ℝ) ≤ (4 * N + 1) ^ Fintype.card ι := by
  have hk : 0 ≤ ⌊N⌋ := Int.floor_nonneg.2 hN
  calc ((sumset (cubeA β N)).card : ℝ)
      ≤ ((Fintype.piFinset fun _ : ι => Finset.Icc (-(2 * ⌊N⌋)) (2 * ⌊N⌋)).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card (sumset_cubeA_subset β N)).trans Finset.card_image_le
    _ = (2 * ((2 * ⌊N⌋ : ℤ) : ℝ) + 1) ^ Fintype.card ι := card_piFinset_Icc _ (by omega)
    _ ≤ _ := by
        apply pow_le_pow_left₀ (by positivity)
        have := Int.floor_le N
        push_cast; linarith

lemma card_cubeA_le {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (N : ℝ) (hN : 0 ≤ N) :
    ((cubeA β N).card : ℝ) ≤ (2 * N + 1) ^ Fintype.card ι := by
  have hk : 0 ≤ ⌊N⌋ := Int.floor_nonneg.2 hN
  calc ((cubeA β N).card : ℝ)
      ≤ ((Fintype.piFinset fun _ : ι => Finset.Icc (-⌊N⌋) ⌊N⌋).card : ℝ) := by
        exact_mod_cast Finset.card_image_le
    _ = (2 * (⌊N⌋ : ℝ) + 1) ^ Fintype.card ι := card_piFinset_Icc _ hk
    _ ≤ _ := by
        apply pow_le_pow_left₀ (by positivity)
        have := Int.floor_le N
        linarith

/-- **`U²([±N]^n_a)` controls every linear phase on Kai's cube**:
`‖Σ_{x ∈ [±N]^n_a} f(x) e(φ(x))‖⁴ ≤ (4N+1)^n (2N+1)^{3n} ‖f‖⁴_{U²([±N]^n_a)}`. With
`KaiCor92U2` this gives `‖Σ 1_Ω (Λ^a − Λ^a_{Cramér,Q})(x) e(φ(x))‖ ≪_A N^n (log N)^{−A}`
uniformly in the additive phase `φ`. -/
theorem norm_cubeA_twist_pow_four_le {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (N : ℝ) (hN : 0 ≤ N)
    (f : 𝓞 K → ℂ) (φ : 𝓞 K →+ ℝ) :
    ‖∑ x ∈ cubeA β N, f x * eC (φ x)‖ ^ 4 ≤
      (4 * N + 1) ^ Fintype.card ι * (2 * N + 1) ^ (3 * Fintype.card ι) *
        gowersU2 (cubeA β N) f ^ 4 := by
  refine (norm_sum_twist_pow_four_le _ f φ).trans ?_
  have hq : (quadCount (cubeA β N) : ℝ) ≤ (2 * N + 1) ^ (3 * Fintype.card ι) := by
    calc (quadCount (cubeA β N) : ℝ) ≤ ((cubeA β N).card : ℝ) ^ 3 := by
          exact_mod_cast quadCount_le _
      _ ≤ ((2 * N + 1) ^ Fintype.card ι) ^ 3 :=
          pow_le_pow_left₀ (by positivity) (card_cubeA_le β N hN) 3
      _ = _ := by rw [← pow_mul, mul_comm (Fintype.card ι) 3]
  have hU : 0 ≤ gowersU2 (cubeA β N) f ^ 4 := by positivity
  rw [mul_assoc]
  exact mul_le_mul (card_sumset_cubeA_le β N hN) (mul_le_mul_of_nonneg_right hq hU)
    (by positivity) (by positivity)

end Cube

end ManinKP.PrimeAP3
