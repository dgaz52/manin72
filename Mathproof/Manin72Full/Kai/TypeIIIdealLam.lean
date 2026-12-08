module

public import Mathproof.Manin72Full.Kai.TypeIIIdealBlock

@[expose] public section

/-! # F2-2 (KaiCor92U2 campaign): Vaughan's decomposition of `Σ_v Λ^a(v) e(⟨θ, v⟩)`

The hypotheses of `typeII_vaughan_swap` are discharged for `Λ^a_K` (`lam`, Kai/Interface) and
K3's `vaughan_identity_ideal`.

* `quoI β v`: the ideal `J` with `(pt β v) = a J`; `span_pt_eq`, `lam_eq`, `lam_of_pt_eq_zero`.
* `vaughanRest U V 𝔠`: the three non-bilinear terms of Vaughan's identity,
  `Λ_{≤V}(𝔠) + Σ_{𝔡|𝔠} μ_{≤U}(𝔡)(log N𝔠 − log N𝔡) − Σ_{𝔡𝔢|𝔠} μ_{≤U}(𝔡) Λ_{≤V}(𝔢)`.
* `lam_sum_vaughan`: there is `C ≥ 1` (depending on `β`) such that for every box radius `R ≥ 0`,
  every `S`, `U`, `V`, `θ` and every `X ≥ C R^n`,
  `Σ_{v ∈ S ∩ [−R,R]^ι} Λ^a(v) e(⟨θ,v⟩)
     = Σ_{v ≠ 0} vaughanRest U V (J v) e(⟨θ,v⟩)
       + Σ_{𝔪, 𝔢 ∈ I_X} (Σ_{𝔡|𝔪} μ_{>U}(𝔡)) Λ_{>V}(𝔢) Σ_{v : (pt β v) = a𝔪𝔢} e(⟨θ,v⟩)`.
* `typeII_coeff_A_le`, `typeII_coeff_A_eq_zero`, `typeII_coeff_B_eq_zero`, `typeII_coeff_B_le`:
  the coefficients of the bilinear term: `|A(𝔪)| ≤ τ_K(𝔪)`, `A(𝔪) = 0` for `N𝔪 ≤ U`,
  `B(𝔢) = 0` for `N𝔢 ≤ V`, `0 ≤ B(𝔢) ≤ log N𝔢`.
* `lam_sum_vaughan_restricted`: the same decomposition with the bilinear term restricted to
  `U < N𝔪`, `V < N𝔢`.
-/

set_option linter.unusedSectionVars false

namespace ManinKP.Kai.TypeII

open ManinKP.PrimeAP3 NumberField Module Finset

open scoped Classical

variable {K : Type*} [Field K] [NumberField K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma exists_span_pt_eq {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (v : ι → ℤ) :
    ∃ J : Ideal (𝓞 K), Ideal.span {pt β v} = a * J :=
  Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem a).mpr (pt_mem β v))

/-- The ideal `J` with `(pt β v) = a J`. -/
noncomputable def quoI {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (v : ι → ℤ) : Ideal (𝓞 K) :=
  (exists_span_pt_eq β v).choose

lemma span_pt_eq {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (v : ι → ℤ) :
    Ideal.span {pt β v} = a * quoI β v :=
  (exists_span_pt_eq β v).choose_spec

lemma lam_eq_of_span {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) (v : ι → ℤ)
    {J : Ideal (𝓞 K)} (h : Ideal.span {pt β v} = a * J) : lam β v = vonMangoldtK J := by
  have hex : ∃ J : Ideal (𝓞 K), Ideal.span {pt β v} = a * J := ⟨J, h⟩
  unfold lam vonMangoldtA
  rw [dif_pos hex]
  congr 1
  exact mul_left_cancel₀ (show a ≠ 0 from ha) (hex.choose_spec.symm.trans h)

lemma lam_eq {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) (v : ι → ℤ) :
    lam β v = vonMangoldtK (quoI β v) :=
  lam_eq_of_span ha β v (span_pt_eq β v)

lemma vonMangoldtK_bot' : vonMangoldtK (⊥ : Ideal (𝓞 K)) = 0 := by
  unfold vonMangoldtK
  rw [dif_neg]
  rintro ⟨p, _, hp0, m, hm, hpm⟩
  have : p ^ m ≠ ⊥ := pow_ne_zero _ hp0
  exact this hpm.symm

lemma lam_of_pt_eq_zero {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) {v : ι → ℤ}
    (h : pt β v = 0) : lam β v = 0 := by
  have hs : Ideal.span {pt β v} = a * ⊥ := by
    rw [h, Ideal.mul_bot, Ideal.span_singleton_eq_bot]
  rw [lam_eq_of_span ha β v hs, vonMangoldtK_bot']

lemma quoI_ne_bot {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) {v : ι → ℤ} (h : pt β v ≠ 0) :
    quoI β v ≠ ⊥ := by
  intro h0
  have h1 := span_pt_eq β v
  rw [h0, Ideal.mul_bot, Ideal.span_singleton_eq_bot] at h1
  exact h h1

/-- The three non-bilinear terms of Vaughan's identity. -/
noncomputable def vaughanRest (U V : ℝ) (c : Ideal (𝓞 K)) : ℝ :=
  truncLe V vonMangoldtK c
    + ∑ d ∈ idealDivs c, truncLe U mobiusK d *
        (Real.log (Ideal.absNorm c) - Real.log (Ideal.absNorm d))
    - conv3 c (truncLe U mobiusK) (truncLe V vonMangoldtK)

/-- **Vaughan's decomposition of the exponential sum over prime elements.** -/
theorem lam_sum_vaughan {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ R : ℤ, 0 ≤ R → ∀ (S : Set (ι → ℝ)) (U V X : ℝ),
      C * (R : ℝ) ^ finrank ℚ K ≤ X → ∀ θ : ι → ℝ,
      ∑ v ∈ latticeIn S R, (lam β v : ℂ) * eK (ph θ v) =
        ∑ v ∈ (latticeIn S R).filter (fun v => pt β v ≠ 0),
            ((vaughanRest U V (quoI β v) : ℝ) : ℂ) * eK (ph θ v)
          + ∑ 𝔪 ∈ idealsNormLe K X, ∑ 𝔢 ∈ idealsNormLe K X,
              ((∑ d ∈ idealDivs 𝔪, truncGt U mobiusK d : ℝ) : ℂ) *
                ((truncGt V vonMangoldtK 𝔢 : ℝ) : ℂ) *
              ∑ v ∈ (latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢),
                eK (ph θ v) := by
  obtain ⟨C, hC, hnorm⟩ := exists_absNorm_pt_le β
  refine ⟨C, hC, fun R hR S U V X hXle θ => ?_⟩
  have hRr : (0 : ℝ) ≤ R := by exact_mod_cast hR
  have hX0 : 0 ≤ X := (mul_nonneg (by linarith) (pow_nonneg hRr _)).trans hXle
  have hJ : ∀ v ∈ latticeIn S R, pt β v ≠ 0 → Ideal.span {pt β v} = a * quoI β v :=
    fun v _ _ => span_pt_eq β v
  have hX : ∀ v ∈ latticeIn S R, pt β v ≠ 0 → (Ideal.absNorm (quoI β v) : ℝ) ≤ X := by
    intro v hv hv0
    have hs : Ideal.span {pt β v} ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]; exact hv0
    calc (Ideal.absNorm (quoI β v) : ℝ) ≤ Ideal.absNorm (Ideal.span {pt β v}) :=
          absNorm_le_of_dvd hs ⟨a, by rw [span_pt_eq β v, mul_comm]⟩
      _ ≤ C * (R : ℝ) ^ finrank ℚ K :=
          hnorm R hR v (mem_boxZ.mpr (mem_latticeIn.mp hv).1)
      _ ≤ X := hXle
  have hsw := typeII_vaughan_swap ha β S R (quoI β) hJ hX0 hX (truncGt U mobiusK)
    (truncGt V vonMangoldtK) θ
  have h0 : ∑ v ∈ latticeIn S R, (lam β v : ℂ) * eK (ph θ v) =
      ∑ v ∈ (latticeIn S R).filter (fun v => pt β v ≠ 0), (lam β v : ℂ) * eK (ph θ v) := by
    symm
    refine sum_filter_of_ne fun v _ hne h0 => hne ?_
    rw [lam_of_pt_eq_zero ha β h0]; simp
  rw [← hsw, ← sum_add_distrib, h0]
  refine sum_congr rfl fun v hv => ?_
  have hv0 := (mem_filter.mp hv).2
  have hl : lam β v = vaughanRest U V (quoI β v) +
      conv3 (quoI β v) (truncGt U mobiusK) (truncGt V vonMangoldtK) := by
    rw [lam_eq ha]
    unfold vaughanRest
    exact vaughan_identity_ideal (quoI β v) (quoI_ne_bot β hv0) U V
  rw [hl, Complex.ofReal_add, add_mul]

/-! ## The coefficients of the bilinear term -/

lemma typeII_coeff_A_le (U : ℝ) {𝔪 : Ideal (𝓞 K)} (h𝔪 : 𝔪 ≠ ⊥) :
    ‖((∑ d ∈ idealDivs 𝔪, truncGt U mobiusK d : ℝ) : ℂ)‖ ≤ tauK 𝔪 := by
  exact norm_divisorSum_truncGt_mobiusK_le U 𝔪

lemma typeII_coeff_A_eq_zero {U : ℝ} {𝔪 : Ideal (𝓞 K)} (h𝔪 : 𝔪 ≠ ⊥)
    (h : (Ideal.absNorm 𝔪 : ℝ) ≤ U) :
    ((∑ d ∈ idealDivs 𝔪, truncGt U mobiusK d : ℝ) : ℂ) = 0 := by
  rw [divisorSum_truncGt_eq_zero h𝔪 h, Complex.ofReal_zero]

lemma typeII_coeff_B_eq_zero {V : ℝ} {𝔢 : Ideal (𝓞 K)} (h : (Ideal.absNorm 𝔢 : ℝ) ≤ V) :
    truncGt V vonMangoldtK 𝔢 = 0 := by
  unfold truncGt
  rw [if_neg (not_lt.mpr h)]

lemma typeII_coeff_B_nonneg (V : ℝ) (𝔢 : Ideal (𝓞 K)) : 0 ≤ truncGt V vonMangoldtK 𝔢 := by
  unfold truncGt
  split_ifs
  · exact vonMangoldtK_nonneg 𝔢
  · exact le_rfl

lemma typeII_coeff_B_le (V : ℝ) (𝔢 : Ideal (𝓞 K)) :
    truncGt V vonMangoldtK 𝔢 ≤ vonMangoldtK 𝔢 := by
  unfold truncGt
  split_ifs
  · exact le_rfl
  · exact vonMangoldtK_nonneg 𝔢

/-- **Vaughan's decomposition, bilinear term restricted to `U < N𝔪`, `V < N𝔢`.** -/
theorem lam_sum_vaughan_restricted {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ R : ℤ, 0 ≤ R → ∀ (S : Set (ι → ℝ)) (U V X : ℝ),
      C * (R : ℝ) ^ finrank ℚ K ≤ X → ∀ θ : ι → ℝ,
      ∑ v ∈ latticeIn S R, (lam β v : ℂ) * eK (ph θ v) =
        ∑ v ∈ (latticeIn S R).filter (fun v => pt β v ≠ 0),
            ((vaughanRest U V (quoI β v) : ℝ) : ℂ) * eK (ph θ v)
          + ∑ 𝔪 ∈ (idealsNormLe K X).filter (fun 𝔪 => U < (Ideal.absNorm 𝔪 : ℝ)),
              ∑ 𝔢 ∈ (idealsNormLe K X).filter (fun 𝔢 => V < (Ideal.absNorm 𝔢 : ℝ)),
              ((∑ d ∈ idealDivs 𝔪, truncGt U mobiusK d : ℝ) : ℂ) *
                ((truncGt V vonMangoldtK 𝔢 : ℝ) : ℂ) *
              ∑ v ∈ (latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢),
                eK (ph θ v) := by
  obtain ⟨C, hC, h⟩ := lam_sum_vaughan ha β
  refine ⟨C, hC, fun R hR S U V X hXle θ => ?_⟩
  have hRr : (0 : ℝ) ≤ R := by exact_mod_cast hR
  have hX0 : 0 ≤ X := (mul_nonneg (by linarith) (pow_nonneg hRr _)).trans hXle
  rw [h R hR S U V X hXle θ]
  congr 1
  symm
  rw [sum_filter]
  refine sum_congr rfl fun 𝔪 h𝔪 => ?_
  have h𝔪0 := ((mem_idealsNormLe hX0).mp h𝔪).1
  split_ifs with hU
  · rw [sum_filter]
    refine sum_congr rfl fun 𝔢 _ => ?_
    split_ifs with hV
    · rfl
    · rw [typeII_coeff_B_eq_zero (not_lt.mp hV), Complex.ofReal_zero, mul_zero, zero_mul]
  · symm
    refine sum_eq_zero fun 𝔢 _ => ?_
    rw [typeII_coeff_A_eq_zero h𝔪0 (not_lt.mp hU), zero_mul, zero_mul]

end ManinKP.Kai.TypeII
