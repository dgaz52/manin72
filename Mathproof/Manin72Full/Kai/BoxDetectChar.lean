module

public import Mathproof.Manin72Full.Kai.BoxDetectInterface
public import Mathproof.Manin72Full.Kai.Pointwise

@[expose] public section

/-! # K4-2: basic facts about the Hecke interface objects, and unit folding

* `InfType.eval_mul`, `InfType.norm_eval`: `λ_T` is a unitary character of `K^×`.
* `idealVal_eq_of_span`: for unit-twisted `ψ`, `ψ(J) = ψ(x)` for every generator `x` of `aJ`
  (independent of the choice in `idealVal`).
* `sum_vonMangoldtA_fold`: the unit-folding identity
  `Σ_{x ∈ P} Λ^a(x) f(x) = Σ_J Λ_K(J) Σ_{x ∈ P, (x) = aJ} f(x)` for a finite set `P ⊆ a ∖ 0`.
-/

namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField Module Finset NumberField.InfinitePlace

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma eval_factor_mul (k : ℤ) (t : ℝ) (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b / (‖a * b‖ : ℂ)) ^ k * Complex.exp (Complex.I * ((t * Real.log ‖a * b‖ : ℝ) : ℂ)) =
      ((a / (‖a‖ : ℂ)) ^ k * Complex.exp (Complex.I * ((t * Real.log ‖a‖ : ℝ) : ℂ))) *
      ((b / (‖b‖ : ℂ)) ^ k * Complex.exp (Complex.I * ((t * Real.log ‖b‖ : ℝ) : ℂ))) := by
  have ha' : (‖a‖ : ℝ) ≠ 0 := norm_ne_zero_iff.2 ha
  have hb' : (‖b‖ : ℝ) ≠ 0 := norm_ne_zero_iff.2 hb
  rw [norm_mul, Real.log_mul ha' hb']
  have e1 : a * b / ((‖a‖ * ‖b‖ : ℝ) : ℂ) = (a / (‖a‖ : ℂ)) * (b / (‖b‖ : ℂ)) := by
    push_cast; field_simp
  rw [e1, mul_zpow]
  have e2 : Complex.I * ((t * (Real.log ‖a‖ + Real.log ‖b‖) : ℝ) : ℂ) =
      Complex.I * ((t * Real.log ‖a‖ : ℝ) : ℂ) + Complex.I * ((t * Real.log ‖b‖ : ℝ) : ℂ) := by
    push_cast; ring
  rw [e2, Complex.exp_add]; ring

/-- `λ_T` is multiplicative on `K^×`. -/
theorem InfType.eval_mul (T : InfType K) (x y : K) (hx : x ≠ 0) (hy : y ≠ 0) :
    T.eval (x * y) = T.eval x * T.eval y := by
  unfold InfType.eval
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [map_mul]
  exact eval_factor_mul _ _ _ _ ((map_ne_zero _).2 hx) ((map_ne_zero _).2 hy)

/-- `|λ_T(x)| = 1` on `K^×`. -/
theorem InfType.norm_eval (T : InfType K) (x : K) (hx : x ≠ 0) : ‖T.eval x‖ = 1 := by
  unfold InfType.eval
  rw [norm_prod]
  refine Finset.prod_eq_one fun w _ => ?_
  have h0 : w.embedding x ≠ 0 := (map_ne_zero _).2 hx
  have hn : ‖w.embedding x / (‖w.embedding x‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm, div_self (norm_ne_zero_iff.2 h0)]
  rw [norm_mul, norm_zpow, hn, one_zpow, one_mul, Complex.norm_exp_I_mul_ofReal]

/-- For unit-twisted `ψ`, `ψ(J)` is `ψ(x)` for any generator `x` of `aJ`. -/
theorem idealVal_eq_of_span {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (Φ : (ι → ℤ) → ℂ)
    (T : InfType K) (hU : UnitTwisted β Φ T) (J : Ideal (𝓞 K)) (x : 𝓞 K) (hx0 : x ≠ 0)
    (hx : Ideal.span {x} = a * J) : idealVal β Φ T J = heckeVal β Φ T x := by
  have hP : (a * J).IsPrincipal := ⟨⟨x, hx.symm⟩⟩
  unfold idealVal
  rw [dif_pos hP]
  have hgspan := @Submodule.IsPrincipal.span_singleton_generator _ _ _ _ _ (a * J) hP
  obtain ⟨u, hu⟩ : Associated x (@Submodule.IsPrincipal.generator _ _ _ _ _ (a * J) hP) := by
    rw [← Ideal.span_singleton_eq_span_singleton]; exact hx.trans hgspan.symm
  have hxa : x ∈ a := by
    have h1 : x ∈ a * J := hx ▸ Ideal.mem_span_singleton_self x
    exact Ideal.mul_le_left (I := a) (J := J) h1
  rw [← hu, mul_comm]
  exact hU u x hxa hx0

/-- The ideal `J` with `(x) = aJ` (`⊥` if none). -/
noncomputable def idealOf (a : Ideal (𝓞 K)) (x : 𝓞 K) : Ideal (𝓞 K) :=
  open Classical in
  if h : ∃ J : Ideal (𝓞 K), Ideal.span {x} = a * J then h.choose else ⊥

lemma vonMangoldtK_bot : vonMangoldtK (⊥ : Ideal (𝓞 K)) = 0 := by
  unfold vonMangoldtK
  rw [dif_neg]
  rintro ⟨p, _, hp0, m, hm, hpm⟩
  have : p ^ m ≠ ⊥ := pow_ne_zero _ hp0
  exact this hpm.symm

lemma vonMangoldtA_eq (a : Ideal (𝓞 K)) (x : 𝓞 K) :
    vonMangoldtA a x = vonMangoldtK (idealOf a x) := by
  unfold vonMangoldtA idealOf
  split_ifs with h
  · rfl
  · exact vonMangoldtK_bot.symm

lemma span_eq_idealOf {a : Ideal (𝓞 K)} {x : 𝓞 K} {J : Ideal (𝓞 K)}
    (hx : Ideal.span {x} = a * J) : Ideal.span {x} = a * idealOf a x := by
  have h : ∃ J : Ideal (𝓞 K), Ideal.span {x} = a * J := ⟨J, hx⟩
  unfold idealOf; rw [dif_pos h]; exact h.choose_spec

lemma idealOf_eq {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) {x : 𝓞 K} {J : Ideal (𝓞 K)}
    (hx : Ideal.span {x} = a * J) : idealOf a x = J := by
  have h1 := span_eq_idealOf hx
  rw [hx] at h1
  exact (mul_left_cancel₀ ha h1).symm

/-- **Unit folding.** For a finite `P ⊆ a` of nonzero elements,
`Σ_{x∈P} Λ^a(x) f(x) = Σ_{J} Λ_K(J) Σ_{x∈P, (x) = aJ} f(x)`, `J` over `idealOf a '' P`. -/
theorem sum_vonMangoldtA_fold {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (P : Finset (𝓞 K))
    (hP : ∀ x ∈ P, ∃ J : Ideal (𝓞 K), Ideal.span {x} = a * J) (f : 𝓞 K → ℂ) :
    ∑ x ∈ P, (vonMangoldtA a x : ℂ) * f x =
      ∑ J ∈ P.image (idealOf a), (vonMangoldtK J : ℂ) *
        ∑ x ∈ P.filter (fun x => Ideal.span {x} = a * J), f x := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := idealOf a) (t := P.image (idealOf a))
    (fun x hx => Finset.mem_image_of_mem _ hx)]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Finset.mul_sum]
  have hfil : P.filter (fun x => idealOf a x = J) = P.filter (fun x => Ideal.span {x} = a * J) := by
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hx, rfl⟩
      obtain ⟨J', hJ'⟩ := hP x hx
      exact ⟨hx, span_eq_idealOf hJ'⟩
    · rintro ⟨hx, h⟩
      exact ⟨hx, idealOf_eq ha h⟩
  rw [← hfil]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [vonMangoldtA_eq, (Finset.mem_filter.1 hx).2]

end ManinKP.Kai
