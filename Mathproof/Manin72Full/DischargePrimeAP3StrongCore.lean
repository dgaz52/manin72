module

public import Mathproof.Manin72Full.DischargePrimeAP3T4Glue

@[expose] public section

/-! # Lane P4f-3: the strong circle-method core

`CircleMethodCoreStrong`: the core with explicit, pairwise distinct prime factors `P j` of
`x, y, x + 2y` (relative to `I j`) lying outside a prescribed finite set `T`.

* `circleMethodCoreStrong_of_kai : KaiCor92U2 → CramerTripleLower → CircleMethodCoreStrong`;
* `circleMethodCoreStrong_of_kai_count`: the same from the P4f-2 sieve count.

Same transference as `circleMethodCore_of_kai`; the bad pairs (`BadPair`) are counted by
`card_badPair_le` (`card_primePow_coord` + `card_fibre_span_le`) and absorbed into the
`N^{3n/2}` error. No sorry, no new axioms.
-/

namespace ManinKP.PrimeAP3

open NumberField Module Finset

section StrongHelpers

/-- Pair version of `tcount_le_bad`. -/
lemma tcount_le_badPair {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A₁ A₂ A₃ : Finset (ι → ℤ)) (f₁ f₂ f₃ : (ι → ℤ) → ℝ)
    (h : ∀ x ∈ A₁, ∀ y ∈ A₂, x + (2 : ℤ) • y ∈ A₃) (B : ℝ) (hB : 0 ≤ B)
    (hf₁ : ∀ x ∈ A₁, 0 ≤ f₁ x ∧ f₁ x ≤ B) (hf₂ : ∀ x ∈ A₂, 0 ≤ f₂ x ∧ f₂ x ≤ B)
    (hf₃ : ∀ x ∈ A₃, 0 ≤ f₃ x ∧ f₃ x ≤ B)
    (Bad : (ι → ℤ) × (ι → ℤ) → Prop) [DecidablePred Bad]
    (hbad : ∀ x ∈ A₁, ∀ y ∈ A₂, f₁ x * f₂ y * f₃ (x + (2 : ℤ) • y) ≠ 0 → Bad (x, y)) :
    tcount A₁ A₂ A₃ f₁ f₂ f₃ ≤ B ^ 3 * (((A₁ ×ˢ A₂).filter Bad).card : ℝ) := by
  rw [tcount_eq_double A₁ A₂ A₃ f₁ f₂ f₃ h, Finset.card_filter, Nat.cast_sum, Finset.mul_sum,
    Finset.sum_product]
  refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => ?_
  by_cases hz : f₁ x * f₂ y * f₃ (x + (2 : ℤ) • y) = 0
  · rw [hz]; exact mul_nonneg (pow_nonneg hB 3) (Nat.cast_nonneg _)
  · rw [if_pos (hbad x hx y hy hz), Nat.cast_one, mul_one]
    have h3 := h x hx y hy
    have := mul_le_mul (mul_le_mul (hf₁ x hx).2 (hf₂ y hy).2 (hf₂ y hy).1 hB) (hf₃ _ h3).2
      (hf₃ _ h3).1 (mul_nonneg hB hB)
    linarith [show B * B * B = B ^ 3 by ring]

lemma card_filter_prod_le_left {α β : Type*} (A₁ : Finset α) (A₂ : Finset β)
    (R : α × β → Prop) [DecidablePred R] (m : ℝ)
    (h : ∀ x ∈ A₁, ((A₂.filter fun y => R (x, y)).card : ℝ) ≤ m) :
    (((A₁ ×ˢ A₂).filter R).card : ℝ) ≤ A₁.card * m := by
  have e : ((A₁ ×ˢ A₂).filter R).card = ∑ x ∈ A₁, (A₂.filter fun y => R (x, y)).card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.card_filter]
  rw [e, Nat.cast_sum]
  calc ∑ x ∈ A₁, (((A₂.filter fun y => R (x, y)).card : ℕ) : ℝ) ≤ ∑ _x ∈ A₁, m :=
        Finset.sum_le_sum h
    _ = A₁.card * m := by rw [Finset.sum_const, nsmul_eq_mul]

lemma card_filter_prod_le_right {α β : Type*} (A₁ : Finset α) (A₂ : Finset β)
    (R : α × β → Prop) [DecidablePred R] (m : ℝ)
    (h : ∀ y ∈ A₂, ((A₁.filter fun x => R (x, y)).card : ℝ) ≤ m) :
    (((A₁ ×ˢ A₂).filter R).card : ℝ) ≤ A₂.card * m := by
  have e : ((A₁ ×ˢ A₂).filter R).card = ∑ y ∈ A₂, (A₁.filter fun x => R (x, y)).card := by
    rw [Finset.card_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.card_filter]
  rw [e, Nat.cast_sum]
  calc ∑ y ∈ A₂, (((A₁.filter fun x => R (x, y)).card : ℕ) : ℝ) ≤ ∑ _y ∈ A₂, m :=
        Finset.sum_le_sum h
    _ = A₂.card * m := by rw [Finset.sum_const, nsmul_eq_mul]

lemma card_filter_or_le {γ : Type*} [DecidableEq γ] (s : Finset γ) (R p q : γ → Prop) [DecidablePred R]
    [DecidablePred p] [DecidablePred q] (h : ∀ a ∈ s, R a → p a ∨ q a) :
    ((s.filter R).card : ℝ) ≤ (s.filter p).card + (s.filter q).card := by
  have hsub : s.filter R ⊆ s.filter p ∪ s.filter q := by
    intro a ha
    rw [Finset.mem_filter] at ha
    rcases h a ha.1 ha.2 with h' | h'
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨ha.1, h'⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨ha.1, h'⟩)
  exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- Cardinality is monotone along an injective map into a filter. -/
lemma card_filter_le_of_injOn {α β : Type*} (s : Finset α) (t : Finset β) (p : α → Prop)
    (q : β → Prop) [DecidablePred p] [DecidablePred q] (f : α → β)
    (hf : ∀ a ∈ s, p a → f a ∈ t ∧ q (f a)) (hinj : Function.Injective f) :
    ((s.filter p).card : ℝ) ≤ (t.filter q).card := by
  exact_mod_cast Finset.card_le_card_of_injOn f
    (fun a ha => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ha
      exact Finset.mem_filter.2 (hf a h1 h2))
    (fun a _ a' _ h => hinj h)

variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]

lemma exists_prime_factor_of_vonMangoldtA {a : Ideal (𝓞 K)} {x : 𝓞 K}
    (h : vonMangoldtA a x ≠ 0) (hpp : ¬ IsPrimePowGen a x) :
    ∃ P : Ideal (𝓞 K), P.IsPrime ∧ P ≠ ⊥ ∧ Ideal.span {x} = a * P := by
  obtain ⟨p, hp, hp0, m, hm, hspan, -⟩ := vonMangoldtA_spec h
  have hm1 : m = 1 := by
    by_contra hne
    exact hpp ⟨p, hp, hp0, m, by omega, hspan⟩
  subst hm1
  exact ⟨p, hp, hp0, by rw [hspan, pow_one]⟩

open Classical in
/-- Fibres of `w ↦ (el b w)` over a nonzero ideal, in a coordinate box. -/
theorem card_fibre_coord (b : Basis ι ℤ (𝓞 K)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ (∑ i, canNorm ((b i : 𝓞 K) : K)) * R →
      ∀ A : Finset (ι → ℤ), (∀ w ∈ A, ∀ i, |(w i : ℝ)| ≤ R) → ∀ J : Ideal (𝓞 K), J ≠ ⊥ →
      ((A.filter fun w => Ideal.span {el b w} = J).card : ℝ) ≤
        Nat.card (NumberField.Units.torsion K) *
          (2 * C * Real.log ((∑ i, canNorm ((b i : 𝓞 K) : K)) * R) + 1) ^
            NumberField.Units.rank K := by
  obtain ⟨C, hC, h⟩ := card_fibre_span_le (K := K)
  refine ⟨C, hC, fun R hR A hA J hJ => ?_⟩
  have himg := h _ hR (A.image (el b)) J hJ (fun x hx => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hx
    exact canNorm_el_le b w R (hA w hw))
  refine le_trans ?_ himg
  rw [Finset.filter_image, Finset.card_image_of_injective _ (el_injective b)]

end StrongHelpers

end ManinKP.PrimeAP3
namespace ManinKP.PrimeAP3

open NumberField Module Finset

section BadPairs

lemma card_filter_le_nine {γ : Type*} (s : Finset γ) (R d1 d2 d3 d4 d5 d6 d7 d8 d9 : γ → Prop)
    [DecidablePred R] [DecidablePred d1] [DecidablePred d2] [DecidablePred d3]
    [DecidablePred d4] [DecidablePred d5] [DecidablePred d6] [DecidablePred d7]
    [DecidablePred d8] [DecidablePred d9]
    (h : ∀ a ∈ s, R a → d1 a ∨ d2 a ∨ d3 a ∨ d4 a ∨ d5 a ∨ d6 a ∨ d7 a ∨ d8 a ∨ d9 a) :
    ((s.filter R).card : ℝ) ≤ (s.filter d1).card + (s.filter d2).card + (s.filter d3).card +
      (s.filter d4).card + (s.filter d5).card + (s.filter d6).card + (s.filter d7).card +
      (s.filter d8).card + (s.filter d9).card := by
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a ha => ?_
  have n : ∀ (q : Prop) [Decidable q], (0 : ℝ) ≤ if q then 1 else 0 := fun q _ => by
    split_ifs <;> norm_num
  have n1 := n (d1 a); have n2 := n (d2 a); have n3 := n (d3 a)
  have n4 := n (d4 a); have n5 := n (d5 a); have n6 := n (d6 a)
  have n7 := n (d7 a); have n8 := n (d8 a); have n9 := n (d9 a)
  by_cases hR : R a
  · rw [if_pos hR]
    rcases h a ha hR with h | h | h | h | h | h | h | h | h <;> (rw [if_pos h]; linarith)
  · rw [if_neg hR]; linarith

variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Bad pairs for the strong core: a proper prime power, a prime factor in `T`, or two of
`x, y, x + 2y` with the same prime factor. -/
def BadPair (b : Basis ι ℤ (𝓞 K)) (I : Fin 3 → Ideal (𝓞 K)) (T : Finset (Ideal (𝓞 K)))
    (p : (ι → ℤ) × (ι → ℤ)) : Prop :=
  IsPrimePowGen (I 0) (el b p.1) ∨ IsPrimePowGen (I 1) (el b p.2) ∨
  IsPrimePowGen (I 2) (el b (p.1 + (2 : ℤ) • p.2)) ∨
  (∃ P ∈ T, P ≠ ⊥ ∧ Ideal.span {el b p.1} = I 0 * P) ∨
  (∃ P ∈ T, P ≠ ⊥ ∧ Ideal.span {el b p.2} = I 1 * P) ∨
  (∃ P ∈ T, P ≠ ⊥ ∧ Ideal.span {el b (p.1 + (2 : ℤ) • p.2)} = I 2 * P) ∨
  (∃ P, P ≠ ⊥ ∧ Ideal.span {el b p.1} = I 0 * P ∧ Ideal.span {el b p.2} = I 1 * P) ∨
  (∃ P, P ≠ ⊥ ∧ Ideal.span {el b p.1} = I 0 * P ∧
      Ideal.span {el b (p.1 + (2 : ℤ) • p.2)} = I 2 * P) ∨
  (∃ P, P ≠ ⊥ ∧ Ideal.span {el b p.2} = I 1 * P ∧
      Ideal.span {el b (p.1 + (2 : ℤ) • p.2)} = I 2 * P)

lemma add_two_left_injective (y : ι → ℤ) : Function.Injective fun x : ι → ℤ => x + (2 : ℤ) • y :=
  add_left_injective _

lemma add_two_right_injective (x : ι → ℤ) : Function.Injective fun y : ι → ℤ => x + (2 : ℤ) • y := by
  intro y y' h
  funext i
  have := congrFun h i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
  omega

lemma ideal_mul_ne_bot {I P : Ideal (𝓞 K)} (hI : I ≠ ⊥) (hP : P ≠ ⊥) : I * P ≠ ⊥ := by
  intro h
  rcases Ideal.mul_eq_bot.1 h with h | h
  · exact hI h
  · exact hP h

lemma ideal_mul_left_cancel {I P P' : Ideal (𝓞 K)} (hI : I ≠ ⊥) (h : I * P = I * P') : P = P' := by
  have hI0 : I ≠ 0 := by rw [Ideal.zero_eq_bot]; exact hI
  exact mul_left_cancel₀ hI0 h

open Classical in
/-- **Counting bad pairs.** -/
theorem card_badPair_le (b : Basis ι ℤ (𝓞 K)) (I : Fin 3 → Ideal (𝓞 K)) (hI : ∀ j, I j ≠ ⊥)
    (T : Finset (Ideal (𝓞 K))) :
    ∃ Cp Cf : ℝ, 0 ≤ Cp ∧ 0 ≤ Cf ∧ ∀ R : ℝ, 2 ≤ (∑ i, canNorm ((b i : 𝓞 K) : K)) * R →
      ∀ A₁ A₂ A₃ : Finset (ι → ℤ), (∀ w ∈ A₁, ∀ i, |(w i : ℝ)| ≤ R) →
      (∀ w ∈ A₂, ∀ i, |(w i : ℝ)| ≤ R) → (∀ w ∈ A₃, ∀ i, |(w i : ℝ)| ≤ R) →
      (∀ x ∈ A₁, ∀ y ∈ A₂, x + (2 : ℤ) • y ∈ A₃) → ∀ V : ℝ, (A₁.card : ℝ) ≤ V →
      (A₂.card : ℝ) ≤ V →
      (((A₁ ×ˢ A₂).filter (BadPair b I T)).card : ℝ) ≤
        3 * (Cp * ((∑ i, canNorm ((b i : 𝓞 K) : K)) * R) ^ ((finrank ℚ K : ℝ) / 2) *
          Real.log ((∑ i, canNorm ((b i : 𝓞 K) : K)) * R) ^ (NumberField.Units.rank K + 1)) * V +
        3 * (T.card + 1) * (Nat.card (NumberField.Units.torsion K) *
          (2 * Cf * Real.log ((∑ i, canNorm ((b i : 𝓞 K) : K)) * R) + 1) ^
            NumberField.Units.rank K) * V := by
  obtain ⟨Cp0, hCp0, hp0⟩ := card_primePow_coord b (I 0) (hI 0)
  obtain ⟨Cp1, hCp1, hp1⟩ := card_primePow_coord b (I 1) (hI 1)
  obtain ⟨Cp2, hCp2, hp2⟩ := card_primePow_coord b (I 2) (hI 2)
  obtain ⟨Cf, hCf, hf⟩ := card_fibre_coord b
  refine ⟨Cp0 + Cp1 + Cp2, Cf, by linarith, hCf,
    fun R hR A₁ A₂ A₃ h1 h2 h3 hs V hV1 hV2 => ?_⟩
  set Cb := ∑ i, canNorm ((b i : 𝓞 K) : K) with hCb
  have hlog0 : 0 ≤ Real.log (Cb * R) := Real.log_nonneg (by linarith)
  have hCbR : 0 ≤ Cb * R := by linarith
  set G := (Cp0 + Cp1 + Cp2) * (Cb * R) ^ ((finrank ℚ K : ℝ) / 2) *
    Real.log (Cb * R) ^ (NumberField.Units.rank K + 1) with hGdef
  set F := (Nat.card (NumberField.Units.torsion K) : ℝ) *
    (2 * Cf * Real.log (Cb * R) + 1) ^ NumberField.Units.rank K with hFdef
  have hF0 : 0 ≤ F := by rw [hFdef]; positivity
  have hG0 : 0 ≤ G := by rw [hGdef]; positivity
  have hV0 : 0 ≤ V := le_trans (Nat.cast_nonneg _) hV1
  have hG : ∀ (j : Fin 3) (A : Finset (ι → ℤ)), (∀ w ∈ A, ∀ i, |(w i : ℝ)| ≤ R) →
      ((A.filter fun w => IsPrimePowGen (I j) (el b w)).card : ℝ) ≤ G := by
    intro j A hA
    have hle : ∀ Cj : ℝ, 0 ≤ Cj → Cj ≤ Cp0 + Cp1 + Cp2 →
        Cj * (Cb * R) ^ ((finrank ℚ K : ℝ) / 2) *
          Real.log (Cb * R) ^ (NumberField.Units.rank K + 1) ≤ G := by
      intro Cj h0 hle
      have : 0 ≤ (Cb * R) ^ ((finrank ℚ K : ℝ) / 2) *
          Real.log (Cb * R) ^ (NumberField.Units.rank K + 1) := by positivity
      rw [hGdef, mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right hle this
    fin_cases j
    · exact (hp0 R hR A hA).trans (hle Cp0 hCp0 (by linarith))
    · exact (hp1 R hR A hA).trans (hle Cp1 hCp1 (by linarith))
    · exact (hp2 R hR A hA).trans (hle Cp2 hCp2 (by linarith))
  have hFib : ∀ (A : Finset (ι → ℤ)), (∀ w ∈ A, ∀ i, |(w i : ℝ)| ≤ R) → ∀ J : Ideal (𝓞 K),
      J ≠ ⊥ → ((A.filter fun w => Ideal.span {el b w} = J).card : ℝ) ≤ F :=
    fun A hA J hJ => hf R (by linarith) A hA J hJ
  have hT : ∀ (j : Fin 3) (A : Finset (ι → ℤ)), (∀ w ∈ A, ∀ i, |(w i : ℝ)| ≤ R) →
      ((A.filter fun w => ∃ P ∈ T, P ≠ ⊥ ∧ Ideal.span {el b w} = I j * P).card : ℝ) ≤
        T.card * F := by
    intro j A hA
    have hsub : (A.filter fun w => ∃ P ∈ T, P ≠ ⊥ ∧ Ideal.span {el b w} = I j * P) ⊆
        (T.filter fun P => P ≠ ⊥).biUnion
          fun P => A.filter fun w => Ideal.span {el b w} = I j * P := by
      intro w hw
      obtain ⟨hwA, P, hPT, hP0, hsp⟩ := Finset.mem_filter.1 hw
      exact Finset.mem_biUnion.2 ⟨P, Finset.mem_filter.2 ⟨hPT, hP0⟩,
        Finset.mem_filter.2 ⟨hwA, hsp⟩⟩
    calc ((A.filter fun w => ∃ P ∈ T, P ≠ ⊥ ∧ Ideal.span {el b w} = I j * P).card : ℝ)
        ≤ ∑ P ∈ T.filter (fun P => P ≠ ⊥),
            ((A.filter fun w => Ideal.span {el b w} = I j * P).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ _P ∈ T.filter (fun P => P ≠ ⊥), F := Finset.sum_le_sum fun P hP =>
          hFib A hA _ (ideal_mul_ne_bot (hI j) (Finset.mem_filter.1 hP).2)
      _ = (T.filter fun P => P ≠ ⊥).card * F := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ T.card * F := mul_le_mul_of_nonneg_right
          (by exact_mod_cast Finset.card_filter_le _ _) hF0
  -- the nine pieces
  have c := card_filter_le_nine (A₁ ×ˢ A₂) (BadPair b I T)
    (fun p => IsPrimePowGen (I 0) (el b p.1)) (fun p => IsPrimePowGen (I 1) (el b p.2))
    (fun p => IsPrimePowGen (I 2) (el b (p.1 + (2 : ℤ) • p.2)))
    (fun p => ∃ P ∈ T, P ≠ ⊥ ∧ Ideal.span {el b p.1} = I 0 * P)
    (fun p => ∃ P ∈ T, P ≠ ⊥ ∧ Ideal.span {el b p.2} = I 1 * P)
    (fun p => ∃ P ∈ T, P ≠ ⊥ ∧ Ideal.span {el b (p.1 + (2 : ℤ) • p.2)} = I 2 * P)
    (fun p => ∃ P, P ≠ ⊥ ∧ Ideal.span {el b p.1} = I 0 * P ∧ Ideal.span {el b p.2} = I 1 * P)
    (fun p => ∃ P, P ≠ ⊥ ∧ Ideal.span {el b p.1} = I 0 * P ∧
      Ideal.span {el b (p.1 + (2 : ℤ) • p.2)} = I 2 * P)
    (fun p => ∃ P, P ≠ ⊥ ∧ Ideal.span {el b p.2} = I 1 * P ∧
      Ideal.span {el b (p.1 + (2 : ℤ) • p.2)} = I 2 * P)
    (fun a _ h => h)
  have d1 := card_filter_prod_le_right A₁ A₂ (fun p => IsPrimePowGen (I 0) (el b p.1)) G
    (fun y _ => hG 0 A₁ h1)
  have d2 := card_filter_prod_le_left A₁ A₂ (fun p => IsPrimePowGen (I 1) (el b p.2)) G
    (fun x _ => hG 1 A₂ h2)
  have d3 := card_filter_prod_le_right A₁ A₂
    (fun p => IsPrimePowGen (I 2) (el b (p.1 + (2 : ℤ) • p.2))) G
    (fun y hy => (card_filter_le_of_injOn A₁ A₃ _ (fun z => IsPrimePowGen (I 2) (el b z))
      (fun x => x + (2 : ℤ) • y) (fun x hx hp => ⟨hs x hx y hy, hp⟩)
      (add_two_left_injective y)).trans (hG 2 A₃ h3))
  have d4 := card_filter_prod_le_right A₁ A₂
    (fun p => ∃ P ∈ T, P ≠ ⊥ ∧ Ideal.span {el b p.1} = I 0 * P) (T.card * F)
    (fun y _ => hT 0 A₁ h1)
  have d5 := card_filter_prod_le_left A₁ A₂
    (fun p => ∃ P ∈ T, P ≠ ⊥ ∧ Ideal.span {el b p.2} = I 1 * P) (T.card * F)
    (fun x _ => hT 1 A₂ h2)
  have d6 := card_filter_prod_le_right A₁ A₂
    (fun p => ∃ P ∈ T, P ≠ ⊥ ∧ Ideal.span {el b (p.1 + (2 : ℤ) • p.2)} = I 2 * P) (T.card * F)
    (fun y hy => (card_filter_le_of_injOn A₁ A₃ _
      (fun z => ∃ P ∈ T, P ≠ ⊥ ∧ Ideal.span {el b z} = I 2 * P)
      (fun x => x + (2 : ℤ) • y) (fun x hx hp => ⟨hs x hx y hy, hp⟩)
      (add_two_left_injective y)).trans (hT 2 A₃ h3))
  have d7 := card_filter_prod_le_left A₁ A₂
    (fun p => ∃ P, P ≠ ⊥ ∧ Ideal.span {el b p.1} = I 0 * P ∧ Ideal.span {el b p.2} = I 1 * P) F
    (fun x _ => by
      by_cases hx0 : ∃ P, P ≠ ⊥ ∧ Ideal.span {el b x} = I 0 * P
      · obtain ⟨P0, hP0, hs0⟩ := hx0
        refine (card_filter_le_of_injOn A₂ A₂ _ (fun y => Ideal.span {el b y} = I 1 * P0) id
          (fun y hy hp => ?_) Function.injective_id).trans
          (hFib A₂ h2 _ (ideal_mul_ne_bot (hI 1) hP0))
        obtain ⟨P, -, hsx, hsy⟩ := hp
        have hPP : P = P0 := ideal_mul_left_cancel (hI 0) (hsx.symm.trans hs0)
        exact ⟨hy, by rw [← hPP]; exact hsy⟩
      · have he : (A₂.filter fun y => ∃ P, P ≠ ⊥ ∧ Ideal.span {el b (x, y).1} = I 0 * P ∧
            Ideal.span {el b (x, y).2} = I 1 * P) = ∅ :=
          Finset.filter_eq_empty_iff.2 fun y _ ⟨P, hP, hsx, _⟩ => hx0 ⟨P, hP, hsx⟩
        rw [he, Finset.card_empty, Nat.cast_zero]; exact hF0)
  have d8 := card_filter_prod_le_left A₁ A₂
    (fun p => ∃ P, P ≠ ⊥ ∧ Ideal.span {el b p.1} = I 0 * P ∧
      Ideal.span {el b (p.1 + (2 : ℤ) • p.2)} = I 2 * P) F
    (fun x hx => by
      by_cases hx0 : ∃ P, P ≠ ⊥ ∧ Ideal.span {el b x} = I 0 * P
      · obtain ⟨P0, hP0, hs0⟩ := hx0
        refine (card_filter_le_of_injOn A₂ A₃ _ (fun z => Ideal.span {el b z} = I 2 * P0)
          (fun y => x + (2 : ℤ) • y) (fun y hy hp => ?_) (add_two_right_injective x)).trans
          (hFib A₃ h3 _ (ideal_mul_ne_bot (hI 2) hP0))
        obtain ⟨P, -, hsx, hsz⟩ := hp
        have hPP : P = P0 := ideal_mul_left_cancel (hI 0) (hsx.symm.trans hs0)
        exact ⟨hs x hx y hy, by rw [← hPP]; exact hsz⟩
      · have he : (A₂.filter fun y => ∃ P, P ≠ ⊥ ∧ Ideal.span {el b (x, y).1} = I 0 * P ∧
            Ideal.span {el b ((x, y).1 + (2 : ℤ) • (x, y).2)} = I 2 * P) = ∅ :=
          Finset.filter_eq_empty_iff.2 fun y _ ⟨P, hP, hsx, _⟩ => hx0 ⟨P, hP, hsx⟩
        rw [he, Finset.card_empty, Nat.cast_zero]; exact hF0)
  have d9 := card_filter_prod_le_right A₁ A₂
    (fun p => ∃ P, P ≠ ⊥ ∧ Ideal.span {el b p.2} = I 1 * P ∧
      Ideal.span {el b (p.1 + (2 : ℤ) • p.2)} = I 2 * P) F
    (fun y hy => by
      by_cases hy0 : ∃ P, P ≠ ⊥ ∧ Ideal.span {el b y} = I 1 * P
      · obtain ⟨P1, hP1, hs1⟩ := hy0
        refine (card_filter_le_of_injOn A₁ A₃ _ (fun z => Ideal.span {el b z} = I 2 * P1)
          (fun x => x + (2 : ℤ) • y) (fun x hx hp => ?_) (add_two_left_injective y)).trans
          (hFib A₃ h3 _ (ideal_mul_ne_bot (hI 2) hP1))
        obtain ⟨P, -, hsy, hsz⟩ := hp
        have hPP : P = P1 := ideal_mul_left_cancel (hI 1) (hsy.symm.trans hs1)
        exact ⟨hs x hx y hy, by rw [← hPP]; exact hsz⟩
      · have he : (A₁.filter fun x => ∃ P, P ≠ ⊥ ∧ Ideal.span {el b (x, y).2} = I 1 * P ∧
            Ideal.span {el b ((x, y).1 + (2 : ℤ) • (x, y).2)} = I 2 * P) = ∅ :=
          Finset.filter_eq_empty_iff.2 fun x _ ⟨P, hP, hsy, _⟩ => hy0 ⟨P, hP, hsy⟩
        rw [he, Finset.card_empty, Nat.cast_zero]; exact hF0)
  have m1 := mul_le_mul_of_nonneg_right hV1 hG0
  have m2 := mul_le_mul_of_nonneg_right hV2 hG0
  have hTF : 0 ≤ (T.card : ℝ) * F := mul_nonneg (Nat.cast_nonneg _) hF0
  have m3 := mul_le_mul_of_nonneg_right hV1 hTF
  have m4 := mul_le_mul_of_nonneg_right hV2 hTF
  have m5 := mul_le_mul_of_nonneg_right hV1 hF0
  have m6 := mul_le_mul_of_nonneg_right hV2 hF0
  linarith

end BadPairs

end ManinKP.PrimeAP3
namespace ManinKP.PrimeAP3

open NumberField Module Finset Filter

section StrongMain

/-- **The strong core**: `CircleMethodCore` with explicit prime factors `P j` of
`x, y, x + 2y` (relative to `I j`), pairwise distinct and outside a prescribed finite set `T`. -/
def CircleMethodCoreStrong : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℤ (𝓞 K)) (D 𝔪 : Ideal (𝓞 K)) (k : ℕ) (I 𝔪c : Fin 3 → Ideal (𝓞 K))
    (c : Fin 3 → 𝓞 K) (T : Finset (Ideal (𝓞 K))), D ≠ ⊥ → 𝔪 ≠ ⊥ →
    (∀ j, I j ≠ ⊥ ∧ D * 𝔪 ^ k ≤ I j ∧ 𝔪 ^ k * I j ≤ D) →
    (∀ j, 𝔪c j ≤ 𝔪 ∧ 𝔪 ^ k ≤ 𝔪c j) →
    (∀ j, c j ∈ I j ∧ IsGenerator (I j) (𝔪c j) (c j)) →
    (∀ x y : 𝓞 K, InClass (I 0) (𝔪c 0) (c 0) x → InClass (I 1) (𝔪c 1) (c 1) y →
      InClass (I 2) (𝔪c 2) (c 2) (x + 2 * y)) →
    ∀ (u v : ι → ℝ) (δ : ℝ), 0 < δ → ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      ∃ x y : 𝓞 K, (∀ i, |(b.repr x i : ℝ) - N * u i| ≤ δ * N) ∧
        (∀ i, |(b.repr y i : ℝ) - N * v i| ≤ δ * N) ∧
        InClass (I 0) (𝔪c 0) (c 0) x ∧ InClass (I 1) (𝔪c 1) (c 1) y ∧
        InClass (I 2) (𝔪c 2) (c 2) (x + 2 * y) ∧
        ∃ P : Fin 3 → Ideal (𝓞 K), (∀ j, (P j).IsPrime ∧ P j ≠ ⊥ ∧ P j ∉ T) ∧
          Ideal.span {x} = I 0 * P 0 ∧ Ideal.span {y} = I 1 * P 1 ∧
          Ideal.span {x + 2 * y} = I 2 * P 2 ∧
          P 0 ≠ P 1 ∧ P 0 ≠ P 2 ∧ P 1 ≠ P 2

set_option maxHeartbeats 3200000 in
/-- **Assembly of the strong core**: Kai's corollary + the Cramér count. The bad pairs
(proper prime powers, prime factors in `T`, repeated prime factors) are absorbed into the
`N^{3n/2}` error by `card_badPair_le`. -/
theorem circleMethodCoreStrong_of_kai (hK : KaiCor92U2) (hT4 : CramerTripleLower) :
    CircleMethodCoreStrong := by
  intro K _ _ ι _ _ b D 𝔪 k I 𝔪c c T hD h𝔪 hI h𝔪c hc hcls u v δ hδ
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
  obtain ⟨Cp, Cf, hCpnn, hCf, hbadc⟩ := card_badPair_le b I hIne T
  -- constants
  set Cb := ∑ i, canNorm ((b i : 𝓞 K) : K) with hCbdef
  have hCb : 0 < Cb := canNorm_basis_sum_pos b hn
  set Ku := radK u v δ with hKudef
  have hKu : 1 ≤ Ku := one_le_radK u v δ hδ
  set K' := (C₀0 + C₀1 + C₀2) * Ku + 1 with hK'def
  have hK' : 1 ≤ K' := by have : 0 ≤ (C₀0 + C₀1 + C₀2) * Ku := by positivity
                          linarith
  set Cs := C0 + C1 + C2 with hCsdef
  set r := NumberField.Units.rank K with hrdef
  set Xg := (dedekindZeta_residue K)⁻¹ * ((2 * (n : ℝ)) ^ n) ^ (2 * n) with hXg
  have hres := dedekindZeta_residue_pos K
  have hXg0 : 0 ≤ Xg := by positivity
  set KB := 2 * (n : ℝ) + Xg * Real.exp (8 * n) * 6 ^ (8 * n) with hKB
  set Kv := 6 * δ + 1 with hKv
  have hCs0 : 0 ≤ Cs := by rw [hCsdef]; linarith
  set Xt := (Nat.card (NumberField.Units.torsion K) : ℝ) * (4 * Cf + 1) ^ r with hXt
  have hXt0 : 0 ≤ Xt := by rw [hXt]; positivity
  have hK'0 : 0 < K' := by linarith
  have hKu0 : 0 < Ku := by linarith
  have hKv0 : 0 < Kv := by rw [hKv]; linarith
  have hKBnn : 0 ≤ KB := by rw [hKB]; positivity
  set K₁ := 3 * KB ^ 3 * (Cp * (Cb * Ku) ^ ((n : ℝ) / 2) * 2 ^ (r + 1) +
    ((T.card : ℝ) + 1) * Xt) * Kv ^ n with hK₁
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
      BadPair b I T (x, y) := by
    intro x hx y hy hne
    by_contra hB
    have h012 := mul_ne_zero_iff.1 hne
    have h01 := mul_ne_zero_iff.1 h012.1
    obtain ⟨cl0, v0⟩ := hne_spec 0 x h01.1
    obtain ⟨cl1, v1⟩ := hne_spec 1 y h01.2
    obtain ⟨cl2, v2⟩ := hne_spec 2 _ h012.2
    obtain ⟨P0, hP0, hP00, hs0⟩ := exists_prime_factor_of_vonMangoldtA v0
      (fun h => hB (Or.inl h))
    obtain ⟨P1, hP1, hP10, hs1⟩ := exists_prime_factor_of_vonMangoldtA v1
      (fun h => hB (Or.inr (Or.inl h)))
    obtain ⟨P2, hP2, hP20, hs2⟩ := exists_prime_factor_of_vonMangoldtA v2
      (fun h => hB (Or.inr (Or.inr (Or.inl h))))
    have t0 : P0 ∉ T := fun hm =>
      hB (Or.inr (Or.inr (Or.inr (Or.inl ⟨P0, hm, hP00, hs0⟩))))
    have t1 : P1 ∉ T := fun hm =>
      hB (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨P1, hm, hP10, hs1⟩)))))
    have t2 : P2 ∉ T := fun hm =>
      hB (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨P2, hm, hP20, hs2⟩))))))
    have e01 : P0 ≠ P1 := fun he =>
      hB (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨P0, hP00, hs0, by rw [he]; exact hs1⟩)))))))
    have e02 : P0 ≠ P2 := fun he =>
      hB (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨P0, hP00, hs0, by rw [he]; exact hs2⟩))))))))
    have e12 : P1 ≠ P2 := fun he =>
      hB (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨P1, hP10, hs1, by rw [he]; exact hs2⟩))))))))
    apply hno
    refine ⟨el b x, el b y, fun i => ?_, fun i => ?_, cl0, cl1, ?_, ![P0, P1, P2], ?_, hs0, hs1,
      ?_, e01, e02, e12⟩
    · rw [repr_el]
      have := (mem_ibox _ _ x).1 hx i
      simpa [Pi.smul_apply, smul_eq_mul] using this
    · rw [repr_el]
      have := (mem_ibox _ _ y).1 hy i
      simpa [Pi.smul_apply, smul_eq_mul] using this
    · rw [← el_add_two]; exact cl2
    · intro j
      fin_cases j
      · exact ⟨hP0, hP00, t0⟩
      · exact ⟨hP1, hP10, t1⟩
      · exact ⟨hP2, hP20, t2⟩
    · rw [← el_add_two]; exact hs2
  have hTf := tcount_le_badPair A₁ A₂ A₃ _ _ _ hsum B hB0
    (fun w hw => hfw 0 w (hco1 w hw)) (fun w hw => hfw 1 w (hco2 w hw))
    (fun w hw => hfw 2 w (hco3 w hw)) (BadPair b I T) hbad
  -- bad-pair counts
  have hbc := hbadc (Ku * N) hCbKuN A₁ A₂ A₃ hco1 hco2 hco3 hsum V hA1V hA2V
  rw [hfin] at hbc
  set Vpp := Cp * (Cb * (Ku * N)) ^ ((n : ℝ) / 2) * Real.log (Cb * (Ku * N)) ^ (r + 1)
    with hVppdef
  set Fb := (Nat.card (NumberField.Units.torsion K) : ℝ) *
    (2 * Cf * Real.log (Cb * (Ku * N)) + 1) ^ r with hFbdef
  have hE2 : tcount A₁ A₂ A₃ (clsW b (I 0) (𝔪c 0) (c 0) (vonMangoldtA (I 0)))
      (clsW b (I 1) (𝔪c 1) (c 1) (vonMangoldtA (I 1)))
      (clsW b (I 2) (𝔪c 2) (c 2) (vonMangoldtA (I 2))) ≤
        B ^ 3 * (3 * Vpp * V + 3 * ((T.card : ℝ) + 1) * Fb * V) :=
    hTf.trans (mul_le_mul_of_nonneg_left hbc (pow_nonneg hB0 3))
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
  have hFb0 : 0 ≤ Fb := by rw [hFbdef]; positivity
  have hNh : 1 ≤ N ^ ((n : ℝ) / 2) := Real.one_le_rpow hN1 (by positivity)
  have hFble : Fb ≤ Xt * L ^ (r + 1) * N ^ ((n : ℝ) / 2) := by
    have hc1 := mul_le_mul_of_nonneg_left hlogCKN hCf
    have h2c : 2 * Cf * Real.log (Cb * (Ku * N)) + 1 ≤ (4 * Cf + 1) * L := by
      have := mul_le_mul_of_nonneg_left hL1 (by linarith : (0 : ℝ) ≤ 4 * Cf + 1)
      linarith
    have h0c : 0 ≤ 2 * Cf * Real.log (Cb * (Ku * N)) + 1 := by positivity
    have hp := pow_le_pow_left₀ h0c h2c r
    have hLr : L ^ r ≤ L ^ (r + 1) := pow_le_pow_right₀ hL1 (by omega)
    have hX : 0 ≤ Xt * L ^ (r + 1) := by positivity
    calc Fb ≤ (Nat.card (NumberField.Units.torsion K) : ℝ) * ((4 * Cf + 1) * L) ^ r := by
          rw [hFbdef]; exact mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)
      _ = Xt * L ^ r := by rw [hXt, mul_pow]; ring
      _ ≤ Xt * L ^ (r + 1) := mul_le_mul_of_nonneg_left hLr hXt0
      _ ≤ Xt * L ^ (r + 1) * N ^ ((n : ℝ) / 2) := le_mul_of_one_le_right hX hNh
  have hE2' : B ^ 3 * (3 * Vpp * V + 3 * ((T.card : ℝ) + 1) * Fb * V) ≤
      K₁ * (N ^ ((n : ℝ) / 2) * N ^ n) * L ^ (24 * n + r + 1) := by
    have hV0 : 0 ≤ V := by rw [hVdef]; positivity
    have hT1 : (0 : ℝ) ≤ (T.card : ℝ) + 1 := by positivity
    have h1 := pow_le_pow_left₀ hB0 hBle 3
    have h2 : Vpp * V ≤ (Cp * (Cb * Ku) ^ ((n : ℝ) / 2) * N ^ ((n : ℝ) / 2) *
        (2 ^ (r + 1) * L ^ (r + 1))) * (Kv ^ n * N ^ n) :=
      mul_le_mul hVpple hVle hV0 (le_trans hVpp0 hVpple)
    have h3 : Fb * V ≤ (Xt * L ^ (r + 1) * N ^ ((n : ℝ) / 2)) * (Kv ^ n * N ^ n) :=
      mul_le_mul hFble hVle hV0 (le_trans hFb0 hFble)
    have h4 := mul_le_mul_of_nonneg_left h3 hT1
    have hin : 3 * Vpp * V + 3 * ((T.card : ℝ) + 1) * Fb * V ≤
        3 * ((Cp * (Cb * Ku) ^ ((n : ℝ) / 2) * N ^ ((n : ℝ) / 2) *
          (2 ^ (r + 1) * L ^ (r + 1))) * (Kv ^ n * N ^ n)) +
        3 * (((T.card : ℝ) + 1) * ((Xt * L ^ (r + 1) * N ^ ((n : ℝ) / 2)) * (Kv ^ n * N ^ n))) := by
      linarith
    have hin0 : 0 ≤ 3 * Vpp * V + 3 * ((T.card : ℝ) + 1) * Fb * V := by positivity
    calc B ^ 3 * (3 * Vpp * V + 3 * ((T.card : ℝ) + 1) * Fb * V)
        ≤ (KB * L ^ (8 * n)) ^ 3 *
          (3 * ((Cp * (Cb * Ku) ^ ((n : ℝ) / 2) * N ^ ((n : ℝ) / 2) *
            (2 ^ (r + 1) * L ^ (r + 1))) * (Kv ^ n * N ^ n)) +
          3 * (((T.card : ℝ) + 1) * ((Xt * L ^ (r + 1) * N ^ ((n : ℝ) / 2)) *
            (Kv ^ n * N ^ n)))) :=
          mul_le_mul h1 hin hin0 (by positivity)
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

end StrongMain

end ManinKP.PrimeAP3

namespace ManinKP.PrimeAP3

open NumberField Module Finset

open Classical in
/-- **Composition**: Kai's corollary + the unweighted sieve count (P4f-2 T4 INTERFACE) give the strong core. -/
theorem circleMethodCoreStrong_of_kai_count (hK : KaiCor92U2)
    (hS : ∀ (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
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
          (((ibox (N • u) (δ * N) ×ˢ ibox (N • v) (δ * N)).filter fun p : (ι → ℤ) × (ι → ℤ) =>
            (InClass (I 0) (𝔪c 0) (c 0) (el b p.1) ∧ Ideal.span {el b p.1} ⊔
              Ideal.span {((primorialLt Q : ℕ) : 𝓞 K)} * I 0 = I 0) ∧
            (InClass (I 1) (𝔪c 1) (c 1) (el b p.2) ∧ Ideal.span {el b p.2} ⊔
              Ideal.span {((primorialLt Q : ℕ) : 𝓞 K)} * I 1 = I 1) ∧
            (InClass (I 2) (𝔪c 2) (c 2) (el b p.1 + 2 * el b p.2) ∧
              Ideal.span {el b p.1 + 2 * el b p.2} ⊔
              Ideal.span {((primorialLt Q : ℕ) : 𝓞 K)} * I 2 = I 2)).card : ℝ)) :
    CircleMethodCoreStrong :=
  circleMethodCoreStrong_of_kai hK (cramerTripleLower_of_count hS)

end ManinKP.PrimeAP3
