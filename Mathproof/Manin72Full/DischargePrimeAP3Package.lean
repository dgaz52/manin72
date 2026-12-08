module

public import Mathproof.Manin72Full.DischargePrimeAP3StrongCore
public import Mathproof.Manin72Full.ZywinaAssembly

@[expose] public section

/-! # Lane P7: packaging `CircleMethodCoreStrong → PrimeAP3NumberField`

`primeAP3NumberField_of_strongCore : CircleMethodCoreStrong → PrimeAP3NumberField`.

`CircleMethodCoreStrong` is P4f's statement (DischargePrimeAP3StrongCore, "P4f-3 STRONG CORE"): explicit
prime parts `P j` of `x, y, x + 2y`, pairwise distinct; this file uses `T = ∅`.

Packaging (all proved here):
* `𝔪 = ∏_{p ∈ S} p`; `s₁` generates `𝔪^h` (`h` the class number), `s = s₁^e` makes the
  targets `s a₀(p)`, `s (b₀(p) − a₀(p))` integral at `S` and is an `S`-unit (`exists_scale`).
* Global targets `c₁ ≈ s a₀`, `c₀ ≈ s (b₀ − a₀)` at every `p ∈ S` by approximation + CRT, all of
  `c₀, c₁, c₀ + 2c₁` nonzero (`exists_targets`).
* `T = 𝔪^{R'}`, `I j = (c j) + T`, `𝔪c j = T / I j`, `D = ⊤`, `k = R'`: then `IsGenerator` is
  definitional, `𝔪c j ≤ 𝔪` because `v_p(c j) < R'`, and compatibility is linear.
* Output `a = y / s`, `b = (x + y) / s`, so `a + b = (x + 2y)/s`, `a − b = −x/s`.
  `(z) = I J` with `I ⊇ T` and `J ∉ S` (from the generator class) makes `z/s` a prime of `O_{K,S}`
  (`prime_of_ifval`); distinct `J` give non-associates (`not_associated_of_ifval`).
* Targets `u = v = b.repr s`: at every real place `a/b ≈ 1/2` and `b > 0` (`real_place_bound`).

No sorry, no new axioms.
-/

namespace ManinKP.PrimeAP3

open NumberField Module IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero

/-! ### The value group `ℤᵐ⁰` -/

lemma le_exp_neg_one_of_lt_one {x : ℤᵐ⁰} (h : x < 1) : x ≤ exp (-1) := by
  by_cases hx : x = 0
  · rw [hx]; exact zero_le
  rw [← exp_log hx] at h ⊢
  rw [← exp_zero, exp_lt_exp] at h
  rw [exp_le_exp]; omega

lemma eq_exp_neg_one_of {x : ℤᵐ⁰} (h1 : x ≤ exp (-1)) (h2 : ¬ x ≤ exp (-2)) : x = exp (-1) := by
  have hx : x ≠ 0 := by rintro rfl; exact h2 zero_le
  rw [← exp_log hx] at h1 h2 ⊢
  rw [exp_le_exp] at h1 h2
  rw [exp_inj]; omega

lemma exp_neg_one_ne_one : (exp (-1) : ℤᵐ⁰) ≠ 1 := by
  rw [← exp_zero, Ne, exp_inj]; norm_num

lemma exists_nat_exp_le {ι : Type*} (s : Finset ι) (f : ι → ℤᵐ⁰) (hf : ∀ i ∈ s, f i ≠ 0) :
    ∃ m : ℕ, ∀ i ∈ s, exp (-(m : ℤ)) ≤ f i := by
  refine ⟨∑ j ∈ s, (-WithZero.log (f j)).toNat, fun i hi => ?_⟩
  rw [← exp_log (hf i hi), exp_le_exp]
  have h1 : (-WithZero.log (f i)).toNat ≤ ∑ j ∈ s, (-WithZero.log (f j)).toNat :=
    Finset.single_le_sum (f := fun j => (-WithZero.log (f j)).toNat) (fun _ _ => Nat.zero_le _) hi
  have h2 : -WithZero.log (f i) ≤ ((-WithZero.log (f i)).toNat : ℤ) := Int.self_le_toNat _
  have h3 : (((-WithZero.log (f i)).toNat : ℕ) : ℤ) ≤
      ((∑ j ∈ s, (-WithZero.log (f j)).toNat : ℕ) : ℤ) := by exact_mod_cast h1
  omega

lemma exists_nat_le_exp {ι : Type*} (s : Finset ι) (f : ι → ℤᵐ⁰) :
    ∃ m : ℕ, ∀ i ∈ s, f i ≤ exp (m : ℤ) := by
  refine ⟨∑ j ∈ s, (WithZero.log (f j)).toNat, fun i hi => ?_⟩
  by_cases h0 : f i = 0
  · rw [h0]; exact zero_le
  rw [← exp_log h0, exp_le_exp]
  have h1 : (WithZero.log (f i)).toNat ≤ ∑ j ∈ s, (WithZero.log (f j)).toNat :=
    Finset.single_le_sum (f := fun j => (WithZero.log (f j)).toNat) (fun _ _ => Nat.zero_le _) hi
  have h2 : WithZero.log (f i) ≤ ((WithZero.log (f i)).toNat : ℤ) := Int.self_le_toNat _
  have h3 : (((WithZero.log (f i)).toNat : ℕ) : ℤ) ≤
      ((∑ j ∈ s, (WithZero.log (f j)).toNat : ℕ) : ℤ) := by exact_mod_cast h1
  omega

/-! ### Prime elements of `O_{K,S}` by valuations -/

section SPrime

variable {K : Type} [Field K] [NumberField K]

lemma val_coe (v : HeightOneSpectrum (𝓞 K)) (r : 𝓞 K) :
    v.valuation K (algebraMap (𝓞 K) K r) = v.intValuation r :=
  v.valuation_of_algebraMap r

theorem valuation_eq_one_of_isUnit {S : Set (HeightOneSpectrum (𝓞 K))} {u : S.integer K}
    (hu : IsUnit u) {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ S) :
    v.valuation K (u : K) = 1 := by
  obtain ⟨w, rfl⟩ := hu
  have h3 : v.valuation K ((w : S.integer K) : K) *
      v.valuation K (((w⁻¹ : (S.integer K)ˣ) : S.integer K) : K) = 1 := by
    rw [← map_mul, ← Subalgebra.coe_mul, Units.mul_inv, Subalgebra.coe_one, map_one]
  refine le_antisymm ((w : S.integer K).2 v hv) ?_
  calc (1 : ℤᵐ⁰) = _ := h3.symm
    _ ≤ v.valuation K ((w : S.integer K) : K) * 1 :=
        mul_le_mul_right (((w⁻¹ : (S.integer K)ˣ) : S.integer K).2 v hv) _
    _ = _ := mul_one _

theorem valuation_eq_of_associated {S : Set (HeightOneSpectrum (𝓞 K))} {a a' : S.integer K}
    (h : Associated a a') {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ S) :
    v.valuation K (a : K) = v.valuation K (a' : K) := by
  obtain ⟨u, rfl⟩ := h
  rw [Subalgebra.coe_mul, map_mul, valuation_eq_one_of_isUnit u.isUnit hv, mul_one]

/-- An `S`-integer with valuation `exp(-1)` at one place `q ∉ S` and `1` at every other place
outside `S` is a prime element of `O_{K,S}`. -/
theorem prime_of_valuation {S : Set (HeightOneSpectrum (𝓞 K))} (a : S.integer K)
    (q : HeightOneSpectrum (𝓞 K)) (hq : q ∉ S) (hqa : q.valuation K (a : K) = exp (-1))
    (hv : ∀ v ∉ S, v ≠ q → v.valuation K (a : K) = 1) : Prime a := by
  have ha0 : (a : K) ≠ 0 := by
    intro h; rw [h, map_zero] at hqa; exact exp_ne_zero hqa.symm
  have hdvd : ∀ c : S.integer K, q.valuation K (c : K) ≤ exp (-1) → a ∣ c := by
    intro c hc
    refine ⟨⟨(c : K) / a, fun v hvS => ?_⟩, ?_⟩
    · rw [map_div₀]
      by_cases hvq : v = q
      · subst hvq
        rw [hqa, div_eq_mul_inv, ← exp_neg, neg_neg]
        calc v.valuation K (c : K) * exp 1 ≤ exp (-1) * exp 1 := mul_le_mul_left hc _
          _ = 1 := by rw [← exp_add]; simp
      · rw [hv v hvS hvq, div_one]; exact c.2 v hvS
    · apply Subtype.ext
      rw [Subalgebra.coe_mul]
      field_simp
  have hdvd' : ∀ c : S.integer K, a ∣ c → q.valuation K (c : K) ≤ exp (-1) := by
    rintro c ⟨d, rfl⟩
    rw [Subalgebra.coe_mul, map_mul, hqa]
    calc exp (-1) * q.valuation K (d : K) ≤ exp (-1) * 1 := mul_le_mul_right (d.2 q hq) _
      _ = exp (-1) := mul_one _
  have hlt : ¬ (1 : ℤᵐ⁰) ≤ exp (-1) := by
    rw [← exp_zero, exp_le_exp]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · exact fun h => ha0 (by simp [h])
  · intro hu
    have := hdvd' 1 (isUnit_iff_dvd_one.mp hu)
    rw [Subalgebra.coe_one, map_one] at this
    exact hlt this
  · intro c d h
    have h1 := hdvd' _ h
    rw [Subalgebra.coe_mul, map_mul] at h1
    by_contra hcon
    push_neg at hcon
    have hc : ¬ q.valuation K (c : K) ≤ exp (-1) := fun h' => hcon.1 (hdvd c h')
    have hd : ¬ q.valuation K (d : K) ≤ exp (-1) := fun h' => hcon.2 (hdvd d h')
    have hc1 : q.valuation K (c : K) = 1 :=
      le_antisymm (c.2 q hq) (not_lt.mp fun h' => hc (le_exp_neg_one_of_lt_one h'))
    have hd1 : q.valuation K (d : K) = 1 :=
      le_antisymm (d.2 q hq) (not_lt.mp fun h' => hd (le_exp_neg_one_of_lt_one h'))
    rw [hc1, hd1, one_mul] at h1
    exact hlt h1

open Classical in
theorem prime_of_ifval {S : Set (HeightOneSpectrum (𝓞 K))} (a : S.integer K)
    {J : Ideal (𝓞 K)} (hJ : J.IsPrime) (hJ0 : J ≠ ⊥) (hJS : ∀ v ∈ S, v.asIdeal ≠ J)
    (hval : ∀ v ∉ S, v.valuation K (a : K) = if v.asIdeal = J then exp (-1) else 1) :
    Prime a := by
  let q : HeightOneSpectrum (𝓞 K) := ⟨J, hJ, hJ0⟩
  have hq : q ∉ S := fun h => hJS q h rfl
  refine prime_of_valuation a q hq (by rw [hval q hq, if_pos rfl]) fun v hv hvq => ?_
  rw [hval v hv, if_neg]
  intro h; exact hvq (HeightOneSpectrum.ext h)

open Classical in
theorem not_associated_of_ifval {S : Set (HeightOneSpectrum (𝓞 K))} (a a' : S.integer K)
    {J J' : Ideal (𝓞 K)} (hJ : J.IsPrime) (hJ0 : J ≠ ⊥) (hJS : ∀ v ∈ S, v.asIdeal ≠ J)
    (hval : ∀ v ∉ S, v.valuation K (a : K) = if v.asIdeal = J then exp (-1) else 1)
    (hval' : ∀ v ∉ S, v.valuation K (a' : K) = if v.asIdeal = J' then exp (-1) else 1)
    (hJJ : J ≠ J') : ¬ Associated a a' := by
  let q : HeightOneSpectrum (𝓞 K) := ⟨J, hJ, hJ0⟩
  have hq : q ∉ S := fun h => hJS q h rfl
  intro h
  have e := valuation_eq_of_associated h hq
  rw [hval q hq, hval' q hq, if_pos rfl, if_neg hJJ] at e
  exact exp_neg_one_ne_one e

end SPrime

/-! ### Ideals supported on `S` -/

section Ideals

variable {K : Type} [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))

lemma prodS_le {p : HeightOneSpectrum (𝓞 K)} (hp : p ∈ S) :
    (∏ q ∈ S, q.asIdeal) ≤ p.asIdeal :=
  Ideal.prod_le_inf.trans (Finset.inf_le hp)

lemma prodS_not_le {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ S) :
    ¬ (∏ q ∈ S, q.asIdeal) ≤ v.asIdeal := by
  intro h
  obtain ⟨q, hq, hle⟩ := (v.isPrime.prod_le).mp h
  have hqv : q = v := HeightOneSpectrum.ext (q.isMaximal.eq_of_le v.isPrime.ne_top hle)
  exact hv (hqv ▸ hq)

lemma prodS_ne_bot : (∏ q ∈ S, q.asIdeal) ≠ ⊥ := by
  rw [← Ideal.zero_eq_bot]
  exact Finset.prod_ne_zero_iff.mpr fun p _ => by rw [Ideal.zero_eq_bot]; exact p.ne_bot

lemma exists_gen_pow :
    ∃ s₁ : 𝓞 K, Ideal.span {s₁} = (∏ q ∈ S, q.asIdeal) ^ classNumber K := by
  have hm : (∏ q ∈ S, q.asIdeal) ∈ nonZeroDivisors (Ideal (𝓞 K)) :=
    mem_nonZeroDivisors_of_ne_zero (by rw [Ne, Ideal.zero_eq_bot]; exact prodS_ne_bot S)
  have h1 : ClassGroup.mk0 ((⟨_, hm⟩ : nonZeroDivisors (Ideal (𝓞 K))) ^ classNumber K) = 1 := by
    rw [map_pow, classNumber, pow_card_eq_one]
  have h2 : ((⟨_, hm⟩ : nonZeroDivisors (Ideal (𝓞 K))) ^ classNumber K) =
      ⟨_ ^ classNumber K, pow_mem hm _⟩ := Subtype.ext (by simp)
  rw [h2, ClassGroup.mk0_eq_one_iff] at h1
  haveI := h1
  exact ⟨_, Ideal.span_singleton_generator _⟩

lemma exists_small_gen (R : ℕ) :
    ∃ g : 𝓞 K, g ≠ 0 ∧ ∀ p ∈ S, g ∈ p.asIdeal ^ R := by
  obtain ⟨s₁, hs₁⟩ := exists_gen_pow S
  have hh : classNumber K ≠ 0 := classNumber_ne_zero K
  have hs₁0 : s₁ ≠ 0 := by
    rintro rfl
    rw [Ideal.span_singleton_eq_bot.mpr rfl] at hs₁
    have : (∏ q ∈ S, q.asIdeal) ^ classNumber K ≠ 0 :=
      pow_ne_zero _ (by rw [Ne, Ideal.zero_eq_bot]; exact prodS_ne_bot S)
    exact this (by rw [← hs₁, Ideal.zero_eq_bot])
  refine ⟨s₁ ^ R, pow_ne_zero _ hs₁0, fun p hp => Ideal.pow_mem_pow ?_ R⟩
  rw [← Ideal.span_singleton_le_iff_mem, hs₁]
  exact (Ideal.pow_le_self hh).trans (prodS_le S hp)

/-- An `S`-unit `s ∈ 𝓞 K` making two families of targets integral at `S`. -/
lemma exists_scale (A B : HeightOneSpectrum (𝓞 K) → K) :
    ∃ s : 𝓞 K, s ≠ 0 ∧
      (∀ v ∉ (S : Set (HeightOneSpectrum (𝓞 K))), v.valuation K (algebraMap (𝓞 K) K s) = 1) ∧
      (∀ p ∈ S, p.valuation K (algebraMap (𝓞 K) K s * A p) ≤ 1) ∧
      (∀ p ∈ S, p.valuation K (algebraMap (𝓞 K) K s * B p) ≤ 1) := by
  obtain ⟨s₁, hs₁⟩ := exists_gen_pow S
  have hh : classNumber K ≠ 0 := classNumber_ne_zero K
  have hs₁0 : s₁ ≠ 0 := by
    rintro rfl
    rw [Ideal.span_singleton_eq_bot.mpr rfl] at hs₁
    have : (∏ q ∈ S, q.asIdeal) ^ classNumber K ≠ 0 :=
      pow_ne_zero _ (by rw [Ne, Ideal.zero_eq_bot]; exact prodS_ne_bot S)
    exact this (by rw [← hs₁, Ideal.zero_eq_bot])
  obtain ⟨e, he⟩ := exists_nat_le_exp S
    (fun p => max (p.valuation K (A p)) (p.valuation K (B p)))
  have hsp : ∀ p ∈ S, p.valuation K (algebraMap (𝓞 K) K s₁) ≤ exp (-1) := by
    intro p hp
    refine le_exp_neg_one_of_lt_one ?_
    rw [val_coe, p.intValuation_lt_one_iff_mem, ← Ideal.span_singleton_le_iff_mem, hs₁]
    exact (Ideal.pow_le_self hh).trans (prodS_le S hp)
  have hspe : ∀ p ∈ S, p.valuation K (algebraMap (𝓞 K) K (s₁ ^ e)) ≤ exp (-(e : ℤ)) := by
    intro p hp
    rw [map_pow, map_pow]
    calc _ ≤ (exp (-1) : ℤᵐ⁰) ^ e := pow_le_pow_left' (hsp p hp) e
      _ = exp (-(e : ℤ)) := by rw [← exp_nsmul]; congr 1; simp
  have key : ∀ p ∈ S, ∀ z : K, p.valuation K z ≤ exp (e : ℤ) →
      p.valuation K (algebraMap (𝓞 K) K (s₁ ^ e) * z) ≤ 1 := by
    intro p hp z hz
    rw [map_mul]
    calc _ ≤ exp (-(e : ℤ)) * exp (e : ℤ) := mul_le_mul' (hspe p hp) hz
      _ = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  refine ⟨s₁ ^ e, pow_ne_zero _ hs₁0, fun v hv => ?_, fun p hp => key p hp _
    ((le_max_left _ _).trans (he p hp)), fun p hp => key p hp _ ((le_max_right _ _).trans (he p hp))⟩
  rw [map_pow, map_pow, val_coe]
  have hnot : s₁ ∉ v.asIdeal := by
    rw [← Ideal.span_singleton_le_iff_mem, hs₁]
    intro h
    exact prodS_not_le S hv (Ideal.IsPrime.le_of_pow_le (hP := v.isPrime) h)
  have h1 : v.intValuation s₁ = 1 :=
    le_antisymm (v.intValuation_le_one s₁)
      (not_lt.mp fun h => hnot ((v.intValuation_lt_one_iff_mem s₁).mp h))
  rw [h1, one_pow]

end Ideals

/-! ### Avoiding zero -/

lemma exists_avoid {R : Type*} [CommRing R] [IsDomain R] [CharZero R] (A B g : R) (hg : g ≠ 0) :
    ∃ n : ℕ, A + n * g ≠ 0 ∧ B + n * g ≠ 0 := by
  have key : ∀ m n : ℕ, m ≠ n → ∀ C : R, C + m * g = 0 → C + n * g = 0 → False := by
    intro m n hmn C h1 h2
    have : ((m : R) - n) * g = 0 := by linear_combination h1 - h2
    rcases mul_eq_zero.mp this with h | h
    · exact hmn (Nat.cast_injective (sub_eq_zero.mp h))
    · exact hg h
  by_contra hcon
  push_neg at hcon
  have h0 := hcon 0
  have h1 := hcon 1
  have h2 := hcon 2
  by_cases a0 : A + ((0 : ℕ) : R) * g = 0
  · by_cases a1 : A + ((1 : ℕ) : R) * g = 0
    · exact key 0 1 (by norm_num) A a0 a1
    · have b1 := h1 a1
      by_cases a2 : A + ((2 : ℕ) : R) * g = 0
      · exact key 0 2 (by norm_num) A a0 a2
      · exact key 1 2 (by norm_num) B b1 (h2 a2)
  · have b0 := h0 a0
    by_cases a1 : A + ((1 : ℕ) : R) * g = 0
    · by_cases a2 : A + ((2 : ℕ) : R) * g = 0
      · exact key 1 2 (by norm_num) A a1 a2
      · exact key 0 2 (by norm_num) B b0 (h2 a2)
    · exact key 0 1 (by norm_num) B b0 (h1 a1)

/-! ### Global targets -/

section Targets

variable {K : Type} [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))

lemma exists_targets (s : 𝓞 K) (A B : HeightOneSpectrum (𝓞 K) → K)
    (hA : ∀ p ∈ S, p.valuation K (algebraMap (𝓞 K) K s * A p) ≤ 1)
    (hB : ∀ p ∈ S, p.valuation K (algebraMap (𝓞 K) K s * B p) ≤ 1) (R : ℕ) :
    ∃ α β : HeightOneSpectrum (𝓞 K) → 𝓞 K, ∃ c₀ c₁ : 𝓞 K,
      (∀ p ∈ S, p.valuation K (algebraMap (𝓞 K) K (α p) - algebraMap (𝓞 K) K s * A p) ≤
        exp (-(R : ℤ))) ∧
      (∀ p ∈ S, p.valuation K (algebraMap (𝓞 K) K (β p) - algebraMap (𝓞 K) K s * B p) ≤
        exp (-(R : ℤ))) ∧
      (∀ p ∈ S, c₁ - α p ∈ p.asIdeal ^ R) ∧ (∀ p ∈ S, c₀ - β p ∈ p.asIdeal ^ R) ∧
      c₀ ≠ 0 ∧ c₁ ≠ 0 ∧ c₀ + 2 * c₁ ≠ 0 := by
  classical
  haveI : CharZero (𝓞 K) := ⟨fun m n h => Nat.cast_injective (R := K)
    (by simpa using congrArg (algebraMap (𝓞 K) K) h)⟩
  have happ : ∀ (F : HeightOneSpectrum (𝓞 K) → K),
      (∀ p ∈ S, p.valuation K (algebraMap (𝓞 K) K s * F p) ≤ 1) →
      ∀ p, ∃ α : 𝓞 K, p ∈ S →
        p.valuation K (algebraMap (𝓞 K) K α - algebraMap (𝓞 K) K s * F p) ≤ exp (-(R : ℤ)) := by
    intro F hF p
    by_cases hp : p ∈ S
    · obtain ⟨α, hα⟩ := exists_valuation_sub_lt_of_integer (R := 𝓞 K) p (hF p hp)
        (Units.mk0 (exp (-(R : ℤ))) exp_ne_zero)
      exact ⟨α, fun _ => le_of_lt (by simpa only [Units.val_mk0] using hα)⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose α hα using happ A hA
  choose β hβ using happ B hB
  have hprime : ∀ p ∈ S, Prime p.asIdeal := fun p _ => p.prime
  have hcop : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.asIdeal ≠ q.asIdeal :=
    fun p _ q _ hpq h => hpq (HeightOneSpectrum.ext h)
  obtain ⟨c₁', hc₁'⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := S)
    (fun p => p.asIdeal) (fun _ => R) hprime hcop (fun p => α p)
  obtain ⟨c₀', hc₀'⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := S)
    (fun p => p.asIdeal) (fun _ => R) hprime hcop (fun p => β p)
  obtain ⟨g, hg0, hg⟩ := exists_small_gen S R
  obtain ⟨n₁, hn₁, -⟩ := exists_avoid c₁' c₁' g hg0
  obtain ⟨n₀, hn₀, hn₂⟩ := exists_avoid c₀' (c₀' + 2 * (c₁' + n₁ * g)) g hg0
  refine ⟨α, β, c₀' + n₀ * g, c₁' + n₁ * g, fun p hp => hα p hp, fun p hp => hβ p hp,
    fun p hp => ?_, fun p hp => ?_, hn₀, hn₁, ?_⟩
  · have : c₁' + n₁ * g - α p = (c₁' - α p) + n₁ * g := by ring
    rw [this]
    exact Ideal.add_mem _ (hc₁' p hp) (Ideal.mul_mem_left _ _ (hg p hp))
  · have : c₀' + n₀ * g - β p = (c₀' - β p) + n₀ * g := by ring
    rw [this]
    exact Ideal.add_mem _ (hc₀' p hp) (Ideal.mul_mem_left _ _ (hg p hp))
  · have : c₀' + n₀ * g + 2 * (c₁' + n₁ * g) = c₀' + 2 * (c₁' + n₁ * g) + n₀ * g := by ring
    rw [this]; exact hn₂

end Targets

/-! ### Adic balls -/

section Balls

variable {K : Type} [Field K] [NumberField K]

lemma inAdicBall_div {p : HeightOneSpectrum (𝓞 K)} {s : 𝓞 K} (hs : algebraMap (𝓞 K) K s ≠ 0)
    {t α : 𝓞 K} {a₀ z : K} {M R : ℕ}
    (hR : exp (-(R : ℤ)) ≤ exp (-(M : ℤ)) * p.valuation K (algebraMap (𝓞 K) K s))
    (h1 : t - α ∈ p.asIdeal ^ R) (h2 : p.valuation K (z - algebraMap (𝓞 K) K s * a₀) ≤ exp (-(R : ℤ)))
    (hz : z = algebraMap (𝓞 K) K α) :
    InAdicBall p a₀ (algebraMap (𝓞 K) K t / algebraMap (𝓞 K) K s) M := by
  unfold InAdicBall
  subst hz
  have hv : p.valuation K (algebraMap (𝓞 K) K s) ≠ 0 := (Valuation.ne_zero_iff _).mpr hs
  have h1' : p.valuation K (algebraMap (𝓞 K) K t - algebraMap (𝓞 K) K α) ≤ exp (-(R : ℤ)) := by
    rw [← map_sub, val_coe]
    exact (p.intValuation_le_pow_iff_mem _ _).mpr h1
  have h3 : p.valuation K (algebraMap (𝓞 K) K t - algebraMap (𝓞 K) K s * a₀) ≤
      exp (-(R : ℤ)) := by
    have : algebraMap (𝓞 K) K t - algebraMap (𝓞 K) K s * a₀ =
        (algebraMap (𝓞 K) K t - algebraMap (𝓞 K) K α) +
          (algebraMap (𝓞 K) K α - algebraMap (𝓞 K) K s * a₀) := by ring
    rw [this]
    exact (Valuation.map_add _ _ _).trans (max_le h1' h2)
  have key : p.valuation K (algebraMap (𝓞 K) K t / algebraMap (𝓞 K) K s - a₀) *
      p.valuation K (algebraMap (𝓞 K) K s) ≤
        exp (-(M : ℤ)) * p.valuation K (algebraMap (𝓞 K) K s) := by
    rw [← map_mul, sub_mul, div_mul_cancel₀ _ hs, mul_comm a₀]
    exact h3.trans hR
  have := mul_le_mul_left key (p.valuation K (algebraMap (𝓞 K) K s))⁻¹
  rwa [mul_inv_cancel_right₀ hv, mul_inv_cancel_right₀ hv] at this

end Balls

/-! ### Archimedean estimates -/

section Arch

variable {K : Type} [Field K] [NumberField K]

lemma norm_emb_sub_le {ι : Type} [Fintype ι] (b : Basis ι ℤ (𝓞 K)) (φ : K →+* ℂ) (z s : 𝓞 K)
    (N δ : ℝ) (h : ∀ i, |(b.repr z i : ℝ) - N * (b.repr s i : ℝ)| ≤ δ * N) :
    ‖φ (algebraMap (𝓞 K) K z) - (N : ℂ) * φ (algebraMap (𝓞 K) K s)‖ ≤
      δ * N * ∑ i, ‖φ (algebraMap (𝓞 K) K (b i))‖ := by
  have hexp : ∀ w : 𝓞 K, φ (algebraMap (𝓞 K) K w) =
      ∑ i, ((b.repr w i : ℤ) : ℂ) * φ (algebraMap (𝓞 K) K (b i)) := by
    intro w
    conv_lhs => rw [← b.sum_repr w]
    simp only [map_sum, zsmul_eq_mul, map_mul, map_intCast]
  have e : φ (algebraMap (𝓞 K) K z) - (N : ℂ) * φ (algebraMap (𝓞 K) K s) =
      ∑ i, ((((b.repr z i : ℝ) - N * (b.repr s i : ℝ) : ℝ)) : ℂ) * φ (algebraMap (𝓞 K) K (b i)) := by
    rw [hexp z, hexp s, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast; ring
  rw [e]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (h i) (norm_nonneg _)

lemma exists_delta (s : 𝓞 K) (hs : algebraMap (𝓞 K) K s ≠ 0) {ι : Type} [Fintype ι]
    (b : Basis ι ℤ (𝓞 K)) {θ : ℝ} (hθ : 0 < θ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ φ : K →+* ℂ,
      δ * ∑ i, ‖φ (algebraMap (𝓞 K) K (b i))‖ ≤ θ * ‖φ (algebraMap (𝓞 K) K s)‖ := by
  obtain ⟨φ₀, -, hmin⟩ := Finset.exists_min_image Finset.univ
    (fun φ : K →+* ℂ => ‖φ (algebraMap (𝓞 K) K s)‖) Finset.univ_nonempty
  set m := ‖φ₀ (algebraMap (𝓞 K) K s)‖
  have hm : 0 < m := norm_pos_iff.mpr ((map_ne_zero φ₀).mpr hs)
  set C := ∑ φ : K →+* ℂ, ∑ i, ‖φ (algebraMap (𝓞 K) K (b i))‖
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨θ * m / (C + 1), by positivity, fun φ => ?_⟩
  have hCφ : ∑ i, ‖φ (algebraMap (𝓞 K) K (b i))‖ ≤ C + 1 := by
    have := Finset.single_le_sum (f := fun φ : K →+* ℂ => ∑ i, ‖φ (algebraMap (𝓞 K) K (b i))‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ φ)
    linarith
  calc θ * m / (C + 1) * ∑ i, ‖φ (algebraMap (𝓞 K) K (b i))‖ ≤ θ * m / (C + 1) * (C + 1) :=
        mul_le_mul_of_nonneg_left hCφ (by positivity)
    _ = θ * m := div_mul_cancel₀ _ (by positivity)
    _ ≤ θ * ‖φ (algebraMap (𝓞 K) K s)‖ :=
        mul_le_mul_of_nonneg_left (hmin φ (Finset.mem_univ φ)) hθ.le

lemma real_place_bound {σ X Y N θ ε : ℝ} (hσ : σ ≠ 0) (hN : 0 < N) (_hθ0 : 0 ≤ θ)
    (hθ4 : θ ≤ 1 / 4) (hθε : θ ≤ ε / 4) (hε : 0 < ε)
    (hX : |X - N * σ| ≤ N * θ * |σ|) (hY : |Y - N * σ| ≤ N * θ * |σ|) :
    |(Y / σ) / ((X + Y) / σ) - 1 / 2| < ε ∧ 0 < (X + Y) / σ := by
  have hσa : 0 < |σ| := abs_pos.mpr hσ
  have hX' : |X / σ - N| ≤ N * θ := by
    rw [show X / σ - N = (X - N * σ) / σ by field_simp, abs_div, div_le_iff₀ hσa]; exact hX
  have hY' : |Y / σ - N| ≤ N * θ := by
    rw [show Y / σ - N = (Y - N * σ) / σ by field_simp, abs_div, div_le_iff₀ hσa]; exact hY
  rw [add_div]
  obtain ⟨hx1, hx2⟩ := abs_le.mp hX'
  obtain ⟨hy1, hy2⟩ := abs_le.mp hY'
  have hNθ : N * θ ≤ N / 4 := by nlinarith
  have hNθε : N * θ ≤ N * ε / 4 := by nlinarith
  have hden : 3 * N / 2 ≤ X / σ + Y / σ := by linarith
  have hpos : 0 < X / σ + Y / σ := by linarith
  have hεd : ε * (3 * N / 2) ≤ ε * (X / σ + Y / σ) := mul_le_mul_of_nonneg_left hden hε.le
  have hNε : 0 < N * ε := mul_pos hN hε
  refine ⟨?_, hpos⟩
  rw [abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hpos]; nlinarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hpos]; nlinarith

end Arch

/-! ### Elements `z / s` of `O_{K,S}` -/

section DS

variable {K : Type} [Field K] [NumberField K]

/-- `z / s` as an `S`-integer, for an `S`-unit `s ∈ 𝓞 K`. -/
noncomputable def ds (S : Set (HeightOneSpectrum (𝓞 K))) (s : 𝓞 K)
    (hs : ∀ v ∉ S, v.valuation K (algebraMap (𝓞 K) K s) = 1) (z : 𝓞 K) : S.integer K :=
  ⟨algebraMap (𝓞 K) K z / algebraMap (𝓞 K) K s, fun v hv => by
    rw [map_div₀, hs v hv, div_one]; exact v.valuation_le_one z⟩

lemma coe_ds (S : Set (HeightOneSpectrum (𝓞 K))) (s : 𝓞 K) (hs) (z : 𝓞 K) :
    ((ds S s hs z : S.integer K) : K) = algebraMap (𝓞 K) K z / algebraMap (𝓞 K) K s := rfl

open Classical in
lemma intValuation_of_span_eq {z : 𝓞 K} {I J : Ideal (𝓞 K)} (hz : Ideal.span {z} = I * J)
    (hJ : J.IsPrime) (hJ0 : J ≠ ⊥) (v : HeightOneSpectrum (𝓞 K)) (hIv : ¬ I ≤ v.asIdeal) :
    v.intValuation z = if v.asIdeal = J then exp (-1) else 1 := by
  split_ifs with hvJ
  · have h1 : v.intValuation z ≤ exp (-((1 : ℕ) : ℤ)) := by
      rw [v.intValuation_le_pow_iff_mem, pow_one, hvJ]
      exact (Ideal.span_singleton_le_iff_mem _).mp (hz.le.trans Ideal.mul_le_right)
    have h2 : ¬ v.intValuation z ≤ exp (-((2 : ℕ) : ℤ)) := by
      rw [v.intValuation_le_pow_iff_dvd, hvJ, hz, pow_two]
      intro h
      have hJne : J ≠ 0 := by rwa [Ne, Ideal.zero_eq_bot]
      have hJI : J ∣ I := (mul_dvd_mul_iff_right hJne).mp h
      exact hIv (by rw [hvJ]; exact Ideal.le_of_dvd hJI)
    exact eq_exp_neg_one_of (by simpa using h1) (by simpa using h2)
  · have hz' : z ∉ v.asIdeal := by
      rw [← Ideal.span_singleton_le_iff_mem, hz]
      intro h
      rcases v.isPrime.mul_le.mp h with h | h
      · exact hIv h
      · exact hvJ ((hJ.isMaximal hJ0).eq_of_le v.isPrime.ne_top h).symm
    exact le_antisymm (v.intValuation_le_one z)
      (not_lt.mp fun h => hz' ((v.intValuation_lt_one_iff_mem z).mp h))

open Classical in
lemma val_ds {S : Set (HeightOneSpectrum (𝓞 K))} {s : 𝓞 K} (hs) {z : 𝓞 K} {I J : Ideal (𝓞 K)}
    (hz : Ideal.span {z} = I * J) (hJ : J.IsPrime) (hJ0 : J ≠ ⊥)
    (hIS : ∀ v ∉ S, ¬ I ≤ v.asIdeal) :
    ∀ v ∉ S, v.valuation K ((ds S s hs z : S.integer K) : K) =
      if v.asIdeal = J then exp (-1) else 1 := by
  intro v hv
  rw [coe_ds, map_div₀, hs v hv, div_one, val_coe]
  exact intValuation_of_span_eq hz hJ hJ0 v (hIS v hv)

/-- The prime part of an element in a generator class is not a prime of `S`. -/
lemma ne_of_class {z c : 𝓞 K} {I J 𝔪c T : Ideal (𝓞 K)} (hz : Ideal.span {z} = I * J)
    (hI0 : I ≠ ⊥) (hT : T = I * 𝔪c) (hcT : Ideal.span {c} ⊔ T = I) (hzc : z - c ∈ T)
    {P : Ideal (𝓞 K)} (hP : P.IsPrime) (hcP : 𝔪c ≤ P) : P ≠ J := by
  intro hPJ
  rw [← hPJ] at hz
  have hTP : T ≤ I * P := by rw [hT]; exact Ideal.mul_mono_right hcP
  have hzP : z ∈ I * P := (Ideal.span_singleton_le_iff_mem _).mp hz.le
  have hcP' : c ∈ I * P := by
    have e : c = z - (z - c) := by ring
    rw [e]; exact Ideal.sub_mem _ hzP (hTP hzc)
  have h1 : I ≤ I * P :=
    calc I = Ideal.span {c} ⊔ T := hcT.symm
      _ ≤ I * P := sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hcP') hTP
  have h2 : I * P = I * ⊤ := by rw [Ideal.mul_top]; exact le_antisymm Ideal.mul_le_left h1
  have hI0' : I ≠ 0 := by rwa [Ne, Ideal.zero_eq_bot]
  exact hP.ne_top (mul_left_cancel₀ hI0' h2)

lemma exists_of_primeWeight_pos {I : Ideal (𝓞 K)} {x : 𝓞 K} (h : 0 < primeWeight I x) :
    ∃ J : Ideal (𝓞 K), J.IsPrime ∧ J ≠ ⊥ ∧ Ideal.span {x} = I * J := by
  unfold primeWeight at h
  split_ifs at h with hJ
  · exact hJ
  · exact absurd h (lt_irrefl 0)

end DS

/-! ### The packaging theorem -/

theorem primeAP3NumberField_of_strongCore (hC : CircleMethodCoreStrong) :
    PrimeAP3NumberField := by
  intro K _ _ S a₀ b₀ M ε hε
  classical
  -- the modulus `𝔪 = ∏_{p ∈ S} p`
  set 𝔪 : Ideal (𝓞 K) := ∏ q ∈ S, q.asIdeal with h𝔪def
  have h𝔪0 : 𝔪 ≠ ⊥ := prodS_ne_bot S
  -- the `S`-unit scale `s`
  obtain ⟨s, hs0, hsv, hsA, hsB⟩ := exists_scale S a₀ (fun p => b₀ p - a₀ p)
  have hsK : algebraMap (𝓞 K) K s ≠ 0 := by
    rw [Ne, ← map_zero (algebraMap (𝓞 K) K)]
    exact (IsFractionRing.injective (𝓞 K) K).ne hs0
  -- the ball radius `R₀`
  obtain ⟨m, hm⟩ := exists_nat_exp_le S (fun p => p.valuation K (algebraMap (𝓞 K) K s))
    (fun p _ => (Valuation.ne_zero_iff _).mpr hsK)
  set R₀ : ℕ := M + m with hR₀def
  have hR₀ : ∀ p ∈ S, exp (-(R₀ : ℤ)) ≤ exp (-(M : ℤ)) * p.valuation K (algebraMap (𝓞 K) K s) :=
    fun p hp => by
      rw [show (-(R₀ : ℤ)) = -(M : ℤ) + -(m : ℤ) by push_cast [hR₀def]; ring, exp_add]
      exact mul_le_mul_right (hm p hp) _
  -- global targets
  obtain ⟨α, β, c₀, c₁, hα, hβ, hc₁, hc₀, hc₀0, hc₁0, hc₂0⟩ :=
    exists_targets S s a₀ (fun p => b₀ p - a₀ p) hsA hsB R₀
  set c : Fin 3 → 𝓞 K := ![c₀, c₁, c₀ + 2 * c₁] with hcdef
  have hc0' : c 0 = c₀ := rfl
  have hc1' : c 1 = c₁ := rfl
  have hc2' : c 2 = c₀ + 2 * c₁ := rfl
  have hc0 : ∀ j, c j ≠ 0 := by
    intro j; fin_cases j
    · exact hc₀0
    · exact hc₁0
    · exact hc₂0
  -- the class exponent `R'`
  obtain ⟨m', hm'⟩ := exists_nat_exp_le ((Finset.univ : Finset (Fin 3)) ×ˢ S)
    (fun q => q.2.intValuation (c q.1)) (fun q _ => q.2.intValuation_ne_zero _ (hc0 q.1))
  set R' : ℕ := R₀ + m' + 1 with hR'def
  have hcR' : ∀ j, ∀ p ∈ S, c j ∉ p.asIdeal ^ R' := by
    intro j p hp h
    rw [← p.intValuation_le_pow_iff_mem] at h
    have := (hm' (j, p) (Finset.mem_product.mpr ⟨Finset.mem_univ _, hp⟩)).trans h
    rw [exp_le_exp] at this
    omega
  set T : Ideal (𝓞 K) := 𝔪 ^ R' with hTdef
  have hT0 : T ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot]
    exact pow_ne_zero _ (by rw [Ne, Ideal.zero_eq_bot]; exact h𝔪0)
  have hTp : ∀ p ∈ S, T ≤ p.asIdeal ^ R₀ := fun p hp =>
    (Ideal.pow_right_mono (prodS_le S hp) R').trans (Ideal.pow_le_pow_right (by omega))
  have hTv : ∀ v ∉ S, ¬ T ≤ v.asIdeal := fun v hv h =>
    prodS_not_le S hv (Ideal.IsPrime.le_of_pow_le (hP := v.isPrime) h)
  set I : Fin 3 → Ideal (𝓞 K) := fun j => Ideal.span {c j} ⊔ T with hIdef
  have hIT : ∀ j, ∃ 𝔫 : Ideal (𝓞 K), T = I j * 𝔫 := fun j =>
    Ideal.dvd_iff_le.mpr le_sup_right
  choose 𝔪c h𝔪c using hIT
  have hI0 : ∀ j, I j ≠ ⊥ := fun j h => hT0 (eq_bot_iff.mpr (h ▸ (le_sup_right : T ≤ I j)))
  have hIv : ∀ j, ∀ v ∉ S, ¬ I j ≤ v.asIdeal := fun j v hv h =>
    hTv v hv ((le_sup_right : T ≤ I j).trans h)
  have h𝔪cS : ∀ j, ∀ p ∈ S, 𝔪c j ≤ p.asIdeal := by
    intro j p hp
    by_contra hn
    have hcop : IsCoprime (p.asIdeal ^ R') (𝔪c j) := by
      apply IsCoprime.pow_left
      rw [Ideal.isCoprime_iff_sup_eq]
      by_contra hne
      exact hn (le_sup_right.trans_eq (p.isMaximal.eq_of_le hne le_sup_left).symm)
    have hdvd : p.asIdeal ^ R' ∣ I j * 𝔪c j := by
      rw [← h𝔪c j]; exact Ideal.dvd_iff_le.mpr (Ideal.pow_right_mono (prodS_le S hp) R')
    exact hcR' j p hp (Ideal.le_of_dvd (hcop.dvd_of_dvd_mul_right hdvd)
      (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)))
  have h𝔪c𝔪 : ∀ j, 𝔪c j ≤ 𝔪 := by
    intro j
    refine Ideal.le_of_dvd (Finset.prod_dvd_of_coprime ?_ fun p hp =>
      Ideal.dvd_iff_le.mpr (h𝔪cS j p hp))
    intro p _ q _ hpq
    show IsCoprime p.asIdeal q.asIdeal
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra hne
    have e := p.isMaximal.eq_of_le hne le_sup_left
    have hqp : q.asIdeal ≤ p.asIdeal := le_sup_right.trans_eq e.symm
    exact hpq (HeightOneSpectrum.ext (q.isMaximal.eq_of_le p.isPrime.ne_top hqp).symm)
  have hT𝔪c : ∀ j, T ≤ 𝔪c j := fun j => (h𝔪c j).le.trans Ideal.mul_le_right
  have hcls : ∀ j z, InClass (I j) (𝔪c j) (c j) z ↔ z ∈ I j ∧ z - c j ∈ T := by
    intro j z; unfold InClass; rw [← h𝔪c j]
  -- archimedean data
  set θ : ℝ := min (1 / 4) (ε / 4) with hθdef
  have hθ : 0 < θ := lt_min (by norm_num) (by linarith)
  have hθ4 : θ ≤ 1 / 4 := min_le_left _ _
  have hθε : θ ≤ ε / 4 := min_le_right _ _
  set bK := RingOfIntegers.basis K
  obtain ⟨δ, hδ, hδφ⟩ := exists_delta s hsK bK hθ
  set u : Free.ChooseBasisIndex ℤ (𝓞 K) → ℝ := fun i => (bK.repr s i : ℝ)
  -- apply the core
  obtain ⟨N₀, hN₀⟩ := hC K bK ⊤ 𝔪 R' I 𝔪c c ∅ top_ne_bot h𝔪0
    (fun j => ⟨hI0 j, by rw [Ideal.top_mul]; exact le_sup_right, le_top⟩)
    (fun j => ⟨h𝔪c𝔪 j, hT𝔪c j⟩)
    (fun j => ⟨Ideal.mem_sup_left (Ideal.mem_span_singleton_self _),
      (congrArg (fun t => Ideal.span {c j} ⊔ t) (h𝔪c j)).symm.trans rfl⟩)
    (by
      intro x y hx hy
      rw [hcls] at hx hy ⊢
      have e : x + 2 * y - c 2 = (x - c 0) + 2 * (y - c 1) := by rw [hc0', hc1', hc2']; ring
      have hmem : x + 2 * y - c 2 ∈ T := by
        rw [e]; exact Ideal.add_mem _ hx.2 (Ideal.mul_mem_left _ _ hy.2)
      refine ⟨?_, hmem⟩
      have e2 : x + 2 * y = c 2 + (x + 2 * y - c 2) := by ring
      rw [e2]
      exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
        (Ideal.mem_sup_right hmem))
    u u δ hδ
  set N : ℝ := max N₀ 1 with hNdef
  have hN : 0 < N := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨x, y, hxb, hyb, hxc, hyc, hzc, P, hP, hsx, hsy, hsz, hJ01, hJ02, hJ12⟩ :=
    hN₀ N (le_max_left _ _)
  rw [hcls] at hxc hyc hzc
  -- prime parts
  obtain ⟨hJ₀p, hJ₀0, -⟩ := hP 0
  obtain ⟨hJ₁p, hJ₁0, -⟩ := hP 1
  obtain ⟨hJ₂p, hJ₂0, -⟩ := hP 2
  set J₀ := P 0
  set J₁ := P 1
  set J₂ := P 2
  have hJS : ∀ j (z : 𝓞 K) (J : Ideal (𝓞 K)), Ideal.span {z} = I j * J → z - c j ∈ T →
      ∀ v ∈ (S : Set (HeightOneSpectrum (𝓞 K))), v.asIdeal ≠ J := fun j z J hz hzc v hv =>
    ne_of_class hz (hI0 j) (h𝔪c j) rfl hzc v.isPrime (h𝔪cS j v hv)
  have hIS : ∀ j, ∀ v ∉ (S : Set (HeightOneSpectrum (𝓞 K))), ¬ I j ≤ v.asIdeal :=
    fun j v hv => hIv j v hv
  set Sset : Set (HeightOneSpectrum (𝓞 K)) := (S : Set (HeightOneSpectrum (𝓞 K)))
  have hvx := val_ds (S := Sset) hsv hsx hJ₀p hJ₀0 (hIS 0)
  have hvy := val_ds (S := Sset) hsv hsy hJ₁p hJ₁0 (hIS 1)
  have hvz := val_ds (S := Sset) hsv hsz hJ₂p hJ₂0 (hIS 2)
  have hpx := prime_of_ifval _ hJ₀p hJ₀0 (hJS 0 x J₀ hsx hxc.2) hvx
  have hpy := prime_of_ifval _ hJ₁p hJ₁0 (hJS 1 y J₁ hsy hyc.2) hvy
  have hpz := prime_of_ifval _ hJ₂p hJ₂0 (hJS 2 _ J₂ hsz hzc.2) hvz
  -- the output
  set a := ds Sset s hsv y with hadef
  set b := ds Sset s hsv (x + y) with hbdef
  have hab : a + b = ds Sset s hsv (x + 2 * y) := by
    apply Subtype.ext
    simp only [Subalgebra.coe_add, coe_ds, hadef, hbdef, map_add, map_mul, map_ofNat]
    ring
  have hamb : a - b = -ds Sset s hsv x := by
    apply Subtype.ext
    simp only [Subalgebra.coe_sub, Subalgebra.coe_neg, coe_ds, hadef, hbdef, map_add]
    ring
  -- archimedean bounds for every complex embedding
  have hφx : ∀ φ : K →+* ℂ, ‖φ (algebraMap (𝓞 K) K x) - (N : ℂ) * φ (algebraMap (𝓞 K) K s)‖ ≤
      N * θ * ‖φ (algebraMap (𝓞 K) K s)‖ := fun φ => by
    refine (norm_emb_sub_le bK φ x s N δ hxb).trans ?_
    have := hδφ φ
    nlinarith
  have hφy : ∀ φ : K →+* ℂ, ‖φ (algebraMap (𝓞 K) K y) - (N : ℂ) * φ (algebraMap (𝓞 K) K s)‖ ≤
      N * θ * ‖φ (algebraMap (𝓞 K) K s)‖ := fun φ => by
    refine (norm_emb_sub_le bK φ y s N δ hyb).trans ?_
    have := hδφ φ
    nlinarith
  refine ⟨a, b, hpy.ne_zero, ?_, fun p hp => ⟨?_, ?_⟩, fun w hw => ?_, ?_⟩
  · -- `b ≠ 0`
    intro hb0
    have hb0' : algebraMap (𝓞 K) K (x + y) = 0 := by
      have := congrArg (fun t : Sset.integer K => (t : K)) hb0
      simp only [hbdef, coe_ds, ZeroMemClass.coe_zero, div_eq_zero_iff] at this
      exact this.resolve_right hsK
    let φ : K →+* ℂ := Classical.arbitrary _
    have hφs : 0 < ‖φ (algebraMap (𝓞 K) K s)‖ := norm_pos_iff.mpr ((map_ne_zero φ).mpr hsK)
    have h0 : φ (algebraMap (𝓞 K) K x) + φ (algebraMap (𝓞 K) K y) = 0 := by
      rw [← map_add, ← map_add, hb0', map_zero]
    have e : -(2 * (N : ℂ) * φ (algebraMap (𝓞 K) K s)) =
        (φ (algebraMap (𝓞 K) K x) - (N : ℂ) * φ (algebraMap (𝓞 K) K s)) +
          (φ (algebraMap (𝓞 K) K y) - (N : ℂ) * φ (algebraMap (𝓞 K) K s)) := by
      linear_combination -h0
    have h1 := norm_add_le (φ (algebraMap (𝓞 K) K x) - (N : ℂ) * φ (algebraMap (𝓞 K) K s))
      (φ (algebraMap (𝓞 K) K y) - (N : ℂ) * φ (algebraMap (𝓞 K) K s))
    rw [← e, norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hN, show ‖(2 : ℂ)‖ = 2 by simp] at h1
    have h2 := hφx φ
    have h3 := hφy φ
    nlinarith [mul_pos hN hφs]
  · -- ball for `a`
    show InAdicBall p (a₀ p) (algebraMap (𝓞 K) K y / algebraMap (𝓞 K) K s) M
    exact inAdicBall_div hsK (hR₀ p hp)
      (show y - α p ∈ p.asIdeal ^ R₀ by
        have e : y - α p = (y - c₁) + (c₁ - α p) := by ring
        rw [e]; exact Ideal.add_mem _ (hTp p hp hyc.2) (hc₁ p hp))
      (hα p hp) rfl
  · -- ball for `b`
    show InAdicBall p (b₀ p) (algebraMap (𝓞 K) K (x + y) / algebraMap (𝓞 K) K s) M
    refine inAdicBall_div (α := β p + α p) hsK (hR₀ p hp)
      (show x + y - (β p + α p) ∈ p.asIdeal ^ R₀ by
        have e : x + y - (β p + α p) = (x - c₀) + (y - c₁) + ((c₀ - β p) + (c₁ - α p)) := by ring
        rw [e]
        exact Ideal.add_mem _ (Ideal.add_mem _ (hTp p hp hxc.2) (hTp p hp hyc.2))
          (Ideal.add_mem _ (hc₀ p hp) (hc₁ p hp)))
      ?_ rfl
    have e : algebraMap (𝓞 K) K (β p + α p) - algebraMap (𝓞 K) K s * b₀ p =
        (algebraMap (𝓞 K) K (β p) - algebraMap (𝓞 K) K s * (b₀ p - a₀ p)) +
          (algebraMap (𝓞 K) K (α p) - algebraMap (𝓞 K) K s * a₀ p) := by
      rw [map_add]; ring
    rw [e]
    exact (Valuation.map_add _ _ _).trans (max_le (hβ p hp) (hα p hp))
  · -- real places
    set r := InfinitePlace.embedding_of_isReal hw
    have hra : r (a : K) = r (algebraMap (𝓞 K) K y) / r (algebraMap (𝓞 K) K s) := by
      rw [hadef, coe_ds, map_div₀]
    have hrb : r (b : K) = (r (algebraMap (𝓞 K) K x) + r (algebraMap (𝓞 K) K y)) /
        r (algebraMap (𝓞 K) K s) := by
      rw [hbdef, coe_ds, map_div₀, map_add, map_add]
    have hσ : r (algebraMap (𝓞 K) K s) ≠ 0 := (map_ne_zero r).mpr hsK
    have hreal : ∀ t : 𝓞 K, ‖w.embedding (algebraMap (𝓞 K) K t) - (N : ℂ) *
        w.embedding (algebraMap (𝓞 K) K s)‖ ≤ N * θ * ‖w.embedding (algebraMap (𝓞 K) K s)‖ →
        |r (algebraMap (𝓞 K) K t) - N * r (algebraMap (𝓞 K) K s)| ≤
          N * θ * |r (algebraMap (𝓞 K) K s)| := by
      intro t ht
      rw [← InfinitePlace.embedding_of_isReal_apply hw, ← InfinitePlace.embedding_of_isReal_apply hw,
        ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_real, Real.norm_eq_abs] at ht
      exact ht
    rw [hra, hrb]
    exact real_place_bound hσ hN hθ.le hθ4 hθε hε (hreal x (hφx _)) (hreal y (hφy _))
  · -- the prime triple
    refine ⟨hpy, by rw [hab]; exact hpz, by rw [hamb]; exact hpx.neg, ?_, ?_, ?_⟩
    · rw [hab]
      exact not_associated_of_ifval _ _ hJ₁p hJ₁0 (hJS 1 y J₁ hsy hyc.2) hvy hvz hJ12
    · rw [hamb, Associated.neg_right_iff]
      exact not_associated_of_ifval _ _ hJ₁p hJ₁0 (hJS 1 y J₁ hsy hyc.2) hvy hvx hJ01.symm
    · rw [hab, hamb, Associated.neg_right_iff]
      exact not_associated_of_ifval _ _ hJ₂p hJ₂0 (hJS 2 _ J₂ hsz hzc.2) hvz hvx hJ02.symm

end ManinKP.PrimeAP3
