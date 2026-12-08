module

public import Mathproof.Manin72Full.Kai.HeckeBridgeNorm
public import Mathproof.Manin72Full.Kai.MinorIdeals
public import TauCeti.NumberTheory.NumberField.Global.RayClass.ClassNumber
import all TauCeti.NumberTheory.NumberField.Global.RayClass.ClassNumber

@[expose] public section

/-! # F3 bridge, part 5: counting bounds

* `card_support_qMod`: `2^{#primes over q} ≤ q^n`.
* `norm_badSum_le`: the ideals not prime to `q` contribute
  `≤ #{𝔭 ∣ q} · (log₂ X + 1) · log X` to `heckeSum` (imprimitive Euler factors are negligible).
* `card_rayClassGroup_qMod_le`: `#Cl_{(q)} ≤ h_K · q^n`.
-/

namespace ManinKP.Kai

open TauCeti TauCeti.GlobalNumberFields NumberField NumberField.InfinitePlace IsDedekindDomain
  Module ManinKP.PrimeAP3

variable {K : Type*} [Field K] [NumberField K]

theorem HeckeBridge.mem_idealsUpTo {X : ℝ} {J : Ideal (𝓞 K)} :
    J ∈ idealsUpTo K X ↔ Ideal.absNorm J ≤ ⌊X⌋₊ := by
  simp [idealsUpTo]

theorem HeckeBridge.absNorm_le_of_mem {X : ℝ} (hX : 0 ≤ X) {J : Ideal (𝓞 K)}
    (hJ : J ∈ idealsUpTo K X) : (Ideal.absNorm J : ℝ) ≤ X :=
  (Nat.cast_le.mpr (HeckeBridge.mem_idealsUpTo.mp hJ)).trans (Nat.floor_le hX)

theorem vonMangoldtK_le_log (J : Ideal (𝓞 K)) :
    vonMangoldtK J ≤ Real.log (Ideal.absNorm J) := by
  by_cases h : vonMangoldtK J = 0
  · rw [h]; exact Real.log_natCast_nonneg _
  · obtain ⟨p, hp, hp0, m, hm, rfl⟩ := vonMangoldtK_ne_zero h
    rw [vonMangoldtK_primePow hp hp0 hm, map_pow, Nat.cast_pow]
    have h1 : (1 : ℝ) ≤ (Ideal.absNorm p : ℝ) := by exact_mod_cast absNorm_pos hp0
    exact Real.log_le_log (by linarith) (le_self_pow₀ h1 (by omega))

theorem two_le_absNorm (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]; exact v.isPrime.ne_top
  omega

/-- `2^{#primes over q} ≤ q^n`. -/
theorem card_support_qMod (q : ℕ) [NeZero q] :
    2 ^ (qMod K q).support.card ≤ q ^ Module.finrank ℤ (𝓞 K) := by
  classical
  set S := (qMod K q).support
  have hdvd : ∏ v ∈ S, v.asIdeal ∣ Ideal.span {((q : ℕ) : 𝓞 K)} := by
    have hinj : Set.InjOn (fun v : HeightOneSpectrum (𝓞 K) => v.asIdeal) (S : Set _) :=
      fun v _ w _ h => HeightOneSpectrum.ext h
    rw [← Finset.prod_image (f := fun I : Ideal (𝓞 K) => I) hinj]
    refine Finset.prod_primes_dvd _ (fun I hI => ?_) (fun I hI => ?_)
    · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hI
      exact v.prime
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hI
      exact (Modulus.mem_support_iff _ v).mp hv
  have h1 : Ideal.absNorm (∏ v ∈ S, v.asIdeal) ∣ q ^ Module.finrank ℤ (𝓞 K) := by
    rw [← Ideal.absNorm_span_natCast (S := 𝓞 K)]
    exact Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hdvd)
  have h2 : 2 ^ S.card ≤ Ideal.absNorm (∏ v ∈ S, v.asIdeal) := by
    rw [map_prod]
    exact Finset.pow_card_le_prod S _ 2 fun v _ => two_le_absNorm v
  exact h2.trans (Nat.le_of_dvd (pow_pos (Nat.pos_of_ne_zero (NeZero.ne q)) _) h1)

/-- The bad set: ideals of norm `≤ X` not prime to `q` on which `Λ_K` is nonzero. -/
theorem card_badSet_le (q : ℕ) [NeZero q] (X : ℝ) [DecidablePred fun J : Ideal (𝓞 K) =>
      J ∉ integralIdealsPrimeTo (qMod K q) ∧ vonMangoldtK J ≠ 0] :
    ((idealsUpTo K X).filter fun J =>
        J ∉ integralIdealsPrimeTo (qMod K q) ∧ vonMangoldtK J ≠ 0).card ≤
      (qMod K q).support.card * (Nat.log 2 ⌊X⌋₊ + 1) := by
  classical
  rw [← Finset.card_range (Nat.log 2 ⌊X⌋₊ + 1), ← Finset.card_product]
  refine (Finset.card_le_card ?_).trans (Finset.card_image_le
    (f := fun p : HeightOneSpectrum (𝓞 K) × ℕ => p.1.asIdeal ^ p.2))
  intro J hJ
  obtain ⟨hJX, hJq, hJΛ⟩ := Finset.mem_filter.mp hJ
  obtain ⟨p, hp, hp0, m, hm, rfl⟩ := vonMangoldtK_ne_zero hJΛ
  have hne : p ^ m ≠ ⊥ := pow_ne_zero _ hp0
  have hex : ∃ v ∈ (qMod K q).support, v.asIdeal ∣ p ^ m := by
    by_contra hc
    push_neg at hc
    exact hJq (NumberFieldArithmetic.mem_integralIdealsAway_iff.mpr ⟨hne, hc⟩)
  obtain ⟨v, hv, hvd⟩ := hex
  have hvp : v.asIdeal ∣ p := v.prime.dvd_of_dvd_pow hvd
  have hpv : p = v.asIdeal :=
    (hp.isMaximal hp0).eq_of_le v.isPrime.ne_top (Ideal.le_of_dvd hvp)
  have hN : Ideal.absNorm (p ^ m) ≤ ⌊X⌋₊ := HeckeBridge.mem_idealsUpTo.mp hJX
  have hm' : m ≤ Nat.log 2 ⌊X⌋₊ := by
    refine Nat.le_log_of_pow_le (by norm_num) (le_trans ?_ hN)
    rw [map_pow, hpv]
    exact Nat.pow_le_pow_left (two_le_absNorm v) m
  refine Finset.mem_image.mpr ⟨(v, m), Finset.mem_product.mpr ⟨hv, Finset.mem_range.mpr ?_⟩, ?_⟩
  · omega
  · simp [hpv]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) {q : ℕ}
  [NeZero q] (Φ : (ι → ℤ) → ℂ) (T : InfType K)

open Classical in
/-- **Ideals not prime to `q` are negligible** in `heckeSum`. -/
theorem norm_badSum_le (ha : a ≠ ⊥) (hb : ∀ v, ‖Φ v‖ ≤ 1) (hU : UnitTwisted β Φ T) {X : ℝ}
    (hX : 1 ≤ X) :
    ‖∑ J ∈ idealsUpTo K X, (if J ∈ integralIdealsPrimeTo (qMod K q) then (0 : ℂ)
        else (vonMangoldtK J : ℂ) * idealVal β Φ T J)‖ ≤
      ((qMod K q).support.card * (Nat.log 2 ⌊X⌋₊ + 1) : ℕ) * Real.log X := by
  have hterm : ∀ J ∈ idealsUpTo K X,
      ‖(if J ∈ integralIdealsPrimeTo (qMod K q) then (0 : ℂ)
        else (vonMangoldtK J : ℂ) * idealVal β Φ T J)‖ ≤
      (if J ∉ integralIdealsPrimeTo (qMod K q) ∧ vonMangoldtK J ≠ 0 then Real.log X else 0) := by
    intro J hJ
    by_cases h1 : J ∈ integralIdealsPrimeTo (qMod K q)
    · simp [h1]
    · by_cases h2 : vonMangoldtK J = 0
      · simp [h1, h2]
      · have hJ0 : J ≠ ⊥ := by
          rintro rfl; exact h2 vonMangoldtK_bot
        have haJ : a * J ≠ ⊥ := fun h => (Ideal.mul_eq_bot.mp h).elim ha hJ0
        have hN : (1 : ℝ) ≤ (Ideal.absNorm J : ℝ) := by exact_mod_cast absNorm_pos hJ0
        rw [if_neg h1, if_pos ⟨h1, h2⟩, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (vonMangoldtK_nonneg J)]
        calc vonMangoldtK J * ‖idealVal β Φ T J‖ ≤ vonMangoldtK J * 1 :=
              mul_le_mul_of_nonneg_left (norm_idealVal_le β Φ T hb hU J haJ)
                (vonMangoldtK_nonneg J)
          _ = vonMangoldtK J := mul_one _
          _ ≤ Real.log (Ideal.absNorm J) := vonMangoldtK_le_log J
          _ ≤ Real.log X := Real.log_le_log (by linarith)
              (HeckeBridge.absNorm_le_of_mem (by linarith) hJ)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_badSet_le q X))
    (Real.log_nonneg hX)

/-- `#Cl_{(q)} ≤ h_K · q^n`. -/
theorem card_rayClassGroup_qMod_le (q : ℕ) [NeZero q] :
    Nat.card (RayClassGroup (qMod K q)) ≤ classNumber K * q ^ Module.finrank ℤ (𝓞 K) := by
  have h := card_rayClassGroup_mul_index (qMod K q)
  have hidx : 1 ≤ (unitsCongruenceSubgroup (qMod K q)).index :=
    Nat.one_le_iff_ne_zero.mpr Subgroup.FiniteIndex.index_ne_zero
  have hI : (qMod K q).finitePart ≠ ⊥ := (qMod K q).finitePart_ne_bot
  haveI : Finite (𝓞 K ⧸ (qMod K q).finitePart) := Ring.HasFiniteQuotients.finiteQuotient hI
  have hunits : Nat.card (𝓞 K ⧸ (qMod K q).finitePart)ˣ ≤ q ^ Module.finrank ℤ (𝓞 K) := by
    have h1 : Nat.card (𝓞 K ⧸ (qMod K q).finitePart)ˣ ≤ Nat.card (𝓞 K ⧸ (qMod K q).finitePart) :=
      Nat.card_le_card_of_injective _ Units.val_injective
    have h2 : Nat.card (𝓞 K ⧸ (qMod K q).finitePart) = q ^ Module.finrank ℤ (𝓞 K) := by
      rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, qMod_finitePart,
        Ideal.absNorm_span_natCast]
    exact h1.trans h2.le
  have hcl : Nat.card (ClassGroup (𝓞 K)) = classNumber K := by
    rw [Nat.card_eq_fintype_card]; rfl
  calc Nat.card (RayClassGroup (qMod K q))
      ≤ Nat.card (RayClassGroup (qMod K q)) * (unitsCongruenceSubgroup (qMod K q)).index :=
        Nat.le_mul_of_pos_right _ hidx
    _ = Nat.card (ClassGroup (𝓞 K)) *
          (Nat.card (𝓞 K ⧸ (qMod K q).finitePart)ˣ * 2 ^ (qMod K q).infinitePart.card) := h
    _ = classNumber K * Nat.card (𝓞 K ⧸ (qMod K q).finitePart)ˣ := by
        rw [hcl, qMod_infinitePart, Finset.card_empty, pow_zero, mul_one]
    _ ≤ classNumber K * q ^ Module.finrank ℤ (𝓞 K) := Nat.mul_le_mul_left _ hunits

end ManinKP.Kai
