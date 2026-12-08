module

public import Mathproof.Manin72Full.Kai.HeckeBridgeBad
public import Mathlib.Analysis.Complex.ExponentialBounds

public import Mathlib.Analysis.SpecialFunctions.Log.Base
@[expose] public section

/-! # F3 bridge, part 6: `HeckePrimeSumError` from the prime number theorem for Grössencharacters

* `grossenSum ψ X = Σ_{N J ≤ X} Λ_K(J) ψ(J)` and its main term `grossenMain ψ X`
  (`X^{1+it}/(1+it)` when `ψ = N^{it}` on the ideals prime to the modulus, else `0`).
* `GrossenPNT`: the Siegel–Walfisz prime number theorem for the Grössencharacters mod `(q)` with
  infinity type, uniform for `q, |T| ≤ (log X)^B`. This is the statement about Hecke
  `L`-functions; it is NOT proved here.
* `PrincipalCoeff`: the coefficient of the norm character in the decomposition of a norm-type
  `Φ λ_T` is `N(a)^{it} · genAvg / h_K`. A counting statement; NOT proved here.
* `heckePrimeSumError_of_grossenPNT : GrossenPNT → PrincipalCoeff → HeckePrimeSumError`.
-/

namespace ManinKP.Kai

open TauCeti TauCeti.GlobalNumberFields NumberField NumberField.InfinitePlace IsDedekindDomain
  Module ManinKP.PrimeAP3

variable {K : Type*} [Field K] [NumberField K]

section Defs

variable {𝔪 : Modulus K} {T : InfType K}

/-- `Σ_{N J ≤ X} Λ_K(J) ψ(J)`. -/
noncomputable def grossenSum (ψ : GrossenChar 𝔪 T) (X : ℝ) : ℂ :=
  ∑ J ∈ idealsUpTo K X, (vonMangoldtK J : ℂ) * ψ.val J

open Classical in
/-- Main term of `grossenSum`: `X^{1+it}/(1+it)` if `T` is of norm type `t` and `ψ = N^{it}` on
the ideals prime to `𝔪`; `0` otherwise. -/
noncomputable def grossenMain (ψ : GrossenChar 𝔪 T) (X : ℝ) : ℂ :=
  if h : ∃ t : ℝ, T.IsNormType t ∧ ∀ J ∈ integralIdealsPrimeTo 𝔪,
      ψ.val J = ((Ideal.absNorm J : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I) then
    (X : ℂ) ^ (1 + (h.choose : ℂ) * Complex.I) / (1 + (h.choose : ℂ) * Complex.I)
  else 0

theorem grossenMain_of_not_normType (h : ¬ ∃ t : ℝ, T.IsNormType t) (ψ : GrossenChar 𝔪 T)
    (X : ℝ) : grossenMain ψ X = 0 := by
  unfold grossenMain
  rw [dif_neg]
  rintro ⟨t, ht, -⟩
  exact h ⟨t, ht⟩

open Classical in
theorem grossenMain_ofNorm_twist {t : ℝ} (hT : T.IsNormType t) (η : RayClassCharacter 𝔪)
    (X : ℝ) :
    grossenMain ((GrossenChar.ofNorm 𝔪 hT).twist η) X =
      if η = 1 then (X : ℂ) ^ (1 + (t : ℂ) * Complex.I) / (1 + (t : ℂ) * Complex.I) else 0 := by
  classical
  by_cases hη : η = 1
  · rw [if_pos hη]
    have h : ∃ t' : ℝ, T.IsNormType t' ∧ ∀ J ∈ integralIdealsPrimeTo 𝔪,
        ((GrossenChar.ofNorm 𝔪 hT).twist η).val J =
          ((Ideal.absNorm J : ℝ) : ℂ) ^ ((t' : ℂ) * Complex.I) :=
      ⟨t, hT, fun J hJ => by
        rw [GrossenChar.twist_val_of_mem _ _ hJ, hη, MonoidHom.one_apply, Units.val_one, mul_one,
          GrossenChar.ofNorm_val 𝔪 hT hJ]⟩
    unfold grossenMain
    rw [dif_pos h, h.choose_spec.1.unique hT]
  · rw [if_neg hη]
    unfold grossenMain
    rw [dif_neg]
    rintro ⟨t', hT', hval⟩
    obtain rfl : t' = t := hT'.unique hT
    apply hη
    refine MonoidHom.ext fun r => ?_
    obtain ⟨J, rfl⟩ := idealClass_surjective 𝔪 r
    have h1 := hval J J.2
    rw [GrossenChar.twist_val_of_mem _ _ J.2, GrossenChar.ofNorm_val 𝔪 hT J.2] at h1
    have hne : ((Ideal.absNorm (J : Ideal (𝓞 K)) : ℝ) : ℂ) ^ ((t' : ℂ) * Complex.I) ≠ 0 := by
      rw [← GrossenChar.ofNorm_val 𝔪 hT J.2]
      intro h0
      have := (GrossenChar.ofNorm 𝔪 hT).norm_val_of_mem J.2
      rw [h0, norm_zero] at this
      exact zero_ne_one this
    have h2 := mul_left_cancel₀ hne (h1.trans (mul_one _).symm)
    apply Units.ext
    rw [MonoidHom.one_apply, Units.val_one]
    exact h2

end Defs

/-- **Prime number theorem for Grössencharacters mod `(q)` with infinity type, Siegel–Walfisz
uniformity.** For each `A, B` there are `C, X₀` with: for `X ≥ X₀`, `q ≤ (log X)^B`, infinity type
of size `≤ (log X)^B` and every Grössencharacter `ψ` mod `(q)` of that type,
`|Σ_{N J ≤ X} Λ(J) ψ(J) − main| ≤ C X (log X)^{−A}`. -/
def GrossenPNT : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (A B : ℝ), 0 < A → 0 < B →
    ∃ C X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ Real.log X ^ B →
      ∀ T : InfType K, T.size ≤ Real.log X ^ B → ∀ ψ : GrossenChar (qMod K q) T,
        ‖grossenSum ψ X - grossenMain ψ X‖ ≤ C * X * Real.log X ^ (-A)

/-- **Coefficient of the norm character.** For a norm-type, unit-twisted `Φ λ_T`, the sum over
the ray classes mod `(q)` of `idealVal · conj N^{it}` is `#Cl_q · N(a)^{it} · genAvg / h_K`. -/
def PrincipalCoeff : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (a : Ideal (𝓞 K)), a ≠ ⊥ → ∀ (β : Basis ι ℤ a) (q : ℕ) [NeZero q] (Φ : (ι → ℤ) → ℂ)
    (T : InfType K) (t : ℝ) (hT : T.IsNormType t), QPeriodic q Φ → UnitTwisted β Φ T →
    ∑ᶠ r : RayClassGroup (qMod K q), classFn β Φ T (GrossenChar.ofNorm (qMod K q) hT) r =
      (Nat.card (RayClassGroup (qMod K q)) : ℂ) *
        (genAvg β q Φ * ((Ideal.absNorm a : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I) /
          (classNumber K : ℂ))

section Reduce

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ)
  (Φ : (ι → ℤ) → ℂ) (T : InfType K)

theorem heckeMain_of_normType {T : InfType K} {t : ℝ} (hT : T.IsNormType t) (X : ℝ) :
    heckeMain β q Φ T X =
      genAvg β q Φ * ((Ideal.absNorm a : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I) *
        (X : ℂ) ^ (1 + (t : ℂ) * Complex.I) /
        ((1 + (t : ℂ) * Complex.I) * (classNumber K : ℂ)) := by
  have h : ∃ t : ℝ, T.IsNormType t := ⟨t, hT⟩
  unfold heckeMain
  rw [dif_pos h, h.choose_spec.unique hT]

theorem heckeMain_of_not_normType (h : ¬ ∃ t : ℝ, T.IsNormType t) (X : ℝ) :
    heckeMain β q Φ T X = 0 := by
  unfold heckeMain
  rw [dif_neg h]

variable {q} [NeZero q]

open Classical in
/-- `heckeSum` is the combination of the `grossenSum`s of the twists, plus the ideals not prime
to `q`. -/
theorem heckeSum_split (c : RayClassCharacter (qMod K q) → ℂ) (ψ : GrossenChar (qMod K q) T)
    (hdec : ∀ J ∈ integralIdealsPrimeTo (qMod K q),
      idealVal β Φ T J = ∑ η : RayClassCharacter (qMod K q), c η * (ψ.twist η).val J) (X : ℝ) :
    heckeSum β Φ T X =
      ∑ η : RayClassCharacter (qMod K q), c η * grossenSum (ψ.twist η) X +
        ∑ J ∈ idealsUpTo K X, (if J ∈ integralIdealsPrimeTo (qMod K q) then (0 : ℂ)
          else (vonMangoldtK J : ℂ) * idealVal β Φ T J) := by
  have key : ∀ J : Ideal (𝓞 K), (vonMangoldtK J : ℂ) * idealVal β Φ T J =
      (∑ η : RayClassCharacter (qMod K q), c η * ((vonMangoldtK J : ℂ) * (ψ.twist η).val J)) +
        (if J ∈ integralIdealsPrimeTo (qMod K q) then (0 : ℂ)
          else (vonMangoldtK J : ℂ) * idealVal β Φ T J) := by
    intro J
    by_cases h : J ∈ integralIdealsPrimeTo (qMod K q)
    · rw [if_pos h, add_zero, hdec J h, Finset.mul_sum]
      exact Finset.sum_congr rfl fun η _ => by ring
    · rw [if_neg h]
      have h0 : ∑ η : RayClassCharacter (qMod K q),
          c η * ((vonMangoldtK J : ℂ) * (ψ.twist η).val J) = 0 :=
        Finset.sum_eq_zero fun η _ => by
          rw [GrossenChar.val_of_not_mem _ h, mul_zero, mul_zero]
      rw [h0, zero_add]
  unfold heckeSum grossenSum
  rw [Finset.sum_congr rfl fun J _ => key J, Finset.sum_add_distrib, Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun η _ => by rw [Finset.mul_sum]

end Reduce

theorem HeckeBridge.eventually_log_rpow_le (G : ℝ) :
    ∃ N₀ : ℝ, ∀ N ≥ N₀, Real.log N ^ G ≤ N := by
  have h := (isLittleO_log_rpow_rpow_atTop G one_pos).bound one_pos
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (h.and (Filter.eventually_gt_atTop (1 : ℝ)))
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨h1, h2⟩ := hN₀ N hN
  rw [Real.rpow_one, one_mul, Real.norm_eq_abs, Real.norm_eq_abs] at h1
  exact (le_abs_self _).trans (h1.trans (abs_of_pos (by linarith)).le)

theorem card_rayClassCharacter (𝔪 : Modulus K) :
    Fintype.card (RayClassCharacter 𝔪) = Nat.card (RayClassGroup 𝔪) := by
  have : NeZero (Monoid.exponent (RayClassGroup 𝔪) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  rw [← Nat.card_eq_fintype_card]
  exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (RayClassGroup 𝔪) ℂ

/-- **The bridge.** `HeckePrimeSumError` (K4's element-level statement) follows from the prime
number theorem for Grössencharacters and the coefficient of the norm character. -/
theorem heckePrimeSumError_of_grossenPNT (hG : GrossenPNT) (hP : PrincipalCoeff) :
    HeckePrimeSumError := by
  intro K _ _ ι _ _ a ha β A B hA hB
  classical
  set d : ℕ := Module.finrank ℤ (𝓞 K) with hd
  have hA' : 0 < A + B * d := by positivity
  obtain ⟨C', X₀', hC'⟩ := hG K (A + B * d) B hA' hB
  obtain ⟨X₁, hX₁⟩ := HeckeBridge.eventually_log_rpow_le (B * d + 3 + A)
  refine ⟨classNumber K * |C'| + 1, max (max X₀' X₁) (Real.exp 3), ?_⟩
  intro X hX q hq1 hqB Φ T hΦ hb hU hTsize
  haveI : NeZero q := ⟨by omega⟩
  have hX0 : X₀' ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX1 : X₁ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hXe : Real.exp 3 ≤ X := le_trans (le_max_right _ _) hX
  have hXpos : 0 < X := lt_of_lt_of_le (Real.exp_pos 3) hXe
  have hX1' : 1 ≤ X := by linarith [Real.add_one_le_exp (3 : ℝ)]
  have hL3 : 3 ≤ Real.log X := by
    rw [← Real.log_exp 3]; exact Real.log_le_log (Real.exp_pos 3) hXe
  set L : ℝ := Real.log X with hL
  have hLpos : 0 < L := by linarith
  have hLA : 0 ≤ X * L ^ (-A) := mul_nonneg hXpos.le (Real.rpow_nonneg hLpos.le _)
  have hCnn : 0 ≤ (classNumber K : ℝ) * |C'| := mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
  by_cases hemp : IsEmpty (GrossenChar (qMod K q) T)
  · have hsum : heckeSum β Φ T X = 0 := by
      unfold heckeSum
      refine Finset.sum_eq_zero fun J _ => ?_
      by_cases hJ : J = ⊥
      · rw [hJ, vonMangoldtK_bot]; simp
      · rw [idealVal_eq_zero_of_isEmpty β Φ T hΦ hU hemp J
          (fun h => (Ideal.mul_eq_bot.mp h).elim ha hJ), mul_zero]
    have hmain : heckeMain β q Φ T X = 0 := by
      refine heckeMain_of_not_normType β q Φ T ?_ X
      rintro ⟨t, hT⟩
      exact hemp.false (GrossenChar.ofNorm _ hT)
    rw [hsum, hmain, sub_zero, norm_zero, mul_assoc]
    exact mul_nonneg (by linarith) hLA
  · have hex : ∃ (ψ0 : GrossenChar (qMod K q) T) (c : RayClassCharacter (qMod K q) → ℂ),
        (∀ η, ‖c η‖ ≤ 1) ∧
        (∀ J ∈ integralIdealsPrimeTo (qMod K q),
          idealVal β Φ T J = ∑ η : RayClassCharacter (qMod K q), c η * (ψ0.twist η).val J) ∧
        heckeMain β q Φ T X =
          ∑ η : RayClassCharacter (qMod K q), c η * grossenMain (ψ0.twist η) X := by
      by_cases hN : ∃ t : ℝ, T.IsNormType t
      · obtain ⟨t, hT⟩ := hN
        obtain ⟨c, hc, hdec, hc1⟩ :=
          idealVal_decomp β Φ T ha hΦ hb hU (GrossenChar.ofNorm (qMod K q) hT)
        refine ⟨_, c, hc, hdec, ?_⟩
        have hcard : (Nat.card (RayClassGroup (qMod K q)) : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr Nat.card_pos.ne'
        have hc1' : c 1 = genAvg β q Φ * ((Ideal.absNorm a : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I) /
            (classNumber K : ℂ) := by
          rw [hP K a ha β q Φ T t hT hΦ hU] at hc1
          exact mul_left_cancel₀ hcard hc1
        rw [heckeMain_of_normType β q Φ hT X,
          Finset.sum_congr rfl fun η _ => by rw [grossenMain_ofNorm_twist hT η X],
          Finset.sum_eq_single 1 (fun η _ hη => by rw [if_neg hη, mul_zero])
            (fun h => absurd (Finset.mem_univ _) h), if_pos rfl, hc1']
        rw [div_mul_div_comm, mul_comm ((classNumber K : ℕ) : ℂ) (1 + (t : ℂ) * Complex.I)]
      · obtain ⟨ψ0⟩ := not_isEmpty_iff.mp hemp
        obtain ⟨c, hc, hdec, -⟩ := idealVal_decomp β Φ T ha hΦ hb hU ψ0
        refine ⟨ψ0, c, hc, hdec, ?_⟩
        rw [heckeMain_of_not_normType β q Φ T hN X]
        exact (Finset.sum_eq_zero fun η _ => by
          rw [grossenMain_of_not_normType hN, mul_zero]).symm
    obtain ⟨ψ0, c, hc, hdec, hmain⟩ := hex
    rw [heckeSum_split β Φ T c ψ0 hdec X, hmain, add_sub_right_comm, ← Finset.sum_sub_distrib]
    -- the characters
    have hB0 : ∀ η : RayClassCharacter (qMod K q),
        ‖grossenSum (ψ0.twist η) X - grossenMain (ψ0.twist η) X‖ ≤
          |C'| * X * L ^ (-(A + B * d)) := fun η =>
      (hC' X hX0 q hqB T hTsize (ψ0.twist η)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C') hXpos.le)
          (Real.rpow_nonneg hLpos.le _))
    have hB0nn : 0 ≤ |C'| * X * L ^ (-(A + B * d)) :=
      mul_nonneg (mul_nonneg (abs_nonneg _) hXpos.le) (Real.rpow_nonneg hLpos.le _)
    have hsum1 : ‖∑ η : RayClassCharacter (qMod K q),
        (c η * grossenSum (ψ0.twist η) X - c η * grossenMain (ψ0.twist η) X)‖ ≤
        (Fintype.card (RayClassCharacter (qMod K q)) : ℝ) * (|C'| * X * L ^ (-(A + B * d))) := by
      calc ‖∑ η : RayClassCharacter (qMod K q),
            (c η * grossenSum (ψ0.twist η) X - c η * grossenMain (ψ0.twist η) X)‖
          ≤ ∑ η : RayClassCharacter (qMod K q),
              ‖c η * grossenSum (ψ0.twist η) X - c η * grossenMain (ψ0.twist η) X‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _η : RayClassCharacter (qMod K q), |C'| * X * L ^ (-(A + B * d)) :=
            Finset.sum_le_sum fun η _ => by
              rw [← mul_sub, norm_mul]
              calc ‖c η‖ * ‖grossenSum (ψ0.twist η) X - grossenMain (ψ0.twist η) X‖
                  ≤ 1 * (|C'| * X * L ^ (-(A + B * d))) :=
                    mul_le_mul (hc η) (hB0 η) (norm_nonneg _) zero_le_one
                _ = _ := one_mul _
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hqd : ((q : ℝ)) ^ d ≤ L ^ (B * d) := by
      rw [Real.rpow_mul hLpos.le, Real.rpow_natCast]
      exact pow_le_pow_left₀ (Nat.cast_nonneg q) hqB d
    have hcardle : (Fintype.card (RayClassCharacter (qMod K q)) : ℝ) ≤
        (classNumber K : ℝ) * L ^ (B * d) := by
      rw [card_rayClassCharacter]
      calc (Nat.card (RayClassGroup (qMod K q)) : ℝ)
          ≤ ((classNumber K * q ^ d : ℕ) : ℝ) :=
            Nat.cast_le.mpr (card_rayClassGroup_qMod_le q)
        _ = (classNumber K : ℝ) * (q : ℝ) ^ d := by push_cast; ring
        _ ≤ (classNumber K : ℝ) * L ^ (B * d) :=
            mul_le_mul_of_nonneg_left hqd (Nat.cast_nonneg _)
    have hr1 : L ^ (B * d) * L ^ (-(A + B * d)) = L ^ (-A) := by
      rw [← Real.rpow_add hLpos]; congr 1; ring
    have hpart1 : (Fintype.card (RayClassCharacter (qMod K q)) : ℝ) *
        (|C'| * X * L ^ (-(A + B * d))) ≤ (classNumber K : ℝ) * |C'| * (X * L ^ (-A)) := by
      calc (Fintype.card (RayClassCharacter (qMod K q)) : ℝ) * (|C'| * X * L ^ (-(A + B * d)))
          ≤ ((classNumber K : ℝ) * L ^ (B * d)) * (|C'| * X * L ^ (-(A + B * d))) :=
            mul_le_mul_of_nonneg_right hcardle hB0nn
        _ = (classNumber K : ℝ) * |C'| * (X * (L ^ (B * d) * L ^ (-(A + B * d)))) := by ring
        _ = _ := by rw [hr1]
    -- the ideals not prime to q
    have hbad := norm_badSum_le β Φ T ha hb hU hX1' (q := q)
    have hS : (((qMod K q).support.card : ℕ) : ℝ) ≤ L ^ (B * d) := by
      have h1 : (qMod K q).support.card ≤ q ^ d :=
        (Nat.lt_two_pow_self).le.trans (card_support_qMod (K := K) q)
      calc (((qMod K q).support.card : ℕ) : ℝ) ≤ ((q ^ d : ℕ) : ℝ) := Nat.cast_le.mpr h1
        _ = (q : ℝ) ^ d := by push_cast; ring
        _ ≤ _ := hqd
    have hfl : (1 : ℝ) ≤ (⌊X⌋₊ : ℝ) := by
      exact_mod_cast Nat.floor_pos.mpr hX1'
    have hlog2 : ((Nat.log 2 ⌊X⌋₊ : ℕ) : ℝ) ≤ 2 * L := by
      have h1 := Real.natLog_le_logb ⌊X⌋₊ 2
      have h2 : Real.log (⌊X⌋₊ : ℝ) ≤ L :=
        Real.log_le_log (by linarith) (Nat.floor_le hXpos.le)
      have h3 : (0.5 : ℝ) < Real.log 2 := by
        have := Real.log_two_gt_d9; linarith
      have h4 : Real.logb ((2 : ℕ) : ℝ) (⌊X⌋₊ : ℝ) ≤ 2 * L := by
        rw [Real.logb, div_le_iff₀ (by push_cast; linarith)]
        push_cast
        nlinarith
      exact h1.trans h4
    have h3 : L ^ (3 : ℝ) = L * L * L := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    have hpart2 : (((qMod K q).support.card * (Nat.log 2 ⌊X⌋₊ + 1) : ℕ) : ℝ) * L ≤
        X * L ^ (-A) := by
      have hE := hX₁ X hX1
      have hr3 : L ^ (B * d + 3) = L ^ (B * d + 3 + A) * L ^ (-A) := by
        rw [← Real.rpow_add hLpos]; congr 1; ring
      have hr4 : L ^ (B * d + 3) = L ^ (B * d) * (L * L * L) := by
        rw [Real.rpow_add hLpos, h3]
      have hSnn : (0 : ℝ) ≤ L ^ (B * d) := Real.rpow_nonneg hLpos.le _
      calc (((qMod K q).support.card * (Nat.log 2 ⌊X⌋₊ + 1) : ℕ) : ℝ) * L
          = (((qMod K q).support.card : ℕ) : ℝ) * (((Nat.log 2 ⌊X⌋₊ : ℕ) : ℝ) + 1) * L := by
            push_cast; ring
        _ ≤ L ^ (B * d) * (2 * L + 1) * L := by
            refine mul_le_mul_of_nonneg_right ?_ hLpos.le
            exact mul_le_mul hS (by linarith) (by positivity) hSnn
        _ ≤ L ^ (B * d) * (L * L * L) := by
            rw [mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ hSnn
            nlinarith
        _ = L ^ (B * d + 3 + A) * L ^ (-A) := by rw [← hr4, hr3]
        _ ≤ X * L ^ (-A) := mul_le_mul_of_nonneg_right hE (Real.rpow_nonneg hLpos.le _)
    calc ‖∑ η : RayClassCharacter (qMod K q),
          (c η * grossenSum (ψ0.twist η) X - c η * grossenMain (ψ0.twist η) X) +
          ∑ J ∈ idealsUpTo K X, (if J ∈ integralIdealsPrimeTo (qMod K q) then (0 : ℂ)
            else (vonMangoldtK J : ℂ) * idealVal β Φ T J)‖
        ≤ (classNumber K : ℝ) * |C'| * (X * L ^ (-A)) + X * L ^ (-A) :=
          (norm_add_le _ _).trans (add_le_add (hsum1.trans hpart1) (hbad.trans hpart2))
      _ = (classNumber K * |C'| + 1) * X * L ^ (-A) := by ring

end ManinKP.Kai
