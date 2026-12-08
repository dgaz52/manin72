module

public import Mathproof.Manin72Full.Kai.GrossenPNTAbel
public import Mathproof.Manin72Full.Kai.HeckeBridgeReduce
public import Mathproof.Manin72Full.Kai.HeckeBridgeLWeight

@[expose] public section

/-!
# F14 (bridge half): `GrossenCards → DedekindPsi → GrossenPNT`, given the weight-level `WeightPNT`

* `GrossenCards` : the card-level input (trichotomy generic / real twist / principal twist);
* `grossenSum_eq_ppSum` : `grossenSum ψ X` is the prime-power sum of the weight of `ψ`;
* `norm_grossenSum_sub_twisted_le` : comparison with a primitive weight twisted by `N^{it}`;
* `grossenPNT_of_cards (hW : WeightPNT) (hC : GrossenCards) (hZ : DedekindPsi) : GrossenPNT`.

`WeightPNT` is proved in `GrossenPNTAnalytic` (`weightPNT`); that module cannot be imported here
(`ManinKP.Kai.absNorm_pos` is declared in both `ZeroFreePos` and `MinorIdeals`).
-/

open Complex
open TauCeti TauCeti.LFunctions TauCeti.GlobalNumberFields NumberField IsDedekindDomain ManinKP.PrimeAP3

namespace ManinKP.Kai

variable {K : Type*} [Field K] [NumberField K]

/-- `ψ(𝔭) = w(𝔭) N𝔭^{it}` at the primes `𝔭` prime to `𝔪`. -/
def AgreeTw {𝔪 : Modulus K} {T : InfType K} (ψ : GrossenChar 𝔪 T) (w : UnitaryIdealWeight K)
    (t : ℝ) : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 K), v.asIdeal ∈ integralIdealsPrimeTo 𝔪 →
    ψ.val v.asIdeal =
      w.1 v.asIdeal * ((Ideal.absNorm v.asIdeal : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I)

/-- `ψ = N^{it}` on the ideals prime to `𝔪` (the condition inside `grossenMain`). -/
def IsPrincipalTw {𝔪 : Modulus K} {T : InfType K} (ψ : GrossenChar 𝔪 T) : Prop :=
  ∃ t : ℝ, T.IsNormType t ∧ ∀ J ∈ integralIdealsPrimeTo 𝔪,
    ψ.val J = ((Ideal.absNorm J : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I)

/-- Generic alternative: non-polar cards for the primitive weights of `ψ` and `ψ²`. -/
def GenericAlt (D : ℝ) {q : ℕ} [NeZero q] {T : InfType K} (ψ : GrossenChar (qMod K q) T) : Prop :=
  ¬ IsPrincipalTw ψ ∧
  ∃ (w₁ w₂ : UnitaryIdealWeight K) (d₁ d₂ : AnalyticLFunctionData),
    AgreeTw ψ w₁ 0 ∧
    (∀ P : HeightOneSpectrum (𝓞 K), w₁.1 P.asIdeal ≠ 0 → w₂.1 P.asIdeal = w₁.1 P.asIdeal ^ 2) ∧
    CardFor w₁ d₁ (D * (T.size + 1)) D q ∧ CardFor w₂ d₂ (D * (T.size + 1)) D q ∧
    d₁.polarOrder = 0 ∧ d₂.polarOrder = 0

/-- Real-twist alternative: `ψ = N^{it} χ` with `χ` real and non-principal; a self-dual non-polar
card for the primitive weight of `χ`, with Siegel's bound (`sg ε` is the ineffective constant). -/
def RealAlt (D : ℝ) (sg : ℝ → ℝ) {q : ℕ} [NeZero q] {T : InfType K}
    (ψ : GrossenChar (qMod K q) T) : Prop :=
  ¬ IsPrincipalTw ψ ∧
  ∃ (t : ℝ) (w₁ : UnitaryIdealWeight K) (d₁ : AnalyticLFunctionData),
    |t| ≤ T.size ∧ AgreeTw ψ w₁ t ∧
    (∀ P : HeightOneSpectrum (𝓞 K), w₁.1 P.asIdeal ≠ 0 → w₁.1 P.asIdeal ^ 2 = 1) ∧
    CardFor w₁ d₁ D D q ∧ d₁.polarOrder = 0 ∧ d₁.dual = d₁ ∧
    ∀ ε : ℝ, 0 < ε → ∀ β : ℝ, d₁.entireCompletion (β : ℂ) = 0 →
      β ≤ 1 - sg ε * (q : ℝ) ^ (-ε)

/-- **The card-level input of `GrossenPNT`**: a Dedekind zeta card, and for every Grössencharacter
`ψ` mod `(q)` one of the three alternatives, with `D = D(K)` and Siegel constants `sg = sg(K)`. -/
def GrossenCards : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    ∃ (D : ℝ) (w₀ : UnitaryIdealWeight K) (d₀ : AnalyticLFunctionData) (sg : ℝ → ℝ),
      1 ≤ D ∧ (∀ ε : ℝ, 0 < ε → 0 < sg ε) ∧ ZetaCard w₀ d₀ D ∧
      ∀ (q : ℕ) [NeZero q] (T : InfType K) (ψ : GrossenChar (qMod K q) T),
        GenericAlt D ψ ∨ RealAlt D sg ψ ∨ IsPrincipalTw ψ

/-! ### `grossenSum` as a prime-power sum -/

section Grossen

variable {𝔪 : Modulus K} {T : InfType K}

theorem GrossenChar.val_pow (ψ : GrossenChar 𝔪 T) (I : Ideal (𝓞 K)) (k : ℕ) :
    ψ.val (I ^ k) = ψ.val I ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact ψ.val_one
  | succ k ih => rw [pow_succ, pow_succ, ψ.val_mul, ih]

theorem ppC_grossen (ψ : GrossenChar 𝔪 T) (pe : HeightOneSpectrum (𝓞 K) × ℕ) :
    ppC ψ.weight pe =
      (vonMangoldtK (pe.1.asIdeal ^ (pe.2 + 1)) : ℂ) * ψ.val (pe.1.asIdeal ^ (pe.2 + 1)) := by
  unfold ppC
  rw [vonMangoldtK_primePow pe.1.isPrime pe.1.ne_bot (Nat.le_add_left 1 pe.2),
    GrossenChar.val_pow, GrossenChar.weight_apply, Complex.natCast_log]

theorem ppN_eq_absNorm (pe : HeightOneSpectrum (𝓞 K) × ℕ) :
    ppN pe = Ideal.absNorm (pe.1.asIdeal ^ (pe.2 + 1)) := by
  unfold ppN
  rw [map_pow]

theorem primePow_injective : Function.Injective
    (fun pe : HeightOneSpectrum (𝓞 K) × ℕ => pe.1.asIdeal ^ (pe.2 + 1)) := by
  intro pe pe' h
  have h' : pe.1.asIdeal ^ (pe.2 + 1) = pe'.1.asIdeal ^ (pe'.2 + 1) := h
  have hle : pe.1.asIdeal ≤ pe'.1.asIdeal := by
    have := pe'.1.isPrime
    apply Ideal.IsPrime.le_of_pow_le (n := pe.2 + 1)
    exact h'.le.trans (Ideal.pow_le_self (Nat.succ_ne_zero _))
  have he : pe.1.asIdeal = pe'.1.asIdeal :=
    (isMaximal_of_prime pe.1.isPrime pe.1.ne_bot).eq_of_le pe'.1.isPrime.ne_top hle
  have hv : pe.1 = pe'.1 := HeightOneSpectrum.ext he
  have hn : ppN pe = ppN pe' := by
    rw [ppN_eq_absNorm, ppN_eq_absNorm, h']
  unfold ppN at hn
  rw [← hv] at hn
  have hk : pe.2 + 1 = pe'.2 + 1 :=
    Nat.pow_right_injective (ppN_two_le_absNorm pe.1) hn
  exact Prod.ext hv (Nat.succ_injective hk)

/-- `grossenSum` is the prime-power sum of the weight of `ψ`. -/
theorem grossenSum_eq_ppSum (ψ : GrossenChar 𝔪 T) (X : ℝ) :
    grossenSum ψ X = ppSum ψ.weight ⌊X⌋₊ := by
  classical
  unfold grossenSum ppSum
  rw [Finset.sum_congr rfl fun pe _ => ppC_grossen ψ pe,
    ← Finset.sum_image (f := fun J : Ideal (𝓞 K) => (vonMangoldtK J : ℂ) * ψ.val J)
      (g := fun pe : HeightOneSpectrum (𝓞 K) × ℕ => pe.1.asIdeal ^ (pe.2 + 1))
      (fun a _ b _ h => primePow_injective h)]
  symm
  refine Finset.sum_subset ?_ ?_
  · intro J hJ
    obtain ⟨pe, hpe, rfl⟩ := Finset.mem_image.mp hJ
    rw [HeckeBridge.mem_idealsUpTo, ← ppN_eq_absNorm]
    exact mem_ppS.mp hpe
  · intro J hJ hJn
    by_contra hne
    have hv : vonMangoldtK J ≠ 0 := by
      intro h0
      apply hne
      rw [h0, Complex.ofReal_zero, zero_mul]
    obtain ⟨p, hp, hp0, m, hm, rfl⟩ := vonMangoldtK_ne_zero hv
    apply hJn
    refine Finset.mem_image.mpr ⟨(⟨p, hp, hp0⟩, m - 1), ?_, ?_⟩
    · rw [mem_ppS, ppN_eq_absNorm]
      show Ideal.absNorm (p ^ (m - 1 + 1)) ≤ ⌊X⌋₊
      rw [Nat.sub_add_cancel hm]
      exact HeckeBridge.mem_idealsUpTo.mp hJ
    · show p ^ (m - 1 + 1) = p ^ m
      rw [Nat.sub_add_cancel hm]

theorem natCast_pow_cpow' (N k : ℕ) (s : ℂ) :
    (((N ^ k : ℕ) : ℂ)) ^ s = ((N : ℂ) ^ s) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Nat.cast_mul, Complex.natCast_mul_natCast_cpow, ih, pow_succ]

/-- Comparison of `grossenSum ψ` with the twisted prime-power sum of a weight `w` agreeing with
`ψ N^{-it}` at the primes prime to `𝔪`. -/
theorem norm_grossenSum_sub_twisted_le (ψ : GrossenChar 𝔪 T) (w : UnitaryIdealWeight K) (t : ℝ)
    (h : AgreeTw ψ w t) (X : ℝ) :
    ‖grossenSum ψ X - ∑ pe ∈ ppS K ⌊X⌋₊, ppC w.1 pe * twF t (ppN pe)‖ ≤
      (𝔪.support.card : ℝ) * (Real.log (⌊X⌋₊ : ℝ) / Real.log 2 + 1) * Real.log (⌊X⌋₊ : ℝ) := by
  classical
  set N := ⌊X⌋₊ with hN
  rw [grossenSum_eq_ppSum]
  unfold ppSum
  rw [← Finset.sum_sub_distrib]
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
  set Bd : Finset (HeightOneSpectrum (𝓞 K) × ℕ) :=
    𝔪.support ×ˢ Finset.range (⌊Real.log (N : ℝ) / Real.log 2⌋₊ + 1) with hBd
  have hterm : ∀ pe ∈ ppS K N,
      ‖ppC ψ.weight pe - ppC w.1 pe * twF t (ppN pe)‖ ≤
        if pe ∈ Bd then Real.log (N : ℝ) else 0 := by
    intro pe hpe
    have hpN : ppN pe ≤ N := mem_ppS.mp hpe
    by_cases hmem : pe.1.asIdeal ∈ integralIdealsPrimeTo 𝔪
    · have he : ppC ψ.weight pe = ppC w.1 pe * twF t (ppN pe) := by
        unfold ppC twF ppN
        rw [natCast_pow_cpow', GrossenChar.weight_apply, h pe.1 hmem, mul_pow,
          Complex.ofReal_natCast]
        ring
      rw [he, sub_self, norm_zero]
      split_ifs
      · exact hlogN
      · exact le_rfl
    · have hsupp : pe.1 ∈ 𝔪.support := by
        by_contra hn
        exact hmem (NumberFieldArithmetic.mem_integralIdealsAway_iff_isPrimeTo.mpr
          (Ideal.isPrimeTo_asIdeal_iff.mpr hn))
      have hk : pe.2 < ⌊Real.log (N : ℝ) / Real.log 2⌋₊ + 1 := by
        have h1 : ((2 : ℝ)) ^ (pe.2 + 1) ≤ (N : ℝ) := by
          exact_mod_cast (two_pow_le_ppN pe).trans hpN
        have h2 : ((pe.2 + 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
          rw [← Real.log_pow]
          exact Real.log_le_log (by positivity) h1
        have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have h3 : ((pe.2 + 1 : ℕ) : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := by
          rw [le_div_iff₀ hl2]; exact h2
        have h4 : pe.2 + 1 ≤ ⌊Real.log (N : ℝ) / Real.log 2⌋₊ := Nat.le_floor h3
        omega
      have hB' : pe ∈ Bd := by
        rw [hBd]
        exact Finset.mem_product.mpr ⟨hsupp, Finset.mem_range.mpr hk⟩
      simp only [hB', ↓reduceIte]
      have h0 : ppC ψ.weight pe = 0 := by
        unfold ppC
        rw [GrossenChar.weight_apply, ψ.val_of_not_mem hmem, zero_pow (Nat.succ_ne_zero _),
          mul_zero]
      rw [h0, zero_sub, norm_neg, norm_mul, norm_twF t (ppN_pos pe), mul_one]
      refine (norm_ppC_le w pe).trans ?_
      exact Real.log_le_log (by exact_mod_cast ppN_pos pe) (by exact_mod_cast hpN)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.sum_filter]
  have hc : ((ppS K N).filter (· ∈ Bd)).card ≤ Bd.card :=
    Finset.card_le_card fun pe hpe => (Finset.mem_filter.mp hpe).2
  rw [Finset.sum_const, nsmul_eq_mul]
  have hBc : (Bd.card : ℝ) ≤
      (𝔪.support.card : ℝ) * (Real.log (N : ℝ) / Real.log 2 + 1) := by
    rw [hBd, Finset.card_product, Finset.card_range, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hf : ((⌊Real.log (N : ℝ) / Real.log 2⌋₊ : ℕ) : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 :=
      Nat.floor_le (div_nonneg hlogN hl2.le)
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  calc (((ppS K N).filter (· ∈ Bd)).card : ℝ) * Real.log (N : ℝ)
      ≤ (Bd.card : ℝ) * Real.log (N : ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hlogN
    _ ≤ _ := mul_le_mul_of_nonneg_right hBc hlogN

end Grossen

/-- The bad-prime term is `≤ 6 n B (log X)^3` for `q ≤ (log X)^B`. -/
theorem bad_le (q : ℕ) [NeZero q] {X B : ℝ} (hX : 1 ≤ X) (hL1 : 1 ≤ Real.log X) (hB : 0 < B)
    (hqL : (q : ℝ) ≤ Real.log X ^ B) :
    ((qMod K q).support.card : ℝ) * (Real.log (⌊X⌋₊ : ℝ) / Real.log 2 + 1) *
        Real.log (⌊X⌋₊ : ℝ) ≤
      6 * (Module.finrank ℤ (𝓞 K) : ℝ) * B * Real.log X ^ 3 := by
  set L : ℝ := Real.log X with hL
  set n : ℝ := (Module.finrank ℤ (𝓞 K) : ℝ) with hn
  set c : ℝ := ((qMod K q).support.card : ℝ) with hc
  have hL0 : 0 < L := by linarith
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have hl2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hcard : c * Real.log 2 ≤ n * Real.log q := by
    have h1 : ((2 : ℝ)) ^ (qMod K q).support.card ≤ (q : ℝ) ^ Module.finrank ℤ (𝓞 K) := by
      exact_mod_cast card_support_qMod (K := K) q
    have h2 := Real.log_le_log (by positivity) h1
    rwa [Real.log_pow, Real.log_pow] at h2
  have hlogq : Real.log q ≤ B * L := by
    have h1 : Real.log q ≤ Real.log (L ^ B) := Real.log_le_log hq0 hqL
    rw [Real.log_rpow hL0] at h1
    have h2 : Real.log L ≤ L := by
      have := Real.log_le_sub_one_of_pos hL0
      linarith
    have := mul_le_mul_of_nonneg_left h2 hB.le
    linarith
  have hc2 : c ≤ 2 * n * B * L := by
    have h1 : c * (1 / 2) ≤ c * Real.log 2 := mul_le_mul_of_nonneg_left hl2 hc0
    have h2 : n * Real.log q ≤ n * (B * L) := mul_le_mul_of_nonneg_left hlogq hn0
    linarith
  have hN1 : 1 ≤ ⌊X⌋₊ := Nat.floor_pos.mpr hX
  have hlN0 : 0 ≤ Real.log (⌊X⌋₊ : ℝ) := Real.log_natCast_nonneg _
  have hlN : Real.log (⌊X⌋₊ : ℝ) ≤ L :=
    Real.log_le_log (by exact_mod_cast hN1) (Nat.floor_le (by linarith))
  have hdiv : Real.log (⌊X⌋₊ : ℝ) / Real.log 2 + 1 ≤ 3 * L := by
    have h1 : Real.log (⌊X⌋₊ : ℝ) / Real.log 2 ≤ 2 * L := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  have hdiv0 : 0 ≤ Real.log (⌊X⌋₊ : ℝ) / Real.log 2 + 1 := by
    have : 0 ≤ Real.log (⌊X⌋₊ : ℝ) / Real.log 2 := div_nonneg hlN0 (by linarith)
    linarith
  have h2nBL : 0 ≤ 2 * n * B * L := by positivity
  calc c * (Real.log (⌊X⌋₊ : ℝ) / Real.log 2 + 1) * Real.log (⌊X⌋₊ : ℝ)
      ≤ (2 * n * B * L) * (3 * L) * L :=
        mul_le_mul (mul_le_mul hc2 hdiv hdiv0 h2nBL) hlN hlN0 (by positivity)
    _ = 6 * n * B * L ^ 3 := by ring

/-- **`GrossenPNT` from the cards.** `hW` is `weightPNT` (module `GrossenPNTAnalytic`). -/
theorem grossenPNT_of_cards (hW : WeightPNT) (hC : GrossenCards) (hZ : DedekindPsi) :
    GrossenPNT := by
  intro K _ _ A B hA hB
  obtain ⟨hG, hR, hT⟩ := hW
  obtain ⟨D, w₀, d₀, sg, hD, hsg, hZc, hcases⟩ := hC K
  obtain ⟨Ct, hCt0, hCt⟩ := hT K
  obtain ⟨CG, XG, hGen⟩ := hG K D A B hD hA hB w₀ d₀ hZc
  obtain ⟨CR, XR, hReal⟩ :=
    hR K D (A + B) (B + 1) hD (by linarith) (by linarith) w₀ d₀ hZc sg hsg
  obtain ⟨CD, hDed⟩ := hZ K w₀ hZc.one (A + B) (by linarith)
  obtain ⟨C₂, X₂, hC₂0, hX₂4, htw₂⟩ :=
    twist_pnt (K := K) A B Ct (max CR 0) hA hB hCt0 (le_max_right _ _)
  obtain ⟨C₃, X₃, hC₃0, hX₃4, htw₃⟩ :=
    twist_pnt (K := K) A B (Ct + 1) (max CD 0) hA hB (by linarith) (le_max_right _ _)
  obtain ⟨L₅, hL₅1, hL₅⟩ := exists_rpow_le_exp_half (A + (3 : ℕ))
  set n : ℝ := (Module.finrank ℤ (𝓞 K) : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  refine ⟨6 * n * B + (max CG 0 + C₂ + C₃),
    max (max XG (max X₂ X₃))
      (max (Real.exp L₅) (max ((max XR 1) ^ 2) (Real.exp (2 * 2 ^ B)))), ?_⟩
  intro X hX q _ hqL T hTL ψ
  have hXa := (le_max_left _ _).trans hX
  have hXb := (le_max_right _ _).trans hX
  have hXG : XG ≤ X := (le_max_left _ _).trans hXa
  have hX₂ : X₂ ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hXa
  have hX₃ : X₃ ≤ X := ((le_max_right _ _).trans (le_max_right _ _)).trans hXa
  have hX5 : Real.exp L₅ ≤ X := (le_max_left _ _).trans hXb
  have hXc := (le_max_right _ _).trans hXb
  have hXR2 : (max XR 1) ^ 2 ≤ X := (le_max_left _ _).trans hXc
  have hXe : Real.exp (2 * 2 ^ B) ≤ X := (le_max_right _ _).trans hXc
  have hX4 : 4 ≤ X := hX₂4.trans hX₂
  have hX0 : 0 < X := by linarith
  set L : ℝ := Real.log X with hL
  have hLL₅ : L₅ ≤ L := (Real.le_log_iff_exp_le hX0).mpr hX5
  have hL1 : 1 ≤ L := hL₅1.trans hLL₅
  have hL0 : 0 < L := by linarith
  have hLB : 2 * 2 ^ B ≤ L := (Real.le_log_iff_exp_le hX0).mpr hXe
  have h2B : (0 : ℝ) < 2 ^ B := Real.rpow_pos_of_pos (by norm_num) B
  set R : ℝ := Real.sqrt X with hRdef
  have hRe : R = Real.exp (L / 2) := sqrt_eq_exp_half hX0
  have hRR : R * R = X := Real.mul_self_sqrt hX0.le
  have hR0 : 0 ≤ R := Real.sqrt_nonneg X
  have hR2 : 2 ≤ R := by
    by_contra h
    push Not at h
    nlinarith
  have hRX : R ≤ X := by nlinarith
  have hRM : max XR 1 ≤ R := by
    have hM1 : (1 : ℝ) ≤ max XR 1 := le_max_right _ _
    by_contra h
    push Not at h
    nlinarith
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hS0 : 0 ≤ T.size := by
    unfold InfType.size
    exact Finset.sum_nonneg fun w _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hLA : 0 < L ^ (-A) := Real.rpow_pos_of_pos hL0 _
  set Y : ℝ := X * L ^ (-A) with hY
  have hY0 : 0 ≤ Y := mul_nonneg hX0.le hLA.le
  have hL3 : L ^ 3 ≤ Y := by
    have h1 : L ^ (A + (3 : ℕ)) ≤ R := hRe ▸ hL₅ L hLL₅
    rw [Real.rpow_add_natCast hL0.ne'] at h1
    have h2 : L ^ 3 = L ^ A * L ^ 3 * L ^ (-A) := by
      rw [Real.rpow_neg hL0.le]
      field_simp
    rw [h2, hY]
    exact mul_le_mul_of_nonneg_right (h1.trans hRX) hLA.le
  have hRHS : (6 * n * B + (max CG 0 + C₂ + C₃)) * X * L ^ (-A) =
      6 * n * B * Y + max CG 0 * Y + C₂ * Y + C₃ * Y := by rw [hY]; ring
  have hC₂Y : 0 ≤ C₂ * Y := mul_nonneg hC₂0 hY0
  have hC₃Y : 0 ≤ C₃ * Y := mul_nonneg hC₃0 hY0
  have hCGY : 0 ≤ max CG 0 * Y := mul_nonneg (le_max_right _ _) hY0
  have hbad : ∀ (w : UnitaryIdealWeight K) (t : ℝ), AgreeTw ψ w t →
      ‖grossenSum ψ X - ∑ pe ∈ ppS K ⌊X⌋₊, ppC w.1 pe * twF t (ppN pe)‖ ≤ 6 * n * B * Y := by
    intro w t hag
    refine ((norm_grossenSum_sub_twisted_le ψ w t hag X).trans
      (bad_le q (by linarith) hL1 hB hqL)).trans ?_
    exact mul_le_mul_of_nonneg_left hL3 (by positivity)
  -- facts about `j ∈ [√X, X]`
  have hjf : ∀ j : ℕ, R ≤ (j : ℝ) → j ≤ ⌊X⌋₊ →
      L / 2 ≤ Real.log (j : ℝ) ∧ (2 : ℝ) ≤ (j : ℝ) := by
    intro j hRj _
    refine ⟨?_, hR2.trans hRj⟩
    have h1 : Real.log R = L / 2 := Real.log_sqrt hX0.le
    rw [← h1]
    exact Real.log_le_log (by linarith) hRj
  rcases hcases q T ψ with hgen | hreal | hprin
  · -- generic
    obtain ⟨hnp, w₁, w₂, d₁, d₂, hag, hsq, c1, c2, hp1, hp2⟩ := hgen
    have hmain : grossenMain ψ X = 0 := by
      unfold grossenMain
      split_ifs with h
      · exact absurd h hnp
      · rfl
    have h1 := hGen X hXG q hq1 hqL T.size hS0 hTL w₁ w₂ d₁ d₂ hsq c1 c2 hp1 hp2
    have h2 := hbad w₁ 0 hag
    have e : ∑ pe ∈ ppS K ⌊X⌋₊, ppC w₁.1 pe * twF 0 (ppN pe) = ppSum w₁.1 ⌊X⌋₊ := by
      unfold ppSum
      refine Finset.sum_congr rfl fun pe _ => ?_
      have : twF 0 (ppN pe) = 1 := by simp [twF]
      rw [this, mul_one]
    rw [e] at h2
    rw [hmain, sub_zero, hRHS]
    have h3 := norm_add_le (grossenSum ψ X - ppSum w₁.1 ⌊X⌋₊) (ppSum w₁.1 ⌊X⌋₊)
    rw [sub_add_cancel] at h3
    have h4 : CG * X * L ^ (-A) ≤ max CG 0 * Y := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hY0
    linarith
  · -- real twist
    obtain ⟨hnp, t, w₁, d₁, ht, hag, hreal', c1, hp1, hdual, hsieg⟩ := hreal
    have hmain : grossenMain ψ X = 0 := by
      unfold grossenMain
      split_ifs with h
      · exact absurd h hnp
      · rfl
    have htriv : ∀ j : ℕ, 1 ≤ j →
        ‖ppSum w₁.1 j - 0 * (j : ℂ)‖ ≤ Ct * (j : ℝ) * (1 + Real.log (j : ℝ)) := by
      intro j _
      rw [zero_mul, sub_zero]
      exact hCt w₁ j
    have hgood : ∀ j : ℕ, Real.sqrt X ≤ (j : ℝ) → j ≤ ⌊X⌋₊ →
        ‖ppSum w₁.1 j - 0 * (j : ℂ)‖ ≤
          max CR 0 * (j : ℝ) * (Real.log X / 2) ^ (-(A + B)) := by
      intro j hRj hjN
      rw [zero_mul, sub_zero]
      obtain ⟨hl1, hj2⟩ := hjf j hRj hjN
      have hXRj : XR ≤ (j : ℝ) := (le_max_left XR 1).trans (hRM.trans hRj)
      have hlj0 : 0 < Real.log (j : ℝ) := by linarith
      have h2Blj : (2 : ℝ) ^ B ≤ Real.log (j : ℝ) := by linarith
      have hqj : (q : ℝ) ≤ Real.log (j : ℝ) ^ (B + 1) := by
        calc (q : ℝ) ≤ L ^ B := hqL
          _ ≤ (2 * Real.log (j : ℝ)) ^ B := Real.rpow_le_rpow hL0.le (by linarith) hB.le
          _ = 2 ^ B * Real.log (j : ℝ) ^ B := Real.mul_rpow (by norm_num) hlj0.le
          _ ≤ Real.log (j : ℝ) * Real.log (j : ℝ) ^ B :=
              mul_le_mul_of_nonneg_right h2Blj (Real.rpow_nonneg hlj0.le _)
          _ = Real.log (j : ℝ) ^ (B + 1) := by rw [Real.rpow_add_one hlj0.ne']; ring
      have h := hReal (j : ℝ) hXRj q hq1 hqj w₁ d₁ hreal' c1 hp1 hdual hsieg
      rw [Nat.floor_natCast] at h
      refine h.trans ?_
      have hδj : Real.log (j : ℝ) ^ (-(A + B)) ≤ (L / 2) ^ (-(A + B)) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hl1 (by linarith)
      have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      calc CR * (j : ℝ) * Real.log (j : ℝ) ^ (-(A + B))
          ≤ max CR 0 * (j : ℝ) * Real.log (j : ℝ) ^ (-(A + B)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hj0)
              (Real.rpow_nonneg hlj0.le _)
        _ ≤ max CR 0 * (j : ℝ) * (L / 2) ^ (-(A + B)) :=
            mul_le_mul_of_nonneg_left hδj (mul_nonneg (le_max_right _ _) hj0)
    have h1 := htw₂ X hX₂ w₁ 0 t (ht.trans hTL) (by simp) htriv hgood
    rw [zero_mul, sub_zero] at h1
    have h2 := hbad w₁ t hag
    rw [hmain, sub_zero, hRHS]
    have h3 := norm_add_le
      (grossenSum ψ X - ∑ pe ∈ ppS K ⌊X⌋₊, ppC w₁.1 pe * twF t (ppN pe))
      (∑ pe ∈ ppS K ⌊X⌋₊, ppC w₁.1 pe * twF t (ppN pe))
    rw [sub_add_cancel] at h3
    have h4 : C₂ * X * L ^ (-A) = C₂ * Y := by rw [hY]; ring
    linarith
  · -- principal twist
    have hmain : grossenMain ψ X = twG hprin.choose X := by
      unfold grossenMain twG
      split_ifs with h
      · show (X : ℂ) ^ (1 + ((Exists.choose h : ℝ) : ℂ) * Complex.I) /
            (1 + ((Exists.choose h : ℝ) : ℂ) * Complex.I) =
          (X : ℂ) ^ (((Exists.choose h : ℝ) : ℂ) * Complex.I + 1) /
            (((Exists.choose h : ℝ) : ℂ) * Complex.I + 1)
        rw [add_comm]
      · exact absurd hprin h
    obtain ⟨hTt, hval⟩ := hprin.choose_spec
    set t : ℝ := hprin.choose with htdef
    have hag : AgreeTw ψ w₀ t := fun v hv => by rw [hval _ hv, hZc.one v, one_mul]
    have ht : |t| ≤ T.size := by
      obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
      have h1 : |T.t w| ≤ T.size := by
        unfold InfType.size
        exact (le_add_of_nonneg_left (abs_nonneg _)).trans
          (Finset.single_le_sum (f := fun w => |(T.k w : ℝ)| + |T.t w|)
            (fun i _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ w))
      have hm : (1 : ℝ) ≤ (w.mult : ℝ) := InfinitePlace.one_le_mult
      have h2 : |t| ≤ |T.t w| := by
        rw [(hTt w).1, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ (w.mult : ℝ))]
        exact le_mul_of_one_le_right (abs_nonneg t) hm
      exact h2.trans h1
    have htriv : ∀ j : ℕ, 1 ≤ j →
        ‖ppSum w₀.1 j - 1 * (j : ℂ)‖ ≤ (Ct + 1) * (j : ℝ) * (1 + Real.log (j : ℝ)) := by
      intro j hj1
      have h1 := hCt w₀ j
      have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      have hlog : 0 ≤ Real.log (j : ℝ) := Real.log_natCast_nonneg j
      have h2 : (j : ℝ) ≤ (j : ℝ) * (1 + Real.log (j : ℝ)) :=
        le_mul_of_one_le_right hj0 (by linarith)
      have h3 : ‖(1 : ℂ) * (j : ℂ)‖ = (j : ℝ) := by simp
      have h4 := norm_sub_le (ppSum w₀.1 j) (1 * (j : ℂ))
      have h5 : (Ct + 1) * (j : ℝ) * (1 + Real.log (j : ℝ)) =
          Ct * (j : ℝ) * (1 + Real.log (j : ℝ)) + (j : ℝ) * (1 + Real.log (j : ℝ)) := by ring
      linarith
    have hgood : ∀ j : ℕ, Real.sqrt X ≤ (j : ℝ) → j ≤ ⌊X⌋₊ →
        ‖ppSum w₀.1 j - 1 * (j : ℂ)‖ ≤
          max CD 0 * (j : ℝ) * (Real.log X / 2) ^ (-(A + B)) := by
      intro j hRj hjN
      obtain ⟨hl1, hj2⟩ := hjf j hRj hjN
      have hlj0 : 0 < Real.log (j : ℝ) := by linarith
      have h := hDed (j : ℝ) hj2
      rw [Nat.floor_natCast, Complex.ofReal_natCast] at h
      rw [one_mul]
      refine h.trans ?_
      have hδj : Real.log (j : ℝ) ^ (-(A + B)) ≤ (L / 2) ^ (-(A + B)) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hl1 (by linarith)
      have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      calc CD * (j : ℝ) * Real.log (j : ℝ) ^ (-(A + B))
          ≤ max CD 0 * (j : ℝ) * Real.log (j : ℝ) ^ (-(A + B)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hj0)
              (Real.rpow_nonneg hlj0.le _)
        _ ≤ max CD 0 * (j : ℝ) * (L / 2) ^ (-(A + B)) :=
            mul_le_mul_of_nonneg_left hδj (mul_nonneg (le_max_right _ _) hj0)
    have h1 := htw₃ X hX₃ w₀ 1 t (ht.trans hTL) (by simp) htriv hgood
    rw [one_mul] at h1
    have h2 := hbad w₀ t hag
    rw [hmain, hRHS]
    have h3 := norm_add_le
      (grossenSum ψ X - ∑ pe ∈ ppS K ⌊X⌋₊, ppC w₀.1 pe * twF t (ppN pe))
      ((∑ pe ∈ ppS K ⌊X⌋₊, ppC w₀.1 pe * twF t (ppN pe)) - twG t X)
    rw [sub_add_sub_cancel] at h3
    have h4 : C₃ * X * L ^ (-A) = C₃ * Y := by rw [hY]; ring
    linarith

end ManinKP.Kai
