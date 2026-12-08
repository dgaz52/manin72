module

public import Mathproof.Manin72Full.ZywinaBalanceLocal

@[expose] public section

/-! # Lane 20: Zywina Lemma 3.1(e),(f) (the λ-balance) and the composed Lemma 3.1

Zywina, arXiv 2505.16960, proof of Lemma 3.1, equations (3.4), (3.5).

* `card_pow_two` : finite subgroups of `F^×/F^×²` have order a power of `2`.
* `exists_nonsq_primes` : any number of primes outside a finite set where `D` is not a local square,
  from lane 9's `MultiquadraticFrobenius` (`u = D`, `ε = 1`).
* `cHalf v`, `cTwo v` : Zywina Lemma 2.3(i), (iv) centres (global elements): `(1, −1−π)`
  (`λ = 1/2`, `v(a+b) = 1`) and `(−1/2, 1/2+π²)` (`λ = 2`, `v(a+b) = 2`, `−2a(a+b) = π²`).
* `zywina_hf0` : lane 15's missing `hf0`, together with Lemma 3.1(e) (`J` odd).
* `zywina_lemma31` : Lemma 3.1 complete: `Lemma31g` for `Φ₁`, `Φ_D`, `hf` (lane 16's form),
  neighbourhoods, (e) in lane 19's `zywina_lemma38` form, and `hΦ` (lane 13's form).
-/

namespace ManinKP.ZywinaBalance

open Filter Topology ManinKP.ZywinaPhiHat ManinKP.ZywinaRegions ManinKP.ZywinaDyadic
  ManinKP.ZywinaCount ManinKP.ZywinaSelmer
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField

section Pow

variable {F : Type*} [Field F]

/-- Finite subgroups of `F^×/F^×²` have order a power of `2`. -/
theorem card_pow_two (H : Subgroup (SqCl F)) [Finite H] : ∃ k : ℕ, Nat.card H = 2 ^ k := by
  have hp : IsPGroup 2 H := fun g => ⟨1, by
    ext1; simp only [pow_one, Subgroup.coe_pow, OneMemClass.coe_one, sq]
    exact sqClass_mul_self (g : SqCl F)⟩
  exact hp.exists_card_eq

end Pow

section Primes

variable {K : Type} [Field K] [NumberField K]

/-- `n` distinct primes outside `T` at which `D` is not a local square (lane 9's
`MultiquadraticFrobenius` with one generator `D` and sign `1`). -/
theorem exists_nonsq_primes (hMF : MultiquadraticFrobenius) {D : K} (hDns : ¬ IsSquare D)
    (T : Finset (HeightOneSpectrum (𝓞 K))) (n : ℕ) :
    ∃ s : Finset (HeightOneSpectrum (𝓞 K)), s.card = n ∧ Disjoint T s ∧
      ∀ v ∈ s, ¬ IsLocSq v D := by
  classical
  have hD0 : D ≠ 0 := fun h => hDns ⟨0, by rw [h]; ring⟩
  induction n with
  | zero => exact ⟨∅, rfl, Finset.disjoint_empty_right _, by simp⟩
  | succ n ih =>
    obtain ⟨s, hs, hTs, hns⟩ := ih
    obtain ⟨p, hp, hpD⟩ := hMF K 1 (fun _ => D) (fun _ => 1) (fun _ => hD0) (by
      intro t ht
      rcases Finset.eq_empty_or_nonempty t with rfl | ⟨i, hi⟩
      · simp
      · exfalso
        have : t = {i} := Finset.eq_singleton_iff_unique_mem.2 ⟨hi, fun j _ => Subsingleton.elim _ _⟩
        rw [this, Finset.prod_singleton] at ht
        exact hDns ht) (T ∪ s)
    have hpD' : ¬ IsLocSq p D := fun h => by
      have := (hpD 0).1 h; exact absurd this (by decide)
    have hpT : p ∉ T := fun h => hp (Finset.mem_union_left _ h)
    have hps : p ∉ s := fun h => hp (Finset.mem_union_right _ h)
    refine ⟨insert p s, by rw [Finset.card_insert_of_notMem hps, hs], ?_, ?_⟩
    · rw [Finset.disjoint_insert_right]; exact ⟨hpT, hTs⟩
    · intro v hv
      rcases Finset.mem_insert.1 hv with rfl | hv
      · exact hpD'
      · exact hns v hv

end Primes

section Centres

variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

/-- A uniformizer of `v` in `K`. -/
noncomputable def piK : K := (v.valuation_exists_uniformizer K).choose

theorem val_piK : v.valuation K (piK v) = WithZero.exp (-1) :=
  (v.valuation_exists_uniformizer K).choose_spec

theorem piK_ne_zero : piK v ≠ 0 := fun h => by
  have := val_piK v; rw [h, map_zero] at this; exact WithZero.zero_ne_coe this

theorem valK_two (hv2 : (2 : 𝓞 K) ∉ v.asIdeal) : v.valuation K 2 = 1 := by
  rw [← val_algebraMap, map_ofNat]; exact ManinKP.TauHilbert.adicCompletion_val_two v hv2

/-- Zywina Lemma 2.3(i) centre `(1, −1−π)` (valuations `(0, 1, 0)`). -/
noncomputable def cHalf : v.adicCompletion K × v.adicCompletion K :=
  (algebraMap K _ 1, algebraMap K _ (-1 - piK v))

/-- Zywina Lemma 2.3(iv) centre `(−1/2, 1/2+π²)` (valuations `(0, 2, 0)`, `−2a(a+b) = π²`). -/
noncomputable def cTwo : v.adicCompletion K × v.adicCompletion K :=
  (algebraMap K _ (-1 / 2), algebraMap K _ (1 / 2 + piK v ^ 2))

theorem nondeg_of_K {a b : K} (ha : a ≠ 0) (hab : a + b ≠ 0) (hamb : a - b ≠ 0) :
    algebraMap K (v.adicCompletion K) a ≠ 0 ∧
      algebraMap K (v.adicCompletion K) a + algebraMap K (v.adicCompletion K) b ≠ 0 ∧
      algebraMap K (v.adicCompletion K) a - algebraMap K (v.adicCompletion K) b ≠ 0 := by
  refine ⟨(map_ne_zero _).2 ha, ?_, ?_⟩
  · rw [← map_add]; exact (map_ne_zero _).2 hab
  · rw [← map_sub]; exact (map_ne_zero _).2 hamb

theorem ne_of_val {x y : K} (h : v.valuation K x ≠ v.valuation K y) : x ≠ y := fun e => h (by rw [e])

theorem cHalf_nondeg (hv2 : (2 : 𝓞 K) ∉ v.asIdeal) :
    (cHalf v).1 ≠ 0 ∧ (cHalf v).1 + (cHalf v).2 ≠ 0 ∧ (cHalf v).1 - (cHalf v).2 ≠ 0 := by
  refine nondeg_of_K v one_ne_zero ?_ ?_
  · rw [show (1 : K) + (-1 - piK v) = -piK v by ring]; exact neg_ne_zero.2 (piK_ne_zero v)
  · rw [show (1 : K) - (-1 - piK v) = 2 + piK v by ring]
    intro h
    have e : piK v = -2 := by linear_combination h
    have := val_piK v
    rw [e, Valuation.map_neg, valK_two v hv2] at this
    rw [← WithZero.exp_zero, WithZero.exp_inj] at this
    norm_num at this

theorem cTwo_nondeg :
    (cTwo v).1 ≠ 0 ∧ (cTwo v).1 + (cTwo v).2 ≠ 0 ∧ (cTwo v).1 - (cTwo v).2 ≠ 0 := by
  refine nondeg_of_K v (by norm_num) ?_ ?_
  · rw [show (-1 / 2 : K) + (1 / 2 + piK v ^ 2) = piK v ^ 2 by ring]
    exact pow_ne_zero 2 (piK_ne_zero v)
  · rw [show (-1 / 2 : K) - (1 / 2 + piK v ^ 2) = -(1 + piK v ^ 2) by ring]
    refine neg_ne_zero.2 fun h => ?_
    have e : piK v ^ 2 = -1 := by linear_combination h
    have := congrArg (v.valuation K) e
    rw [map_pow, val_piK, Valuation.map_neg, map_one, ← WithZero.exp_nsmul,
      ← WithZero.exp_zero, WithZero.exp_inj] at this
    norm_num at this

theorem card_phiCentre_alg (d a b : K) :
    Nat.card (phiCentre v d (algebraMap K (v.adicCompletion K) a)
        (algebraMap K (v.adicCompletion K) b)) =
      finCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) v := by
  unfold phiCentre finCard; rw [phiCoeffs_algebraMap]

theorem cHalf_card_one (hv2 : (2 : 𝓞 K) ∉ v.asIdeal) :
    Nat.card (phiCentre v 1 (cHalf v).1 (cHalf v).2) = 2 := by
  rw [cHalf, card_phiCentre_alg]
  refine finCard_eq_two_of_case010_one v hv2 (map_one _) ?_
  rw [show (1 : K) + (-1 - piK v) = -piK v by ring, Valuation.map_neg, val_piK]

theorem cHalf_card_D (hv2 : (2 : 𝓞 K) ∉ v.asIdeal) {D : K} (hD : v.valuation K D = 1)
    (hns : ¬ IsLocSq v D) : Nat.card (phiCentre v D (cHalf v).1 (cHalf v).2) = 4 := by
  rw [cHalf, card_phiCentre_alg]
  refine finCard_eq_four_of_case010_nonsq v hv2 (map_one _) ?_ hD hns
  rw [show (1 : K) + (-1 - piK v) = -piK v by ring, Valuation.map_neg, val_piK]

theorem cTwo_vals (hv2 : (2 : 𝓞 K) ∉ v.asIdeal) :
    v.valuation K (-1 / 2) = 1 ∧ v.valuation K (-1 / 2 + (1 / 2 + piK v ^ 2)) = WithZero.exp (-2) ∧
      IsSquare (algebraMap K (v.adicCompletion K) (-2 * (-1 / 2) * (-1 / 2 + (1 / 2 + piK v ^ 2)))) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show (-1 / 2 : K) = -(2⁻¹) by ring, Valuation.map_neg, map_inv₀, valK_two v hv2, inv_one]
  · rw [show (-1 / 2 : K) + (1 / 2 + piK v ^ 2) = piK v ^ 2 by ring, map_pow, val_piK,
      ← WithZero.exp_nsmul]; norm_num
  · rw [show (-2 * (-1 / 2) * (-1 / 2 + (1 / 2 + piK v ^ 2)) : K) = piK v ^ 2 by ring, map_pow]
    exact ⟨_, sq _⟩

theorem cTwo_card_one (hv2 : (2 : 𝓞 K) ∉ v.asIdeal) :
    Nat.card (phiCentre v 1 (cTwo v).1 (cTwo v).2) = 4 := by
  obtain ⟨h1, h2, h3⟩ := cTwo_vals v hv2
  rw [cTwo, card_phiCentre_alg]
  exact finCard_eq_four_of_case020_sq v hv2 h1 h2 h3

theorem cTwo_card_D (hv2 : (2 : 𝓞 K) ∉ v.asIdeal) {D : K} (hD : v.valuation K D = 1)
    (hns : ¬ IsLocSq v D) : Nat.card (phiCentre v D (cTwo v).1 (cTwo v).2) = 2 := by
  obtain ⟨h1, h2, h3⟩ := cTwo_vals v hv2
  rw [cTwo, card_phiCentre_alg]
  exact finCard_eq_two_of_case020_nonsq v hv2 h1 h2 hD h3 hns

theorem cHalf_val_add : Valued.v ((cHalf v).1 + (cHalf v).2) = WithZero.exp (-1) := by
  rw [cHalf, ← map_add, val_algebraMap, show (1 : K) + (-1 - piK v) = -piK v by ring,
    Valuation.map_neg, val_piK]

theorem cTwo_val_add (hv2 : (2 : 𝓞 K) ∉ v.asIdeal) :
    Valued.v ((cTwo v).1 + (cTwo v).2) = WithZero.exp (-2) := by
  rw [cTwo, ← map_add, val_algebraMap]; exact (cTwo_vals v hv2).2.1

end Centres

section Balance

variable {K : Type} [Field K] [NumberField K]

/-- **Zywina (3.4), (3.5): the λ-balance on `S0 ∪ S1o`** (lane 15's missing `hf0`) **and
Lemma 3.1(e)**. Given arbitrary centres `c0` (used on `S0`), there are a finite set `S1o` of primes
outside `S0` at which `D` is not a local square, a subset `J ⊆ S1o` of odd size, and centres `c1`
(equal to `c0` off `S1o`; `(1, −1−π)` on `J`, `(−1/2, 1/2+π²)` on `S1o \ J`) such that
`∏_{S0 ∪ S1o} |Φ_{1,v}| = ∏_{S0 ∪ S1o} |Φ_{D,v}|`. With `2^i`, `2^j` the `S0` products,
`|J| = 2i+1` (each contributes `2 : 4`) and `|S1o \ J| = i+j+1` (each `4 : 2`). -/
theorem zywina_hf0 [DecidableEq (HeightOneSpectrum (𝓞 K))] (hMF : MultiquadraticFrobenius)
    (S0 : Finset (HeightOneSpectrum (𝓞 K)))
    (hdy : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S0) {D : K}
    (hDns : ¬ IsSquare D) (hD : ∀ v ∉ S0, v.valuation K D = 1)
    (c0 : ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletion K × v.adicCompletion K) :
    ∃ (S1o J : Finset (HeightOneSpectrum (𝓞 K)))
      (c1 : ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletion K × v.adicCompletion K),
      Disjoint S0 S1o ∧ J ⊆ S1o ∧ (∀ v ∉ S1o, c1 v = c0 v) ∧
      (∀ v ∈ S1o, (c1 v).1 ≠ 0 ∧ (c1 v).1 + (c1 v).2 ≠ 0 ∧ (c1 v).1 - (c1 v).2 ≠ 0) ∧
      ∏ v ∈ S0 ∪ S1o, Nat.card (phiCentre v 1 (c1 v).1 (c1 v).2) =
        ∏ v ∈ S0 ∪ S1o, Nat.card (phiCentre v D (c1 v).1 (c1 v).2) ∧
      Odd J.card ∧
      (∀ v ∈ S1o, (2 : 𝓞 K) ∉ v.asIdeal ∧ v.valuation K D = 1 ∧ ¬ IsLocSq v D) ∧
      (∀ v ∈ J, Valued.v ((c1 v).1 + (c1 v).2) = WithZero.exp (-1)) ∧
      (∀ v ∈ S1o, v ∉ J → Valued.v ((c1 v).1 + (c1 v).2) = WithZero.exp (-2)) := by
  haveI : ∀ v : HeightOneSpectrum (𝓞 K), Finite (SqCl (v.adicCompletion K)) := finite_sqCl
  choose k1 hk1 using fun v : HeightOneSpectrum (𝓞 K) =>
    card_pow_two (phiCentre v 1 (c0 v).1 (c0 v).2)
  choose kD hkD using fun v : HeightOneSpectrum (𝓞 K) =>
    card_pow_two (phiCentre v D (c0 v).1 (c0 v).2)
  set i := ∑ v ∈ S0, k1 v
  set j := ∑ v ∈ S0, kD v
  obtain ⟨s, hs, hS0s, hns⟩ := exists_nonsq_primes hMF hDns S0 ((2 * i + 1) + (i + j + 1))
  obtain ⟨J, hJs, hJc⟩ := Finset.exists_subset_card_eq (show 2 * i + 1 ≤ s.card by omega)
  have hsJ : (s \ J).card + J.card = s.card := Finset.card_sdiff_add_card_eq_card hJs
  have hloc : ∀ v ∈ s, (2 : 𝓞 K) ∉ v.asIdeal ∧ v.valuation K D = 1 ∧ ¬ IsLocSq v D := by
    intro v hv
    have hv0 : v ∉ S0 := fun h => Finset.disjoint_left.1 hS0s h hv
    exact ⟨fun h => hv0 (hdy v h), hD v hv0, hns v hv⟩
  let c1 : ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletion K × v.adicCompletion K :=
    fun v => if v ∈ J then cHalf v else if v ∈ s then cTwo v else c0 v
  have hcJ : ∀ v ∈ J, c1 v = cHalf v := fun v hv => if_pos hv
  have hcT : ∀ v ∈ s, v ∉ J → c1 v = cTwo v := fun v hv hvJ => by
    simp only [c1, if_neg hvJ, if_pos hv]
  have hc0 : ∀ v ∉ s, c1 v = c0 v := fun v hv => by
    simp only [c1, if_neg (fun h => hv (hJs h)), if_neg hv]
  refine ⟨s, J, c1, hS0s, hJs, hc0, fun v hv => ?_, ?_, by rw [hJc]; exact odd_two_mul_add_one i,
    hloc, fun v hv => by rw [hcJ v hv]; exact cHalf_val_add v,
    fun v hv hvJ => by rw [hcT v hv hvJ]; exact cTwo_val_add v (hloc v hv).1⟩
  · by_cases hvJ : v ∈ J
    · rw [hcJ v hvJ]; exact cHalf_nondeg v (hloc v hv).1
    · rw [hcT v hv hvJ]; exact cTwo_nondeg v
  · -- the balance
    have hS0 : ∀ (d : K) (k : HeightOneSpectrum (𝓞 K) → ℕ),
        (∀ v, Nat.card (phiCentre v d (c0 v).1 (c0 v).2) = 2 ^ k v) →
        ∏ v ∈ S0, Nat.card (phiCentre v d (c1 v).1 (c1 v).2) = 2 ^ ∑ v ∈ S0, k v := by
      intro d k hk
      rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun v hv => ?_
      rw [hc0 v (Finset.disjoint_left.1 hS0s hv), hk v]
    have hsplit : ∀ d : K, ∏ v ∈ S0 ∪ s, Nat.card (phiCentre v d (c1 v).1 (c1 v).2) =
        (∏ v ∈ S0, Nat.card (phiCentre v d (c1 v).1 (c1 v).2)) *
          ((∏ v ∈ s \ J, Nat.card (phiCentre v d (c1 v).1 (c1 v).2)) *
            ∏ v ∈ J, Nat.card (phiCentre v d (c1 v).1 (c1 v).2)) := fun d => by
      rw [Finset.prod_union hS0s, Finset.prod_sdiff hJs]
    have hJ1 : ∏ v ∈ J, Nat.card (phiCentre v 1 (c1 v).1 (c1 v).2) = 2 ^ J.card := by
      rw [← Finset.prod_const]; refine Finset.prod_congr rfl fun v hv => ?_
      rw [hcJ v hv]; exact cHalf_card_one v (hloc v (hJs hv)).1
    have hJD : ∏ v ∈ J, Nat.card (phiCentre v D (c1 v).1 (c1 v).2) = 4 ^ J.card := by
      rw [← Finset.prod_const]; refine Finset.prod_congr rfl fun v hv => ?_
      obtain ⟨h2, h3, h4⟩ := hloc v (hJs hv)
      rw [hcJ v hv]; exact cHalf_card_D v h2 h3 h4
    have hT1 : ∏ v ∈ s \ J, Nat.card (phiCentre v 1 (c1 v).1 (c1 v).2) = 4 ^ (s \ J).card := by
      rw [← Finset.prod_const]; refine Finset.prod_congr rfl fun v hv => ?_
      obtain ⟨hvs, hvJ⟩ := Finset.mem_sdiff.1 hv
      rw [hcT v hvs hvJ]; exact cTwo_card_one v (hloc v hvs).1
    have hTD : ∏ v ∈ s \ J, Nat.card (phiCentre v D (c1 v).1 (c1 v).2) = 2 ^ (s \ J).card := by
      rw [← Finset.prod_const]; refine Finset.prod_congr rfl fun v hv => ?_
      obtain ⟨hvs, hvJ⟩ := Finset.mem_sdiff.1 hv
      obtain ⟨h2, h3, h4⟩ := hloc v hvs
      rw [hcT v hvs hvJ]; exact cTwo_card_D v h2 h3 h4
    rw [hsplit, hsplit, hS0 1 k1 hk1, hS0 D kD hkD, hJ1, hJD, hT1, hTD,
      show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add,
      ← pow_add]
    congr 1
    omega

/-- **Zywina Lemma 3.1, complete.** Inputs: lane 9's named hypotheses `WeakApproxSquareClasses`
(for (g)) and `MultiquadraticFrobenius` (inert primes for (e), (f)); `S0` containing the dyadic
primes and those where `D` is not a unit (put lane 16's `exists_classGroup_trivial` set into it);
`D` not a square in `K`; any nondegenerate centres `c0` on `S0` (Zywina: `(1, b_p)`,
`b_p ∈ n₀ p O_p`, which gives (c), (d)).
Output, with `Φ_d v := phiCentre v d (c v).1 (c v).2`:
* `Disjoint S0 S1`, `c = c0` on `S0`, nondegenerate centres and open regions `U_v` on `S0 ∪ S1`;
* (g): `Lemma31g S0 S1 Φ_1`, `Lemma31g S0 S1 Φ_D` (lane 16's form);
* (f): `∏_{S0 ∪ S1} |Φ_1| = ∏_{S0 ∪ S1} |Φ_D|` (lane 16's `hf`);
* (e): `J ⊆ S1` of odd size, `D` a unit nonsquare at `v ∈ J`, `v(a+b)` odd on `J` and even on
  `S1 \ J`, both at the centres and, for every global `(a, b)` in the regions, in exactly the
  `hJ` / `hgen` shape of lane 19's `zywina_lemma38` (`x = a + b`);
* (a): lane 13's `hΦ` for `d = 1` and `d = D` on `S0 ∪ S1`. -/
theorem zywina_lemma31 [DecidableEq (HeightOneSpectrum (𝓞 K))]
    (hW : WeakApproxSquareClasses) (hMF : MultiquadraticFrobenius)
    (S0 : Finset (HeightOneSpectrum (𝓞 K)))
    (hdy : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S0) {D : K}
    (hDns : ¬ IsSquare D) (hD : ∀ v ∉ S0, v.valuation K D = 1)
    (c0 : ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletion K × v.adicCompletion K)
    (hc0 : ∀ v ∈ S0, (c0 v).1 ≠ 0 ∧ (c0 v).1 + (c0 v).2 ≠ 0 ∧ (c0 v).1 - (c0 v).2 ≠ 0) :
    ∃ (S1 J : Finset (HeightOneSpectrum (𝓞 K)))
      (c : ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletion K × v.adicCompletion K),
      Disjoint S0 S1 ∧ J ⊆ S1 ∧ (∀ v ∈ S0, c v = c0 v) ∧
      (∀ v ∈ S0 ∪ S1, (c v).1 ≠ 0 ∧ (c v).1 + (c v).2 ≠ 0 ∧ (c v).1 - (c v).2 ≠ 0) ∧
      (∀ v ∈ S0 ∪ S1, regionU v 1 (c v).1 (c v).2 ∈ 𝓝 ((c v).1, (c v).2) ∧
        regionU v D (c v).1 (c v).2 ∈ 𝓝 ((c v).1, (c v).2)) ∧
      Lemma31g S0 S1 (fun v => phiCentre v 1 (c v).1 (c v).2) ∧
      Lemma31g S0 S1 (fun v => phiCentre v D (c v).1 (c v).2) ∧
      ∏ v ∈ S0 ∪ S1, Nat.card (phiCentre v 1 (c v).1 (c v).2) =
        ∏ v ∈ S0 ∪ S1, Nat.card (phiCentre v D (c v).1 (c v).2) ∧
      Odd J.card ∧
      (∀ v ∈ S1, (2 : 𝓞 K) ∉ v.asIdeal ∧ v.valuation K D = 1) ∧
      (∀ v ∈ J, ¬ IsLocSq v D ∧ Valued.v ((c v).1 + (c v).2) = WithZero.exp (-1)) ∧
      (∀ v ∈ S1, v ∉ J → ∃ m : ℤ, Even m ∧ Valued.v ((c v).1 + (c v).2) = WithZero.exp m) ∧
      ∀ a b : K, (∀ v ∈ S0 ∪ S1,
          (algebraMap K (v.adicCompletion K) a, algebraMap K (v.adicCompletion K) b) ∈
            regionU v 1 (c v).1 (c v).2 ∧
          (algebraMap K (v.adicCompletion K) a, algebraMap K (v.adicCompletion K) b) ∈
            regionU v D (c v).1 (c v).2) →
        (∀ v ∈ S0 ∪ S1,
          kummerImage (algebraMap K (v.adicCompletion K) (-2 * zA a b 1))
              (algebraMap K (v.adicCompletion K) (zA a b 1 ^ 2 - 4 * zB a b 1)) =
            phiCentre v 1 (c v).1 (c v).2 ∧
          kummerImage (algebraMap K (v.adicCompletion K) (-2 * zA a b D))
              (algebraMap K (v.adicCompletion K) (zA a b D ^ 2 - 4 * zB a b D)) =
            phiCentre v D (c v).1 (c v).2) ∧
        (∀ v ∈ J, (2 : 𝓞 K) ∉ v.asIdeal ∧ v.valuation K D = 1 ∧ ¬ IsLocSq v D ∧
          ∃ m : ℤ, Odd m ∧ v.valuation K (a + b) = WithZero.exp m) ∧
        (∀ v ∈ S1, v ∉ J → (2 : 𝓞 K) ∉ v.asIdeal ∧ v.valuation K D = 1 ∧
          ∃ m : ℤ, Even m ∧ v.valuation K (a + b) = WithZero.exp m) := by
  have hD0 : D ≠ 0 := fun h => hDns ⟨0, by rw [h]; ring⟩
  obtain ⟨S1o, J, c1, hS0o, hJo, hc1, hnd1, hf0, hJodd, hloc, hJval, hTval⟩ :=
    zywina_hf0 hMF S0 hdy hDns hD c0
  -- Lemma 3.1(g), following lane 15's `zywina_lemma31g` with explicit centres on `S1'`
  obtain ⟨S1', hdisj, hsurj⟩ := exists_surj_selmer hW (S0 ∪ S1o)
  have hS0' : ∀ v ∈ S1', v ∉ S0 := fun v hv h0 =>
    Finset.disjoint_left.1 hdisj (Finset.mem_union_left _ h0) hv
  have hS1o' : ∀ v ∈ S1', v ∉ S1o := fun v hv h0 =>
    Finset.disjoint_left.1 hdisj (Finset.mem_union_right _ h0) hv
  have h2' : ∀ v ∈ S1', (2 : 𝓞 K) ∉ v.asIdeal := fun v hv h => hS0' v hv (hdy v h)
  let c : ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletion K × v.adicCompletion K :=
    fun v => if v ∈ S1' then centre100 v else c1 v
  have hc' : ∀ v ∈ S1', c v = centre100 v := fun v hv => if_pos hv
  have hcn : ∀ v ∉ S1', c v = c1 v := fun v hv => if_neg hv
  have hodd : ∀ d : K, (∀ v ∈ S1', v.valuation K d = 1) → ∀ v ∈ S1',
      ∃ t : v.adicCompletion K, t ≠ 0 ∧ (∃ m : ℤ, Odd m ∧ Valued.v t = WithZero.exp m) ∧
        sqClass t ∈ phiCentre v d (c v).1 (c v).2 := by
    intro d hd v hv
    obtain ⟨hvβ, hΦ⟩ := phiCentre_centre100 v (h2' v hv) (hd v hv)
    refine ⟨_, fun h => by rw [h, map_zero] at hvβ; exact WithZero.zero_ne_coe hvβ,
      ⟨-1, by decide, hvβ⟩, ?_⟩
    rw [hc' v hv, hΦ]; exact Subgroup.subset_closure rfl
  have hg1 := lemma31g_of_surj S0 S1o S1' hdisj (fun v => phiCentre v 1 (c v).1 (c v).2) hsurj
    (hodd 1 fun v _ => by simp)
  have hgD := lemma31g_of_surj S0 S1o S1' hdisj (fun v => phiCentre v D (c v).1 (c v).2) hsurj
    (hodd D fun v hv => hD v (hS0' v hv))
  have heq : ∀ v ∈ S1', phiCentre v 1 (c v).1 (c v).2 = phiCentre v D (c v).1 (c v).2 :=
    fun v hv => by rw [hc' v hv]; exact phiCentre_centre100_indep v (h2' v hv) (hD v (hS0' v hv))
  have hf0' : ∏ v ∈ S0 ∪ S1o, Nat.card (phiCentre v 1 (c v).1 (c v).2) =
      ∏ v ∈ S0 ∪ S1o, Nat.card (phiCentre v D (c v).1 (c v).2) := by
    have hcc : ∀ v ∈ S0 ∪ S1o, c v = c1 v := fun v hv =>
      hcn v fun h => Finset.disjoint_left.1 hdisj hv h
    have e : ∀ d : K, ∏ v ∈ S0 ∪ S1o, Nat.card (phiCentre v d (c v).1 (c v).2) =
        ∏ v ∈ S0 ∪ S1o, Nat.card (phiCentre v d (c1 v).1 (c1 v).2) := fun d =>
      Finset.prod_congr rfl fun v hv => by rw [hcc v hv]
    rw [e, e]; exact hf0
  have hf := zywina_lemma31f S0 S1o S1' hdisj (fun v => phiCentre v 1 (c v).1 (c v).2)
    (fun v => phiCentre v D (c v).1 (c v).2) hf0' heq
  -- bookkeeping
  have hS0S1 : Disjoint S0 (S1o ∪ S1') :=
    Finset.disjoint_union_right.2 ⟨hS0o, Finset.disjoint_of_subset_left
      Finset.subset_union_left hdisj⟩
  have hcS0 : ∀ v ∈ S0, c v = c0 v := fun v hv => by
    rw [hcn v fun h => hS0' v h hv, hc1 v fun h => Finset.disjoint_left.1 hS0o hv h]
  have hnd : ∀ v ∈ S0 ∪ (S1o ∪ S1'),
      (c v).1 ≠ 0 ∧ (c v).1 + (c v).2 ≠ 0 ∧ (c v).1 - (c v).2 ≠ 0 := by
    intro v hv
    rcases Finset.mem_union.1 hv with h | h
    · rw [hcS0 v h]; exact hc0 v h
    rcases Finset.mem_union.1 h with h | h
    · rw [hcn v fun h' => hS1o' v h' h]; exact hnd1 v h
    · rw [hc' v h]; exact centre100_nondeg v
  have hJS1' : ∀ v ∈ J, v ∉ S1' := fun v hv h => hS1o' v h (hJo hv)
  have hloc' : ∀ v ∈ S1o ∪ S1', (2 : 𝓞 K) ∉ v.asIdeal ∧ v.valuation K D = 1 := by
    intro v hv
    rcases Finset.mem_union.1 hv with h | h
    · exact ⟨(hloc v h).1, (hloc v h).2.1⟩
    · exact ⟨h2' v h, hD v (hS0' v h)⟩
  have hJc : ∀ v ∈ J, Valued.v ((c v).1 + (c v).2) = WithZero.exp (-1) := fun v hv => by
    rw [hcn v (hJS1' v hv)]; exact hJval v hv
  have hev : ∀ v ∈ S1o ∪ S1', v ∉ J →
      ∃ m : ℤ, Even m ∧ Valued.v ((c v).1 + (c v).2) = WithZero.exp m := by
    intro v hv hvJ
    rcases Finset.mem_union.1 hv with h | h
    · rw [hcn v fun h' => hS1o' v h' h]; exact ⟨-2, by decide, hTval v h hvJ⟩
    · rw [hc' v h]; exact ⟨0, by decide, by rw [WithZero.exp_zero]; exact val_unif_add_one v⟩
  refine ⟨S1o ∪ S1', J, c, hS0S1, hJo.trans Finset.subset_union_left, hcS0, hnd,
    fun v hv => ⟨regionU_mem_nhds v 1 one_ne_zero (hnd v hv).1 (hnd v hv).2.1 (hnd v hv).2.2,
      regionU_mem_nhds v D hD0 (hnd v hv).1 (hnd v hv).2.1 (hnd v hv).2.2⟩,
    hg1, hgD, hf, hJodd, hloc', fun v hv => ⟨(hloc v (hJo hv)).2.2, hJc v hv⟩, hev, ?_⟩
  intro a b hU
  have hval : ∀ v ∈ S0 ∪ (S1o ∪ S1'), v.valuation K (a + b) = Valued.v ((c v).1 + (c v).2) :=
    fun v hv => (valuation_eq_of_mem_regionU v 1 (hU v hv).1).2.1
  have hmem : ∀ v ∈ S1o ∪ S1', v ∈ S0 ∪ (S1o ∪ S1') := fun v hv => Finset.mem_union_right _ hv
  refine ⟨fun v hv => ⟨kummerImage_eq_phiCentre v 1 (hU v hv).1,
    kummerImage_eq_phiCentre v D (hU v hv).2⟩, fun v hv => ?_, fun v hv hvJ => ?_⟩
  · have hv1 : v ∈ S1o ∪ S1' := Finset.mem_union_left _ (hJo hv)
    refine ⟨(hloc' v hv1).1, (hloc' v hv1).2, (hloc v (hJo hv)).2.2, -1, by decide, ?_⟩
    rw [hval v (hmem v hv1), hJc v hv]
  · obtain ⟨m, hm, hvm⟩ := hev v hv hvJ
    exact ⟨(hloc' v hv).1, (hloc' v hv).2, m, hm, by rw [hval v (hmem v hv), hvm]⟩

end Balance

end ManinKP.ZywinaBalance

