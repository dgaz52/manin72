module

public import Mathproof.Manin72Full.DischargePrimeAP3Sieve2

@[expose] public section

/-! # Lane P6: Brun's pure sieve for periodic sets in boxes

`sieve_box_lower`: for `Base` periodic mod `M`, sieving events `E_p` periodic mod `p` (distinct
primes `p ∈ P` prime to `M`), and a box `∏ [a_i, c_i)`, the sifted count is at least
`X ∏_P (1 − g) − X · tail − #{U : |U| ≤ L} · d Λ (ℓ₁ + Λ)^{d−1}`, where
`X = #Base(mod M)/M^d · ∏ (c_i − a_i)`, `g p = #E_p(mod p) / p^d`, `ℓ₁ ≥ c_i − a_i`, and
`Λ ≥ M ∏_U p` for `|U| ≤ L`. Combines `brun_pure_sieve_lower`, the CRT count and the box
brackets. No sorry, no new axioms.
-/

namespace ManinKP.PrimeAP3

open Finset

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

lemma periodic_base_forall (M : ℕ) (Base : (κ → ℤ) → Prop) (hB : PeriodicMod M Base)
    (E : ℕ → (κ → ℤ) → Prop) (hE : ∀ p, PeriodicMod p (E p)) (U : Finset ℕ) :
    PeriodicMod (M * ∏ p ∈ U, p) (fun w => Base w ∧ ∀ p ∈ U, E p w) := by
  intro x y hxy
  have h1 := (hB.of_dvd (Dvd.intro _ rfl)) x y hxy
  have h2 : ∀ p ∈ U, (E p x ↔ E p y) := fun p hp =>
    ((hE p).of_dvd (Dvd.dvd.mul_left (dvd_prod_of_mem _ hp) M)) x y hxy
  constructor
  · rintro ⟨hb, he⟩; exact ⟨h1.1 hb, fun p hp => (h2 p hp).1 (he p hp)⟩
  · rintro ⟨hb, he⟩; exact ⟨h1.2 hb, fun p hp => (h2 p hp).2 (he p hp)⟩

set_option maxHeartbeats 1600000 in
theorem sieve_box_lower (hκ : 1 ≤ Fintype.card κ)
    (M : ℕ) (hM : 0 < M) (Base : (κ → ℤ) → Prop) [DecidablePred Base] (hB : PeriodicMod M Base)
    (E : ℕ → (κ → ℤ) → Prop) [∀ p, DecidablePred (E p)] (hE : ∀ p, PeriodicMod p (E p))
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ Nat.Coprime M p)
    (a c : κ → ℤ) (hac : ∀ i, a i ≤ c i) (ℓ₁ : ℝ) (hℓ₁ : ∀ i, ((c i - a i : ℤ) : ℝ) ≤ ℓ₁)
    (L : ℕ) (hL : Odd L) (Λ : ℝ)
    (hΛ : ∀ U ∈ P.powerset, U.card ≤ L → ((M * ∏ p ∈ U, p : ℕ) : ℝ) ≤ Λ)
    (X : ℝ) (hX : X = (((resBox M).filter Base).card : ℝ) / (M : ℝ) ^ Fintype.card κ *
      ∏ i, ((c i - a i : ℤ) : ℝ))
    (g : ℕ → ℝ) (hg : ∀ p, g p = (((resBox p).filter (E p)).card : ℝ) / (p : ℝ) ^ Fintype.card κ) :
    X * ∏ p ∈ P, (1 - g p) - X * (∑ U ∈ P.powerset, if L < U.card then ∏ p ∈ U, g p else 0) -
        ((P.powerset.filter (fun U => U.card ≤ L)).card : ℝ) *
          (Fintype.card κ * Λ * (ℓ₁ + Λ) ^ (Fintype.card κ - 1)) ≤
      (((Fintype.piFinset fun i => Finset.Ico (a i) (c i)).filter
        (fun w => Base w ∧ ∀ p ∈ P, ¬ E p w)).card : ℝ) := by
  set d := Fintype.card κ with hd
  set box := Fintype.piFinset fun i => Finset.Ico (a i) (c i) with hbox
  have hℓ0 : ∀ i, (0 : ℝ) ≤ ((c i - a i : ℤ) : ℝ) := fun i => by
    have := hac i; exact_mod_cast (by omega : (0 : ℤ) ≤ c i - a i)
  have hne : Nonempty κ := Fintype.card_pos_iff.1 hκ
  have hℓ₁0 : 0 ≤ ℓ₁ := (hℓ0 hne.some).trans (hℓ₁ _)
  have hX0 : 0 ≤ X := by rw [hX]; exact mul_nonneg (by positivity) (prod_nonneg fun i _ => hℓ0 i)
  have hg0 : ∀ p ∈ P, 0 ≤ g p := fun p _ => by rw [hg]; positivity
  have key := brun_pure_sieve_lower (box.filter Base) (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one)
    P E L hL X (d * Λ * (ℓ₁ + Λ) ^ (d - 1)) hX0 g hg0 ?_
  · simpa only [sum_const, nsmul_eq_mul, mul_one, filter_filter] using key
  intro U hU hUL
  have hU' : ∀ p ∈ U, p.Prime ∧ Nat.Coprime M p := fun p hp => hP p (mem_powerset.1 hU hp)
  set m := M * ∏ p ∈ U, p with hmdef
  have hm : 0 < m := Nat.mul_pos hM (prod_pos fun p hp => (hU' p hp).1.pos)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hper := periodic_base_forall M Base hB E hE U
  have hres := card_resBox_filter_forall M hM Base hB E hE U hU'
  have hlo := card_box_filter_ge m hm _ hper a c hac
  have hhi := card_box_filter_le m hm _ hper a c hac
  set A := ((box.filter (fun w => Base w ∧ ∀ p ∈ U, E p w)).card : ℝ) with hA
  have hAeq : ∑ s ∈ (box.filter Base).filter (fun s => ∀ p ∈ U, E p s), (1 : ℝ) = A := by
    rw [sum_const, nsmul_eq_mul, mul_one, filter_filter]
  rw [hAeq]
  set res := (((resBox m).filter (fun w => Base w ∧ ∀ p ∈ U, E p w)).card : ℝ) with hresdef
  set f : κ → ℝ := fun i => (((c i - a i) / (m : ℤ) : ℤ) : ℝ) with hfdef
  set t : κ → ℝ := fun i => ((c i - a i : ℤ) : ℝ) / m with htdef
  have hmz : (0 : ℤ) < m := by exact_mod_cast hm
  have hf0 : ∀ i, 0 ≤ f i := fun i => by
    simp only [hfdef]
    exact_mod_cast Int.ediv_nonneg (by have := hac i; omega) hmz.le
  have hft : ∀ i, f i ≤ t i := fun i => by
    simp only [hfdef, htdef]
    rw [le_div_iff₀ hmR]
    have := Int.ediv_mul_le (c i - a i) hmz.ne'
    exact_mod_cast this
  have htf : ∀ i, t i ≤ f i + 1 := fun i => by
    simp only [hfdef, htdef]
    rw [div_le_iff₀ hmR]
    have := Int.lt_ediv_add_one_mul_self (c i - a i) hmz
    have hz : c i - a i < (c i - a i) / (m : ℤ) * m + m := by linarith
    have h' : ((c i - a i : ℤ) : ℝ) < (((c i - a i) / (m : ℤ) : ℤ) : ℝ) * (m : ℝ) + m := by
      exact_mod_cast hz
    linarith
  have hlo' : res * ∏ i, f i ≤ A := by
    have : ((((resBox m).filter (fun w => Base w ∧ ∀ p ∈ U, E p w)).card *
        ∏ i, ((c i - a i) / (m : ℤ)).toNat : ℕ) : ℝ) ≤ A := by
      rw [hA]; exact_mod_cast hlo
    push_cast at this
    convert this using 2
    refine prod_congr rfl fun i _ => ?_
    have hq : 0 ≤ (c i - a i) / (m : ℤ) := Int.ediv_nonneg (sub_nonneg.2 (hac i)) hmz.le
    have h2 : ((((c i - a i) / (m : ℤ)).toNat : ℕ) : ℝ) = (((c i - a i) / (m : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hq
    exact h2.symm
  have hhi' : A ≤ res * ∏ i, (f i + 1) := by
    have : A ≤ ((((resBox m).filter (fun w => Base w ∧ ∀ p ∈ U, E p w)).card *
        ∏ i, ((c i - a i) / (m : ℤ) + 1).toNat : ℕ) : ℝ) := by
      rw [hA]; exact_mod_cast hhi
    push_cast at this
    convert this using 2
    refine prod_congr rfl fun i _ => ?_
    have hq : 0 ≤ (c i - a i) / (m : ℤ) + 1 :=
      add_nonneg (Int.ediv_nonneg (sub_nonneg.2 (hac i)) hmz.le) zero_le_one
    have h2 : ((((c i - a i) / (m : ℤ) + 1).toNat : ℕ) : ℝ) =
        (((c i - a i) / (m : ℤ) : ℤ) : ℝ) + 1 := by
      have := Int.toNat_of_nonneg hq
      exact_mod_cast this
    exact h2.symm
  -- the main term is `res ∏ t`
  have hmain : X * ∏ p ∈ U, g p = res * ∏ i, t i := by
    rw [hX, hresdef, hres]
    simp only [htdef, hg]
    rw [prod_div_distrib, prod_div_distrib, prod_const, card_univ]
    push_cast
    rw [hmdef]
    push_cast
    rw [mul_pow, prod_pow]
    have hM0 : (M : ℝ) ^ d ≠ 0 := pow_ne_zero _ (by exact_mod_cast hM.ne')
    have hP0 : ∏ p ∈ U, ((p : ℝ)) ^ d ≠ 0 :=
      prod_ne_zero_iff.2 fun p hp => pow_ne_zero _ (by exact_mod_cast (hU' p hp).1.ne_zero)
    have key : ∀ b M' S T Q : ℝ, b / M' * S * (T / Q) = b * T * (S / (M' * Q)) := by
      intro b M' S T Q; ring
    rw [← hd]
    exact key _ _ _ _ _
  rw [hmain]
  have hpf : ∏ i, f i ≤ ∏ i, t i := prod_le_prod₀ (fun i _ => hf0 i) (fun i _ => hft i)
  have hpt : ∏ i, t i ≤ ∏ i, (f i + 1) :=
    prod_le_prod₀ (fun i _ => (hf0 i).trans (hft i)) (fun i _ => htf i)
  have hres0 : 0 ≤ res := by positivity
  have habs : |A - res * ∏ i, t i| ≤ res * (∏ i, (f i + 1) - ∏ i, f i) := by
    rw [abs_sub_le_iff]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left hpf hres0,
      mul_le_mul_of_nonneg_left hpt hres0]
  refine habs.trans ?_
  -- the boundary term
  set F := ℓ₁ / m with hF
  have hfF : ∀ i, f i ≤ F := fun i => (hft i).trans (div_le_div_of_nonneg_right (hℓ₁ i) hmR.le)
  have hF0 : 0 ≤ F := div_nonneg hℓ₁0 hmR.le
  have hb := prod_add_one_sub_prod_le univ f F (fun i _ => hf0 i) (fun i _ => hfF i)
  rw [card_univ] at hb
  obtain ⟨d', hd'⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  have hdd : d - 1 = d' := by omega
  have hpw : (F + 1) ^ d = (F + 1) * (F + 1) ^ d' := by rw [hd', pow_succ']
  rw [← hd, hpw] at hb
  have hD : ∏ i, (f i + 1) - ∏ i, f i ≤ (d : ℝ) * (F + 1) ^ d' := by
    have hF1 : 0 < F + 1 := by linarith
    have h2 : (F + 1) * (∏ i, (f i + 1) - ∏ i, f i) ≤ (F + 1) * ((d : ℝ) * (F + 1) ^ d') := by
      calc (F + 1) * (∏ i, (f i + 1) - ∏ i, f i) ≤ (d : ℝ) * ((F + 1) * (F + 1) ^ d') := hb
        _ = (F + 1) * ((d : ℝ) * (F + 1) ^ d') := by ring
    exact le_of_mul_le_mul_left h2 hF1
  have hresle : res ≤ (m : ℝ) ^ d := by
    have : ((resBox m).filter (fun w => Base w ∧ ∀ p ∈ U, E p w)).card ≤ m ^ d := by
      rw [hd, ← card_resBox (κ := κ) m]; exact card_le_card (filter_subset _ _)
    rw [hresdef]; exact_mod_cast this
  have hDnn : 0 ≤ ∏ i, (f i + 1) - ∏ i, f i := by
    linarith [hpf.trans hpt]
  have hmΛ : (m : ℝ) ≤ Λ := by
    have := hΛ U hU hUL
    rw [hmdef]; exact_mod_cast this
  calc res * (∏ i, (f i + 1) - ∏ i, f i) ≤ (m : ℝ) ^ d * ((d : ℝ) * (F + 1) ^ d') :=
        mul_le_mul hresle hD hDnn (by positivity)
    _ = (d : ℝ) * m * ((m : ℝ) * (F + 1)) ^ d' := by rw [hd', pow_succ', mul_pow]; push_cast; ring
    _ = (d : ℝ) * m * (ℓ₁ + m) ^ d' := by
        congr 2
        rw [hF]; field_simp
    _ ≤ (d : ℝ) * Λ * (ℓ₁ + Λ) ^ d' := by
        have h1 : (ℓ₁ + m) ^ d' ≤ (ℓ₁ + Λ) ^ d' :=
          pow_le_pow_left₀ (by linarith) (by linarith) _
        have h2 : (d : ℝ) * m ≤ d * Λ := mul_le_mul_of_nonneg_left hmΛ (by positivity)
        exact mul_le_mul h2 h1 (pow_nonneg (by linarith) _)
          (mul_nonneg (Nat.cast_nonneg _) (by linarith))
    _ = (d : ℝ) * Λ * (ℓ₁ + Λ) ^ (d - 1) := by rw [hdd]

end ManinKP.PrimeAP3
