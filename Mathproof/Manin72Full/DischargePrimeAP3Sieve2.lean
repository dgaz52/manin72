module

public import Mathproof.Manin72Full.DischargePrimeAP3Sieve

@[expose] public section

/-! # Lane P6: generic CRT counting and sieve estimates

* `card_resBox_filter_and`: CRT multiplicativity of residue counts for coprime moduli;
* `card_resBox_filter_forall`: the iterated version `#{Base ∧ ∀ p ∈ U, E_p} = #Base · ∏ #E_p`;
* `prod_add_one_sub_prod_le`: boundary term `(F+1)(∏(f+1) − ∏ f) ≤ |s| (F+1)^{|s|}`;
* `card_powerset_card_le`: `#{U ⊆ P : |U| ≤ L} ≤ (|P| + 1)^L`;
* `tail_exp_le`: `Σ_{L < k ≤ n} S^k/k! ≤ (S/T)^{L+1} e^T` for `0 ≤ S ≤ T`;
* `exp_neg_le_prod_one_sub`: `exp(−2 Σ g) ≤ ∏ (1 − g)` for `0 ≤ g ≤ 1/2`.
No sorry, no new axioms.
-/

namespace ManinKP.PrimeAP3

open Finset

section CRTCount

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

lemma PeriodicMod.of_dvd {m m' : ℕ} {A : (κ → ℤ) → Prop} (hA : PeriodicMod m A) (h : m ∣ m') :
    PeriodicMod m' A := fun x y hxy =>
  hA x y fun i => Int.ModEq.of_dvd (Int.natCast_dvd_natCast.2 h) (hxy i)

lemma emod_mem_resBox (m : ℕ) (hm : 0 < m) (w : κ → ℤ) :
    (fun i => w i % (m : ℤ)) ∈ resBox (κ := κ) m := by
  have hz : (0 : ℤ) < m := by exact_mod_cast hm
  rw [resBox, Fintype.mem_piFinset]
  intro i
  exact mem_Ico.2 ⟨Int.emod_nonneg _ hz.ne', Int.emod_lt_of_pos _ hz⟩

lemma card_resBox (m : ℕ) : (resBox (κ := κ) m).card = m ^ Fintype.card κ := by
  simp [resBox, Fintype.card_piFinset, Int.card_Ico]

/-- **CRT multiplicativity** of residue counts. -/
theorem card_resBox_filter_and (m₁ m₂ : ℕ) (h₁ : 0 < m₁) (h₂ : 0 < m₂)
    (hc : Nat.Coprime m₁ m₂) (A B : (κ → ℤ) → Prop) [DecidablePred A] [DecidablePred B]
    (hA : PeriodicMod m₁ A) (hB : PeriodicMod m₂ B) :
    ((resBox (m₁ * m₂)).filter (fun w => A w ∧ B w)).card =
      ((resBox m₁).filter A).card * ((resBox m₂).filter B).card := by
  set φ : (κ → ℤ) → (κ → ℤ) × (κ → ℤ) :=
    fun w => (fun i => w i % (m₁ : ℤ), fun i => w i % (m₂ : ℤ)) with hφ
  have hinj : Set.InjOn φ ((resBox (m₁ * m₂) : Finset (κ → ℤ)) : Set (κ → ℤ)) := by
    intro w hw w' hw' h
    simp only [hφ, Prod.mk.injEq, funext_iff] at h
    funext i
    have e1 : w i ≡ w' i [ZMOD m₁] := h.1 i
    have e2 : w i ≡ w' i [ZMOD m₂] := h.2 i
    have e : w i ≡ w' i [ZMOD (m₁ : ℤ) * m₂] :=
      (Int.modEq_and_modEq_iff_modEq_mul (by simpa using hc)).1 ⟨e1, e2⟩
    have hw1 := mem_Ico.1 (Fintype.mem_piFinset.1 (mem_coe.1 hw) i)
    have hw2 := mem_Ico.1 (Fintype.mem_piFinset.1 (mem_coe.1 hw') i)
    push_cast at hw1 hw2
    unfold Int.ModEq at e
    rwa [Int.emod_eq_of_lt hw1.1 hw1.2, Int.emod_eq_of_lt hw2.1 hw2.2] at e
  have himage : (resBox (m₁ * m₂)).image φ = resBox m₁ ×ˢ resBox m₂ := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro q hq
      obtain ⟨w, -, rfl⟩ := mem_image.1 hq
      exact mem_product.2 ⟨emod_mem_resBox m₁ h₁ w, emod_mem_resBox m₂ h₂ w⟩
    · rw [card_image_of_injOn hinj, card_product, card_resBox, card_resBox, card_resBox,
        mul_pow]
  have hA' : ∀ w, A w ↔ A (φ w).1 := fun w => hA w _ fun i => (Int.mod_modEq (w i) m₁).symm
  have hB' : ∀ w, B w ↔ B (φ w).2 := fun w => hB w _ fun i => (Int.mod_modEq (w i) m₂).symm
  rw [← card_product, ← card_image_of_injOn (hinj.mono (coe_subset.2 (filter_subset _ _)))]
  congr 1
  ext ⟨u, v⟩
  simp only [mem_image, mem_filter, mem_product]
  constructor
  · rintro ⟨w, ⟨-, hAw, hBw⟩, hwe⟩
    rw [Prod.ext_iff] at hwe; obtain ⟨rfl, rfl⟩ := hwe
    exact ⟨⟨emod_mem_resBox m₁ h₁ w, (hA' w).1 hAw⟩, ⟨emod_mem_resBox m₂ h₂ w, (hB' w).1 hBw⟩⟩
  · rintro ⟨⟨hu, hAu⟩, ⟨hv, hBv⟩⟩
    have : (u, v) ∈ (resBox (m₁ * m₂)).image φ := by rw [himage]; exact mem_product.2 ⟨hu, hv⟩
    obtain ⟨w, hw, hwe⟩ := mem_image.1 this
    refine ⟨w, ⟨hw, (hA' w).2 ?_, (hB' w).2 ?_⟩, hwe⟩
    · rw [hwe]; exact hAu
    · rw [hwe]; exact hBv

/-- **Iterated CRT count**: for distinct primes `p ∈ U` coprime to `M`,
`#{r mod M ∏ U : Base r ∧ ∀ p ∈ U, E_p r} = #{Base mod M} · ∏_{p ∈ U} #{E_p mod p}`. -/
theorem card_resBox_filter_forall (M : ℕ) (hM : 0 < M) (Base : (κ → ℤ) → Prop)
    [DecidablePred Base] (hB : PeriodicMod M Base) (E : ℕ → (κ → ℤ) → Prop)
    [∀ p, DecidablePred (E p)] (hE : ∀ p, PeriodicMod p (E p)) (U : Finset ℕ)
    (hU : ∀ p ∈ U, p.Prime ∧ Nat.Coprime M p) :
    ((resBox (M * ∏ p ∈ U, p)).filter (fun w => Base w ∧ ∀ p ∈ U, E p w)).card =
      ((resBox M).filter Base).card * ∏ p ∈ U, ((resBox p).filter (E p)).card := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hU' : ∀ p ∈ s, p.Prime ∧ Nat.Coprime M p := fun p hp => hU p (mem_insert_of_mem hp)
    have hpa := hU a (mem_insert_self a s)
    have hpos : 0 < M * ∏ p ∈ s, p :=
      Nat.mul_pos hM (prod_pos fun p hp => (hU' p hp).1.pos)
    have hcop : Nat.Coprime (M * ∏ p ∈ s, p) a := by
      refine Nat.coprime_mul_iff_left.2 ⟨hpa.2, ?_⟩
      refine Nat.Coprime.prod_left fun p hp => ?_
      exact (Nat.coprime_primes (hU' p hp).1 hpa.1).2 (fun h => ha (h ▸ hp))
    have hper : PeriodicMod (M * ∏ p ∈ s, p) (fun w => Base w ∧ ∀ p ∈ s, E p w) := by
      intro x y hxy
      have h1 := (hB.of_dvd (Dvd.intro _ rfl)) x y hxy
      have h2 : ∀ p ∈ s, (E p x ↔ E p y) := fun p hp =>
        ((hE p).of_dvd (Dvd.dvd.mul_left (dvd_prod_of_mem _ hp) M)) x y hxy
      constructor
      · rintro ⟨hb, he⟩; exact ⟨h1.1 hb, fun p hp => (h2 p hp).1 (he p hp)⟩
      · rintro ⟨hb, he⟩; exact ⟨h1.2 hb, fun p hp => (h2 p hp).2 (he p hp)⟩
    have key := card_resBox_filter_and (M * ∏ p ∈ s, p) a hpos hpa.1.pos hcop
      (fun w => Base w ∧ ∀ p ∈ s, E p w) (E a) hper (hE a)
    have hm : M * ∏ p ∈ insert a s, p = (M * ∏ p ∈ s, p) * a := by
      rw [prod_insert ha]; ring
    have hf : (resBox (M * ∏ p ∈ insert a s, p)).filter
        (fun w => Base w ∧ ∀ p ∈ insert a s, E p w) =
        (resBox ((M * ∏ p ∈ s, p) * a)).filter
          (fun w => (Base w ∧ ∀ p ∈ s, E p w) ∧ E a w) := by
      rw [hm]
      refine filter_congr fun w _ => ?_
      simp only [mem_insert, forall_eq_or_imp]
      tauto
    rw [hf, key, ih hU', prod_insert ha]
    ring

end CRTCount

section Estimates

/-- Boundary term of a product: `(F + 1) (∏ (f + 1) − ∏ f) ≤ |s| (F + 1)^{|s|}` for `0 ≤ f ≤ F`. -/
theorem prod_add_one_sub_prod_le {κ : Type*} (s : Finset κ) (f : κ → ℝ) (F : ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfF : ∀ i ∈ s, f i ≤ F) :
    (F + 1) * (∏ i ∈ s, (f i + 1) - ∏ i ∈ s, f i) ≤ s.card * (F + 1) ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hf0' : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf0 i (mem_insert_of_mem hi)
    have hfF' : ∀ i ∈ s, f i ≤ F := fun i hi => hfF i (mem_insert_of_mem hi)
    have ih' := ih hf0' hfF'
    have ha0 := hf0 a (mem_insert_self a s)
    have haF := hfF a (mem_insert_self a s)
    have hF0 : 0 ≤ F := ha0.trans haF
    have hP1 : ∏ i ∈ s, (f i + 1) ≤ (F + 1) ^ s.card := by
      calc ∏ i ∈ s, (f i + 1) ≤ ∏ _i ∈ s, (F + 1) :=
            prod_le_prod₀ (fun i hi => by linarith [hf0' i hi]) (fun i hi => by linarith [hfF' i hi])
        _ = (F + 1) ^ s.card := by rw [prod_const]
    have hdiff : 0 ≤ ∏ i ∈ s, (f i + 1) - ∏ i ∈ s, f i := by
      have : ∏ i ∈ s, f i ≤ ∏ i ∈ s, (f i + 1) :=
        prod_le_prod₀ hf0' (fun i _ => by linarith)
      linarith
    rw [prod_insert ha, prod_insert ha, card_insert_of_notMem ha]
    have hpow : (F + 1) ^ (s.card + 1) = (F + 1) ^ s.card * (F + 1) := pow_succ _ _
    have hpos : 0 ≤ (F + 1) ^ s.card := by positivity
    have e1 : (F + 1) * ((f a + 1) * ∏ i ∈ s, (f i + 1) - f a * ∏ i ∈ s, f i) =
        (F + 1) * ∏ i ∈ s, (f i + 1) +
          f a * ((F + 1) * (∏ i ∈ s, (f i + 1) - ∏ i ∈ s, f i)) := by ring
    rw [e1, hpow]
    push_cast
    have h2 : f a * ((F + 1) * (∏ i ∈ s, (f i + 1) - ∏ i ∈ s, f i)) ≤
        F * (s.card * (F + 1) ^ s.card) :=
      mul_le_mul haF ih' (by positivity) hF0
    nlinarith [mul_le_mul_of_nonneg_left hP1 (by linarith : (0 : ℝ) ≤ F + 1)]

/-- `Σ_{k ≤ L} n^k ≤ (n + 1)^L`. -/
lemma sum_pow_le_succ_pow (n L : ℕ) : ∑ k ∈ range (L + 1), n ^ k ≤ (n + 1) ^ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    have h1 : n ^ (L + 1) ≤ (∑ k ∈ range (L + 1), n ^ k) * n := by
      rw [pow_succ]
      exact Nat.mul_le_mul_right _ (single_le_sum (fun _ _ => Nat.zero_le _)
        (mem_range.2 (Nat.lt_succ_self L)))
    rw [sum_range_succ]
    calc ∑ k ∈ range (L + 1), n ^ k + n ^ (L + 1)
        ≤ ∑ k ∈ range (L + 1), n ^ k + (∑ k ∈ range (L + 1), n ^ k) * n := by omega
      _ = (∑ k ∈ range (L + 1), n ^ k) * (n + 1) := by ring
      _ ≤ (n + 1) ^ L * (n + 1) := Nat.mul_le_mul_right _ ih
      _ = (n + 1) ^ (L + 1) := (pow_succ _ _).symm

/-- `#{U ⊆ P : |U| ≤ L} ≤ (|P| + 1)^L`. -/
theorem card_powerset_card_le {β : Type*} [DecidableEq β] (P : Finset β) (L : ℕ) :
    (P.powerset.filter (fun U => U.card ≤ L)).card ≤ (P.card + 1) ^ L := by
  have hsub : P.powerset.filter (fun U => U.card ≤ L) ⊆
      (range (L + 1)).biUnion (fun k => P.powersetCard k) := by
    intro U hU
    rw [mem_filter, mem_powerset] at hU
    rw [mem_biUnion]
    exact ⟨U.card, mem_range.2 (Nat.lt_succ_of_le hU.2), mem_powersetCard.2 ⟨hU.1, rfl⟩⟩
  calc _ ≤ _ := card_le_card hsub
    _ ≤ ∑ k ∈ range (L + 1), (P.powersetCard k).card := card_biUnion_le
    _ = ∑ k ∈ range (L + 1), P.card.choose k := by simp_rw [card_powersetCard]
    _ ≤ ∑ k ∈ range (L + 1), P.card ^ k := sum_le_sum fun k _ => Nat.choose_le_pow _ _
    _ ≤ _ := sum_pow_le_succ_pow _ _

/-- Exponential tail: `Σ_{L < k ≤ n} S^k / k! ≤ (S/T)^{L+1} e^T` for `0 ≤ S ≤ T`, `0 < T`. -/
theorem tail_exp_le (S T : ℝ) (hS : 0 ≤ S) (hT : 0 < T) (hST : S ≤ T) (L n : ℕ) :
    ∑ k ∈ Ioc L n, S ^ k / (k.factorial : ℝ) ≤ (S / T) ^ (L + 1) * Real.exp T := by
  have hq0 : 0 ≤ S / T := div_nonneg hS hT.le
  have hq1 : S / T ≤ 1 := (div_le_one hT).2 hST
  calc ∑ k ∈ Ioc L n, S ^ k / (k.factorial : ℝ)
      = ∑ k ∈ Ioc L n, (S / T) ^ k * (T ^ k / (k.factorial : ℝ)) := by
        refine sum_congr rfl fun k _ => ?_
        rw [div_pow]; field_simp
    _ ≤ ∑ k ∈ Ioc L n, (S / T) ^ (L + 1) * (T ^ k / (k.factorial : ℝ)) := by
        refine sum_le_sum fun k hk => ?_
        have hk' := (mem_Ioc.1 hk).1
        exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq0 hq1 hk') (by positivity)
    _ = (S / T) ^ (L + 1) * ∑ k ∈ Ioc L n, T ^ k / (k.factorial : ℝ) := by rw [mul_sum]
    _ ≤ (S / T) ^ (L + 1) * ∑ k ∈ range (n + 1), T ^ k / (k.factorial : ℝ) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ?_ ?_) (by positivity)
        · intro k hk
          exact mem_range.2 (Nat.lt_succ_of_le (mem_Ioc.1 hk).2)
        · intro _ _ _; positivity
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hT.le _) (by positivity)

/-- `exp(−2 Σ g) ≤ ∏ (1 − g)` when `0 ≤ g ≤ 1/2`. -/
theorem exp_neg_le_prod_one_sub {β : Type*} (P : Finset β) (g : β → ℝ)
    (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p ≤ 1 / 2) :
    Real.exp (-2 * ∑ p ∈ P, g p) ≤ ∏ p ∈ P, (1 - g p) := by
  rw [mul_sum, Real.exp_sum]
  refine prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun p hp => ?_
  obtain ⟨h0, h1⟩ := hg p hp
  have h := inv_one_sub_le_exp (g p) h0 h1
  have hpos : 0 < 1 - g p := by linarith
  rw [inv_le_iff_one_le_mul₀ hpos] at h
  have : Real.exp (-2 * g p) * Real.exp (2 * g p) = 1 := by
    rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos (-2 * g p), Real.exp_pos (2 * g p)]

end Estimates

end ManinKP.PrimeAP3
