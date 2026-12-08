module

public import Mathproof.Manin72Full.ZywinaSelmer

@[expose] public section

/-! # Zywina, Lemmas 3.4 and 3.5 with the exact count |S₃| = n + 1 (lane 14)

Zywina, *Rank one elliptic curves and rank stability*, arXiv 2505.16960, §3.2.

* `exists_kill_finset` : the codimension induction of Lemma 3.4, for an abstract group with
  "local kernels" `N p`: two finite subgroups of order at most `2^(n+1)` containing `P ≠ 1` are
  cut down to `{1, P}` by `n` primes. (Each prime at least halves every subgroup it cuts, a
  proper subgroup having index at least `2`; a subgroup already equal to `{1, P}` stays so,
  because `P` is locally trivial at every chosen prime.)
* `exists_prime_pattern` : the Chebotarev step, from lane 9 `MultiquadraticFrobenius`.
* `zywina_lemma34` : Lemmas 3.4 + 3.5, `S₃ = {p₀, p₁, …, pₙ}`, `S₃.card = n + 1`, the form
  required by lane 10 `ZywinaPhiHat.zywina_lemma39`.
* `hkill_of_lemma34` : lane 9 hypothesis `hkill` of `selmer_eq_of_data`.
-/

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField

namespace ManinKP.ZywinaKill

open ManinKP.ZywinaSelmer

section Abstract

variable {G : Type*} [Group G]

theorem two_mul_card_le_of_not_le {H L : Subgroup G} [Finite L] (hle : H ≤ L)
    (hne : ∃ x ∈ L, x ∉ H) : 2 * Nat.card H ≤ Nat.card L := by
  obtain ⟨k, hk⟩ := Subgroup.card_dvd_of_le hle
  have hpos : 0 < Nat.card L := Nat.card_pos
  rcases k with _ | _ | k
  · omega
  · exfalso
    obtain ⟨x, hxL, hxH⟩ := hne
    have : H = L := Subgroup.eq_of_le_of_card_ge hle (by rw [hk]; omega)
    exact hxH (this ▸ hxL)
  · rw [hk]; nlinarith

/-- All elements of `V` lie in `{1, P}`. -/
def PairGood (V : Subgroup G) (P : G) : Prop := ∀ τ ∈ V, τ = 1 ∨ τ = P

theorem pairGood_of_card_le_two {V : Subgroup G} [Finite V] {P : G} (hP : P ∈ V) (hP1 : P ≠ 1)
    (hc : Nat.card V ≤ 2) : PairGood V P := by
  intro τ hτ
  by_contra h
  push_neg at h
  have hs : ({1, P, τ} : Set G) ⊆ (V : Set G) := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact V.one_mem
    · exact hP
    · exact hτ
  have h3 : ({1, P, τ} : Set G).ncard = 3 :=
    Set.ncard_eq_three.2 ⟨1, P, τ, Ne.symm hP1, Ne.symm h.1, Ne.symm h.2, rfl⟩
  have := Set.ncard_le_ncard hs (Set.toFinite _)
  rw [h3, ← Nat.card_coe_set_eq] at this
  change 3 ≤ Nat.card V at this
  omega

theorem card_le_two_of_pairGood {V : Subgroup G} {P : G} (h : PairGood V P) :
    Nat.card V ≤ 2 := by
  have hs : (V : Set G) ⊆ ({1, P} : Set G) := fun x hx => by
    rcases h x hx with rfl | rfl <;> simp
  have := Set.ncard_le_ncard hs (Set.toFinite _)
  rw [← Nat.card_coe_set_eq] at this
  exact this.trans ((Set.ncard_insert_le _ _).trans (by simp))

variable {ι : Type*} [DecidableEq ι]

/-- **The codimension induction of Zywina's Lemma 3.4, abstractly.** `G` a group, `N p` the
"local kernels". If `P ≠ 1` lies in two finite subgroups `V₁, V₂` of order at most `2^(n+1)`, and
primes realising any pattern "`P` locally trivial, `u, v` not" (for `u, v ∉ {1, P}`) exist outside
any finite set, then `n` primes (outside any finite `F`, distinct, `P` locally trivial at each)
cut both `V₁` and `V₂` down to `{1, P}`. -/
theorem exists_kill_finset (N : ι → Subgroup G) (P : G) (hP1 : P ≠ 1)
    (hprime : ∀ (F : Finset ι) (u v : G), u ≠ 1 → u ≠ P → v ≠ 1 → v ≠ P →
      ∃ p, p ∉ F ∧ P ∈ N p ∧ u ∉ N p ∧ v ∉ N p)
    (hpad : ∀ F : Finset ι, ∃ p, p ∉ F ∧ P ∈ N p) (n : ℕ) :
    ∀ (V₁ V₂ : Subgroup G) [Finite V₁] [Finite V₂], P ∈ V₁ → P ∈ V₂ →
      Nat.card V₁ ≤ 2 ^ (n + 1) → Nat.card V₂ ≤ 2 ^ (n + 1) → ∀ F : Finset ι,
      ∃ S : Finset ι, S.card = n ∧ (∀ p ∈ S, p ∉ F) ∧ (∀ p ∈ S, P ∈ N p) ∧
        (∀ τ ∈ V₁, (∀ p ∈ S, τ ∈ N p) → τ = 1 ∨ τ = P) ∧
        (∀ τ ∈ V₂, (∀ p ∈ S, τ ∈ N p) → τ = 1 ∨ τ = P) := by
  induction n with
  | zero =>
    intro V₁ V₂ _ _ h1 h2 c1 c2 F
    refine ⟨∅, rfl, by simp, by simp, fun τ hτ _ => ?_, fun τ hτ _ => ?_⟩
    · exact pairGood_of_card_le_two h1 hP1 (by simpa using c1) τ hτ
    · exact pairGood_of_card_le_two h2 hP1 (by simpa using c2) τ hτ
  | succ n ih =>
    intro V₁ V₂ _ _ h1 h2 c1 c2 F
    -- a prime cutting every subgroup that is not yet `{1, P}`
    have hbad : ∀ V : Subgroup G, ¬ PairGood V P → ∃ u ∈ V, u ≠ 1 ∧ u ≠ P := by
      intro V hV
      by_contra h
      push_neg at h
      exact hV fun τ hτ => by
        by_cases h1 : τ = 1
        · exact Or.inl h1
        · exact Or.inr (h τ hτ h1)
    obtain ⟨p, hpF, hPp, hcut1, hcut2⟩ : ∃ p, p ∉ F ∧ P ∈ N p ∧
        (¬ PairGood V₁ P → ∃ x ∈ V₁, x ∉ N p) ∧ (¬ PairGood V₂ P → ∃ x ∈ V₂, x ∉ N p) := by
      by_cases g1 : PairGood V₁ P <;> by_cases g2 : PairGood V₂ P
      · obtain ⟨p, hp, hP⟩ := hpad F
        exact ⟨p, hp, hP, fun h => absurd g1 h, fun h => absurd g2 h⟩
      · obtain ⟨v, hv, hv1, hvP⟩ := hbad V₂ g2
        obtain ⟨p, hp, hP, -, hv'⟩ := hprime F v v hv1 hvP hv1 hvP
        exact ⟨p, hp, hP, fun h => absurd g1 h, fun _ => ⟨v, hv, hv'⟩⟩
      · obtain ⟨u, hu, hu1, huP⟩ := hbad V₁ g1
        obtain ⟨p, hp, hP, hu', -⟩ := hprime F u u hu1 huP hu1 huP
        exact ⟨p, hp, hP, fun _ => ⟨u, hu, hu'⟩, fun h => absurd g2 h⟩
      · obtain ⟨u, hu, hu1, huP⟩ := hbad V₁ g1
        obtain ⟨v, hv, hv1, hvP⟩ := hbad V₂ g2
        obtain ⟨p, hp, hP, hu', hv'⟩ := hprime F u v hu1 huP hv1 hvP
        exact ⟨p, hp, hP, fun _ => ⟨u, hu, hu'⟩, fun _ => ⟨v, hv, hv'⟩⟩
    have hcard : ∀ V : Subgroup G, [Finite V] → Nat.card V ≤ 2 ^ (n + 1 + 1) →
        (¬ PairGood V P → ∃ x ∈ V, x ∉ N p) → Nat.card (V ⊓ N p : Subgroup G) ≤ 2 ^ (n + 1) := by
      intro V _ cV hcut
      by_cases g : PairGood V P
      · have h2 := card_le_two_of_pairGood g
        have : Nat.card (V ⊓ N p : Subgroup G) ≤ Nat.card V :=
          Subgroup.card_le_of_le inf_le_left
        have : 2 ≤ 2 ^ (n + 1) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      · obtain ⟨x, hxV, hxN⟩ := hcut g
        have := two_mul_card_le_of_not_le (H := V ⊓ N p) (L := V) inf_le_left
          ⟨x, hxV, fun h => hxN h.2⟩
        rw [pow_succ] at cV
        omega
    haveI : Finite (V₁ ⊓ N p : Subgroup G) :=
      Finite.of_injective _ (Subgroup.inclusion_injective (inf_le_left : V₁ ⊓ N p ≤ V₁))
    haveI : Finite (V₂ ⊓ N p : Subgroup G) :=
      Finite.of_injective _ (Subgroup.inclusion_injective (inf_le_left : V₂ ⊓ N p ≤ V₂))
    obtain ⟨S, hSc, hSF, hSP, hS1, hS2⟩ := ih (V₁ ⊓ N p) (V₂ ⊓ N p) ⟨h1, hPp⟩ ⟨h2, hPp⟩
      (hcard V₁ c1 hcut1) (hcard V₂ c2 hcut2) (insert p F)
    have hpS : p ∉ S := fun h => hSF p h (Finset.mem_insert_self _ _)
    refine ⟨insert p S, by rw [Finset.card_insert_of_notMem hpS, hSc], ?_, ?_, ?_, ?_⟩
    · intro q hq
      rcases Finset.mem_insert.1 hq with rfl | hq
      · exact hpF
      · exact fun h => hSF q hq (Finset.mem_insert_of_mem h)
    · intro q hq
      rcases Finset.mem_insert.1 hq with rfl | hq
      · exact hPp
      · exact hSP q hq
    · intro τ hτ hloc
      exact hS1 τ ⟨hτ, hloc p (Finset.mem_insert_self _ _)⟩
        fun q hq => hloc q (Finset.mem_insert_of_mem hq)
    · intro τ hτ hloc
      exact hS2 τ ⟨hτ, hloc p (Finset.mem_insert_self _ _)⟩
        fun q hq => hloc q (Finset.mem_insert_of_mem hq)

end Abstract

end ManinKP.ZywinaKill

namespace ManinKP.ZywinaKill

open ManinKP.ZywinaSelmer

section Concrete

variable {K : Type} [Field K] [NumberField K]

theorem modPow_mul_eq_one_iff (u v : Units.modPow K 2) : u * v = 1 ↔ u = v := by
  constructor
  · intro h
    calc u = u * v * v := by rw [mul_assoc, modPow_two_mul_self, mul_one]
      _ = v := by rw [h, one_mul]
  · rintro rfl; exact modPow_two_mul_self u

/-- **Zywina, Lemma 3.4, the Chebotarev step**: for square classes `u, v ∉ {1, P}` and `P ≠ 1`
there is a prime outside any finite set at which `P` is a local square and `u`, `v` are not
(`MultiquadraticFrobenius` on `K(√u, √v, √P)`). -/
theorem exists_prime_pattern (hF : MultiquadraticFrobenius) (u v P : Units.modPow K 2)
    (hu1 : u ≠ 1) (huP : u ≠ P) (hv1 : v ≠ 1) (hvP : v ≠ P) (hP1 : P ≠ 1)
    (F : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ p, p ∉ F ∧ locRes p P = 1 ∧ locRes p u ≠ 1 ∧ locRes p v ≠ 1 := by
  obtain ⟨u', rfl⟩ := QuotientGroup.mk_surjective u
  obtain ⟨v', rfl⟩ := QuotientGroup.mk_surjective v
  obtain ⟨P', rfl⟩ := QuotientGroup.mk_surjective P
  have sq : ∀ x : Kˣ, IsSquare (x : K) ↔ (QuotientGroup.mk x : Units.modPow K 2) = 1 :=
    fun x => Units.modPow.mk_eq_one_iff_isSquare.symm
  have hs8 : ∀ s : Finset (Fin 3), s = ∅ ∨ s = {0} ∨ s = {1} ∨ s = {2} ∨ s = {0, 1} ∨
      s = {0, 2} ∨ s = {1, 2} ∨ s = {0, 1, 2} := by decide
  obtain ⟨p, hpF, hpat⟩ := hF K 3 ![(u' : K), (v' : K), (P' : K)] ![1, 1, 0]
    (fun i => by fin_cases i <;> simp) (fun s hsq => by
      rcases hs8 s with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp
      · exfalso; apply hu1; rw [← sq]; simpa using hsq
      · exfalso; apply hv1; rw [← sq]; simpa using hsq
      · exfalso; apply hP1; rw [← sq]; simpa using hsq
      · decide
      · exfalso; apply huP
        rw [← modPow_mul_eq_one_iff, ← QuotientGroup.mk_mul, ← sq]
        simpa using hsq
      · exfalso; apply hvP
        rw [← modPow_mul_eq_one_iff, ← QuotientGroup.mk_mul, ← sq]
        simpa using hsq
      · decide) F
  refine ⟨p, hpF, ?_, ?_, ?_⟩
  · rw [locRes_mk_eq_one_iff]; simpa using (hpat 2).2 (by simp)
  · rw [Ne, locRes_mk_eq_one_iff]
    intro h
    have := (hpat 0).1 (by simpa using h)
    simp at this
  · rw [Ne, locRes_mk_eq_one_iff]
    intro h
    have := (hpat 1).1 (by simpa using h)
    simp at this

/-- A prime outside any finite set at which a given class is a local square. -/
theorem exists_prime_locRes_one (hF : MultiquadraticFrobenius) (P : Units.modPow K 2)
    (F : Finset (HeightOneSpectrum (𝓞 K))) : ∃ p, p ∉ F ∧ locRes p P = 1 := by
  obtain ⟨P', rfl⟩ := QuotientGroup.mk_surjective P
  obtain ⟨p, hpF, hpat⟩ := hF K 1 ![(P' : K)] ![0] (fun i => by fin_cases i; simp)
    (fun s _ => by simp) F
  exact ⟨p, hpF, by rw [locRes_mk_eq_one_iff]; simpa using (hpat 0).2 rfl⟩

/-- **Zywina, Lemma 3.4 (exact) together with Lemma 3.5.** Let `V₁, V_D ≤ Kˣ/Kˣ²` be finite of
order (at most) `2^(n+1)`, both containing `P = [π₁] ≠ 1`, and let `T` be a finite set of primes
(Zywina's `S₀ ∪ S₁ ∪ S₂`). Then there are primes `p₀` and `S₃ ∋ p₀` with `|S₃| = n + 1`, all outside
any prescribed finite set `F`, such that
* every class of `K(T,2)` is a local square at `p₀` (Lemma 3.5);
* `P` is a local square at every `p ∈ S₃ \ {p₀}` (= Zywina's `p₁, …, pₙ`);
* `V_d ∩ ⋂_{p ∈ S₃} ker ρ_p ⊆ {1, P}` for `d ∈ {1, D}` (Lemma 3.4). -/
theorem zywina_lemma34 (hF : MultiquadraticFrobenius) (T : Finset (HeightOneSpectrum (𝓞 K)))
    (V₁ V_D : Subgroup (Units.modPow K 2)) [Finite V₁] [Finite V_D] (P : Units.modPow K 2)
    (hP1 : P ≠ 1) (h1 : P ∈ V₁) (hD : P ∈ V_D) (n : ℕ)
    (c1 : Nat.card V₁ ≤ 2 ^ (n + 1)) (cD : Nat.card V_D ≤ 2 ^ (n + 1))
    (F : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ (p₀ : HeightOneSpectrum (𝓞 K)) (S₃ : Finset (HeightOneSpectrum (𝓞 K))),
      p₀ ∈ S₃ ∧ S₃.card = n + 1 ∧ (∀ p ∈ S₃, p ∉ F) ∧
      (∀ τ ∈ selmerGroup (R := 𝓞 K) (K := K) (S := (↑T : Set _)) (n := 2), locRes p₀ τ = 1) ∧
      (∀ p ∈ S₃, p ≠ p₀ → locRes p P = 1) ∧
      (∀ τ ∈ V₁, (∀ p ∈ S₃, locRes p τ = 1) → τ = 1 ∨ τ = P) ∧
      (∀ τ ∈ V_D, (∀ p ∈ S₃, locRes p τ = 1) → τ = 1 ∨ τ = P) := by
  classical
  obtain ⟨S, hSc, hSF, hSP, hS1, hSD⟩ := exists_kill_finset (ι := HeightOneSpectrum (𝓞 K)) (G := Units.modPow K 2)
    (fun p => (locRes (K := K) p).ker) P hP1
    (fun F u v hu1 huP hv1 hvP => by
      obtain ⟨p, hp, h0, hu, hv⟩ := exists_prime_pattern hF u v P hu1 huP hv1 hvP hP1 F
      exact ⟨p, hp, h0, hu, hv⟩)
    (fun F => exists_prime_locRes_one hF P F) n V₁ V_D h1 hD c1 cD F
  haveI : Finite (selmerGroup (R := 𝓞 K) (K := K) (S := (↑T : Set _)) (n := 2)) :=
    finite_selmerGroup_of_numberField_stoll K _ 2 T.finite_toSet
  obtain ⟨p₀, hp₀, hp₀T⟩ := exists_prime_locRes_trivial hF
    (selmerGroup (R := 𝓞 K) (K := K) (S := (↑T : Set _)) (n := 2)) (F ∪ S)
  have hp₀S : p₀ ∉ S := fun h => hp₀ (Finset.mem_union_right _ h)
  refine ⟨p₀, insert p₀ S, Finset.mem_insert_self _ _, by
    rw [Finset.card_insert_of_notMem hp₀S, hSc], ?_, hp₀T, ?_, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_insert.1 hp with rfl | hp
    · exact fun h => hp₀ (Finset.mem_union_left _ h)
    · exact hSF p hp
  · intro p hp hne
    rcases Finset.mem_insert.1 hp with rfl | hp
    · exact absurd rfl hne
    · exact hSP p hp
  · intro τ hτ hloc
    exact hS1 τ hτ fun p hp => hloc p (Finset.mem_insert_of_mem hp)
  · intro τ hτ hloc
    exact hSD τ hτ fun p hp => hloc p (Finset.mem_insert_of_mem hp)

/-- **Lane 9's `hkill` from Lemma 3.4.** If every Selmer class of `K(T,2)` lies in `V` (Zywina:
`c ∈ V_d`, from the local conditions `Λ_{d,v}` at `S₀ ∪ S₁ ∪ S_∞`) and is locally trivial on `S₃`
(`Λ_{d,p} = 1`, Lemma 3.6), Lemma 3.4's conclusion for `V` gives `hkill`. -/
theorem hkill_of_lemma34 (T : Set (HeightOneSpectrum (𝓞 K))) (Sel V : Subgroup (Units.modPow K 2))
    (P : Units.modPow K 2) (S₃ : Finset (HeightOneSpectrum (𝓞 K)))
    (hV : ∀ τ ∈ V, (∀ p ∈ S₃, locRes p τ = 1) → τ = 1 ∨ τ = P)
    (hSelV : ∀ τ ∈ selmerGroup (R := 𝓞 K) (K := K) (S := T) (n := 2), τ ∈ Sel → τ ∈ V)
    (hSel₃ : ∀ σ ∈ Sel, ∀ p ∈ S₃, locRes p σ = 1) :
    ∀ τ ∈ selmerGroup (R := 𝓞 K) (K := K) (S := T) (n := 2), τ ∈ Sel → τ = 1 ∨ τ = P :=
  fun τ hτ hτS => hV τ (hSelV τ hτ hτS) (hSel₃ τ hτS)

end Concrete

end ManinKP.ZywinaKill

