module

public import Mathproof.Manin72Full.ZywinaCountCard
public import Mathproof.Manin72Full.ZywinaKillHilbert

@[expose] public section

/-! # Zywina Lemma 3.2 (choice of `S₂`, surjectivity of `γ_d`) and the assembled Lemma 3.3 (lane 16)

Zywina, *Rank one elliptic curves and rank stability*, arXiv 2505.16960, §3.2. Namespace
`ManinKP.ZywinaCount`.

* `RayClassPrimes : Prop`: NEW named classical hypothesis (Hecke 1917 / Chebotarev in ray class
  fields, plus weak approximation): principal primes `p = (π)` with prescribed unit square classes of
  `π` on a finite set of primes and prescribed signs at the infinite places. Not an axiom.
* `Lemma31g S0 S1 Φ : Prop`: the form of Zywina's Lemma 3.1(g) consumed here (lane 15's output).
* `isLocSq_of_principal_prime`: such a prime splits in `K(√D)` when `π` is a square on `S₀ ∪ S∞`
  (derived from lane 9's `QuadraticReciprocityK` and lane 14's odd-place Hilbert symbols).
* `zywina_lemma32`: Lemma 3.2 (all three bullets, `S₂` principal, avoiding any finite `F`).
* `sqClass_prime_gen_ne_one`, `sqClass_prime_gen_mem_Vd`: `1 ≠ [π₁] ∈ V_d`.
* `zywina_lemma33`: Lemmas 3.2 + 3.3 assembled: `Lemma33Count` for `V₁`, `V_D`, and
  `|V₁| = |V_D| = 2^{n+1}` (the `h33`/`hV` inputs of lane 13's `h33_of_lemma33`).
-/

namespace ManinKP.ZywinaCount

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField ManinKP.ZywinaPhiHat
  ManinKP.ZywinaRegions ManinKP.ZywinaSelmer ManinKP.ZywinaKill ManinKP.TwistSelmer

variable {K : Type} [Field K] [NumberField K]

theorem prime_gen_ne_zero {π : 𝓞 K} {p : HeightOneSpectrum (𝓞 K)}
    (hp : p.asIdeal = Ideal.span {π}) : π ≠ 0 := by
  rintro rfl
  apply p.ne_bot
  rw [hp, Ideal.span_singleton_eq_bot]

theorem val_prime_gen_ne {π : 𝓞 K} {p v : HeightOneSpectrum (𝓞 K)}
    (hp : p.asIdeal = Ideal.span {π}) (hv : v ≠ p) : v.valuation K (π : K) = 1 := by
  rw [valuation_of_algebraMap, intValuation_eq_one_iff]
  intro hmem
  apply hv
  have hle : p.asIdeal ≤ v.asIdeal := by
    rw [hp, Ideal.span_singleton_le_iff_mem]; exact hmem
  exact (HeightOneSpectrum.ext ((p.isMaximal.eq_of_le v.isPrime.ne_top hle))).symm

theorem val_prime_gen_self {π : 𝓞 K} {p : HeightOneSpectrum (𝓞 K)}
    (hp : p.asIdeal = Ideal.span {π}) : p.valuation K (π : K) = WithZero.exp (-1) := by
  rw [valuation_of_algebraMap, p.intValuation_singleton (prime_gen_ne_zero hp) hp]

/-- **Splitting from reciprocity** (Zywina: "all primes in `S₂` split in `L`", here derived from
`QuadraticReciprocityK` instead of the ray class field containing `L`). Let `D` be a unit outside a
finite `S₀ ⊇ {v | 2}`, `A ⊇ S₀`, and `p = (π) ∉ A` a principal prime with `π` a square at every
infinite place and at every `v ∈ A ∩ S₀` (at `v ∈ A \ S₀` nothing is assumed). Then `D` is a square
in `K_p`: Hilbert's product formula for `(D, π)` leaves `p` as the only possibly bad place. -/
theorem isLocSq_of_principal_prime (hQR : QuadraticReciprocityK)
    (S0 A : Finset (HeightOneSpectrum (𝓞 K))) (hS0A : S0 ⊆ A) {D : K} (hD0 : D ≠ 0)
    (hdy : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S0)
    (hD : ∀ v ∉ S0, v.valuation K D = 1) {π : 𝓞 K} {p : HeightOneSpectrum (𝓞 K)}
    (hpA : p ∉ A) (hp : p.asIdeal = Ideal.span {π})
    (hloc : ∀ v ∈ S0, IsLocSq v (π : K)) (hinf : ∀ w : InfinitePlace K, IsInfSq w (π : K)) :
    IsLocSq p D := by
  classical
  have hπ0 : (π : K) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 K) K)]
    exact prime_gen_ne_zero hp
  have hpS0 : p ∉ S0 := fun h => hpA (hS0A h)
  have hp2 : (2 : 𝓞 K) ∉ p.asIdeal := fun h => hpS0 (hdy p h)
  obtain ⟨Sf, Si, hSf, hSi, hev⟩ := hQR K D π hD0 hπ0
  by_contra hns
  have hpSf : p ∈ Sf := by
    rw [hSf p]
    rw [adic_hilbertSolvable_unit_odd_iff p hp2 (by rw [adic_val_coe]; exact hD p hpS0)
      (adic_not_evenVal_of_exp_odd p _ (-1) (by decide) (by
        rw [adic_val_coe]; exact val_prime_gen_self hp))]
    exact hns
  have hSf1 : Sf = {p} := by
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨hpSf, fun v hv => ?_⟩
    by_contra hvp
    apply (hSf v).1 hv
    by_cases hv0 : v ∈ S0
    · exact hilbertSolvable_comm.1 (hilbertSolvable_of_isSquare_left (hloc v hv0))
    · exact adic_hilbertSolvable_of_units v (fun h => hv0 (hdy v h))
        (by rw [adic_val_coe]; exact hD v hv0)
        (by rw [adic_val_coe]; exact val_prime_gen_ne hp hvp)
  have hSi0 : Si = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun w hw => (hSi w).1 hw ?_
    exact hilbertSolvable_comm.1 (hilbertSolvable_of_isSquare_left (hinf w))
  rw [hSf1, hSi0, Finset.card_singleton, Finset.card_empty] at hev
  exact Nat.not_even_one hev

end ManinKP.ZywinaCount

namespace ManinKP.ZywinaCount

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField ManinKP.ZywinaPhiHat
  ManinKP.ZywinaRegions ManinKP.ZywinaSelmer ManinKP.ZywinaKill ManinKP.TwistSelmer

/-- **Primes in prescribed ray classes** (Hecke 1917; Neukirch VII.13.2 / Chebotarev for the ray class
field), in the form Zywina's Lemma 3.2 uses it. For a finite set `A` of primes of `K`, unit targets
`t_q ∈ O_q^×` (`q ∈ A`), targets `s_w ∈ K_w^×` at the infinite places and any finite `F`, there is a
principal prime `p = (π) ∉ F` with `π t_q⁻¹` a square in `K_q` (`q ∈ A`) and `π s_w⁻¹` a square in
`K_w` (all `w`).

Why this is the classical theorem: choose `N` with `1 + q^N O_q ⊆ O_q^{×2}` for `q ∈ A` and let
`𝔪 = ∏_{q∈A} q^N · ∞_ℝ`. By weak approximation there is `β ∈ K_𝔪` with `β ≡ t_q mod q^N` and
`sgn_w β = sgn s_w` (Zywina (3.10)). Hecke: the ray class of `(β)` in `Cl_𝔪` contains infinitely many
primes `p`, i.e. `p = (βγ)` with `γ ∈ K_{𝔪,1}`; put `π = βγ`. Then `π/t_q ∈ (1 + q^N)·□ ⊆ □` and
`π/s_w > 0` at the real places (every class is a square at a complex place). Lane 9's
`RayClassSplitPrime` (without its Frobenius clause) is the case `t = 1`, `s = 1`. -/
def RayClassPrimes : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (A : Finset (HeightOneSpectrum (𝓞 K)))
    (t : ∀ q : HeightOneSpectrum (𝓞 K), (q.adicCompletion K)ˣ)
    (s : ∀ w : InfinitePlace K, (w.Completion)ˣ),
    (∀ q ∈ A, Valued.v (t q : q.adicCompletion K) = 1) →
    ∀ F : Finset (HeightOneSpectrum (𝓞 K)),
      ∃ (π : 𝓞 K) (p : HeightOneSpectrum (𝓞 K)), p ∉ F ∧ p.asIdeal = Ideal.span {π} ∧
        (∀ q ∈ A, IsSquare (algebraMap K (q.adicCompletion K) (π : K) *
          ((t q : q.adicCompletion K))⁻¹)) ∧
        ∀ w : InfinitePlace K, IsSquare (algebraMap K w.Completion (π : K) * ((s w : w.Completion))⁻¹)

variable {K : Type} [Field K] [NumberField K]

/-- **Zywina Lemma 3.1(g)**, in the form consumed here (LANE 15: produce this). Every family of local
square classes `x` on `S₀ ∪ S₁ ∪ S∞` is `res(τ) · z · φ⁻¹` with `τ ∈ K(S₀ ∪ S₁, 2)` (Zywina takes
`τ ∈ O_{K,S₀∪S₁}^×`, which lies in `K(S₀∪S₁,2)`), `z ∈ ∏_{v∈S₀∪S∞} {1} × ∏_{v∈S₁} O_v^×` and
`φ ∈ ∏ Φ_{d,v}` (`Φ_{d,w} = 1` at the infinite places). -/
def Lemma31g [DecidableEq (HeightOneSpectrum (𝓞 K))] (S0 S1 : Finset (HeightOneSpectrum (𝓞 K)))
    (Φ : ∀ v : HeightOneSpectrum (𝓞 K), Subgroup (SqCl (v.adicCompletion K))) : Prop :=
  ∀ (x : ∀ v : HeightOneSpectrum (𝓞 K), SqCl (v.adicCompletion K))
    (y : ∀ w : InfinitePlace K, SqCl w.Completion),
    ∃ τ ∈ selmerGroup (R := 𝓞 K) (K := K) (S := ((S0 ∪ S1 : Finset _) :
        Set (HeightOneSpectrum (𝓞 K)))) (n := 2),
      ∃ z : ∀ v : HeightOneSpectrum (𝓞 K), (v.adicCompletion K)ˣ,
        (∀ v ∈ S1, Valued.v (z v : v.adicCompletion K) = 1) ∧
        (∀ v ∈ S0, resSq (v.adicCompletion K) τ * (x v)⁻¹ ∈ Φ v) ∧
        (∀ v ∈ S1, resSq (v.adicCompletion K) τ * (QuotientGroup.mk (z v) : SqCl _) * (x v)⁻¹ ∈ Φ v) ∧
        ∀ w : InfinitePlace K, resSq w.Completion τ = y w

theorem sqClass_mem_selmer (S : Set (HeightOneSpectrum (𝓞 K))) {x : K} (hx : x ≠ 0)
    (h : ∀ v ∉ S, v.valuation K x = 1) :
    sqClass x ∈ selmerGroup (R := 𝓞 K) (K := K) (S := S) (n := 2) := by
  have := (sUnitToSelmer K S 2 ⟨Units.mk0 x hx, fun v hv => h v hv⟩).2
  rw [coe_sUnitToSelmer] at this
  rw [sqClass_of_ne hx]
  exact this

theorem sqClass_eq_mk_of_isSquare {E : Type*} [Field E] {x : E} (hx : x ≠ 0) (u : Eˣ)
    (h : IsSquare (x * (u : E)⁻¹)) : sqClass x = (QuotientGroup.mk u : SqCl E) := by
  have hu : (u : E) ≠ 0 := u.ne_zero
  have hxu : x * (u : E)⁻¹ ≠ 0 := mul_ne_zero hx (inv_ne_zero hu)
  calc sqClass x = sqClass (x * (u : E)⁻¹ * u) := by rw [inv_mul_cancel_right₀ hu]
    _ = sqClass (x * (u : E)⁻¹) * sqClass (u : E) := sqClass_mul hxu hu
    _ = QuotientGroup.mk u := by
      rw [(sqClass_eq_one_iff hxu).2 h, one_mul, sqClass_of_ne hu, Units.mk0_val]

end ManinKP.ZywinaCount

namespace ManinKP.ZywinaCount

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField ManinKP.ZywinaPhiHat
  ManinKP.ZywinaRegions ManinKP.ZywinaSelmer ManinKP.ZywinaKill ManinKP.TwistSelmer

variable {K : Type} [Field K] [NumberField K]

/-- **Zywina, Lemma 3.2.** Let `S₀ ⊇ {v | 2}` contain every prime where `D` is not a unit, `S₁`
disjoint from `S₀`, and `F` finite. There is a finite set `S₂` of principal primes, disjoint from
`S₀ ∪ S₁` and from `F`, such that
* every `p ∈ S₂` splits in `L = K(√D)` (`D` is a square in `K_p`);
* for every `Φ` satisfying Lemma 3.1(g), the map `γ_d` of (3.8) is surjective (`GammaSurj`);
* `S₂` contains a prime `p₁ = (π₁)` with `π₁` a square at every `v ∈ S₀ ∪ S₁ ∪ S∞`.
Inputs: `RayClassPrimes` (new, classical) and `QuadraticReciprocityK` (lane 9; replaces Zywina's
`L ⊆ F_𝔪` for the splitting). -/
theorem zywina_lemma32 [DecidableEq (HeightOneSpectrum (𝓞 K))]
    (hR : RayClassPrimes) (hQR : QuadraticReciprocityK)
    (S0 S1 : Finset (HeightOneSpectrum (𝓞 K))) (hdisj : Disjoint S0 S1) {D : K} (hD0 : D ≠ 0)
    (hdy : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S0)
    (hD : ∀ v ∉ S0, v.valuation K D = 1) (F : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ (S2 : Finset (HeightOneSpectrum (𝓞 K))) (π₁ : 𝓞 K) (p₁ : HeightOneSpectrum (𝓞 K)),
      Disjoint (S0 ∪ S1) S2 ∧ (∀ p ∈ S2, p ∉ F) ∧
      (∀ p ∈ S2, ∃ π : 𝓞 K, p.asIdeal = Ideal.span {π}) ∧ (∀ p ∈ S2, IsLocSq p D) ∧
      (∀ Φ : ∀ v : HeightOneSpectrum (𝓞 K), Subgroup (SqCl (v.adicCompletion K)),
        Lemma31g S0 S1 Φ → GammaSurj (S0 ∪ S1 ∪ S2) (S0 ∪ S1) Φ) ∧
      p₁ ∈ S2 ∧ p₁.asIdeal = Ideal.span {π₁} ∧ (∀ v ∈ S0 ∪ S1, IsLocSq v (π₁ : K)) ∧
      ∀ w : InfinitePlace K, IsInfSq w (π₁ : K) := by
  classical
  set A := S0 ∪ S1 with hA
  have hS1odd : ∀ v ∈ S1, (2 : 𝓞 K) ∉ v.asIdeal := fun v hv h =>
    Finset.disjoint_left.1 hdisj (hdy v h) hv
  have hfin : ∀ v ∈ S1, Finite (SqCl (v.adicCompletion K)) := fun v hv =>
    Nat.finite_of_card_ne_zero (by rw [card_sqCl_odd v (hS1odd v hv)]; norm_num)
  -- a unit representative of each unit square class
  have hrep : ∀ (v : HeightOneSpectrum (𝓞 K)) (c : SqCl (v.adicCompletion K)),
      ∃ u : (v.adicCompletion K)ˣ, Valued.v (u : v.adicCompletion K) = 1 ∧
        ((∃ u' : (v.adicCompletion K)ˣ, Valued.v (u' : v.adicCompletion K) = 1 ∧
          (QuotientGroup.mk u' : SqCl _) = c) → (QuotientGroup.mk u : SqCl _) = c) := by
    intro v c
    by_cases h : ∃ u' : (v.adicCompletion K)ˣ, Valued.v (u' : v.adicCompletion K) = 1 ∧
        (QuotientGroup.mk u' : SqCl _) = c
    · obtain ⟨u', hu', hc⟩ := h
      exact ⟨u', hu', fun _ => hc⟩
    · exact ⟨1, by simp, fun h' => absurd h' h⟩
  choose u hu1 huc using hrep
  -- one prime for each (v₀, c)
  have hpr : ∀ (v0 : HeightOneSpectrum (𝓞 K)) (c : SqCl (v0.adicCompletion K)),
      ∃ (π : 𝓞 K) (p : HeightOneSpectrum (𝓞 K)), p ∉ F ∧ p ∉ A ∧ p.asIdeal = Ideal.span {π} ∧
        (∀ q ∈ A, q ≠ v0 → IsLocSq q (π : K)) ∧
        IsSquare (algebraMap K (v0.adicCompletion K) (π : K) * ((u v0 c : v0.adicCompletion K))⁻¹) ∧
        ∀ w : InfinitePlace K, IsInfSq w (π : K) := by
    intro v0 c
    let t : ∀ q : HeightOneSpectrum (𝓞 K), (q.adicCompletion K)ˣ :=
      Function.update (fun q => (1 : (q.adicCompletion K)ˣ)) v0 (u v0 c)
    have ht : ∀ q, Valued.v (t q : q.adicCompletion K) = 1 := by
      intro q
      by_cases hq : q = v0
      · subst hq; simp only [t, Function.update_self]; exact hu1 q c
      · simp only [t, Function.update_of_ne hq, Units.val_one, map_one]
    obtain ⟨π, p, hpF, hp, hA', hw⟩ := hR K (insert v0 A) t 1 (fun q _ => ht q) (F ∪ insert v0 A)
    refine ⟨π, p, fun h => hpF (Finset.mem_union_left _ h),
      fun h => hpF (Finset.mem_union_right _ (Finset.mem_insert_of_mem h)), hp,
      fun q hq hqv => ?_, ?_, fun w => ?_⟩
    · have := hA' q (Finset.mem_insert_of_mem hq)
      simp only [t, Function.update_of_ne hqv, Units.val_one, inv_one, mul_one] at this
      exact this
    · have := hA' v0 (Finset.mem_insert_self _ _)
      simp only [t, Function.update_self] at this
      exact this
    · have := hw w
      simp only [Pi.one_apply, Units.val_one, inv_one, mul_one] at this
      exact this
  choose π p hpF hpA hpπ hploc hpv0 hpinf using hpr
  obtain ⟨π₁, p₁, hp₁F, hp₁, hp₁A, hp₁w⟩ := hR K A 1 1 (fun q _ => by simp) (F ∪ A)
  have hp₁loc : ∀ v ∈ A, IsLocSq v (π₁ : K) := fun v hv => by
    have := hp₁A v hv
    simp only [Pi.one_apply, Units.val_one, inv_one, mul_one] at this
    exact this
  have hp₁inf : ∀ w : InfinitePlace K, IsInfSq w (π₁ : K) := fun w => by
    have := hp₁w w
    simp only [Pi.one_apply, Units.val_one, inv_one, mul_one] at this
    exact this
  -- the set S₂
  let S2 : Finset (HeightOneSpectrum (𝓞 K)) := insert p₁ (S1.attach.biUnion fun v0 =>
    haveI := hfin v0.1 v0.2
    (Set.finite_range fun c : SqCl ((v0 : HeightOneSpectrum (𝓞 K)).adicCompletion K) =>
      p v0 c).toFinset)
  have hmemS2 : ∀ v0 ∈ S1, ∀ c, p v0 c ∈ S2 := by
    intro v0 hv0 c
    refine Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨⟨v0, hv0⟩, Finset.mem_attach _ _, ?_⟩)
    rw [Set.Finite.mem_toFinset]
    exact ⟨c, rfl⟩
  have hS2cases : ∀ q ∈ S2, q = p₁ ∨ ∃ v0 ∈ S1, ∃ c, q = p v0 c := by
    intro q hq
    rcases Finset.mem_insert.1 hq with h | h
    · exact Or.inl h
    · obtain ⟨v0, _, hv⟩ := Finset.mem_biUnion.1 h
      rw [Set.Finite.mem_toFinset] at hv
      obtain ⟨c, rfl⟩ := hv
      exact Or.inr ⟨v0.1, v0.2, c, rfl⟩
  have hsplit : ∀ (π' : 𝓞 K) (p' : HeightOneSpectrum (𝓞 K)), p' ∉ A →
      p'.asIdeal = Ideal.span {π'} → (∀ v ∈ S0, IsLocSq v (π' : K)) →
      (∀ w : InfinitePlace K, IsInfSq w (π' : K)) → IsLocSq p' D :=
    fun π' p' hpA' hp' hl hi =>
      isLocSq_of_principal_prime hQR S0 A Finset.subset_union_left hD0 hdy hD hpA' hp' hl hi
  have hπne : ∀ v0 c, ((π v0 c : 𝓞 K) : K) ≠ 0 := fun v0 c => by
    rw [Ne, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 K) K)]
    exact prime_gen_ne_zero (hpπ v0 c)
  refine ⟨S2, π₁, p₁, ?_, ?_, ?_, ?_, ?_, Finset.mem_insert_self _ _, hp₁, hp₁loc, hp₁inf⟩
  · refine Finset.disjoint_right.2 fun q hq hqA => ?_
    rcases hS2cases q hq with rfl | ⟨v0, _, c, rfl⟩
    · exact hp₁F (Finset.mem_union_right _ hqA)
    · exact hpA v0 c hqA
  · intro q hq
    rcases hS2cases q hq with rfl | ⟨v0, _, c, rfl⟩
    · exact fun h => hp₁F (Finset.mem_union_left _ h)
    · exact hpF v0 c
  · intro q hq
    rcases hS2cases q hq with rfl | ⟨v0, _, c, rfl⟩
    · exact ⟨π₁, hp₁⟩
    · exact ⟨π v0 c, hpπ v0 c⟩
  · intro q hq
    rcases hS2cases q hq with rfl | ⟨v0, hv0, c, rfl⟩
    · exact hsplit π₁ q (fun h => hp₁F (Finset.mem_union_right _ h)) hp₁
        (fun v hv => hp₁loc v (Finset.mem_union_left _ hv)) hp₁inf
    · exact hsplit (π v0 c) (p v0 c) (hpA v0 c) (hpπ v0 c)
        (fun v hv => hploc v0 c v (Finset.mem_union_left _ hv)
          (fun h => Finset.disjoint_left.1 hdisj (h ▸ hv) hv0))
        (hpinf v0 c)
  · intro Φ hg x y
    obtain ⟨τ, hτ, z, hz1, h0, h1, hw⟩ := hg x y
    let g : S1 → SqCl K := fun v0 =>
      sqClass ((π v0 (QuotientGroup.mk (z v0)) : 𝓞 K) : K)
    have hgT : ∀ v0 : S1, g v0 ∈ selmerGroup (R := 𝓞 K) (K := K)
        (S := ((S0 ∪ S1 ∪ S2 : Finset _) : Set (HeightOneSpectrum (𝓞 K)))) (n := 2) :=
      fun v0 => sqClass_mem_selmer _ (hπne _ _) fun v hv =>
        val_prime_gen_ne (hpπ _ _) (fun h => hv (by
          rw [h]; exact Finset.mem_coe.2 (Finset.mem_union_right _ (hmemS2 v0.1 v0.2 _))))
    have hgloc : ∀ (v0 : S1) (q : HeightOneSpectrum (𝓞 K)), q ∈ A → q ≠ v0.1 →
        resSq (q.adicCompletion K) (g v0) = 1 := fun v0 q hq hne => by
      rw [resSq_sqClass, sqClass_eq_one_iff ((map_ne_zero _).2 (hπne _ _))]
      exact hploc v0 _ q hq hne
    have hgv0 : ∀ v0 : S1, resSq (v0.1.adicCompletion K) (g v0) =
        (QuotientGroup.mk (z v0) : SqCl _) := fun v0 => by
      rw [resSq_sqClass, sqClass_eq_mk_of_isSquare ((map_ne_zero _).2 (hπne _ _))
        (u v0 (QuotientGroup.mk (z v0))) (hpv0 v0 _)]
      exact huc v0 _ ⟨z v0, hz1 v0 v0.2, rfl⟩
    have hgw : ∀ (v0 : S1) (w : InfinitePlace K), resSq w.Completion (g v0) = 1 := fun v0 w => by
      rw [resSq_sqClass, sqClass_eq_one_iff ((map_ne_zero _).2 (hπne _ _))]
      exact hpinf v0 _ w
    refine ⟨τ * ∏ v0 ∈ S1.attach, g v0, ?_, fun q hq => ?_, fun w => ?_⟩
    · refine Subgroup.mul_mem _ (selmerGroup.monotone ?_ hτ)
        (Subgroup.prod_mem _ fun v0 _ => hgT v0)
      exact Finset.coe_subset.2 Finset.subset_union_left
    · rw [map_mul, map_prod]
      rcases Finset.mem_union.1 hq with hq0 | hq1
      · rw [Finset.prod_eq_one fun v0 _ => hgloc v0 q hq
          (fun h => Finset.disjoint_left.1 hdisj (h ▸ hq0) v0.2), mul_one]
        exact h0 q hq0
      · rw [Finset.prod_eq_single (⟨q, hq1⟩ : S1)
          (fun v0 _ hne => hgloc v0 q hq (fun h => hne (Subtype.ext h.symm)))
          (fun h => absurd (Finset.mem_attach _ _) h)]
        rw [hgv0 ⟨q, hq1⟩]
        exact h1 q hq1
    · rw [map_mul, map_prod, Finset.prod_eq_one fun v0 _ => hgw v0 w, mul_one]
      exact hw w

end ManinKP.ZywinaCount

namespace ManinKP.ZywinaCount

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField ManinKP.ZywinaPhiHat
  ManinKP.ZywinaRegions ManinKP.ZywinaSelmer ManinKP.ZywinaKill ManinKP.TwistSelmer

variable {K : Type} [Field K] [NumberField K]

/-- `[π₁] ≠ 1`: a generator of a prime is not a square in `K`. -/
theorem sqClass_prime_gen_ne_one {π : 𝓞 K} {p : HeightOneSpectrum (𝓞 K)}
    (hp : p.asIdeal = Ideal.span {π}) : sqClass ((π : 𝓞 K) : K) ≠ 1 := by
  have hπ0 : ((π : 𝓞 K) : K) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 K) K)]
    exact prime_gen_ne_zero hp
  rw [Ne, sqClass_eq_one_iff hπ0]
  rintro ⟨c, hc⟩
  apply adic_not_evenVal_of_exp_odd p (algebraMap K (p.adicCompletion K) (π : K)) (-1) (by decide)
    (by rw [adic_val_coe]; exact val_prime_gen_self hp)
  exact ⟨algebraMap K _ c, by rw [hc, map_mul, map_mul, sq]⟩

/-- `[π₁] ∈ V_d` (Zywina, after Lemma 3.3): `p₁ = (π₁) ∈ T`, and `π₁` is a square at every place of
`A ∪ S∞`. -/
theorem sqClass_prime_gen_mem_Vd (T A : Finset (HeightOneSpectrum (𝓞 K)))
    (Φ : ∀ v : HeightOneSpectrum (𝓞 K), Subgroup (SqCl (v.adicCompletion K)))
    {π : 𝓞 K} {p : HeightOneSpectrum (𝓞 K)} (hp : p.asIdeal = Ideal.span {π}) (hpT : p ∈ T)
    (hloc : ∀ v ∈ A, IsLocSq v (π : K)) (hinf : ∀ w : InfinitePlace K, IsInfSq w (π : K)) :
    sqClass ((π : 𝓞 K) : K) ∈ Vd T A Φ := by
  have hπ0 : ((π : 𝓞 K) : K) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 K) K)]
    exact prime_gen_ne_zero hp
  refine Subgroup.mem_inf.2 ⟨sqClass_mem_selmer _ hπ0 fun v hv =>
    val_prime_gen_ne hp (fun h => hv (by rw [h]; exact hpT)), Subgroup.mem_inf.2 ⟨?_, ?_⟩⟩
  · refine Subgroup.mem_iInf.2 fun v => Subgroup.mem_iInf.2 fun hv => ?_
    rw [Subgroup.mem_comap, resSq_sqClass, (sqClass_eq_one_iff ((map_ne_zero _).2 hπ0)).2
      (hloc v hv)]
    exact (Φ v).one_mem
  · refine Subgroup.mem_iInf.2 fun w => ?_
    rw [Subgroup.mem_comap, resSq_sqClass, (sqClass_eq_one_iff ((map_ne_zero _).2 hπ0)).2
      (hinf w)]
    exact Subgroup.one_mem _

/-- **Zywina Lemmas 3.2 + 3.3, assembled** (lane 16 output for lane 17). Data: `S₀ ⊇ {v | 2}`
containing the primes where `D` is not a unit and large enough that every `O_{K,T}`, `T ⊇ S₀`, is a
PID (`exists_classGroup_trivial`), `S₁` disjoint from `S₀`, the groups `Φ₁`, `Φ_D` of Lemma 3.1 with
3.1(f) and 3.1(g), and a finite set `F` to avoid. Output: `S₂` and `p₁ = (π₁)` as in Lemma 3.2, lane
13's `Lemma33Count` for `V₁ = Vd T A Φ₁` and `V_D = Vd T A Φ_D` (`A = S₀ ∪ S₁`, `T = A ∪ S₂`),
`|V₁| = |V_D| = 2^{n+1}`, and `[π₁]`, a nontrivial class, in both. -/
theorem zywina_lemma33 [DecidableEq (HeightOneSpectrum (𝓞 K))]
    (hR : RayClassPrimes) (hQR : QuadraticReciprocityK) (hDy : DyadicSquareClassCount)
    (S0 S1 : Finset (HeightOneSpectrum (𝓞 K))) (hdisj : Disjoint S0 S1) {D : K} (hD0 : D ≠ 0)
    (hdy : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S0)
    (hD : ∀ v ∉ S0, v.valuation K D = 1)
    (hPID : ∀ T : Finset (HeightOneSpectrum (𝓞 K)), S0 ⊆ T →
      Subsingleton (ClassGroup ((T : Set (HeightOneSpectrum (𝓞 K))).integer K)))
    (Φ₁ Φ_D : ∀ v : HeightOneSpectrum (𝓞 K), Subgroup (SqCl (v.adicCompletion K)))
    (hg₁ : Lemma31g S0 S1 Φ₁) (hg_D : Lemma31g S0 S1 Φ_D)
    (hf : ∏ v ∈ S0 ∪ S1, Nat.card (Φ₁ v) = ∏ v ∈ S0 ∪ S1, Nat.card (Φ_D v))
    (F : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ (S2 : Finset (HeightOneSpectrum (𝓞 K))) (π₁ : 𝓞 K) (p₁ : HeightOneSpectrum (𝓞 K)) (n : ℕ),
      Disjoint (S0 ∪ S1) S2 ∧ (∀ p ∈ S2, p ∉ F) ∧
      (∀ p ∈ S2, ∃ π : 𝓞 K, p.asIdeal = Ideal.span {π}) ∧ (∀ p ∈ S2, IsLocSq p D) ∧
      p₁ ∈ S2 ∧ p₁.asIdeal = Ideal.span {π₁} ∧ (∀ v ∈ S0 ∪ S1, IsLocSq v (π₁ : K)) ∧
      (∀ w : InfinitePlace K, IsInfSq w (π₁ : K)) ∧
      GammaSurj (S0 ∪ S1 ∪ S2) (S0 ∪ S1) Φ₁ ∧ GammaSurj (S0 ∪ S1 ∪ S2) (S0 ∪ S1) Φ_D ∧
      Lemma33Count (S0 ∪ S1) S2 (Vd (S0 ∪ S1 ∪ S2) (S0 ∪ S1) Φ₁) Φ₁ ∧
      Lemma33Count (S0 ∪ S1) S2 (Vd (S0 ∪ S1 ∪ S2) (S0 ∪ S1) Φ_D) Φ_D ∧
      Nat.card (Vd (S0 ∪ S1 ∪ S2) (S0 ∪ S1) Φ₁) = 2 ^ (n + 1) ∧
      Nat.card (Vd (S0 ∪ S1 ∪ S2) (S0 ∪ S1) Φ_D) = 2 ^ (n + 1) ∧
      sqClass ((π₁ : 𝓞 K) : K) ≠ 1 ∧
      sqClass ((π₁ : 𝓞 K) : K) ∈ Vd (S0 ∪ S1 ∪ S2) (S0 ∪ S1) Φ₁ ∧
      sqClass ((π₁ : 𝓞 K) : K) ∈ Vd (S0 ∪ S1 ∪ S2) (S0 ∪ S1) Φ_D := by
  obtain ⟨S2, π₁, p₁, hdisj2, hF, hprin, hsplit, hγ, hp₁S2, hp₁, hp₁loc, hp₁inf⟩ :=
    zywina_lemma32 hR hQR S0 S1 hdisj hD0 hdy hD F
  have hdy' : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S0 ∪ S1 :=
    fun v hv => Finset.mem_union_left _ (hdy v hv)
  haveI := hPID (S0 ∪ S1 ∪ S2) (fun v hv => Finset.mem_union_left _ (Finset.mem_union_left _ hv))
  have hγ₁ := hγ Φ₁ hg₁
  have hγ_D := hγ Φ_D hg_D
  have h33₁ := lemma33Count_of_gammaSurj hDy (S0 ∪ S1) S2 hdisj2 hdy' Φ₁ hγ₁
  have h33_D := lemma33Count_of_gammaSurj hDy (S0 ∪ S1) S2 hdisj2 hdy' Φ_D hγ_D
  have hp₁T : p₁ ∈ S0 ∪ S1 ∪ S2 := Finset.mem_union_right _ hp₁S2
  have hmem₁ := sqClass_prime_gen_mem_Vd (S0 ∪ S1 ∪ S2) (S0 ∪ S1) Φ₁ hp₁ hp₁T hp₁loc hp₁inf
  have hmem_D := sqClass_prime_gen_mem_Vd (S0 ∪ S1 ∪ S2) (S0 ∪ S1) Φ_D hp₁ hp₁T hp₁loc hp₁inf
  have hne := sqClass_prime_gen_ne_one hp₁
  obtain ⟨n, hn₁, hn_D⟩ := exists_card_Vd (S0 ∪ S1) S2 _ _ Φ₁ Φ_D h33₁ h33_D hf _ hne hmem₁
  exact ⟨S2, π₁, p₁, n, hdisj2, hF, hprin, hsplit, hp₁S2, hp₁, hp₁loc, hp₁inf, hγ₁, hγ_D,
    h33₁, h33_D, hn₁, hn_D, hne, hmem₁, hmem_D⟩

end ManinKP.ZywinaCount

