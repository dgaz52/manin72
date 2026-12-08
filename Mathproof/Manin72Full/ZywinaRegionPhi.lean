module

public import Mathproof.Manin72Full.ZywinaRegionLocal
public import Mathproof.Manin72Full.ZywinaBalance
public import Mathproof.Manin72Full.ZywinaPhiHatIneq
public import Mathproof.Manin72Full.ZywinaKillHilbert
public import Mathproof.Manin72Full.ZywinaLocalBridge
public import Mathproof.Manin72Full.ZywinaFinalPrime

@[expose] public section

/-!
# Lane 18: the global region of Zywina section 3.2 and the phi-side Selmer counts

* `card_selPhi_of_local`: Zywina Lemma 3.10 (`|Sel^phi_d| = 2`) for one admissible pair, with
  every hypothesis of lane 14 `card_selPhi_eq_two_zywina` discharged from place-by-place data
  (lane 8 bridge, lane 14 Lemma 3.7 with its sign eta).
* `zywinaRegionData`: lane 19 `ZywinaRegionData` (phi counts plus `PhiHatLocal` on one region)
  from `RayClassPrimes`, `QuadraticReciprocityK`, `DyadicSquareClassCount`,
  `WeakApproxSquareClasses`, `MultiquadraticFrobenius`. Region: S0 (class group, dyadic, D),
  S1 (lane 20 Lemma 3.1), S2 and pi_1 (lane 16), S3 (lane 14), local conditions turned into
  global adic balls by `exists_global_ball`.
* `manin72_zywina_classical`: Manin 7.2 from the classical hypotheses only.
-/

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Topology Filter

namespace ManinKP.ZywinaRegion

section PerPair

open ManinKP.ZywinaPhiHat ManinKP.ZywinaSelmer ManinKP.ZywinaKill ManinKP.ZywinaLocal
open scoped Classical

theorem odd_neg_one' : Odd (-1 : ℤ) := ⟨-1, by norm_num⟩

/-- **Zywina Lemma 3.10 on one admissible pair** `(a, b)`, from the place-by-place data of the
region: lane 14's `card_selPhi_eq_two_zywina` with every hypothesis discharged. -/
theorem card_selPhi_of_local (hQR : QuadraticReciprocityK) {K : Type} [Field K] [NumberField K]
    (a b d : K) (S0 S1 S2 S3 : Finset (HeightOneSpectrum (𝓞 K)))
    (p₀ p₁ q₁ q₂ q₃ : HeightOneSpectrum (𝓞 K)) (π₁ : 𝓞 K) (V : Subgroup (Units.modPow K 2))
    (ha0 : a ≠ 0)
    (hdy : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S0)
    (hd : ∀ v ∉ S0, v.valuation K d = 1)
    (hS2A : ∀ p ∈ S2, p ∉ S0 ∪ S1)
    (hS3T : ∀ p ∈ S3, p ∉ S0 ∪ S1 ∪ S2)
    (hq₁S : q₁ ∉ S0 ∪ S1 ∪ S2 ∪ S3) (hq₂S : q₂ ∉ S0 ∪ S1 ∪ S2 ∪ S3)
    (hq₃S : q₃ ∉ S0 ∪ S1 ∪ S2 ∪ S3)
    (hout : ∀ v ∉ S0 ∪ S1 ∪ S2 ∪ S3, v ≠ q₁ → v ≠ q₂ → v ≠ q₃ →
      v.valuation K a = 1 ∧ v.valuation K (a + b) = 1 ∧ v.valuation K (a - b) = 1)
    (hq₁ : q₁.valuation K a = WithZero.exp (-1) ∧ q₁.valuation K (a + b) = 1 ∧
      q₁.valuation K (a - b) = 1)
    (hq₂ : q₂.valuation K a = 1 ∧ q₂.valuation K (a + b) = WithZero.exp (-1) ∧
      q₂.valuation K (a - b) = 1)
    (hq₃ : q₃.valuation K a = 1 ∧ q₃.valuation K (a + b) = 1 ∧
      q₃.valuation K (a - b) = WithZero.exp (-1))
    (hS3 : ∀ p ∈ S3, p.valuation K a = 1 ∧ p.valuation K (a + b) = 1 ∧
      p.valuation K (a - b) = WithZero.exp (-1))
    (hp₀ : p₀ ∈ S3) (hp₀a : ¬ IsLocSq p₀ a)
    (hS2 : ∀ p ∈ S2, p.valuation K (a - b) = WithZero.exp 1)
    (hp₁ : p₁ ∈ S2) (hp₁π : p₁.asIdeal = Ideal.span {π₁})
    (hloc : ∀ v ∈ S0 ∪ S1, IsLocSq v (π₁ : K)) (hinf : ∀ w : InfinitePlace K, IsInfSq w (π₁ : K))
    (hη : IsLocSq p₁ ((a - b) * (π₁ : K)) ↔
      Odd (((S2.erase p₁) ∪ S3).filter (fun v => ¬ IsLocSq v (π₁ : K))).card)
    (hT₀ : ∀ τ ∈ selmerGroup (R := 𝓞 K) (K := K)
      (S := ((S0 ∪ S1 ∪ S2 : Finset _) : Set (HeightOneSpectrum (𝓞 K)))) (n := 2),
        locRes p₀ τ = 1)
    (hπ0 : (π₁ : K) ≠ 0)
    (hV : ∀ τ ∈ V, (∀ p ∈ S3, locRes p τ = 1) →
      τ = 1 ∨ τ = QuotientGroup.mk (Units.mk0 (π₁ : K) hπ0))
    (hSelV : ∀ τ ∈ selmerGroup (R := 𝓞 K) (K := K)
      (S := ((S0 ∪ S1 ∪ S2 : Finset _) : Set (HeightOneSpectrum (𝓞 K)))) (n := 2),
        τ ∈ selPhi (zA a b d) (zB a b d) → τ ∈ V) :
    Nat.card (selPhi (zA a b d) (zB a b d)) = 2 := by
  have h2 : ∀ v ∉ S0, (2 : 𝓞 K) ∉ v.asIdeal := fun v hv h => hv (hdy v h)
  have hS3S0 : ∀ p ∈ S3, p ∉ S0 := fun p hp h => hS3T p hp (by simp [h])
  have hS3S2 : ∀ p ∈ S3, p ∉ S2 := fun p hp h => hS3T p hp (by simp [h])
  have hS2S0 : ∀ p ∈ S2, p ∉ S0 := fun p hp h => hS2A p hp (by simp [h])
  have hq₁0 : q₁ ∉ S0 := fun h => hq₁S (by simp [h])
  have hq₂0 : q₂ ∉ S0 := fun h => hq₂S (by simp [h])
  have hq₃0 : q₃ ∉ S0 := fun h => hq₃S (by simp [h])
  have hq₁T : q₁ ∉ ((S0 ∪ S1 ∪ S2 : Finset _) : Set (HeightOneSpectrum (𝓞 K))) :=
    fun h => hq₁S (by simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at h; simp; tauto)
  have hq₂T : q₂ ∉ ((S0 ∪ S1 ∪ S2 : Finset _) : Set (HeightOneSpectrum (𝓞 K))) :=
    fun h => hq₂S (by simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at h; simp; tauto)
  have hgood : ∀ v ∉ ((S0 ∪ S1 ∪ S2 : Finset _) : Set (HeightOneSpectrum (𝓞 K))) ∪ {q₁, q₂},
      (2 : 𝓞 K) ∉ v.asIdeal ∧ v.valuation K a = 1 ∧ v.valuation K (a + b) = 1 ∧
        v.valuation K d = 1 := by
    intro v hv
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or] at hv
    obtain ⟨⟨⟨hv0, hv1⟩, hv2⟩, hvq₁, hvq₂⟩ := hv
    refine ⟨h2 v hv0, ?_, ?_, hd v hv0⟩
    · by_cases h3 : v ∈ S3
      · exact (hS3 v h3).1
      by_cases hq : v = q₃
      · rw [hq]; exact hq₃.1
      exact (hout v (by simp [hv0, hv1, hv2, h3]) hvq₁ hvq₂ hq).1
    · by_cases h3 : v ∈ S3
      · exact (hS3 v h3).2.1
      by_cases hq : v = q₃
      · rw [hq]; exact hq₃.2.1
      exact (hout v (by simp [hv0, hv1, hv2, h3]) hvq₁ hvq₂ hq).2.1
  have hSel := selPhi_le_selmerGroup a b d _ hgood
  have hA : sqClass a ∈ selmerGroup (R := 𝓞 K) (K := K)
      (S := ((S0 ∪ S1 ∪ S2 : Finset _) : Set (HeightOneSpectrum (𝓞 K))) ∪ {q₁, q₂}) (n := 2) :=
    fun v hv => vmod_eq_one v ha0 (hgood v hv).2.1
  have hA₁ := vmod_eq_ofAdd_one q₁ ha0 odd_neg_one' hq₁.1
  have hA₂ := vmod_eq_one q₂ ha0 hq₂.1
  have hge : zA a b d ^ 2 - 4 * zB a b d = 2 ^ 3 * a * (a + b) ^ 3 * d ^ 2 := by
    simp only [zA, zB]; ring
  have hgv : q₂.valuation K (zA a b d ^ 2 - 4 * zB a b d) = WithZero.exp (-3) := by
    rw [hge, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, hq₂.1, hq₂.2.1, hd q₂ hq₂0,
      val_two_K q₂ (h2 q₂ hq₂0)]
    simp only [one_pow, one_mul, mul_one, ← WithZero.exp_nsmul]
    norm_num
  have hg0 : zA a b d ^ 2 - 4 * zB a b d ≠ 0 := by
    intro h; rw [h, map_zero] at hgv; exact exp_ne_zero' _ hgv.symm
  have hg : sqClass (zA a b d ^ 2 - 4 * zB a b d) ∈ selPhi (zA a b d) (zB a b d) :=
    sqClass_const_mem_selPhiHat _ _
  have hg₂ := vmod_eq_ofAdd_one q₂ hg0 ⟨-2, by norm_num⟩ hgv
  have hA₀ : locRes p₀ (sqClass a) ≠ 1 := by
    rw [ManinKP.ZywinaRegions.sqClass_of_ne ha0, Ne, locRes_mk_eq_one_iff]; exact hp₀a
  have hloc3 : ∀ p ∈ S3, ∀ σ ∈ selPhi (zA a b d) (zB a b d), locRes p σ = 1 := fun p hp =>
    selPhi_locRes_eq_one a b d p (h2 p (hS3S0 p hp)) (hS3 p hp).1 (hS3 p hp).2.1
      (hd p (hS3S0 p hp)) (hS3 p hp).2.2
  have hSel₀ := hloc3 p₀ hp₀
  have hSel₃ : ∀ σ ∈ selPhi (zA a b d) (zB a b d), ∀ p ∈ S3, locRes p σ = 1 :=
    fun σ hσ p hp => hloc3 p hp σ hσ
  have hSelq₃ := selPhi_locRes_eq_one a b d q₃ (h2 q₃ hq₃0) hq₃.1 hq₃.2.1 (hd q₃ hq₃0) hq₃.2.2
  -- Lemma 3.7
  have hp₁3 : p₁ ∉ S3 := fun h => hS3S2 p₁ h hp₁
  have hq₃2 : q₃ ∉ S2 := fun h => hq₃S (by simp [h])
  have hq₃3 : q₃ ∉ S3 := fun h => hq₃S (by simp [h])
  have hpq : p₁ ≠ q₃ := fun h => hq₃2 (h ▸ hp₁)
  have hamb0 : a - b ≠ 0 := by
    intro h; have := hq₃.2.2; rw [h, map_zero] at this; exact exp_ne_zero' _ this.symm
  have hx : (a - b) * (π₁ : K) ≠ 0 := mul_ne_zero hamb0 hπ0
  have hqπ : q₃.valuation K (π₁ : K) = 1 := val_generator_ne q₃ hp₁π hpq.symm
  have h37 : ¬ IsLocSq q₃ (π₁ : K) := by
    refine zywina_lemma37 hQR (π₁ : K) ((a - b) * π₁) hπ0 hx p₁ q₃ hpq ((S2.erase p₁) ∪ S3)
      (by simp [hp₁3]) (by simp [hq₃2, hq₃3]) hinf (h2 p₁ (hS2S0 p₁ hp₁))
      ⟨-1, odd_neg_one', val_generator p₁ hp₁π⟩ ?_ (h2 q₃ hq₃0) hqπ
      ⟨-1, odd_neg_one', by rw [map_mul, hq₃.2.2, hqπ, mul_one]⟩ ?_ ?_ hη
    · rw [map_mul, hS2 p₁ hp₁, val_generator p₁ hp₁π, ← WithZero.exp_add]; simp
    · intro v hv
      right
      rcases Finset.mem_union.1 hv with hv | hv
      · obtain ⟨hvp, hv2⟩ := Finset.mem_erase.1 hv
        have hπv := val_generator_ne v hp₁π hvp
        exact ⟨h2 v (hS2S0 v hv2), hπv, 1, odd_one, by rw [map_mul, hS2 v hv2, hπv, mul_one]⟩
      · have hπv := val_generator_ne v hp₁π (fun h => hp₁3 (h ▸ hv))
        exact ⟨h2 v (hS3S0 v hv), hπv, -1, odd_neg_one', by
          rw [map_mul, (hS3 v hv).2.2, hπv, mul_one]⟩
    · intro v hvE hvp hvq
      by_cases hA : v ∈ S0 ∪ S1
      · exact Or.inl (hloc v hA)
      right
      have hv2 : v ∉ S2 := fun h => hvE (by simp [h, hvp])
      have hv3 : v ∉ S3 := fun h => hvE (by simp [h])
      have hvS : v ∉ S0 ∪ S1 ∪ S2 ∪ S3 := by
        simp only [Finset.mem_union, not_or] at hA ⊢; exact ⟨⟨hA, hv2⟩, hv3⟩
      have hv0 : v ∉ S0 := fun h => hA (by simp [h])
      have hπv := val_generator_ne v hp₁π hvp
      have hab1 : v.valuation K (a - b) = 1 := by
        by_cases h1 : v = q₁
        · rw [h1]; exact hq₁.2.2
        by_cases h2' : v = q₂
        · rw [h2']; exact hq₂.2.2
        exact (hout v hvS h1 h2' hvq).2.2
      exact ⟨h2 v hv0, hπv, 0, Even.zero, by rw [map_mul, hab1, hπv, mul_one, WithZero.exp_zero]⟩
  have hg1 : sqClass (zA a b d ^ 2 - 4 * zB a b d) ≠ 1 := by
    intro h; rw [h, map_one] at hg₂; exact absurd hg₂ (by decide)
  exact card_selPhi_eq_two_zywina a b d _ q₁ q₂ q₃ p₀ hq₁T hq₂T (sqClass a) _
    (Units.mk0 (π₁ : K) hπ0) S3 V hSel hA hA₁ hA₂ hg hg₂ hT₀ hA₀ hSel₀ hV hSelV hSel₃ hSelq₃
    h37 hg1

end PerPair

section Main

open ManinKP.ZywinaPhiHat ManinKP.ZywinaSelmer ManinKP.ZywinaKill ManinKP.ZywinaLocal
  ManinKP.ZywinaDyadic ManinKP.ZywinaRegions ManinKP.ZywinaCount ManinKP.ZywinaFinal
  ManinKP.ZywinaPhiHatIneq
open scoped Classical

/-- Real places: `0 < a < b` makes `zB a b d = 2a(a+b)²(a-b)d²` negative. -/
theorem zB_neg_of_real {K : Type} [Field K] [NumberField K] {a b d : K} (hd : d ≠ 0)
    (hreal : ∀ (w : InfinitePlace K) (hw : w.IsReal),
      0 < InfinitePlace.embedding_of_isReal hw a ∧
        InfinitePlace.embedding_of_isReal hw a < InfinitePlace.embedding_of_isReal hw b) :
    ∀ (w : InfinitePlace K) (hw : w.IsReal), InfinitePlace.embedding_of_isReal hw (zB a b d) < 0 := by
  intro w hw
  obtain ⟨h0, hlt⟩ := hreal w hw
  set e := InfinitePlace.embedding_of_isReal hw
  have hed : e d ≠ 0 := (map_ne_zero e).2 hd
  have hd2 : 0 < e d ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hed))
  have hab : 0 < e a + e b := by linarith
  rw [show zB a b d = (2 * a * (a + b) ^ 2 * d ^ 2) * (a - b) by simp only [zB]; ring, map_mul]
  apply mul_neg_of_pos_of_neg
  · simp only [map_mul, map_pow, map_add, map_ofNat]
    exact mul_pos (mul_pos (mul_pos two_pos h0) (pow_pos hab 2)) hd2
  · rw [map_sub]; linarith

set_option maxHeartbeats 1600000 in
/-- **Lane 18 main theorem: Zywina's global region with both halves of the Selmer data.**
From the classical hypotheses `RayClassPrimes` (Hecke), `QuadraticReciprocityK` (Hilbert
reciprocity), `DyadicSquareClassCount`, lane 9's `WeakApproxSquareClasses` and
`MultiquadraticFrobenius`, every admissible `(a, b)` in the region has
`|Sel^{φ_1}| = |Sel^{φ_D}| = 2` (Zywina Lemma 3.10) together with lane 19's `PhiHatLocal`. -/
theorem zywinaRegionData (hR : RayClassPrimes) (hQR : QuadraticReciprocityK)
    (hDy : DyadicSquareClassCount) (hW : WeakApproxSquareClasses)
    (hF : MultiquadraticFrobenius) : ZywinaRegionData := by
  intro K _ _ _ D hD
  have hD0 : D ≠ 0 := by rintro rfl; exact hD ⟨0, by ring⟩
  -- `S0`: class group killers, dyadic primes, primes where `D` is not a unit
  obtain ⟨Scg, hScg⟩ := exists_classGroup_trivial (K := K)
  set S0 : Finset (HeightOneSpectrum (𝓞 K)) := Scg ∪
    (finite_setOf_valuation_ne_one (K := K) (two_ne_zero : (2 : K) ≠ 0)).toFinset ∪
    (finite_setOf_valuation_ne_one (K := K) hD0).toFinset with hS0def
  have hdy : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S0 := by
    intro v hv
    refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
    rw [Set.Finite.mem_toFinset]
    intro h
    rw [show (2 : K) = algebraMap (𝓞 K) K 2 from (map_ofNat _ 2).symm, valuation_of_algebraMap,
      intValuation_eq_one_iff] at h
    exact h hv
  have hDv : ∀ v ∉ S0, v.valuation K D = 1 := by
    intro v hv
    by_contra h
    exact hv (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 h))
  have hPID : ∀ T : Finset (HeightOneSpectrum (𝓞 K)), S0 ⊆ T →
      Subsingleton (ClassGroup ((T : Set (HeightOneSpectrum (𝓞 K))).integer K)) :=
    fun T hT => hScg T (fun v hv => hT (Finset.mem_union_left _ (Finset.mem_union_left _ hv)))
  have h2S0 : ∀ v ∉ S0, (2 : 𝓞 K) ∉ v.asIdeal := fun v hv h => hv (hdy v h)
  -- Lemma 3.1 (lane 20), centres `(1, 3)` on `S0`
  obtain ⟨S1, J, c, hdisj01, hJS1, hcS0, hnd, hnhds, hg₁, hg_D, hf, hJodd, hS1loc, -, -, hab31⟩ :=
    ManinKP.ZywinaBalance.zywina_lemma31 hW hF S0 hdy hD hDv (fun _ => (1, 3))
      (fun v _ => (centre13_spec v).2)
  -- Lemmas 3.2, 3.3 (lane 16)
  obtain ⟨S2, π₁, p₁, n, hdisj2, -, -, hsplit, hp₁S2, hp₁, hp₁loc, hp₁inf, -, -, h33₁, h33_D,
      hn₁, hn_D, hne, hmem₁, hmem_D⟩ :=
    zywina_lemma33 hR hQR hDy S0 S1 hdisj01 hD0 hdy hDv hPID
      (fun v => phiCentre v 1 (c v).1 (c v).2) (fun v => phiCentre v D (c v).1 (c v).2)
      hg₁ hg_D hf ∅
  have hπ0 : ((π₁ : 𝓞 K) : K) ≠ 0 := by
    intro h; apply hne; rw [h]; simp [sqClass]
  -- Lemmas 3.4, 3.5 (lane 14)
  obtain ⟨p₀, S3, hp₀, hS3c, hS3F, hT₀, -, hV₁, hV_D⟩ :=
    zywina_lemma34 hF (S0 ∪ S1 ∪ S2)
      (Vd (S0 ∪ S1 ∪ S2) (S0 ∪ S1) (fun v => phiCentre v 1 (c v).1 (c v).2))
      (Vd (S0 ∪ S1 ∪ S2) (S0 ∪ S1) (fun v => phiCentre v D (c v).1 (c v).2))
      (sqClass ((π₁ : 𝓞 K) : K)) hne hmem₁ hmem_D n hn₁.le hn_D.le (S0 ∪ S1 ∪ S2)
  rw [sqClass_of_ne hπ0] at hV₁ hV_D
  -- disjointness
  have hA2 : ∀ p ∈ S0 ∪ S1, p ∉ S2 := fun p hp => Finset.disjoint_left.1 hdisj2 hp
  have hS2A : ∀ p ∈ S2, p ∉ S0 ∪ S1 := fun p hp h => hA2 p h hp
  have hS3T : ∀ p ∈ S3, p ∉ S0 ∪ S1 ∪ S2 := hS3F
  have hp₁A : p₁ ∉ S0 ∪ S1 := hS2A p₁ hp₁S2
  have hp₁0 : p₁ ∉ S0 := fun h => hp₁A (Finset.mem_union_left _ h)
  -- Lemma 3.7's sign `η` (lane 14)
  set η : Prop := Odd (((S2.erase p₁) ∪ S3).filter
    (fun v => ¬ IsLocSq v ((π₁ : 𝓞 K) : K))).card with hηdef
  -- the local regions
  let Q : ∀ p : HeightOneSpectrum (𝓞 K), Set (p.adicCompletion K × p.adicCompletion K) := fun p =>
    {q | (p ∈ S0 ∪ S1 → q ∈ regionU p 1 (c p).1 (c p).2 ∧ q ∈ regionU p D (c p).1 (c p).2) ∧
      (p ∈ S0 → q ∈ setSq p) ∧ (p ∈ S2 → q ∈ setS2 p) ∧
      (p = p₁ → q ∈ setEta p (algebraMap K (p.adicCompletion K) ((π₁ : 𝓞 K) : K)) η) ∧
      (p ∈ S3 → q ∈ setS3 p ∧ q ∈ setNsq p)}
  have hQ : ∀ p ∈ S0 ∪ S1 ∪ S2 ∪ S3, ∃ x, Q p ∈ 𝓝 x := by
    intro p hp
    rcases Finset.mem_union.1 hp with hp | hp3
    · rcases Finset.mem_union.1 hp with hpA | hp2
      · have hp2 : p ∉ S2 := hA2 p hpA
        have hp3 : p ∉ S3 := fun h => hS3T p h (Finset.mem_union_left _ hpA)
        have hpp : p ≠ p₁ := fun h => hp2 (h ▸ hp₁S2)
        refine ⟨((c p).1, (c p).2), ?_⟩
        have hU := hnhds p hpA
        by_cases h0 : p ∈ S0
        · have hsq : ((c p).1, (c p).2) ∈ setSq p := by
            rw [Prod.mk.eta, hcS0 p h0]; exact (centre13_spec p).1
          filter_upwards [hU.1, hU.2, setSq_mem_nhds p hsq (hnd p hpA).2.1] with q h1 h2 h3
          exact ⟨fun _ => ⟨h1, h2⟩, fun _ => h3, fun h => absurd h hp2, fun h => absurd h hpp,
            fun h => absurd h hp3⟩
        · filter_upwards [hU.1, hU.2] with q h1 h2
          exact ⟨fun _ => ⟨h1, h2⟩, fun h => absurd h h0, fun h => absurd h hp2,
            fun h => absurd h hpp, fun h => absurd h hp3⟩
      · have hpA : p ∉ S0 ∪ S1 := hS2A p hp2
        have hp0 : p ∉ S0 := fun h => hpA (Finset.mem_union_left _ h)
        have hp3 : p ∉ S3 := fun h => hS3T p h (Finset.mem_union_right _ hp2)
        by_cases hpp : p = p₁
        · subst hpp
          have hϖ : Valued.v (algebraMap K (p.adicCompletion K) ((π₁ : 𝓞 K) : K)) =
              WithZero.exp (-1) := by
            rw [val_algebraMap]; exact val_generator p hp₁
          obtain ⟨x, hx2, hxη⟩ := exists_centreS2 p (h2S0 p hp0) hϖ η
          refine ⟨x, ?_⟩
          filter_upwards [setS2_mem_nhds p hx2, setEta_mem_nhds p (ne_zero_of_val_eq_exp p hϖ) hxη
            (ne_zero_of_val_eq_exp p hx2.2.2.1)] with q h1 h2
          exact ⟨fun h => absurd h hpA, fun h => absurd h hp0, fun _ => h1, fun _ => h2,
            fun h => absurd h hp3⟩
        · obtain ⟨x, hx2, -⟩ := exists_centreS2 p (h2S0 p hp0) (val_unif p) True
          refine ⟨x, ?_⟩
          filter_upwards [setS2_mem_nhds p hx2] with q h1
          exact ⟨fun h => absurd h hpA, fun h => absurd h hp0, fun _ => h1, fun h => absurd h hpp,
            fun h => absurd h hp3⟩
    · have hpT := hS3T p hp3
      have hp0 : p ∉ S0 := fun h => hpT (by simp [h])
      have hpA : p ∉ S0 ∪ S1 := fun h => hpT (Finset.mem_union_left _ h)
      have hp2 : p ∉ S2 := fun h => hpT (Finset.mem_union_right _ h)
      have hpp : p ≠ p₁ := fun h => hp2 (h ▸ hp₁S2)
      obtain ⟨x, hx3, hxn, hx0⟩ := exists_centreS3 p (h2S0 p hp0)
      refine ⟨x, ?_⟩
      filter_upwards [setS3_mem_nhds p hx3, setNsq_mem_nhds p hxn hx0] with q h1 h2
      exact ⟨fun h => absurd h hpA, fun h => absurd h hp0, fun h => absurd h hp2,
        fun h => absurd h hpp, fun _ => ⟨h1, h2⟩⟩
  choose xc hxc using hQ
  have hball : ∀ p ∈ S0 ∪ S1 ∪ S2 ∪ S3, ∃ (a₀ b₀ : K) (N : ℕ), ∀ M : ℕ, N ≤ M → ∀ a b : K,
      InAdicBall p a₀ a M → InAdicBall p b₀ b M →
        (algebraMap K (p.adicCompletion K) a, algebraMap K (p.adicCompletion K) b) ∈ Q p :=
    fun p hp => exists_global_ball p (hxc p hp)
  choose! a₀ b₀ Nf hab using hball
  refine ⟨S0 ∪ S1 ∪ S2 ∪ S3, a₀, b₀, (S0 ∪ S1 ∪ S2 ∪ S3).sup Nf,
    isUnit_two_integer (fun v hv => Finset.mem_coe.2 (by simp [hdy v hv])), ?_⟩
  intro a b hP hin hreal
  have hloc : ∀ p ∈ S0 ∪ S1 ∪ S2 ∪ S3,
      (algebraMap K (p.adicCompletion K) (a : K), algebraMap K (p.adicCompletion K) (b : K)) ∈ Q p :=
    fun p hp => hab p hp _ (Finset.le_sup hp) _ _ (hin p hp).1 (hin p hp).2
  set A' : K := (a : K)
  set B' : K := (b : K)
  have hcab : (((a + b : ((S0 ∪ S1 ∪ S2 ∪ S3 : Finset _) : Set (HeightOneSpectrum (𝓞 K))).integer K)) : K) = A' + B' := rfl
  have hcamb : (((a - b : ((S0 ∪ S1 ∪ S2 ∪ S3 : Finset _) : Set (HeightOneSpectrum (𝓞 K))).integer K)) : K) = A' - B' := rfl
  -- the primes of (3.13)
  set q₁ := qOf hP.1
  set q₂ := qOf hP.2.1
  set q₃ := qOf hP.2.2.1
  have h12 : q₁ ≠ q₂ := qOf_ne_of_not_associated hP.1 hP.2.1 hP.2.2.2.1
  have h13 : q₁ ≠ q₃ := qOf_ne_of_not_associated hP.1 hP.2.2.1 hP.2.2.2.2.1
  have h23 : q₂ ≠ q₃ := qOf_ne_of_not_associated hP.2.1 hP.2.2.1 hP.2.2.2.2.2
  have hq₁S : q₁ ∉ S0 ∪ S1 ∪ S2 ∪ S3 := fun h => qOf_notMem hP.1 (Finset.mem_coe.2 h)
  have hq₂S : q₂ ∉ S0 ∪ S1 ∪ S2 ∪ S3 := fun h => qOf_notMem hP.2.1 (Finset.mem_coe.2 h)
  have hq₃S : q₃ ∉ S0 ∪ S1 ∪ S2 ∪ S3 := fun h => qOf_notMem hP.2.2.1 (Finset.mem_coe.2 h)
  have hnS : ∀ {v}, v ∉ S0 ∪ S1 ∪ S2 ∪ S3 →
      v ∉ ((S0 ∪ S1 ∪ S2 ∪ S3 : Finset _) : Set (HeightOneSpectrum (𝓞 K))) :=
    fun hv h => hv (Finset.mem_coe.1 h)
  have hq₁ : q₁.valuation K A' = WithZero.exp (-1) ∧ q₁.valuation K (A' + B') = 1 ∧
      q₁.valuation K (A' - B') = 1 :=
    ⟨valuation_qOf hP.1, by rw [← hcab]; exact valuation_eq_one_of_ne_qOf hP.2.1 (hnS hq₁S) h12,
      by rw [← hcamb]; exact valuation_eq_one_of_ne_qOf hP.2.2.1 (hnS hq₁S) h13⟩
  have hq₂ : q₂.valuation K A' = 1 ∧ q₂.valuation K (A' + B') = WithZero.exp (-1) ∧
      q₂.valuation K (A' - B') = 1 :=
    ⟨valuation_eq_one_of_ne_qOf hP.1 (hnS hq₂S) h12.symm, by rw [← hcab]; exact valuation_qOf hP.2.1,
      by rw [← hcamb]; exact valuation_eq_one_of_ne_qOf hP.2.2.1 (hnS hq₂S) h23⟩
  have hq₃ : q₃.valuation K A' = 1 ∧ q₃.valuation K (A' + B') = 1 ∧
      q₃.valuation K (A' - B') = WithZero.exp (-1) :=
    ⟨valuation_eq_one_of_ne_qOf hP.1 (hnS hq₃S) h13.symm,
      by rw [← hcab]; exact valuation_eq_one_of_ne_qOf hP.2.1 (hnS hq₃S) h23.symm,
      by rw [← hcamb]; exact valuation_qOf hP.2.2.1⟩
  have hout : ∀ v ∉ S0 ∪ S1 ∪ S2 ∪ S3, v ≠ q₁ → v ≠ q₂ → v ≠ q₃ →
      v.valuation K A' = 1 ∧ v.valuation K (A' + B') = 1 ∧ v.valuation K (A' - B') = 1 :=
    fun v hv h1 h2 h3 => ⟨valuation_eq_one_of_ne_qOf hP.1 (hnS hv) h1,
      by rw [← hcab]; exact valuation_eq_one_of_ne_qOf hP.2.1 (hnS hv) h2,
      by rw [← hcamb]; exact valuation_eq_one_of_ne_qOf hP.2.2.1 (hnS hv) h3⟩
  have ha0 : A' ≠ 0 := by
    intro h; have := hq₁.1; rw [h, map_zero] at this; exact exp_ne_zero' _ this.symm
  -- local facts from the regions
  have hmemS : ∀ {p}, p ∈ S0 ∪ S1 → p ∈ S0 ∪ S1 ∪ S2 ∪ S3 := fun h => by simp at h ⊢; tauto
  have hmem2 : ∀ {p}, p ∈ S2 → p ∈ S0 ∪ S1 ∪ S2 ∪ S3 := fun h => by simp [h]
  have hmem3 : ∀ {p}, p ∈ S3 → p ∈ S0 ∪ S1 ∪ S2 ∪ S3 := fun h => by simp [h]
  have hS3loc : ∀ p ∈ S3, p.valuation K A' = 1 ∧ p.valuation K (A' + B') = 1 ∧
      p.valuation K (A' - B') = WithZero.exp (-1) := by
    intro p hp
    obtain ⟨⟨h1, h2, h3⟩, -⟩ := (hloc p (hmem3 hp)).2.2.2.2 hp
    refine ⟨?_, ?_, ?_⟩
    · rw [← val_algebraMap]; exact h1
    · rw [← val_algebraMap, map_add]; exact h2
    · rw [← val_algebraMap, map_sub]; exact h3
  have hp₀a : ¬ IsLocSq p₀ A' := ((hloc p₀ (hmem3 hp₀)).2.2.2.2 hp₀).2
  have hS2loc : ∀ p ∈ S2, p.valuation K A' = WithZero.exp 1 ∧
      p.valuation K (A' + B') = WithZero.exp (-1) ∧ p.valuation K (A' - B') = WithZero.exp 1 ∧
      IsLocSq p (-2 * A' * (A' + B')) := by
    intro p hp
    obtain ⟨h1, h2, h3, h4⟩ := (hloc p (hmem2 hp)).2.2.1 hp
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← val_algebraMap]; exact h1
    · rw [← val_algebraMap, map_add]; exact h2
    · rw [← val_algebraMap, map_sub]; exact h3
    · show IsSquare (algebraMap K (p.adicCompletion K) (-2 * A' * (A' + B')))
      simp only [map_mul, map_add, map_neg, map_ofNat]; exact h4
  have hη : IsLocSq p₁ ((A' - B') * ((π₁ : 𝓞 K) : K)) ↔ η := by
    have := (hloc p₁ (hmem2 hp₁S2)).2.2.2.1 rfl
    show IsSquare (algebraMap K (p₁.adicCompletion K) ((A' - B') * ((π₁ : 𝓞 K) : K))) ↔ η
    rw [map_mul, map_sub]; exact this
  have hUd : ∀ v ∈ S0 ∪ S1,
      (algebraMap K (v.adicCompletion K) A', algebraMap K (v.adicCompletion K) B') ∈
        regionU v 1 (c v).1 (c v).2 ∧
      (algebraMap K (v.adicCompletion K) A', algebraMap K (v.adicCompletion K) B') ∈
        regionU v D (c v).1 (c v).2 :=
    fun v hv => (hloc v (hmemS hv)).1 hv
  have hneg : ∀ d : K, d ≠ 0 → ∀ (w : InfinitePlace K) (hw : w.IsReal),
      InfinitePlace.embedding_of_isReal hw (zB A' B' d) < 0 :=
    fun d hd => zB_neg_of_real hd hreal
  obtain ⟨-, hJ', hgen'⟩ := hab31 A' B' hUd
  -- the φ-side counts
  have hcard : ∀ d : K, d = 1 ∨ d = D → Nat.card (selPhi (zA A' B' d) (zB A' B' d)) = 2 := by
    intro d hd
    rcases hd with rfl | hdD
    · have hdv : ∀ v ∉ S0, v.valuation K (1 : K) = 1 := fun v _ => map_one _
      have hd0 : (1 : K) ≠ 0 := one_ne_zero
      exact card_selPhi_of_local hQR A' B' 1 S0 S1 S2 S3 p₀ p₁ q₁ q₂ q₃ π₁ _ ha0 hdy hdv hS2A
        hS3T hq₁S hq₂S hq₃S hout hq₁ hq₂ hq₃ hS3loc hp₀ hp₀a (fun p hp => (hS2loc p hp).2.2.1)
        hp₁S2 hp₁ hp₁loc hp₁inf hη hT₀ hπ0 hV₁
        (hSelV_of_lemma31 A' B' 1 (S0 ∪ S1 ∪ S2) (S0 ∪ S1) c (fun v hv => (hUd v hv).1)
          (hneg 1 hd0))
    · subst d
      exact card_selPhi_of_local hQR A' B' D S0 S1 S2 S3 p₀ p₁ q₁ q₂ q₃ π₁ _ ha0 hdy hDv hS2A
        hS3T hq₁S hq₂S hq₃S hout hq₁ hq₂ hq₃ hS3loc hp₀ hp₀a (fun p hp => (hS2loc p hp).2.2.1)
        hp₁S2 hp₁ hp₁loc hp₁inf hη hT₀ hπ0 hV_D
        (hSelV_of_lemma31 A' B' D (S0 ∪ S1 ∪ S2) (S0 ∪ S1) c (fun v hv => (hUd v hv).2)
          (hneg D hD0))
  refine ⟨hcard 1 (Or.inl rfl), hcard D (Or.inr rfl), ⟨?_⟩⟩
  -- the φ̂-side data (lane 19)
  have hq0 : ∀ {q}, q ∉ S0 ∪ S1 ∪ S2 ∪ S3 → q ∉ S0 := fun h h0 => h (by simp [h0])
  exact
    { A := S0 ∪ S1
      S2 := S2
      S3 := S3
      q1 := q₁
      q2 := q₂
      q3 := q₃
      n := n
      J := J
      h1 := hdisj2
      h2 := Finset.disjoint_left.2 fun x hx h3 => hS3T x h3 hx
      h3 := Finset.disjoint_left.2 fun x hx hq => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl
        · exact hq₁S hx
        · exact hq₂S hx
        · exact hq₃S hx
      h12 := h12
      h13 := h13
      h23 := h23
      hS3c := hS3c
      hgood := fun v hv => by
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hv
        obtain ⟨⟨hvT, hv3⟩, hv1, hv2, hv3'⟩ := hv
        have hvS : v ∉ S0 ∪ S1 ∪ S2 ∪ S3 := by
          simp only [Finset.mem_union, not_or]; exact ⟨hvT, hv3⟩
        obtain ⟨e1, e2, e3⟩ := hout v hvS hv1 hv2 hv3'
        exact ⟨h2S0 v (hq0 hvS), e1, e2, e3, hDv v (hq0 hvS)⟩
      h33 := fun d hd => by
        rcases hd with rfl | hd
        · exact h33_of_lemma31 A' B' 1 (S0 ∪ S1) S2 c _ n h33₁ hn₁ (fun v hv => (hUd v hv).1)
            (hneg 1 one_ne_zero)
        · rw [Set.mem_singleton_iff] at hd; subst d
          exact h33_of_lemma31 A' B' D (S0 ∪ S1) S2 c _ n h33_D hn_D (fun v hv => (hUd v hv).2)
            (hneg D hD0)
      hS2 := fun v hv => by
        have hvA := hS2A v hv
        have hv0 : v ∉ S0 := fun h => hvA (Finset.mem_union_left _ h)
        obtain ⟨e1, e2, -, e4⟩ := hS2loc v hv
        exact ⟨h2S0 v hv0, e1, e2, hDv v hv0, e4, hsplit v hv⟩
      hq1 := ⟨h2S0 _ (hq0 hq₁S), hq₁.1, hq₁.2.1, hDv _ (hq0 hq₁S)⟩
      hq2 := ⟨h2S0 _ (hq0 hq₂S), hq₂.1, hq₂.2.1, hDv _ (hq0 hq₂S)⟩
      hJA := fun x hx => Finset.mem_union_right _ (hJS1 hx)
      hJodd := hJodd
      hJ := hJ'
      hsym := fun v hv hvJ => by
        rcases Finset.mem_union.1 hv with hv | hv
        · rcases Finset.mem_union.1 hv with hvA | hv3
          · by_cases h0 : v ∈ S0
            · right; left
              have := (hloc v (hmemS hvA)).2.1 h0
              show IsSquare (algebraMap K (v.adicCompletion K) (A' + B'))
              rw [map_add]; exact this
            · have h1 : v ∈ S1 := by
                rcases Finset.mem_union.1 hvA with h | h
                · exact absurd h h0
                · exact h
              exact Or.inr (Or.inr (hgen' v h1 hvJ))
          · have hv0 : v ∉ S0 := fun h => hS3T v hv3 (by simp [h])
            exact Or.inr (Or.inr ⟨h2S0 v hv0, hDv v hv0, 0, Even.zero,
              by rw [WithZero.exp_zero]; exact (hS3loc v hv3).2.1⟩)
        · rw [Finset.mem_singleton] at hv; subst hv
          exact Or.inr (Or.inr ⟨h2S0 _ (hq0 hq₃S), hDv _ (hq0 hq₃S), 0, Even.zero,
            by rw [WithZero.exp_zero]; exact hq₃.2.1⟩) }

/-- **Manin's Conjecture 7.2 via Zywina, down to classical hypotheses**: lane 19's
`manin72_of_regionData` fed with `zywinaRegionData`. -/
theorem manin72_zywina_classical (hAP : PrimeAP3NumberField) (hC : CasselsSelmerRatio)
    (hR : RayClassPrimes) (hQR : QuadraticReciprocityK) (hDy : DyadicSquareClassCount)
    (hW : WeakApproxSquareClasses) (hF : MultiquadraticFrobenius) :
    ∀ {m n p : ℕ} (B : (Fin m → ℤ) →ₗ[ℤ] (Fin n → ℤ) →ₗ[ℤ] (Fin p → ℤ)), B ≠ 0 →
      ¬ ComputablePred (ManinBilinear.rawSat B) :=
  manin72_of_regionData hAP hC hQR (zywinaRegionData hR hQR hDy hW hF)

end Main

end ManinKP.ZywinaRegion

