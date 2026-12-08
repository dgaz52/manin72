module

public import Mathproof.Manin72Full.ZywinaFinalDescent
public import Mathproof.Manin72Full.ZywinaCountRay

@[expose] public section

/-!
# Zywina final assembly (lane 17)

* `ZywinaSelmerCounts`: the per-`(a, b)` Selmer counts of Zywina Lemmas 3.9-3.10
  (`#Sel^{φ_d} = 2` for `d ∈ {1, D}`, `#Sel^{φ̂_1} = 4`, `#Sel^{φ̂_D} = 2`) on the same region
  shape as lane 11's `ZywinaTwoDescentCounts`.
* `twoDescentCounts_of_selmerCounts`: (3.17) from the Selmer counts, via lane 17's
  `zywina_index_of_selmer` (Lemma 3.11 with `P₀ = (0,0)`, `P₁`, and the descent of lane 7).
* `zywina_lemma33_wired`: lane 16's `zywina_lemma33` fed into lane 13's `h33_of_lemma33` and
  `hSelV_of_regions` with `A := S₀ ∪ S₁`, `T := A ∪ S₂`, for both `d = 1` and `d = D`, plus lane 14's
  `P = [π₁]` data. Lemma 3.1 (`Lemma31g`, 3.1(f), 3.1(a) on `A`) stays a hypothesis (lane 15).
* `manin72_zywina_full`: Manin 7.2 from `PrimeAP3NumberField` and `ZywinaSelmerCounts`.
-/

open WeierstrassCurve WeierstrassCurve.Affine IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  NumberField

namespace ManinKP.ZywinaFinal

open ManinKP ManinKP.ZywinaPhiHat ManinKP.ZywinaRegions ManinKP.ZywinaCount ManinKP.ZywinaSelmer

/-- Zywina Lemmas 3.9-3.10 output: Selmer counts on admissible `(a, b)`. -/
def ZywinaSelmerCounts : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] (D : K), ¬ IsSquare D →
    ∃ (S : Finset (HeightOneSpectrum (𝓞 K))) (a₀ b₀ : HeightOneSpectrum (𝓞 K) → K) (N : ℕ),
      IsUnit (2 : (S : Set (HeightOneSpectrum (𝓞 K))).integer K) ∧
      ∀ a b : (S : Set (HeightOneSpectrum (𝓞 K))).integer K,
        PrimeAP3Triple (S : Set (HeightOneSpectrum (𝓞 K))) a b →
        (∀ p ∈ S, InAdicBall p (a₀ p) (a : K) N ∧ InAdicBall p (b₀ p) (b : K) N) →
        (∀ (w : InfinitePlace K) (hw : w.IsReal),
          0 < InfinitePlace.embedding_of_isReal hw (a : K) ∧
            InfinitePlace.embedding_of_isReal hw (a : K) <
              InfinitePlace.embedding_of_isReal hw (b : K)) →
        Nat.card (selPhi (zA (a : K) (b : K) 1) (zB (a : K) (b : K) 1)) = 2 ∧
        Nat.card (selPhi (zA (a : K) (b : K) D) (zB (a : K) (b : K) D)) = 2 ∧
        Nat.card (selPhiHat (zA (a : K) (b : K) 1) (zB (a : K) (b : K) 1)) = 4 ∧
        Nat.card (selPhiHat (zA (a : K) (b : K) D) (zB (a : K) (b : K) D)) = 2

theorem twoDescentCounts_of_selmerCounts (h : ZywinaSelmerCounts) : ZywinaTwoDescentCounts := by
  intro K _ _ _ D hD
  obtain ⟨S, a₀, b₀, N, h2, hS⟩ := h K D hD
  refine ⟨S, a₀, b₀, N, h2, fun a b hP hball hreal => ?_⟩
  obtain ⟨c1, cD, d1, dD⟩ := hS a b hP hball hreal
  have hZ := hP.zywinaPrimeData h2
  have hD0 : D ≠ 0 := by rintro rfl; exact hD ⟨0, by ring⟩
  exact zywina_index_of_selmer hP.coe_ne_zero hD0 hZ.not_isSquare_two_a_plus
    hZ.not_isSquare_two_a_minus hZ.not_isSquare_neg_two_a_plus hZ.not_isSquare_prod c1 cD d1 dD

/-- Lane 16's Lemma 3.3 wired into lane 13's consumers, for both twists `d = 1` and `d = D`.
For every `(a, b)` satisfying Lemma 3.1(a) on `A = S₀ ∪ S₁` (`Im δ_{d,v} = Φ_{d,v}`) and the
real-place signs, this gives lane 10's `h33` identity and lane 14's `hSelV`, with `T = A ∪ S₂`
and `V_d = Vd T A Φ_d`; `[π₁]` is lane 14's `P` (nontrivial, in `V₁` and `V_D`). -/
theorem zywina_lemma33_wired {K : Type} [Field K] [NumberField K]
    [DecidableEq (HeightOneSpectrum (𝓞 K))]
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
      sqClass ((π₁ : 𝓞 K) : K) ≠ 1 ∧
      sqClass ((π₁ : 𝓞 K) : K) ∈ Vd (S0 ∪ S1 ∪ S2) (S0 ∪ S1) Φ₁ ∧
      sqClass ((π₁ : 𝓞 K) : K) ∈ Vd (S0 ∪ S1 ∪ S2) (S0 ∪ S1) Φ_D ∧
      ∀ (a b d : K) (Φ : ∀ v : HeightOneSpectrum (𝓞 K), Subgroup (SqCl (v.adicCompletion K))),
        (Φ = Φ₁ ∨ Φ = Φ_D) →
        (∀ v ∈ S0 ∪ S1, kummerImage (algebraMap K (v.adicCompletion K) (-2 * zA a b d))
          (algebraMap K (v.adicCompletion K) (zA a b d ^ 2 - 4 * zB a b d)) = Φ v) →
        (∀ (w : InfinitePlace K) (hw : w.IsReal),
          InfinitePlace.embedding_of_isReal hw (zB a b d) < 0) →
        ((∏ v ∈ S0 ∪ S1, finCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) v) *
            (∏ w, infCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) w) * 2 ^ S2.card =
          2 ^ ((S0 ∪ S1).card + Fintype.card (InfinitePlace K)) * 2 ^ (n + 1)) ∧
        ∀ τ ∈ selmerGroup (R := 𝓞 K) (K := K)
            (S := ((S0 ∪ S1 ∪ S2 : Finset _) : Set (HeightOneSpectrum (𝓞 K)))) (n := 2),
          τ ∈ selPhi (zA a b d) (zB a b d) → τ ∈ Vd (S0 ∪ S1 ∪ S2) (S0 ∪ S1) Φ := by
  obtain ⟨S2, π₁, p₁, n, hdisj2, hF, hprin, hsplit, hp₁S2, hp₁, hp₁loc, hp₁inf, -, -,
    h33₁, h33_D, hn₁, hn_D, hne, hmem₁, hmem_D⟩ :=
    zywina_lemma33 hR hQR hDy S0 S1 hdisj hD0 hdy hD hPID Φ₁ Φ_D hg₁ hg_D hf F
  refine ⟨S2, π₁, p₁, n, hdisj2, hF, hprin, hsplit, hp₁S2, hp₁, hp₁loc, hp₁inf, hne, hmem₁,
    hmem_D, fun a b d Φ hΦ hΦa hneg => ⟨?_, ?_⟩⟩
  · rcases hΦ with rfl | rfl
    · exact h33_of_lemma33 a b d (S0 ∪ S1) S2 _ Φ n h33₁ hn₁ hΦa hneg
    · exact h33_of_lemma33 a b d (S0 ∪ S1) S2 _ Φ n h33_D hn_D hΦa hneg
  · exact hSelV_of_regions a b d (S0 ∪ S1 ∪ S2) (S0 ∪ S1) Φ (fun v hv => (hΦa v hv).le) hneg

/-- **Manin's Conjecture 7.2 via Zywina**, from Kai's prime-AP3 theorem and the Selmer counts of
Zywina Lemmas 3.9-3.10. -/
theorem manin72_zywina_full (hAP : PrimeAP3NumberField) (h : ZywinaSelmerCounts) :
    ∀ {m n p : ℕ} (B : (Fin m → ℤ) →ₗ[ℤ] (Fin n → ℤ) →ₗ[ℤ] (Fin p → ℤ)), B ≠ 0 →
      ¬ ComputablePred (ManinBilinear.rawSat B) :=
  manin72_zywina hAP (twoDescentCounts_of_selmerCounts h)

end ManinKP.ZywinaFinal

