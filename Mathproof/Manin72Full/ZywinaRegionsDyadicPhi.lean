module

public import Mathproof.Manin72Full.ZywinaRegionsDyadicConst

@[expose] public section

/-! # Lane 15: Zywina Lemma 3.1(a), (b) at every finite place, in lane 13's `hΦ` form

* `phiCentre v d a₀ b₀` : Zywina's `Φ_{d,v}` = local Kummer image of `E'_d` at the centre `(a₀, b₀) ∈ K_v²`.
* `regionU v d a₀ b₀` : Zywina's `U_v`; `regionU_mem_nhds` : it is a neighbourhood of any centre with
  `a₀ (a₀ + b₀) (a₀ - b₀) ≠ 0`, at every finite place INCLUDING the dyadic ones.
* `kummerImage_eq_phiCentre`, `valuation_eq_of_mem_regionU` : Lemma 3.1(a), (b) for global `(a, b) ∈ U_v`.
* `zywina_hΦ`, `zywina_hΦ_le` : the `hΦ` hypotheses of lane 13's `h33_of_lemma33` / `hSelV_of_regions`;
  `h33_of_lemma31`, `hSelV_of_lemma31` : those theorems with `Φ := phiCentre` plugged in.
-/

namespace ManinKP.ZywinaDyadic

open Filter Topology ManinKP.ZywinaPhiHat ManinKP.ZywinaRegions
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField

section Regions

variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

theorem exists_small_adic : ∃ ϖ : v.adicCompletion K, ϖ ≠ 0 ∧ Valued.v ϖ < 1 := by
  obtain ⟨π₀, hπ₀⟩ := v.valuation_exists_uniformizer K
  have hπ : Valued.v (algebraMap K (v.adicCompletion K) π₀) = WithZero.exp (-1) := by
    rw [val_algebraMap, hπ₀]
  refine ⟨algebraMap K _ π₀, fun h => by rw [h, map_zero] at hπ; exact WithZero.zero_ne_coe hπ, ?_⟩
  rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num

/-- The isogenous curve's coefficients `(−2 zA, zA² − 4 zB)` as a map `K_v² → K_v²`. -/
def phiCoeffs {F : Type*} [Field F] (d : F) (q : F × F) : F × F :=
  (-2 * zA q.1 q.2 d, zA q.1 q.2 d ^ 2 - 4 * zB q.1 q.2 d)

theorem continuous_phiCoeffs (d : v.adicCompletion K) : Continuous (phiCoeffs d) := by
  have h1 : Continuous fun q : v.adicCompletion K × v.adicCompletion K => q.1 := continuous_fst
  have h2 : Continuous fun q : v.adicCompletion K × v.adicCompletion K => q.2 := continuous_snd
  have hA : Continuous fun q : v.adicCompletion K × v.adicCompletion K => zA q.1 q.2 d := by
    unfold zA; exact ((continuous_const.mul h1).mul (h1.add h2)).mul continuous_const
  have hB : Continuous fun q : v.adicCompletion K × v.adicCompletion K => zB q.1 q.2 d := by
    unfold zB
    exact (((continuous_const.mul h1).mul ((h1.add h2).pow 2)).mul (h1.sub h2)).mul continuous_const
  exact Continuous.prodMk (continuous_const.mul hA) ((hA.pow 2).sub (continuous_const.mul hB))

/-- Nondegeneracy of the centre: `β₀ ≠ 0` and `α₀² − 4β₀ ≠ 0` for `(α₀, β₀) = phiCoeffs d (a₀, b₀)`. -/
theorem phiCoeffs_nondeg {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) {a₀ b₀ d : F} (ha : a₀ ≠ 0)
    (hab : a₀ + b₀ ≠ 0) (hamb : a₀ - b₀ ≠ 0) (hd : d ≠ 0) :
    (phiCoeffs d (a₀, b₀)).2 ≠ 0 ∧
      (phiCoeffs d (a₀, b₀)).1 ^ 2 - 4 * (phiCoeffs d (a₀, b₀)).2 ≠ 0 := by
  simp only [phiCoeffs, zA, zB]
  constructor
  · rw [show (4 * a₀ * (a₀ + b₀) * d) ^ 2 - 4 * (2 * a₀ * (a₀ + b₀) ^ 2 * (a₀ - b₀) * d ^ 2) =
        2 * 2 * 2 * a₀ * (a₀ + b₀) ^ 3 * d ^ 2 by ring]
    simp [h2, ha, hab, hd]
  · rw [show (-2 * (4 * a₀ * (a₀ + b₀) * d)) ^ 2 -
        4 * ((4 * a₀ * (a₀ + b₀) * d) ^ 2 - 4 * (2 * a₀ * (a₀ + b₀) ^ 2 * (a₀ - b₀) * d ^ 2)) =
        2 * 2 * 2 * 2 * 2 * a₀ * (a₀ + b₀) ^ 2 * (a₀ - b₀) * d ^ 2 by ring]
    simp [h2, ha, hab, hamb, hd]

/-- **Zywina's `Φ_{d,v}`**: the local Kummer image of `E'_{d}` at the centre `(a₀, b₀) ∈ K_v²`.
It depends only on the centre, not on `(a, b)`. -/
noncomputable def phiCentre (d : K) (a₀ b₀ : v.adicCompletion K) :
    Subgroup (SqCl (v.adicCompletion K)) :=
  kummerImage (phiCoeffs (algebraMap K (v.adicCompletion K) d) (a₀, b₀)).1
    (phiCoeffs (algebraMap K (v.adicCompletion K) d) (a₀, b₀)).2

/-- **Zywina's region `U_v`** around the centre `(a₀, b₀)`: the Kummer image is `Φ_{d,v}` and the
valuations of `a`, `a + b`, `a − b` are those of the centre (Lemma 3.1(a), (b)). -/
def regionU (d : K) (a₀ b₀ : v.adicCompletion K) : Set (v.adicCompletion K × v.adicCompletion K) :=
  {q | kummerImage (phiCoeffs (algebraMap K (v.adicCompletion K) d) q).1
      (phiCoeffs (algebraMap K (v.adicCompletion K) d) q).2 = phiCentre v d a₀ b₀ ∧
    Valued.v q.1 = Valued.v a₀ ∧ Valued.v (q.1 + q.2) = Valued.v (a₀ + b₀) ∧
    Valued.v (q.1 - q.2) = Valued.v (a₀ - b₀)}

/-- **Zywina Lemma 3.1, key topological observation, at every finite place (dyadic included)**:
`U_v` is a neighbourhood of any nondegenerate centre. -/
theorem regionU_mem_nhds (d : K) (hd : d ≠ 0) {a₀ b₀ : v.adicCompletion K} (ha : a₀ ≠ 0)
    (hab : a₀ + b₀ ≠ 0) (hamb : a₀ - b₀ ≠ 0) : regionU v d a₀ b₀ ∈ 𝓝 (a₀, b₀) := by
  haveI := finite_sqCl v
  have h4 := four_ne_zero_adic v
  have h2 : (2 : v.adicCompletion K) ≠ 0 := by
    intro h; apply h4; rw [show (4 : v.adicCompletion K) = 2 * 2 by norm_num, h, zero_mul]
  have hdF : algebraMap K (v.adicCompletion K) d ≠ 0 := (map_ne_zero _).2 hd
  obtain ⟨hβ, hΔ⟩ := phiCoeffs_nondeg h2 ha hab hamb hdF
  have hk := kummerImage_eventually_eq (henselFour_adic v) h4 (exists_small_adic v) hβ hΔ
  rw [Prod.mk.eta] at hk
  have hk' := ((continuous_phiCoeffs v (algebraMap K (v.adicCompletion K) d)).tendsto (a₀, b₀)).eventually hk
  have hva := (continuous_fst.tendsto (a₀, b₀)).eventually
    (Valued.locally_const ((Valuation.ne_zero_iff _).2 ha))
  have hvab := ((continuous_fst.add continuous_snd).tendsto (a₀, b₀)).eventually
    (Valued.locally_const ((Valuation.ne_zero_iff _).2 hab))
  have hvamb := ((continuous_fst.sub continuous_snd).tendsto (a₀, b₀)).eventually
    (Valued.locally_const ((Valuation.ne_zero_iff _).2 hamb))
  filter_upwards [hk', hva, hvab, hvamb] with q h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

theorem phiCoeffs_algebraMap (a b d : K) :
    phiCoeffs (algebraMap K (v.adicCompletion K) d)
        (algebraMap K (v.adicCompletion K) a, algebraMap K (v.adicCompletion K) b) =
      (algebraMap K (v.adicCompletion K) (-2 * zA a b d),
        algebraMap K (v.adicCompletion K) (zA a b d ^ 2 - 4 * zB a b d)) := by
  ext <;> simp only [phiCoeffs, zA, zB, map_mul, map_sub, map_add, map_pow, map_neg, map_ofNat]

/-- **Zywina Lemma 3.1(a)** for one place: a global `(a, b)` in `U_v` has local image `Φ_{d,v}`. -/
theorem kummerImage_eq_phiCentre (d : K) {a₀ b₀ : v.adicCompletion K} {a b : K}
    (h : (algebraMap K (v.adicCompletion K) a, algebraMap K (v.adicCompletion K) b) ∈
      regionU v d a₀ b₀) :
    kummerImage (algebraMap K (v.adicCompletion K) (-2 * zA a b d))
      (algebraMap K (v.adicCompletion K) (zA a b d ^ 2 - 4 * zB a b d)) = phiCentre v d a₀ b₀ := by
  have := h.1
  rw [phiCoeffs_algebraMap] at this
  exact this

/-- **Zywina Lemma 3.1(b)** for one place: the valuations of `a`, `a + b`, `a − b` on `U_v` are
those of the centre. -/
theorem valuation_eq_of_mem_regionU (d : K) {a₀ b₀ : v.adicCompletion K} {a b : K}
    (h : (algebraMap K (v.adicCompletion K) a, algebraMap K (v.adicCompletion K) b) ∈
      regionU v d a₀ b₀) :
    v.valuation K a = Valued.v a₀ ∧ v.valuation K (a + b) = Valued.v (a₀ + b₀) ∧
      v.valuation K (a - b) = Valued.v (a₀ - b₀) := by
  obtain ⟨-, h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [← val_algebraMap]; exact h1
  · rw [← val_algebraMap, map_add]; exact h2
  · rw [← val_algebraMap, map_sub]; exact h3

/-- **Lemma 3.1(a) in the exact form of lane 13's `hΦ`** (`h33_of_lemma33`): with
`Φ v := phiCentre v d (c v).1 (c v).2` fixed by the centres `c`, every global `(a, b)` lying in all
the `U_v`, `v ∈ A`, satisfies `kummerImage (..at v..) = Φ v` for `v ∈ A`. -/
theorem zywina_hΦ (d : K) (A : Finset (HeightOneSpectrum (𝓞 K)))
    (c : ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletion K × v.adicCompletion K) (a b : K)
    (hU : ∀ v ∈ A, (algebraMap K (v.adicCompletion K) a, algebraMap K (v.adicCompletion K) b) ∈
      regionU v d (c v).1 (c v).2) :
    ∀ v ∈ A, kummerImage (algebraMap K (v.adicCompletion K) (-2 * zA a b d))
      (algebraMap K (v.adicCompletion K) (zA a b d ^ 2 - 4 * zB a b d)) =
        phiCentre v d (c v).1 (c v).2 :=
  fun v hv => kummerImage_eq_phiCentre v d (hU v hv)

/-- The `≤` form, as consumed by lane 13's `hSelV_of_regions`. -/
theorem zywina_hΦ_le (d : K) (A : Finset (HeightOneSpectrum (𝓞 K)))
    (c : ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletion K × v.adicCompletion K) (a b : K)
    (hU : ∀ v ∈ A, (algebraMap K (v.adicCompletion K) a, algebraMap K (v.adicCompletion K) b) ∈
      regionU v d (c v).1 (c v).2) :
    ∀ v ∈ A, kummerImage (algebraMap K (v.adicCompletion K) (-2 * zA a b d))
      (algebraMap K (v.adicCompletion K) (zA a b d ^ 2 - 4 * zB a b d)) ≤
        phiCentre v d (c v).1 (c v).2 :=
  fun v hv => (zywina_hΦ d A c a b hU v hv).le

/-- Lane 13's `hSelV_of_regions`, fed by Lemma 3.1(a): `Sel^{φ_d} ∩ K(T,2) ⊆ V_d` with Zywina's
`Φ_{d,v} = phiCentre`. -/
theorem hSelV_of_lemma31 (a b d : K) (T A : Finset (HeightOneSpectrum (𝓞 K)))
    (c : ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletion K × v.adicCompletion K)
    (hU : ∀ v ∈ A, (algebraMap K (v.adicCompletion K) a, algebraMap K (v.adicCompletion K) b) ∈
      regionU v d (c v).1 (c v).2)
    (hneg : ∀ (w : InfinitePlace K) (hw : w.IsReal),
      InfinitePlace.embedding_of_isReal hw (zB a b d) < 0) :
    ∀ τ ∈ selmerGroup (R := 𝓞 K) (K := K) (S := (T : Set _)) (n := 2),
      τ ∈ selPhi (zA a b d) (zB a b d) →
        τ ∈ Vd T A (fun v => phiCentre v d (c v).1 (c v).2) :=
  hSelV_of_regions a b d T A _ (zywina_hΦ_le d A c a b hU) hneg

/-- Lane 13's `h33_of_lemma33`, fed by Lemma 3.1(a). -/
theorem h33_of_lemma31 (a b d : K) (A S2 : Finset (HeightOneSpectrum (𝓞 K)))
    (c : ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletion K × v.adicCompletion K)
    (V : Subgroup (SqCl K)) (n : ℕ)
    (h33 : Lemma33Count A S2 V (fun v => phiCentre v d (c v).1 (c v).2))
    (hV : Nat.card V = 2 ^ (n + 1))
    (hU : ∀ v ∈ A, (algebraMap K (v.adicCompletion K) a, algebraMap K (v.adicCompletion K) b) ∈
      regionU v d (c v).1 (c v).2)
    (hneg : ∀ (w : InfinitePlace K) (hw : w.IsReal),
      InfinitePlace.embedding_of_isReal hw (zB a b d) < 0) :
    (∏ v ∈ A, finCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) v) *
        (∏ w, infCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) w) * 2 ^ S2.card =
      2 ^ (A.card + Fintype.card (InfinitePlace K)) * 2 ^ (n + 1) :=
  h33_of_lemma33 a b d A S2 V _ n h33 hV (zywina_hΦ d A c a b hU) hneg

end Regions

end ManinKP.ZywinaDyadic

