module

public import Mathproof.Manin72Full.ZywinaFinalAssembly
public import Mathproof.Manin72Full.ZywinaFinalLocal
public import Mathproof.Manin72Full.ZywinaRegionsDyadicHensel

import all Mathlib.Analysis.Normed.Field.WithAbs
@[expose] public section

/-! # Zywina route, lane 19: the φ̂ side as inequalities, Lemma 3.8, and `ZywinaSelmerCounts`

Zywina, arXiv 2505.16960, Lemmas 3.8, 3.9, 3.11.

* `zywina_lemma38`: `D ∉ K_{q₂}^{×2}` from `QuadraticReciprocityK` (lane 9), in the Hilbert-symbol
  form of lane 14's `zywina_lemma37` (Zywina's ray-class argument with `ψ` replaced by `(D, a + b)_v`).
* `prod_local_count_le`, `card_selPhiHat_le_of_cassels`, `zywina_lemma39_le`: Cassels gives
  `|Sel^φ̂| = |Sel^φ| · 2^{|T| + #S∞} / ∏ |Im δ_v|`, so an UPPER bound on `Sel^φ̂` needs only LOWER
  bounds on the local images at `S₃`, `q₁`, `q₂`, `q₃` (exact identities at `A`, `S₂`, `S∞`).
* `zywina_selPhiHat_le`: those lower bounds from lane 13 (`finCard_eq_two_of_good`,
  `finCard_eq_four_of_caseS2`), lane 17 (`two_le_finCard_q₁`, `two_le_finCard_q₂`,
  `four_le_finCard_q₂`) and lane 15 (`finite_sqCl`, giving `one_le_finCard`).
* `card_selPhiHat_one_eq_four`, `card_selPhiHat_D_eq_two`, `selmerCounts_of_bounds`: `≤ 4`, `≤ 2`
  are equalities by Lemma 3.11 (`P₀`, `P₁`), so lane 17's `ZywinaSelmerCounts` follows from the
  `≤` form `ZywinaSelmerBounds`; `zywina_index_of_selmer_le` is (3.17) directly.
* `PhiHatLocal`, `ZywinaRegionData`, `selmerCounts_of_regionData`, `manin72_of_regionData`:
  7.2 from `PrimeAP3NumberField`, `CasselsSelmerRatio`, `QuadraticReciprocityK` and the joint region
  interface (lane 18's φ-side counts plus the φ̂-side local data on the same region).
-/
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField

namespace ManinKP.ZywinaPhiHatIneq

open ManinKP ManinKP.ZywinaPhiHat ManinKP.ZywinaRegions ManinKP.ZywinaSelmer ManinKP.ZywinaKill
  ManinKP.ZywinaFinal

/-! ## Zywina Lemma 3.8 (Hilbert-reciprocity form) -/

theorem zywina_lemma38 (hQR : QuadraticReciprocityK) {K : Type} [Field K] [NumberField K]
    (D x : K) (hD : D ≠ 0) (hx : x ≠ 0) (q : HeightOneSpectrum (𝓞 K))
    (J : Finset (HeightOneSpectrum (𝓞 K))) (hqJ : q ∉ J) (hJodd : Odd J.card)
    (hinf : ∀ w : InfinitePlace K, IsInfSq w D ∨ IsInfSq w x)
    (hJ : ∀ v ∈ J, (2 : 𝓞 K) ∉ v.asIdeal ∧ v.valuation K D = 1 ∧ ¬ IsLocSq v D ∧
      ∃ m : ℤ, Odd m ∧ v.valuation K x = WithZero.exp m)
    (hgen : ∀ v, v ∉ J → v ≠ q → IsLocSq v D ∨ IsLocSq v x ∨ ((2 : 𝓞 K) ∉ v.asIdeal ∧
      v.valuation K D = 1 ∧ ∃ m : ℤ, Even m ∧ v.valuation K x = WithZero.exp m)) :
    ¬ IsLocSq q D := by
  intro hqsq
  obtain ⟨Sf, Si, hSf, hSi, hev⟩ := hQR K D x hD hx
  have hSi0 : Si = ∅ := Finset.eq_empty_of_forall_notMem fun w hw => (hSi w).1 hw (by
    rcases hinf w with h | h
    · exact hilbertSolvable_of_isSquare_left h
    · exact hilbertSolvable_comm.1 (hilbertSolvable_of_isSquare_left h))
  have hSfJ : Sf = J := by
    ext v
    rw [hSf]
    by_cases hvJ : v ∈ J
    · obtain ⟨h2, hD1, hns, m, hm, hxm⟩ := hJ v hvJ
      simp only [hvJ, iff_true]
      rw [adic_hilbertSolvable_unit_odd_iff v h2 (by rw [adic_val_coe, hD1])
        (adic_not_evenVal_of_exp_odd v _ m hm (by rw [adic_val_coe, hxm]))]
      exact hns
    · simp only [hvJ, iff_false, not_not]
      by_cases hvq : v = q
      · subst hvq; exact hilbertSolvable_of_isSquare_left hqsq
      rcases hgen v hvJ hvq with h | h | ⟨h2, hD1, m, hm, hxm⟩
      · exact hilbertSolvable_of_isSquare_left h
      · exact hilbertSolvable_comm.1 (hilbertSolvable_of_isSquare_left h)
      · exact adic_hilbertSolvable_unit_even v h2 (by rw [adic_val_coe, hD1])
          ((_root_.map_ne_zero _).2 hx) (adic_evenVal_of_exp v x m hm hxm)
  rw [hSi0, hSfJ, Finset.card_empty, add_zero] at hev
  exact (Nat.not_even_iff_odd.2 hJodd) hev

/-! ## Lemma 3.9 as inequalities -/

section Count

variable {K : Type} [Field K] [NumberField K]

open scoped Classical

/-- `prod_local_count` with LOWER bounds at `S3`, `q1`, `q3`. -/
theorem prod_local_count_le (c : HeightOneSpectrum (𝓞 K) → ℕ) (ci : InfinitePlace K → ℕ)
    (A S2 S3 : Finset (HeightOneSpectrum (𝓞 K))) (q1 q2 q3 : HeightOneSpectrum (𝓞 K)) (n : ℕ)
    (h1 : Disjoint A S2) (h2 : Disjoint (A ∪ S2) S3) (h3 : Disjoint (A ∪ S2 ∪ S3) {q1, q2, q3})
    (h12 : q1 ≠ q2) (h13 : q1 ≠ q3) (h23 : q2 ≠ q3)
    (h33 : (∏ v ∈ A, c v) * (∏ w, ci w) * 2 ^ S2.card =
      2 ^ (A.card + Fintype.card (InfinitePlace K)) * 2 ^ (n + 1))
    (hS2 : ∀ v ∈ S2, c v = 4) (hS3 : ∀ v ∈ S3, 1 ≤ c v) (hS3c : S3.card = n + 1)
    (hq1 : 2 ≤ c q1) (hq3 : 1 ≤ c q3) :
    2 ^ ((A ∪ S2 ∪ S3 ∪ {q1, q2, q3}).card + Fintype.card (InfinitePlace K)) * c q2 ≤
      (∏ v ∈ A ∪ S2 ∪ S3 ∪ {q1, q2, q3}, c v) * (∏ w, ci w) * 4 := by
  classical
  set c' : HeightOneSpectrum (𝓞 K) → ℕ := fun v =>
    if v ∈ S3 then 1 else if v = q1 then 2 else if v = q3 then 1 else c v with hc'
  have hq : ∀ v ∈ A ∪ S2 ∪ S3, v ≠ q1 ∧ v ≠ q2 ∧ v ≠ q3 := by
    intro v hv
    have := Finset.disjoint_left.1 h3 hv
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this
    exact this
  have hnS3 : ∀ v ∈ A ∪ S2, v ∉ S3 := fun v hv => Finset.disjoint_left.1 h2 hv
  have hA : ∀ v ∈ A, c' v = c v := by
    intro v hv
    have hv' : v ∈ A ∪ S2 := Finset.mem_union_left _ hv
    have hv'' : v ∈ A ∪ S2 ∪ S3 := Finset.mem_union_left _ hv'
    simp only [c', if_neg (hnS3 v hv'), if_neg (hq v hv'').1, if_neg (hq v hv'').2.2]
  have hS2' : ∀ v ∈ S2, c' v = 4 := by
    intro v hv
    have hv' : v ∈ A ∪ S2 := Finset.mem_union_right _ hv
    have hv'' : v ∈ A ∪ S2 ∪ S3 := Finset.mem_union_left _ hv'
    simp only [c', if_neg (hnS3 v hv'), if_neg (hq v hv'').1, if_neg (hq v hv'').2.2]
    exact hS2 v hv
  have hq2S3 : q2 ∉ S3 := fun h =>
    (hq q2 (Finset.mem_union_right _ h)).2.1 rfl
  have hq1S3 : q1 ∉ S3 := fun h =>
    (hq q1 (Finset.mem_union_right _ h)).1 rfl
  have hq3S3 : q3 ∉ S3 := fun h =>
    (hq q3 (Finset.mem_union_right _ h)).2.2 rfl
  have hq2' : c' q2 = c q2 := by
    simp only [c', if_neg hq2S3, if_neg (Ne.symm h12), if_neg h23]
  have key := prod_local_count c' ci A S2 S3 q1 q2 q3 n h1 h2 h3 h12 h13 h23
    (by rw [Finset.prod_congr rfl hA]; exact h33) hS2' (fun v hv => if_pos hv) hS3c
    (by simp [c', hq1S3])
    (by simp [c', hq3S3, Ne.symm h13])
  rw [hq2'] at key
  rw [← key]
  refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_)
  refine Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun v _ => ?_
  simp only [c']
  split_ifs with hv1 hv2 hv3
  · exact hS3 v hv1
  · subst hv2; exact hq1
  · subst hv3; exact hq3
  · exact le_rfl

/-- Cassels with a LOWER bound on the local product: `|Sel^φ̂| ≤ 2^k |Sel^φ|`. -/
theorem card_selPhiHat_le_of_cassels (hC : CasselsSelmerRatio) (α β : K)
    (hne : β * (α ^ 2 - 4 * β) ≠ 0) (T : Finset (HeightOneSpectrum (𝓞 K)))
    (hout : ∀ v ∉ T, finCard (-2 * α) (α ^ 2 - 4 * β) v = 2) (k : ℕ)
    (hprod : 2 ^ (T.card + Fintype.card (InfinitePlace K)) ≤
      (∏ v ∈ T, finCard (-2 * α) (α ^ 2 - 4 * β) v) *
        (∏ w, infCard (-2 * α) (α ^ 2 - 4 * β) w) * 2 ^ k) :
    Finite (selPhiHat α β) ∧ Nat.card (selPhiHat α β) ≤ Nat.card (selPhi α β) * 2 ^ k := by
  obtain ⟨-, hfin, -, hT⟩ := hC K α β hne
  refine ⟨hfin, ?_⟩
  have h := hT T hout
  have hX : 0 < 2 ^ (T.card + Fintype.card (InfinitePlace K)) := by positivity
  generalize (∏ v ∈ T, finCard (-2 * α) (α ^ 2 - 4 * β) v) *
      ∏ w, infCard (-2 * α) (α ^ 2 - 4 * β) w = P at h hprod
  generalize 2 ^ (T.card + Fintype.card (InfinitePlace K)) = X at h hprod hX
  have key : Nat.card (selPhiHat α β) * X ≤ Nat.card (selPhi α β) * 2 ^ k * X :=
    calc Nat.card (selPhiHat α β) * X ≤ Nat.card (selPhiHat α β) * (P * 2 ^ k) :=
          Nat.mul_le_mul_left _ hprod
      _ = Nat.card (selPhiHat α β) * P * 2 ^ k := by ring
      _ = Nat.card (selPhi α β) * X * 2 ^ k := by rw [← h]
      _ = Nat.card (selPhi α β) * 2 ^ k * X := by ring
  exact Nat.le_of_mul_le_mul_right key hX

end Count

end ManinKP.ZywinaPhiHatIneq

namespace ManinKP.ZywinaPhiHatIneq

open ManinKP ManinKP.ZywinaPhiHat ManinKP.ZywinaRegions ManinKP.ZywinaSelmer ManinKP.ZywinaKill
  ManinKP.ZywinaFinal

section Lemma39

variable {K : Type} [Field K] [NumberField K]

open scoped Classical

/-- **Zywina Lemma 3.9, inequality form**, from Cassels' formula and LOWER bounds on the local
images at `S3`, `q1`, `q2`, `q3`: `|Sel^φ̂_1| ≤ 2 |Sel^φ_1|`, `|Sel^φ̂_D| ≤ |Sel^φ_D|`. -/
theorem zywina_lemma39_le (hC : CasselsSelmerRatio) {a b D : K}
    (hab : a * b * (a + b) * (a - b) ≠ 0) (hD : D ≠ 0)
    (A S2 S3 : Finset (HeightOneSpectrum (𝓞 K))) (q1 q2 q3 : HeightOneSpectrum (𝓞 K)) (n : ℕ)
    (h1 : Disjoint A S2) (h2 : Disjoint (A ∪ S2) S3) (h3 : Disjoint (A ∪ S2 ∪ S3) {q1, q2, q3})
    (h12 : q1 ≠ q2) (h13 : q1 ≠ q3) (h23 : q2 ≠ q3) (hS3c : S3.card = n + 1)
    (hout : ∀ d ∈ ({1, D} : Set K), ∀ v ∉ A ∪ S2 ∪ S3 ∪ {q1, q2, q3},
      finCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) v = 2)
    (h33 : ∀ d ∈ ({1, D} : Set K),
      (∏ v ∈ A, finCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) v) *
        (∏ w, infCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) w) * 2 ^ S2.card =
      2 ^ (A.card + Fintype.card (InfinitePlace K)) * 2 ^ (n + 1))
    (hS2 : ∀ d ∈ ({1, D} : Set K), ∀ v ∈ S2,
      finCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) v = 4)
    (hS3 : ∀ d ∈ ({1, D} : Set K), ∀ v ∈ S3,
      1 ≤ finCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) v)
    (hq1 : ∀ d ∈ ({1, D} : Set K), 2 ≤ finCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) q1)
    (hq3 : ∀ d ∈ ({1, D} : Set K), 1 ≤ finCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) q3)
    (hq2₁ : 2 ≤ finCard (-2 * zA a b 1) (zA a b 1 ^ 2 - 4 * zB a b 1) q2)
    (hq2D : 4 ≤ finCard (-2 * zA a b D) (zA a b D ^ 2 - 4 * zB a b D) q2) :
    (Finite (selPhiHat (zA a b 1) (zB a b 1)) ∧
      Nat.card (selPhiHat (zA a b 1) (zB a b 1)) ≤ Nat.card (selPhi (zA a b 1) (zB a b 1)) * 2) ∧
    (Finite (selPhiHat (zA a b D) (zB a b D)) ∧
      Nat.card (selPhiHat (zA a b D) (zB a b D)) ≤ Nat.card (selPhi (zA a b D) (zB a b D))) := by
  have key : ∀ d ∈ ({1, D} : Set K),
      2 ^ ((A ∪ S2 ∪ S3 ∪ {q1, q2, q3}).card + Fintype.card (InfinitePlace K)) *
          finCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) q2 ≤
        (∏ v ∈ A ∪ S2 ∪ S3 ∪ {q1, q2, q3},
          finCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) v) *
        (∏ w, infCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) w) * 4 := fun d hd =>
    prod_local_count_le _ _ A S2 S3 q1 q2 q3 n h1 h2 h3 h12 h13 h23 (h33 d hd) (hS2 d hd)
      (hS3 d hd) hS3c (hq1 d hd) (hq3 d hd)
  have h1m : (1 : K) ∈ ({1, D} : Set K) := Or.inl rfl
  have hDm : D ∈ ({1, D} : Set K) := Or.inr rfl
  constructor
  · have k1 := le_trans (Nat.mul_le_mul_left _ hq2₁) (key 1 h1m)
    have := card_selPhiHat_le_of_cassels hC (zA a b 1) (zB a b 1)
      (zywina_nondeg hab one_ne_zero) _ (hout 1 h1m) 1
      (Nat.le_of_mul_le_mul_right (k1.trans (le_of_eq (by ring))) two_pos)
    simpa using this
  · have kD := le_trans (Nat.mul_le_mul_left _ hq2D) (key D hDm)
    have := card_selPhiHat_le_of_cassels hC (zA a b D) (zB a b D)
      (zywina_nondeg hab hD) _ (hout D hDm) 0
      (Nat.le_of_mul_le_mul_right (kD.trans (le_of_eq (by ring))) four_pos)
    simpa using this

/-- Every local image at a finite place has at least one element (`K_v^×/□` is finite,
lane 15's `finite_sqCl`, dyadic places included). -/
theorem one_le_finCard (α β : K) (v : HeightOneSpectrum (𝓞 K)) : 1 ≤ finCard α β v := by
  haveI := ManinKP.ZywinaDyadic.finite_sqCl v
  unfold finCard
  exact Nat.card_pos

/-- **The φ̂-side bounds from valuation data** (Zywina (3.13), Lemma 3.6 at `S2`, Lemma 2.2(i),
(iii), (iv), (v)): lane 13's `finCard_eq_two_of_good` outside `T`, lane 13's
`finCard_eq_four_of_caseS2` on `S2`, lane 17's `two_le_finCard_q₁`, `two_le_finCard_q₂`,
`four_le_finCard_q₂` (with `D ∉ K_{q₂}^{×2}`, Lemma 3.8), `one_le_finCard` on `S3 ∪ {q3}`; with
Cassels and Lemma 3.10 (`|Sel^φ_d| = 2`): `|Sel^φ̂_1| ≤ 4`, `|Sel^φ̂_D| ≤ 2`. -/
theorem zywina_selPhiHat_le (hC : CasselsSelmerRatio) {a b D : K}
    (hab : a * b * (a + b) * (a - b) ≠ 0) (hD : D ≠ 0)
    (A S2 S3 : Finset (HeightOneSpectrum (𝓞 K))) (q1 q2 q3 : HeightOneSpectrum (𝓞 K)) (n : ℕ)
    (h1 : Disjoint A S2) (h2 : Disjoint (A ∪ S2) S3) (h3 : Disjoint (A ∪ S2 ∪ S3) {q1, q2, q3})
    (h12 : q1 ≠ q2) (h13 : q1 ≠ q3) (h23 : q2 ≠ q3) (hS3c : S3.card = n + 1)
    (hgood : ∀ v ∉ A ∪ S2 ∪ S3 ∪ {q1, q2, q3}, (2 : 𝓞 K) ∉ v.asIdeal ∧
      v.valuation K a = 1 ∧ v.valuation K (a + b) = 1 ∧ v.valuation K (a - b) = 1 ∧
      v.valuation K D = 1)
    (h33 : ∀ d ∈ ({1, D} : Set K),
      (∏ v ∈ A, finCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) v) *
        (∏ w, infCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) w) * 2 ^ S2.card =
      2 ^ (A.card + Fintype.card (InfinitePlace K)) * 2 ^ (n + 1))
    (hS2 : ∀ v ∈ S2, (2 : 𝓞 K) ∉ v.asIdeal ∧ v.valuation K a = WithZero.exp 1 ∧
      v.valuation K (a + b) = WithZero.exp (-1) ∧ v.valuation K D = 1 ∧
      IsLocSq v (-2 * a * (a + b)) ∧ IsLocSq v D)
    (hq1 : (2 : 𝓞 K) ∉ q1.asIdeal ∧ q1.valuation K a = WithZero.exp (-1) ∧
      q1.valuation K (a + b) = 1 ∧ q1.valuation K D = 1)
    (hq2 : (2 : 𝓞 K) ∉ q2.asIdeal ∧ q2.valuation K a = 1 ∧
      q2.valuation K (a + b) = WithZero.exp (-1) ∧ q2.valuation K D = 1)
    (hq2ns : ¬ IsLocSq q2 D)
    (h310₁ : Nat.card (selPhi (zA a b 1) (zB a b 1)) = 2)
    (h310D : Nat.card (selPhi (zA a b D) (zB a b D)) = 2) :
    (Finite (selPhiHat (zA a b 1) (zB a b 1)) ∧
      Nat.card (selPhiHat (zA a b 1) (zB a b 1)) ≤ 4) ∧
    (Finite (selPhiHat (zA a b D) (zB a b D)) ∧
      Nat.card (selPhiHat (zA a b D) (zB a b D)) ≤ 2) := by
  have hval : ∀ d ∈ ({1, D} : Set K), ∀ v : HeightOneSpectrum (𝓞 K),
      v.valuation K D = 1 → v.valuation K d = 1 := by
    rintro d (rfl | rfl) v hv
    · exact map_one _
    · exact hv
  obtain ⟨⟨f1, l1⟩, ⟨fD, lD⟩⟩ := zywina_lemma39_le hC hab hD A S2 S3 q1 q2 q3 n h1 h2 h3
    h12 h13 h23 hS3c
    (fun d hd v hv => by
      obtain ⟨hp2, ha, hapb, hamb, hDv⟩ := hgood v hv
      exact finCard_eq_two_of_good v hp2 ha hapb hamb (hval d hd v hDv))
    h33
    (fun d hd v hv => by
      obtain ⟨hp2, ha, hapb, hDv, hsq, hDsq⟩ := hS2 v hv
      refine finCard_eq_four_of_caseS2 v hp2 ha hapb (hval d hd v hDv) ?_
      rcases hd with rfl | rfl
      · rw [mul_one]; exact hsq
      · rw [map_mul]; exact hsq.mul hDsq)
    (fun d _ v _ => one_le_finCard _ _ v)
    (fun d hd => two_le_finCard_q₁ q1 hq1.1 hq1.2.1 hq1.2.2.1 (hval d hd q1 hq1.2.2.2))
    (fun d _ => one_le_finCard _ _ q3)
    (two_le_finCard_q₂ q2 hq2.1 hq2.2.1 hq2.2.2.1 (map_one _))
    (four_le_finCard_q₂ q2 hq2.1 hq2.2.1 hq2.2.2.1 hq2.2.2.2 hq2ns)
  exact ⟨⟨f1, by rw [h310₁] at l1; exact l1⟩, ⟨fD, by rw [h310D] at lD; exact lD⟩⟩

end Lemma39

/-! ## From `≤` to the exact counts (Lemma 3.11 lower bounds) -/

section Exact

variable {K : Type} [Field K] [NumberField K] [DecidableEq K]

/-- `|Sel^φ̂_1| ≤ 4` forces `= 4`: `δ̂(P₀)`, `δ̂(P₁)` are independent (lane 17's
`four_le_card_quot_phiHat`, `card_quot_phiHat_le`). -/
theorem card_selPhiHat_one_eq_four {a b : K} (hab : a * b * (a + b) * (a - b) ≠ 0)
    (hnsM : ¬ IsSquare (2 * a * (a - b))) (hnsn : ¬ IsSquare (-2 * a * (a + b)))
    (hnsp : ¬ IsSquare (2 * a * (a - b) * (-2 * a * (a + b))))
    [Finite (selPhiHat (zA a b 1) (zB a b 1))]
    (hle : Nat.card (selPhiHat (zA a b 1) (zB a b 1)) ≤ 4) :
    Nat.card (selPhiHat (zA a b 1) (zB a b 1)) = 4 := by
  have ha : a ≠ 0 := fun h => hab (by rw [h]; ring)
  have hp : a + b ≠ 0 := fun h => hab (by rw [h]; ring)
  have hne := zywina_nondeg hab (one_ne_zero (α := K))
  refine le_antisymm hle (le_trans ?_ (card_quot_phiHat_le hne))
  refine four_le_card_quot_phiHat hne (x₁ := -2 * a * (a + b)) (y₁ := 2 * a * (a + b) ^ 2)
    (by have : (-2 : K) ≠ 0 := by norm_num
        exact mul_ne_zero (mul_ne_zero this ha) hp) (zywina_P1_on_curve a b) ?_ hnsn ?_
  · intro hsq; apply hnsM
    refine isSquare_of_isSquare_mul_sq (y := a + b) hp ?_
    convert hsq using 1; (try simp only [zB]); ring
  · intro hsq; apply hnsp
    refine isSquare_of_isSquare_mul_sq (y := a + b) hp ?_
    convert hsq using 1; (try simp only [zB]); ring

/-- `|Sel^φ̂_D| ≤ 2` forces `= 2`: `δ̂(P₀) = [2a(a−b)]` is a nontrivial Selmer class. -/
theorem card_selPhiHat_D_eq_two {a b D : K} (hab : a * b * (a + b) * (a - b) ≠ 0) (hD : D ≠ 0)
    (hnsM : ¬ IsSquare (2 * a * (a - b))) [Finite (selPhiHat (zA a b D) (zB a b D))]
    (hle : Nat.card (selPhiHat (zA a b D) (zB a b D)) ≤ 2) :
    Nat.card (selPhiHat (zA a b D) (zB a b D)) = 2 := by
  have hp : a + b ≠ 0 := fun h => hab (by rw [h]; ring)
  have hB0 : zB a b D ≠ 0 := left_ne_zero_of_mul (zywina_nondeg hab hD)
  refine le_antisymm hle (two_le_card_subgroup _ (sqClass_const_mem_selPhiHat _ _) ?_)
  rw [Ne, sqClass_eq_one_iff hB0]
  intro hsq; apply hnsM
  refine isSquare_of_isSquare_mul_sq (y := (a + b) * D) (mul_ne_zero hp hD) ?_
  convert hsq using 1; simp only [zB]; ring

end Exact

/-! ## `ZywinaSelmerCounts` from the `≤` form -/

/-- Lane 17's `ZywinaSelmerCounts` with the φ̂ counts weakened to `Finite ∧ ≤`. -/
def ZywinaSelmerBounds : Prop :=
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
        (Finite (selPhiHat (zA (a : K) (b : K) 1) (zB (a : K) (b : K) 1)) ∧
          Nat.card (selPhiHat (zA (a : K) (b : K) 1) (zB (a : K) (b : K) 1)) ≤ 4) ∧
        (Finite (selPhiHat (zA (a : K) (b : K) D) (zB (a : K) (b : K) D)) ∧
          Nat.card (selPhiHat (zA (a : K) (b : K) D) (zB (a : K) (b : K) D)) ≤ 2)

theorem selmerCounts_of_bounds (h : ZywinaSelmerBounds) : ZywinaSelmerCounts := by
  intro K _ _ _ D hD
  obtain ⟨S, a₀, b₀, N, h2, hS⟩ := h K D hD
  refine ⟨S, a₀, b₀, N, h2, fun a b hP hball hreal => ?_⟩
  obtain ⟨c1, cD, ⟨f1, l1⟩, ⟨fD, lD⟩⟩ := hS a b hP hball hreal
  have hZ := hP.zywinaPrimeData h2
  have hD0 : D ≠ 0 := by rintro rfl; exact hD ⟨0, by ring⟩
  exact ⟨c1, cD, card_selPhiHat_one_eq_four hP.coe_ne_zero hZ.not_isSquare_two_a_minus
    hZ.not_isSquare_neg_two_a_plus hZ.not_isSquare_prod l1,
    card_selPhiHat_D_eq_two hP.coe_ne_zero hD0 hZ.not_isSquare_two_a_minus lD⟩

end ManinKP.ZywinaPhiHatIneq

namespace ManinKP.ZywinaPhiHatIneq

open ManinKP ManinKP.ZywinaPhiHat ManinKP.ZywinaRegions ManinKP.ZywinaSelmer ManinKP.ZywinaKill
  ManinKP.ZywinaFinal

section Region

variable {K : Type} [Field K] [NumberField K]

open NumberField.InfinitePlace NumberField.InfinitePlace.Completion in
/-- An element positive at every real place is a square at every infinite place. -/
theorem isInfSq_of_pos (x : K) (hpos : ∀ (w : InfinitePlace K) (hw : w.IsReal),
    0 < embedding_of_isReal hw x) (w : InfinitePlace K) : IsInfSq w x := by
  by_cases hw : w.IsReal
  · set e := ringEquivRealOfIsReal hw
    refine ⟨e.symm (Real.sqrt (embedding_of_isReal hw x)), ?_⟩
    apply e.injective
    rw [map_mul, RingEquiv.apply_symm_apply, Real.mul_self_sqrt (hpos w hw).le]
    exact extensionEmbeddingOfIsReal_coe hw _
  · have hc : w.IsComplex := InfinitePlace.not_isReal_iff_isComplex.1 hw
    set e := ringEquivComplexOfIsComplex hc
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (e (algebraMap K w.Completion x))
      (by norm_num : 0 < 2)
    refine ⟨e.symm r, ?_⟩
    apply e.injective
    rw [map_mul, RingEquiv.apply_symm_apply, ← sq, hr]

open scoped Classical

/-- The per-`(a, b)` local data of Zywina §3.3 consumed on the φ̂ side: the place sets
`A = S₀ ∪ S₁`, `S₂`, `S₃` (`|S₃| = n + 1`), the primes `q₁ = (a)`, `q₂ = (a + b)`, `q₃ = (a − b)`
of (3.13), the Lemma 3.3 identity `h33` (lane 17's `zywina_lemma33_wired`), the valuations of
(3.13) and Lemma 3.6 at `S₂`, and the Lemma 3.8 input: `J ⊆ A` the primes of `S₁` inert in `L`
with `v(a + b)` odd (an odd number of them, Lemma 3.1(e)), and at the remaining places of
`A ∪ S₃ ∪ {q₃}` a trivial Hilbert symbol `(D, a + b)_v` (`D` or `a + b` a local square, e.g.
`a + b ∈ 1 + n₀𝒪_v` on `S₀` by Lemma 3.1(d), or both of even valuation at an odd place). -/
structure PhiHatLocal (a b D : K) where
  A : Finset (HeightOneSpectrum (𝓞 K))
  S2 : Finset (HeightOneSpectrum (𝓞 K))
  S3 : Finset (HeightOneSpectrum (𝓞 K))
  q1 : HeightOneSpectrum (𝓞 K)
  q2 : HeightOneSpectrum (𝓞 K)
  q3 : HeightOneSpectrum (𝓞 K)
  n : ℕ
  J : Finset (HeightOneSpectrum (𝓞 K))
  h1 : Disjoint A S2
  h2 : Disjoint (A ∪ S2) S3
  h3 : Disjoint (A ∪ S2 ∪ S3) {q1, q2, q3}
  h12 : q1 ≠ q2
  h13 : q1 ≠ q3
  h23 : q2 ≠ q3
  hS3c : S3.card = n + 1
  hgood : ∀ v ∉ A ∪ S2 ∪ S3 ∪ {q1, q2, q3}, (2 : 𝓞 K) ∉ v.asIdeal ∧
    v.valuation K a = 1 ∧ v.valuation K (a + b) = 1 ∧ v.valuation K (a - b) = 1 ∧
    v.valuation K D = 1
  h33 : ∀ d ∈ ({1, D} : Set K),
    (∏ v ∈ A, finCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) v) *
      (∏ w, infCard (-2 * zA a b d) (zA a b d ^ 2 - 4 * zB a b d) w) * 2 ^ S2.card =
    2 ^ (A.card + Fintype.card (InfinitePlace K)) * 2 ^ (n + 1)
  hS2 : ∀ v ∈ S2, (2 : 𝓞 K) ∉ v.asIdeal ∧ v.valuation K a = WithZero.exp 1 ∧
    v.valuation K (a + b) = WithZero.exp (-1) ∧ v.valuation K D = 1 ∧
    IsLocSq v (-2 * a * (a + b)) ∧ IsLocSq v D
  hq1 : (2 : 𝓞 K) ∉ q1.asIdeal ∧ q1.valuation K a = WithZero.exp (-1) ∧
    q1.valuation K (a + b) = 1 ∧ q1.valuation K D = 1
  hq2 : (2 : 𝓞 K) ∉ q2.asIdeal ∧ q2.valuation K a = 1 ∧
    q2.valuation K (a + b) = WithZero.exp (-1) ∧ q2.valuation K D = 1
  hJA : J ⊆ A
  hJodd : Odd J.card
  hJ : ∀ v ∈ J, (2 : 𝓞 K) ∉ v.asIdeal ∧ v.valuation K D = 1 ∧ ¬ IsLocSq v D ∧
    ∃ m : ℤ, Odd m ∧ v.valuation K (a + b) = WithZero.exp m
  hsym : ∀ v ∈ A ∪ S3 ∪ {q3}, v ∉ J → IsLocSq v D ∨ IsLocSq v (a + b) ∨
    ((2 : 𝓞 K) ∉ v.asIdeal ∧ v.valuation K D = 1 ∧
      ∃ m : ℤ, Even m ∧ v.valuation K (a + b) = WithZero.exp m)

/-- **Lemma 3.8 on the region data**: `D` is not a square in `K_{q₂}` (`q₂` inert in `L`). -/
theorem PhiHatLocal.not_isLocSq_q2 (hQR : QuadraticReciprocityK) {a b D : K}
    (hab : a * b * (a + b) * (a - b) ≠ 0) (hD : D ≠ 0)
    (hpos : ∀ (w : InfinitePlace K) (hw : w.IsReal), 0 < InfinitePlace.embedding_of_isReal hw (a + b))
    (L : PhiHatLocal a b D) : ¬ IsLocSq L.q2 D := by
  have hx : a + b ≠ 0 := fun h => hab (by rw [h]; ring)
  have hqA : ∀ v ∈ L.A ∪ L.S2 ∪ L.S3, v ≠ L.q1 ∧ v ≠ L.q2 ∧ v ≠ L.q3 := by
    intro v hv
    have := Finset.disjoint_left.1 L.h3 hv
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this
    exact this
  refine zywina_lemma38 hQR D (a + b) hD hx L.q2 L.J
    (fun h => (hqA _ (Finset.mem_union_left _ (Finset.mem_union_left _ (L.hJA h)))).2.1 rfl)
    L.hJodd (fun w => Or.inr (isInfSq_of_pos _ hpos w)) L.hJ ?_
  intro v hvJ hvq
  by_cases hT : v ∈ L.A ∪ L.S3 ∪ {L.q3}
  · exact L.hsym v hT hvJ
  by_cases hS2 : v ∈ L.S2
  · exact Or.inl (L.hS2 v hS2).2.2.2.2.2
  by_cases hq1 : v = L.q1
  · subst hq1
    obtain ⟨h2, -, hx1, hD1⟩ := L.hq1
    exact Or.inr (Or.inr ⟨h2, hD1, 0, Even.zero, by rw [WithZero.exp_zero]; exact hx1⟩)
  have hout : v ∉ L.A ∪ L.S2 ∪ L.S3 ∪ {L.q1, L.q2, L.q3} := by
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hT ⊢
    exact ⟨⟨⟨hT.1.1, hS2⟩, hT.1.2⟩, hq1, hvq, hT.2⟩
  obtain ⟨h2, -, hx1, -, hD1⟩ := L.hgood v hout
  exact Or.inr (Or.inr ⟨h2, hD1, 0, Even.zero, by rw [WithZero.exp_zero]; exact hx1⟩)

/-- **The φ̂ side on the region data**: `|Sel^φ̂_1| ≤ 4`, `|Sel^φ̂_D| ≤ 2` (both finite), from
Cassels, Hilbert reciprocity (Lemma 3.8) and Lemma 3.10. -/
theorem PhiHatLocal.selPhiHat_le (hC : CasselsSelmerRatio) (hQR : QuadraticReciprocityK)
    {a b D : K} (hab : a * b * (a + b) * (a - b) ≠ 0) (hD : D ≠ 0)
    (hpos : ∀ (w : InfinitePlace K) (hw : w.IsReal), 0 < InfinitePlace.embedding_of_isReal hw (a + b))
    (L : PhiHatLocal a b D)
    (h310₁ : Nat.card (selPhi (zA a b 1) (zB a b 1)) = 2)
    (h310D : Nat.card (selPhi (zA a b D) (zB a b D)) = 2) :
    (Finite (selPhiHat (zA a b 1) (zB a b 1)) ∧
      Nat.card (selPhiHat (zA a b 1) (zB a b 1)) ≤ 4) ∧
    (Finite (selPhiHat (zA a b D) (zB a b D)) ∧
      Nat.card (selPhiHat (zA a b D) (zB a b D)) ≤ 2) :=
  zywina_selPhiHat_le hC hab hD L.A L.S2 L.S3 L.q1 L.q2 L.q3 L.n L.h1 L.h2 L.h3 L.h12 L.h13
    L.h23 L.hS3c L.hgood L.h33 L.hS2 L.hq1 L.hq2 (L.not_isLocSq_q2 hQR hab hD hpos) h310₁ h310D

end Region

/-- **The joint region interface**: lane 17's region shape, with lane 18's φ-side conclusion
(`|Sel^{φ_d}| = 2`, = lane 18's `ZywinaPhiCounts`) and the φ̂-side local data `PhiHatLocal` on the
SAME region. -/
def ZywinaRegionData : Prop :=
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
        Nonempty (PhiHatLocal (a : K) (b : K) D)

theorem selmerBounds_of_regionData (hC : CasselsSelmerRatio) (hQR : QuadraticReciprocityK)
    (h : ZywinaRegionData) : ZywinaSelmerBounds := by
  intro K _ _ _ D hD
  obtain ⟨S, a₀, b₀, N, h2, hS⟩ := h K D hD
  refine ⟨S, a₀, b₀, N, h2, fun a b hP hball hreal => ?_⟩
  obtain ⟨c1, cD, ⟨L⟩⟩ := hS a b hP hball hreal
  have hD0 : D ≠ 0 := by rintro rfl; exact hD ⟨0, by ring⟩
  have hpos : ∀ (w : InfinitePlace K) (hw : w.IsReal),
      0 < InfinitePlace.embedding_of_isReal hw ((a : K) + (b : K)) := by
    intro w hw
    obtain ⟨h0, hlt⟩ := hreal w hw
    rw [map_add]; linarith
  exact ⟨c1, cD, L.selPhiHat_le hC hQR hP.coe_ne_zero hD0 hpos c1 cD⟩

theorem selmerCounts_of_regionData (hC : CasselsSelmerRatio) (hQR : QuadraticReciprocityK)
    (h : ZywinaRegionData) : ZywinaSelmerCounts :=
  selmerCounts_of_bounds (selmerBounds_of_regionData hC hQR h)

/-- **Manin's Conjecture 7.2 via Zywina**, from Kai's prime-AP3 theorem, Cassels' Selmer ratio,
Hilbert reciprocity, and the joint region data. -/
theorem manin72_of_regionData (hAP : PrimeAP3NumberField) (hC : CasselsSelmerRatio)
    (hQR : QuadraticReciprocityK) (h : ZywinaRegionData) :
    ∀ {m n p : ℕ} (B : (Fin m → ℤ) →ₗ[ℤ] (Fin n → ℤ) →ₗ[ℤ] (Fin p → ℤ)), B ≠ 0 →
      ¬ ComputablePred (ManinBilinear.rawSat B) :=
  manin72_zywina_full hAP (selmerCounts_of_regionData hC hQR h)

end ManinKP.ZywinaPhiHatIneq

namespace ManinKP.ZywinaPhiHatIneq

open ManinKP ManinKP.ZywinaPhiHat ManinKP.ZywinaFinal

/-- **Zywina (3.17) from `Sel^φ̂` bounds** (lane 17's request): `|Sel^φ_d| = 2`, `Sel^φ̂` finite
with `|Sel^φ̂_1| ≤ 4`, `|Sel^φ̂_D| ≤ 2` give `#E₁(K)/2E₁(K) = 4`, `#E_D(K)/2E_D(K) = 2`. -/
theorem zywina_index_of_selmer_le {K : Type} [Field K] [NumberField K] [DecidableEq K]
    {a b D : K} (hab : a * b * (a + b) * (a - b) ≠ 0) (hD : D ≠ 0)
    (hnsP : ¬ IsSquare (2 * a * (a + b))) (hnsM : ¬ IsSquare (2 * a * (a - b)))
    (hnsn : ¬ IsSquare (-2 * a * (a + b)))
    (hnsp : ¬ IsSquare (2 * a * (a - b) * (-2 * a * (a + b))))
    (hφ1 : Nat.card (selPhi (zA a b 1) (zB a b 1)) = 2)
    (hφD : Nat.card (selPhi (zA a b D) (zB a b D)) = 2)
    (hψ1 : Finite (selPhiHat (zA a b 1) (zB a b 1)) ∧
      Nat.card (selPhiHat (zA a b 1) (zB a b 1)) ≤ 4)
    (hψD : Finite (selPhiHat (zA a b D) (zB a b D)) ∧
      Nat.card (selPhiHat (zA a b D) (zB a b D)) ≤ 2) :
    (nsmulAddMonoidHom (α := (zywinaCurve a b 1).toAffine.Point) 2).range.index = 4 ∧
      (nsmulAddMonoidHom (α := (zywinaCurve a b D).toAffine.Point) 2).range.index = 2 := by
  obtain ⟨f1, l1⟩ := hψ1
  obtain ⟨fD, lD⟩ := hψD
  exact zywina_index_of_selmer hab hD hnsP hnsM hnsn hnsp hφ1 hφD
    (card_selPhiHat_one_eq_four hab hnsM hnsn hnsp l1) (card_selPhiHat_D_eq_two hab hD hnsM lD)

end ManinKP.ZywinaPhiHatIneq

