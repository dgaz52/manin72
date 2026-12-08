module

public import Mathlib
public import Mathproof.Manin72Full.Kai.BoxGlueSigned
public import Mathproof.Manin72Full.Kai.BoxUnitsComplete

@[expose] public section

/-! # F10: the unit character families for `signed_sharp_cell_sum`

`signed_sharp_cell_sum` takes a sign family `U : Fin d' → InfType K` and an angular family
`T : Fin d → InfType K`, and the independence hypothesis

  `(lin U (indVec As)).add (lin T m)` of norm type  ⟹  `As = ∅ ∧ m = 0`.

Here the intended instance is built and the hypothesis is *proved* for it:

* `unitU K j = kType K w`  for the real places `w` (reindexed by `Fintype.equivFin`);
* `unitT K e j = angType K w` for the complex places, and `radChar K e l` for `l < rank K`.

`unit_family_independent` is the independence statement; `unitU_eval_sign` is the `±1` hypothesis.
-/

namespace ManinKP.Kai

open NumberField NumberField.Units NumberField.InfinitePlace Finset
open NumberField.Units.dirichletUnitTheorem Module
open scoped Classical

variable (K : Type*) [Field K] [NumberField K]

/-- The sign family: `kType` at the real places. -/
noncomputable def unitU :
    Fin (Fintype.card {w : InfinitePlace K // IsReal w}) → InfType K :=
  fun j => kType K ((Fintype.equivFin {w : InfinitePlace K // IsReal w}).symm j).1

/-- The angular family before reindexing. -/
noncomputable def unitTs (e : ℕ) :
    {w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K) → InfType K :=
  Sum.elim (fun v => angType K v.1) (fun l => radChar K e l)

/-- The angular family: `angType` at the complex places, `radChar` in the unit directions. -/
noncomputable def unitT (e : ℕ) :
    Fin (Fintype.card ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K))) → InfType K :=
  fun j => unitTs K e
    ((Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K))).symm j)

/-- The radial parameter of each member of the angular family. -/
noncomputable def unitC (e : ℕ) :
    {w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K) → Fin (rank K) → ℝ :=
  Sum.elim
    (fun v i => -Complex.arg (v.1.embedding (((fundSystem K i : (𝓞 K)ˣ) : 𝓞 K) : K)))
    (fun l i => if i = l then 2 * Real.pi / e else 0)

variable {K}

lemma kType_k_self (v : InfinitePlace K) : (kType K v).k v = 1 := by
  show (if v = v then (1 : ℤ) else 0) = 1
  simp

lemma kType_k_ne {v w : InfinitePlace K} (h : w ≠ v) : (kType K v).k w = 0 := by
  show (if w = v then (1 : ℤ) else 0) = 0
  rw [if_neg h]

lemma kType_t (v w : InfinitePlace K) : (kType K v).t w = 0 := rfl

lemma angType_k (v w : InfinitePlace K) : (angType K v).k w = (kType K v).k w := by
  show (kType K v).k w + (0 : ℤ) = _
  exact add_zero _

lemma angType_t (v w : InfinitePlace K) : (angType K v).t w =
    (radType K (fun i =>
      -Complex.arg (v.embedding (((fundSystem K i : (𝓞 K)ˣ) : 𝓞 K) : K)))).t w := by
  show (0 : ℝ) + _ = _
  exact zero_add _

lemma unitTs_t (e : ℕ) (s : {w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K))
    (w : InfinitePlace K) : (unitTs K e s).t w = (radType K (unitC K e s)).t w := by
  rcases s with v | l
  · exact angType_t v.1 w
  · rfl

/-- **Independence of the unit families** (the hypothesis `hind` of `signed_sharp_cell_sum`). -/
theorem unit_family_independent {e : ℕ} (he : 0 < e)
    (As : Finset (Fin (Fintype.card {w : InfinitePlace K // IsReal w})))
    (m : Fin (Fintype.card ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K))) → ℤ)
    (h : ∃ t : ℝ, ((InfType.lin (unitU K) (indVec As)).add
      (InfType.lin (unitT K e) m)).IsNormType t) : As = ∅ ∧ m = 0 := by
  obtain ⟨t, h⟩ := h
  set eR := Fintype.equivFin {w : InfinitePlace K // IsReal w} with heR
  set eT := Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K)) with heT
  have hk : ∀ w, ((InfType.lin (unitU K) (indVec As)).add (InfType.lin (unitT K e) m)).k w =
      ∑ j, indVec As j * (unitU K j).k w + ∑ j, m j * (unitT K e j).k w := fun w => rfl
  have ht : ∀ w, ((InfType.lin (unitU K) (indVec As)).add (InfType.lin (unitT K e) m)).t w =
      ∑ j, (indVec As j : ℝ) * (unitU K j).t w + ∑ j, (m j : ℝ) * (unitT K e j).t w :=
    fun w => rfl
  have hUdef : ∀ j, unitU K j = kType K (eR.symm j).1 := fun j => rfl
  have hTdef : ∀ j, unitT K e j = unitTs K e (eT.symm j) := fun j => rfl
  have hne : ∀ {w v : InfinitePlace K}, IsReal w → IsComplex v → w ≠ v := by
    intro w v hw hv hwv
    rw [hwv] at hw
    exact (not_isReal_iff_isComplex.2 hv) hw
  -- the sign part
  have hAs : As = ∅ := by
    refine Finset.not_nonempty_iff_eq_empty.1 ?_
    rintro ⟨j, hj⟩
    have hw : IsReal (eR.symm j).1 := (eR.symm j).2
    have hev := (h (eR.symm j).1).2.1 hw
    rw [hk] at hev
    have h1 : ∑ j', indVec As j' * (unitU K j').k (eR.symm j).1 = 1 := by
      rw [Finset.sum_eq_single j]
      · rw [hUdef, kType_k_self, mul_one]
        unfold indVec
        rw [if_pos hj]
      · intro j' _ hj'
        rw [hUdef, kType_k_ne, mul_zero]
        intro hc
        exact hj' (eR.symm.injective (Subtype.ext hc)).symm
      · intro hc; exact absurd (Finset.mem_univ j) hc
    have h2 : ∑ j', m j' * (unitT K e j').k (eR.symm j).1 = 0 := by
      refine Finset.sum_eq_zero fun j' _ => ?_
      rw [hTdef]
      rcases eT.symm j' with v | l
      · show m j' * (angType K v.1).k (eR.symm j).1 = 0
        rw [angType_k, kType_k_ne (hne hw v.2), mul_zero]
      · show m j' * (0 : ℤ) = 0
        exact mul_zero _
    rw [h1, h2, add_zero] at hev
    exact absurd hev (by decide)
  -- the complex angular part
  have hmc : ∀ v : {w : InfinitePlace K // IsComplex w}, m (eT (Sum.inl v)) = 0 := by
    intro v
    have h0 := (h v.1).2.2 v.2
    rw [hk] at h0
    have h1 : ∑ j', indVec As j' * (unitU K j').k v.1 = 0 := by
      refine Finset.sum_eq_zero fun j' _ => ?_
      rw [hUdef, kType_k_ne (hne (eR.symm j').2 v.2).symm, mul_zero]
    have h2 : ∑ j', m j' * (unitT K e j').k v.1 = m (eT (Sum.inl v)) := by
      rw [Finset.sum_eq_single (eT (Sum.inl v))]
      · rw [hTdef, Equiv.symm_apply_apply]
        show m _ * (angType K v.1).k v.1 = _
        rw [angType_k, kType_k_self, mul_one]
      · intro j' _ hj'
        rw [hTdef]
        rcases hs : eT.symm j' with v' | l
        · show m j' * (angType K v'.1).k v.1 = 0
          rw [angType_k, kType_k_ne, mul_zero]
          intro hc
          apply hj'
          have : v = v' := Subtype.ext hc
          rw [this, ← hs, Equiv.apply_symm_apply]
        · show m j' * (0 : ℤ) = 0
          exact mul_zero _
      · intro hc; exact absurd (Finset.mem_univ _) hc
    rw [h1, h2, zero_add] at h0
    exact h0
  -- the radial part
  have hT : ∀ w, ∑ j, (m j : ℝ) * (unitT K e j).t w = t * (mult w : ℝ) := by
    intro w
    have h0 := (h w).1
    rw [ht] at h0
    have h1 : ∑ j, (indVec As j : ℝ) * (unitU K j).t w = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [hUdef, kType_t, mul_zero]
    rw [h1, zero_add] at h0
    exact h0
  have hTt : ∀ j w, (unitT K e j).t w = (radType K (unitC K e (eT.symm j))).t w :=
    fun j w => by rw [hTdef]; exact unitTs_t e _ w
  have hn : (finrank ℚ K : ℝ) ≠ 0 := by
    exact_mod_cast (finrank_pos (R := ℚ) (M := K)).ne'
  have hs : ∑ w : InfinitePlace K, (mult w : ℝ) = (finrank ℚ K : ℝ) := by
    exact_mod_cast sum_mult_eq (K := K)
  have ht0 : t = 0 := by
    have h1 : ∑ w : InfinitePlace K, ∑ j, (m j : ℝ) * (unitT K e j).t w = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← Finset.mul_sum]
      simp_rw [hTt]
      rw [sum_radType_t, mul_zero]
    simp_rw [hT] at h1
    rw [← Finset.mul_sum, hs] at h1
    exact (mul_eq_zero.1 h1).resolve_right hn
  have hmr : ∀ i : Fin (rank K), m (eT (Sum.inr i)) = 0 := by
    intro i
    have h1 : ∑ w : InfinitePlace K, (∑ j, (m j : ℝ) * (unitT K e j).t w) *
        Real.log (w (((fundSystem K i : (𝓞 K)ˣ) : 𝓞 K) : K)) = 0 :=
      Finset.sum_eq_zero fun w _ => by rw [hT, ht0, zero_mul, zero_mul]
    have h2 : ∑ w : InfinitePlace K, (∑ j, (m j : ℝ) * (unitT K e j).t w) *
        Real.log (w (((fundSystem K i : (𝓞 K)ˣ) : 𝓞 K) : K)) =
        ∑ j, (m j : ℝ) * unitC K e (eT.symm j) i := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← radLog_fund K (unitC K e (eT.symm j)) i]
      unfold radLog
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [hTt, mul_assoc]
    rw [h2, Finset.sum_eq_single (eT (Sum.inr i))] at h1
    · rw [Equiv.symm_apply_apply] at h1
      have h3 : unitC K e (Sum.inr i) i = 2 * Real.pi / e := by
        show (if i = i then 2 * Real.pi / (e : ℝ) else 0) = _
        rw [if_pos rfl]
      rw [h3] at h1
      have he' : (0 : ℝ) < e := by exact_mod_cast he
      have h4 : 2 * Real.pi / (e : ℝ) ≠ 0 := by positivity
      exact_mod_cast (mul_eq_zero.1 h1).resolve_right h4
    · intro j _ hj
      rcases hs' : eT.symm j with v | l
      · have : j = eT (Sum.inl v) := by rw [← hs', Equiv.apply_symm_apply]
        rw [this, hmc v, Int.cast_zero, zero_mul]
      · have hl : i ≠ l := by
          intro hc
          apply hj
          rw [hc, ← hs', Equiv.apply_symm_apply]
        show (m j : ℝ) * (if i = l then 2 * Real.pi / (e : ℝ) else 0) = 0
        rw [if_neg hl, mul_zero]
    · intro hc; exact absurd (Finset.mem_univ _) hc
  refine ⟨hAs, funext fun j => ?_⟩
  rcases hs' : eT.symm j with v | l
  · have : j = eT (Sum.inl v) := by rw [← hs', Equiv.apply_symm_apply]
    rw [this]; exact hmc v
  · have : j = eT (Sum.inr l) := by rw [← hs', Equiv.apply_symm_apply]
    rw [this]; exact hmr l

/-- The sign characters take the values `±1`. -/
theorem unitU_eval_sign (j : Fin (Fintype.card {w : InfinitePlace K // IsReal w})) (x : K)
    (hx : x ≠ 0) : (unitU K j).eval x = 1 ∨ (unitU K j).eval x = -1 := by
  set w := (Fintype.equivFin {w : InfinitePlace K // IsReal w}).symm j with hw
  have hr : NumberField.ComplexEmbedding.IsReal w.1.embedding := isReal_iff.1 w.2
  show (kType K w.1).eval x = 1 ∨ (kType K w.1).eval x = -1
  rw [kType_eval]
  have e1 : w.1.embedding x = ((hr.embedding x : ℝ) : ℂ) :=
    (NumberField.ComplexEmbedding.IsReal.coe_embedding_apply hr x).symm
  have h0 : w.1.embedding x ≠ 0 := (map_ne_zero _).2 hx
  rw [e1] at h0 ⊢
  have hr0 : hr.embedding x ≠ 0 := by exact_mod_cast h0
  rw [Complex.norm_real, Real.norm_eq_abs]
  rcases lt_or_gt_of_ne hr0 with hneg | hpos
  · right
    rw [abs_of_neg hneg]
    push_cast
    field_simp
  · left
    rw [abs_of_pos hpos]
    field_simp

/-- The sign characters are trivial on `H_e` when `e` is even. -/
theorem unitU_trivial {e : ℕ} (he : Even e)
    (j : Fin (Fintype.card {w : InfinitePlace K // IsReal w}))
    (h : (𝓞 K)ˣ) (hh : h ∈ unitPowSubgroup K e) : (unitU K j).eval ((h : 𝓞 K) : K) = 1 := by
  refine eval_one_of_mem_unitPow K (unitU K j) (fun i => ?_) h hh
  have hne : (((fundSystem K i : (𝓞 K)ˣ) : 𝓞 K) : K) ≠ 0 := NumberField.Units.coe_ne_zero _
  rcases unitU_eval_sign j _ hne with h1 | h1
  · rw [h1, one_pow]
  · rw [h1, he.neg_one_pow]

/-- The angular characters are trivial on `H_e`. -/
theorem unitT_trivial {e : ℕ} (he : 0 < e)
    (j : Fin (Fintype.card ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K))))
    (h : (𝓞 K)ˣ) (hh : h ∈ unitPowSubgroup K e) : (unitT K e j).eval ((h : 𝓞 K) : K) = 1 := by
  show (unitTs K e
    ((Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K))).symm j)).eval _ = 1
  rcases (Fintype.equivFin ({w : InfinitePlace K // IsComplex w} ⊕ Fin (rank K))).symm j
    with v | l
  · exact unitChars_trivial K he (Sum.inl v.1) h hh
  · exact unitChars_trivial K he (Sum.inr l) h hh

end ManinKP.Kai
