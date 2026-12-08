module

public import Mathlib
public import Mathproof.Manin72Full.Kai.BoxGlueBridge
public import Mathproof.Manin72Full.Kai.BoxGlueFund

@[expose] public section

/-! # F17: the fundamental finset of the cell-sum theorem

For `e > 0`, `H_e = unitPowSubgroup K e = ⟨ε_l^e⟩` is torsion free and acts on the unit
coordinates by translation by `e ℤ^r`.  So a window of length `e` in every unit coordinate is a
fundamental domain:

`fundP a e M m X = {x ∈ a ∖ 0 : idealOf a x ∈ idealsUpTo K X, unitCoord_l x ∈ [m_l/M, m_l/M + e)}`

is finite (`mem_fundP`), and satisfies the hypotheses `hP1`, `hP2` of `signed_sharp_cell_sum`
for `H = unitPowSubgroup K e` (`fundP_hP1`, `fundP_hP2`).
-/

namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField NumberField.Units NumberField.InfinitePlace Finset Module
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

/-- The unit coordinate is the radial logarithm against a coordinate vector. -/
theorem unitCoord_eq_radLog (x : K) (l : Fin (rank K)) :
    unitCoord K x l = radLog K (fun i => if i = l then (1 : ℝ) else 0) x := by
  rw [radLog_eq_sum_coord, Finset.sum_eq_single l]
  · rw [if_pos rfl, mul_one]
  · intro i _ hi
    rw [if_neg hi, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ l) h

/-- Multiplication by `∏ ε_i^{n_i}` translates the unit coordinates by `n`. -/
theorem unitCoord_fundProd_mul (n : Fin (rank K) → ℤ) {x : K} (hx : x ≠ 0) (l : Fin (rank K)) :
    unitCoord K ((((fundProd K n : (𝓞 K)ˣ) : 𝓞 K) : K) * x) l = (n l : ℝ) + unitCoord K x l := by
  rw [unitCoord_eq_radLog, unitCoord_eq_radLog,
    radLog_mul K _ _ _ (BoxFourier.unit_coe_ne_zero _) hx, radLog_fundProd,
    Finset.sum_eq_single l]
  · rw [if_pos rfl, mul_one]
  · intro i _ hi
    rw [if_neg hi, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ l) h

/-- Two points of a window of length `e` that differ by a multiple of `e` are equal. -/
lemma int_eq_of_window {e : ℕ} (he : 0 < e) {t u u' : ℝ} {n n' : ℤ}
    (h : (e : ℝ) * n + u = (e : ℝ) * n' + u') (hu : u ∈ Set.Ico t (t + e))
    (hu' : u' ∈ Set.Ico t (t + e)) : n = n' := by
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have h1 : (e : ℝ) * ((n : ℝ) - n') < e := by
    have := hu.1
    have := hu'.2
    have e1 : (e : ℝ) * ((n : ℝ) - n') = u' - u := by linarith
    linarith
  have h2 : -(e : ℝ) < (e : ℝ) * ((n : ℝ) - n') := by
    have := hu.2
    have := hu'.1
    have e1 : (e : ℝ) * ((n : ℝ) - n') = u' - u := by linarith
    linarith
  have h3 : ((n : ℝ) - n') < 1 := by
    by_contra hc
    push_neg at hc
    nlinarith
  have h4 : (-1 : ℝ) < (n : ℝ) - n' := by
    by_contra hc
    push_neg at hc
    nlinarith
  have h5 : n - n' < 1 := by exact_mod_cast h3
  have h6 : -1 < n - n' := by exact_mod_cast h4
  omega

/-- `idealOf a` is invariant under units. -/
lemma idealOf_unit_mul {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (h : (𝓞 K)ˣ) {x : 𝓞 K} (hx : x ∈ a) :
    idealOf a ((h : 𝓞 K) * x) = idealOf a x := by
  obtain ⟨J, hJ⟩ := BoxFourier.exists_span_eq_mul hx
  refine idealOf_eq ha ?_
  rw [BoxFourier.span_unit_mul]
  exact span_eq_idealOf hJ

/-- The window set (a set; finite by `fundSet_finite`). -/
def fundSet (a : Ideal (𝓞 K)) (e M : ℕ) (m : Fin (rank K) → ℤ) (X : ℝ) : Set (𝓞 K) :=
  {x | x ∈ a ∧ x ≠ 0 ∧ idealOf a x ∈ idealsUpTo K X ∧
    ∀ l, unitCoord K (x : K) l ∈ Set.Ico ((m l : ℝ) / M) ((m l : ℝ) / M + e)}

lemma coe_unit_mul (h : (𝓞 K)ˣ) (x : 𝓞 K) :
    ((((h : 𝓞 K) * x : 𝓞 K)) : K) = ((h : 𝓞 K) : K) * (x : K) := by
  push_cast
  rfl

theorem fundSet_finite {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) {e : ℕ} (he : 0 < e) (M : ℕ)
    (m : Fin (rank K) → ℤ) (X : ℝ) : (fundSet a e M m X).Finite := by
  obtain ⟨P₀, -, hP2⟩ := exists_fundamental_finset ha (isUnitTransversal_unitPow K he) X
  have hex : ∀ x : 𝓞 K, ∃ h : (𝓞 K)ˣ, x ∈ fundSet a e M m X →
      h ∈ unitPowSubgroup K e ∧ (h : 𝓞 K) * x ∈ P₀ := by
    intro x
    by_cases hx : x ∈ fundSet a e M m X
    · obtain ⟨h, hh, -⟩ := hP2 x hx.1 hx.2.1 hx.2.2.1
      exact ⟨h, fun _ => hh⟩
    · exact ⟨1, fun h => absurd h hx⟩
  choose φ hφ using hex
  refine Set.Finite.of_injOn (f := fun x => (φ x : 𝓞 K) * x) (t := (P₀ : Set (𝓞 K)))
    (fun x hx => (hφ x hx).2) ?_ P₀.finite_toSet
  intro x hx x' hx' hxx
  have hxx' : (φ x : 𝓞 K) * x = (φ x' : 𝓞 K) * x' := hxx
  obtain ⟨n, hn⟩ := (hφ x hx).1
  obtain ⟨n', hn'⟩ := (hφ x' hx').1
  have hx0 : (x : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 hx.2.1
  have hx0' : (x' : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 hx'.2.1
  have hnn : n = n' := by
    funext l
    have h1 := unitCoord_fundProd_mul ((e : ℤ) • n) hx0 l
    have h2 := unitCoord_fundProd_mul ((e : ℤ) • n') hx0' l
    have h3 : (((fundProd K ((e : ℤ) • n) : (𝓞 K)ˣ) : 𝓞 K) : K) * (x : K) =
        (((fundProd K ((e : ℤ) • n') : (𝓞 K)ˣ) : 𝓞 K) : K) * (x' : K) := by
      rw [← hn, ← hn', ← coe_unit_mul, ← coe_unit_mul, hxx']
    rw [h3, h2] at h1
    simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast] at h1
    exact int_eq_of_window he (by linarith) (hx.2.2.2 l) (hx'.2.2.2 l)
  have hφφ : φ x = φ x' := by rw [hn, hn', hnn]
  rw [hφφ] at hxx'
  exact mul_left_cancel₀ (Units.ne_zero _) hxx'

/-- **The fundamental finset.**
`P(X) = {x ∈ a ∖ 0 : idealOf a x ∈ idealsUpTo K X, unitCoord_l x ∈ [m_l/M, m_l/M + e)}`. -/
noncomputable def fundP (a : Ideal (𝓞 K)) (e M : ℕ) (m : Fin (rank K) → ℤ) (X : ℝ) :
    Finset (𝓞 K) :=
  if h : (fundSet a e M m X).Finite then h.toFinset else ∅

theorem mem_fundP {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) {e : ℕ} (he : 0 < e) {M : ℕ}
    {m : Fin (rank K) → ℤ} {X : ℝ} {x : 𝓞 K} :
    x ∈ fundP a e M m X ↔
      x ∈ a ∧ x ≠ 0 ∧ idealOf a x ∈ idealsUpTo K X ∧
        ∀ l, unitCoord K (x : K) l ∈ Set.Ico ((m l : ℝ) / M) ((m l : ℝ) / M + e) := by
  unfold fundP
  rw [dif_pos (fundSet_finite ha he M m X), Set.Finite.mem_toFinset]
  rfl

/-- Hypothesis `hP1` of `signed_sharp_cell_sum`. -/
theorem fundP_hP1 {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) {e : ℕ} (he : 0 < e) (M : ℕ)
    (m : Fin (rank K) → ℤ) (X : ℝ) :
    ∀ x ∈ fundP a e M m X, x ∈ a ∧ x ≠ 0 ∧ idealOf a x ∈ idealsUpTo K X := fun x hx =>
  have h := (mem_fundP ha he).1 hx
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- Hypothesis `hP2` of `signed_sharp_cell_sum`, for `H = unitPowSubgroup K e`. -/
theorem fundP_hP2 {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) {e : ℕ} (he : 0 < e) (M : ℕ)
    (m : Fin (rank K) → ℤ) (X : ℝ) :
    ∀ x : 𝓞 K, x ∈ a → x ≠ 0 → idealOf a x ∈ idealsUpTo K X →
      ∃! h : (𝓞 K)ˣ, h ∈ unitPowSubgroup K e ∧ (h : 𝓞 K) * x ∈ fundP a e M m X := by
  intro x hxa hx0 hxX
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have hxK : (x : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 hx0
  have hcoord : ∀ (k : Fin (rank K) → ℤ) (l : Fin (rank K)),
      unitCoord K ((((fundProd K ((e : ℤ) • k) : (𝓞 K)ˣ) : 𝓞 K) * x : 𝓞 K) : K) l =
        (e : ℝ) * (k l : ℝ) + unitCoord K (x : K) l := by
    intro k l
    rw [coe_unit_mul, unitCoord_fundProd_mul _ hxK]
    simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
  have hmem : ∀ k : Fin (rank K) → ℤ,
      ((fundProd K ((e : ℤ) • k) : (𝓞 K)ˣ) : 𝓞 K) * x ∈ fundP a e M m X ↔
        ∀ l, (e : ℝ) * (k l : ℝ) + unitCoord K (x : K) l ∈
          Set.Ico ((m l : ℝ) / M) ((m l : ℝ) / M + e) := by
    intro k
    rw [mem_fundP ha he]
    constructor
    · rintro ⟨-, -, -, h⟩ l
      rw [← hcoord k l]
      exact h l
    · intro h
      refine ⟨a.mul_mem_left _ hxa, mul_ne_zero (Units.ne_zero _) hx0, ?_, fun l => ?_⟩
      · rw [idealOf_unit_mul ha _ hxa]
        exact hxX
      · rw [hcoord k l]
        exact h l
  set k : Fin (rank K) → ℤ :=
    fun l => ⌈((m l : ℝ) / M - unitCoord K (x : K) l) / e⌉ with hk
  refine ⟨fundProd K ((e : ℤ) • k), ⟨⟨k, rfl⟩, (hmem k).2 fun l => ?_⟩, ?_⟩
  · have h1 : ((m l : ℝ) / M - unitCoord K (x : K) l) / e ≤ (k l : ℝ) := Int.le_ceil _
    have h2 : (k l : ℝ) < ((m l : ℝ) / M - unitCoord K (x : K) l) / e + 1 :=
      Int.ceil_lt_add_one _
    rw [div_le_iff₀ he'] at h1
    have h3 : (k l : ℝ) * e < (m l : ℝ) / M - unitCoord K (x : K) l + e := by
      have := mul_lt_mul_of_pos_right h2 he'
      rw [add_mul, div_mul_cancel₀ _ he'.ne', one_mul] at this
      exact this
    constructor
    · linarith
    · linarith
  · rintro h' ⟨⟨k', rfl⟩, hk'⟩
    have hw' := (hmem k').1 hk'
    have hw : ∀ l, (e : ℝ) * (k l : ℝ) + unitCoord K (x : K) l ∈
        Set.Ico ((m l : ℝ) / M) ((m l : ℝ) / M + e) := by
      intro l
      have h1 : ((m l : ℝ) / M - unitCoord K (x : K) l) / e ≤ (k l : ℝ) := Int.le_ceil _
      have h2 : (k l : ℝ) < ((m l : ℝ) / M - unitCoord K (x : K) l) / e + 1 :=
        Int.ceil_lt_add_one _
      rw [div_le_iff₀ he'] at h1
      have h3 : (k l : ℝ) * e < (m l : ℝ) / M - unitCoord K (x : K) l + e := by
        have := mul_lt_mul_of_pos_right h2 he'
        rw [add_mul, div_mul_cancel₀ _ he'.ne', one_mul] at this
        exact this
      constructor
      · linarith
      · linarith
    have hkk : k' = k := by
      funext l
      exact int_eq_of_window he (by ring) (hw l) (hw' l)
    rw [hkk]

end ManinKP.Kai
