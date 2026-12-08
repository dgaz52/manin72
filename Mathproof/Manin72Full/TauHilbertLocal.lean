module

public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.Topology.Algebra.Valued.WithZeroMulInt

@[expose] public section

/-! # Local square classes at odd places (lane 12, Lane F)

Hensel's lemma for square roots in a complete valued field where `2` is a unit, by Newton's
iteration `x ↦ (x + t / x) / 2`, and its specialisation to the completions `K_v` of a number
field at finite places `v ∤ 2`.

* `isSquare_of_val_sub_one_lt` : complete `Valued` field, `MulArchimedean` value group, `v 2 = 1`:
  every `t` with `v (t - 1) < 1` is a square.
* `adicCompletion_isSquare_of_val_sub_one_lt` : the same for `v.adicCompletion K`, `K` a number
  field, `v ∤ 2`. This is the hypothesis `hsq : ∀ t : L, ν (t - 1) < 1 → IsSquare t` of
  `ManinKP.TwistSelmer.sqc_eq_of_close` / `isSquare_iff_residue` (KPTwistSelmerLocal), `ν = Valued.v`.
-/

namespace ManinKP.TauHilbert

open Filter Topology

section Newton

variable {L : Type*} [Field L] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
  [hv : Valued L Γ₀]

/-- Newton iteration for `√t` starting at `1`. -/
noncomputable def newtonSqrt (t : L) : ℕ → L
  | 0 => 1
  | n + 1 => (newtonSqrt t n + t / newtonSqrt t n) / 2

lemma newtonSqrt_invariant (h2 : Valued.v (2 : L) = 1) {t : L} (ht : Valued.v (t - 1) < 1)
    (n : ℕ) : Valued.v (newtonSqrt t n) = 1 ∧
      Valued.v (newtonSqrt t n ^ 2 - t) ≤ Valued.v (t - 1) ^ (n + 1) := by
  induction n with
  | zero =>
    refine ⟨by simp [newtonSqrt], ?_⟩
    simp only [newtonSqrt, one_pow, zero_add, pow_one]
    rw [← Valuation.map_neg, neg_sub]
  | succ n ih =>
    obtain ⟨hy, he⟩ := ih
    set y := newtonSqrt t n with hy_def
    have hy0 : y ≠ 0 := by intro h; rw [h, map_zero] at hy; exact zero_ne_one hy
    have h20 : (2 : L) ≠ 0 := by intro h; rw [h, map_zero] at h2; exact zero_ne_one h2
    have hc1 : Valued.v (t - 1) ^ (n + 1) ≤ Valued.v (t - 1) := by
      calc Valued.v (t - 1) ^ (n + 1) ≤ Valued.v (t - 1) ^ 1 :=
            pow_le_pow_right_of_le_one' ht.le (by omega)
        _ = _ := pow_one _
    have hes : Valued.v (y ^ 2 - t) < 1 := lt_of_le_of_lt (he.trans hc1) ht
    have hstep : newtonSqrt t (n + 1) - y = -(y ^ 2 - t) / (2 * y) := by
      simp only [newtonSqrt, ← hy_def]; field_simp; ring
    have hstepv : Valued.v (newtonSqrt t (n + 1) - y) = Valued.v (y ^ 2 - t) := by
      rw [hstep, map_div₀, Valuation.map_neg, map_mul, h2, hy, mul_one, div_one]
    refine ⟨?_, ?_⟩
    · have : newtonSqrt t (n + 1) = y + (newtonSqrt t (n + 1) - y) := by ring
      rw [this, Valuation.map_add_eq_of_lt_left, hy]
      rw [hstepv, hy]; exact hes
    · have hid : newtonSqrt t (n + 1) ^ 2 - t = (y ^ 2 - t) ^ 2 / (2 * y) ^ 2 := by
        simp only [newtonSqrt, ← hy_def]; field_simp; ring
      rw [hid, map_div₀, map_pow, map_pow, map_mul, h2, hy, one_mul, one_pow, div_one,
        pow_succ _ (n + 1), sq]
      exact mul_le_mul' he (he.trans hc1)

lemma newtonSqrt_step (h2 : Valued.v (2 : L) = 1) {t : L} (ht : Valued.v (t - 1) < 1) (n : ℕ) :
    Valued.v (newtonSqrt t (n + 1) - newtonSqrt t n) ≤ Valued.v (t - 1) ^ (n + 1) := by
  obtain ⟨hy, he⟩ := newtonSqrt_invariant h2 ht n
  have hy0 : newtonSqrt t n ≠ 0 := by intro h; rw [h, map_zero] at hy; exact zero_ne_one hy
  have h20 : (2 : L) ≠ 0 := by intro h; rw [h, map_zero] at h2; exact zero_ne_one h2
  have hstep : newtonSqrt t (n + 1) - newtonSqrt t n =
      -(newtonSqrt t n ^ 2 - t) / (2 * newtonSqrt t n) := by
    simp only [newtonSqrt]; field_simp; ring
  rw [hstep, map_div₀, Valuation.map_neg, map_mul, h2, hy, mul_one, div_one]
  exact he

lemma newtonSqrt_telescope (h2 : Valued.v (2 : L) = 1) {t : L} (ht : Valued.v (t - 1) < 1)
    (N k : ℕ) : Valued.v (newtonSqrt t (N + k) - newtonSqrt t N) ≤ Valued.v (t - 1) ^ (N + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmono : Valued.v (t - 1) ^ (N + k + 1) ≤ Valued.v (t - 1) ^ (N + 1) :=
      pow_le_pow_right_of_le_one' ht.le (by omega)
    have : newtonSqrt t (N + (k + 1)) - newtonSqrt t N =
        (newtonSqrt t (N + k + 1) - newtonSqrt t (N + k)) +
          (newtonSqrt t (N + k) - newtonSqrt t N) := by
      rw [← add_assoc]; ring
    rw [this]
    exact (Valuation.map_add _ _ _).trans
      (max_le ((newtonSqrt_step h2 ht (N + k)).trans hmono) ih)

lemma newtonSqrt_close (h2 : Valued.v (2 : L) = 1) {t : L} (ht : Valued.v (t - 1) < 1)
    {N m n : ℕ} (hm : N ≤ m) (hn : N ≤ n) :
    Valued.v (newtonSqrt t n - newtonSqrt t m) ≤ Valued.v (t - 1) ^ (N + 1) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hn
  have : newtonSqrt t (N + b) - newtonSqrt t (N + a) =
      (newtonSqrt t (N + b) - newtonSqrt t N) - (newtonSqrt t (N + a) - newtonSqrt t N) := by ring
  rw [this]
  exact (Valuation.map_sub _ _ _).trans
    (max_le (newtonSqrt_telescope h2 ht N b) (newtonSqrt_telescope h2 ht N a))

/-- If `v a ≤ v b` and `b` lies in a basic neighbourhood of `0`, so does `a`. -/
lemma restrict_lt_of_le {a b : L} (hab : Valued.v a ≤ Valued.v b)
    {γ : hv.v.ValueGroup₀ˣ} (hb : hv.v.restrict b < γ.1) :
    hv.v.restrict a < γ.1 := by
  rw [Valuation.restrict_lt_iff_lt_embedding] at hb ⊢
  exact lt_of_le_of_lt hab hb

variable [MulArchimedean Γ₀]

lemma eventually_pow_small {c : L} (hc : Valued.v c < 1)
    (γ : hv.v.ValueGroup₀ˣ) :
    ∀ᶠ n : ℕ in atTop, hv.v.restrict (c ^ n) < γ.1 :=
  (Valued.tendsto_zero_pow_of_v_lt_one hc).eventually
    ((Valued.hasBasis_nhds_zero L Γ₀).mem_of_mem (i := γ) trivial)

lemma newtonSqrt_cauchy (h2 : Valued.v (2 : L) = 1) {t : L} (ht : Valued.v (t - 1) < 1) :
    CauchySeq (newtonSqrt t) := by
  rw [(Valued.hasBasis_uniformity L Γ₀).cauchySeq_iff]
  intro γ _
  obtain ⟨N, hN⟩ := (eventually_pow_small ht γ).exists_forall_of_atTop
  refine ⟨N, fun m hm n hn => ?_⟩
  refine restrict_lt_of_le ?_ (hN (N + 1) (by omega))
  rw [map_pow]
  exact newtonSqrt_close h2 ht hm hn

lemma newtonSqrt_sq_tendsto (h2 : Valued.v (2 : L) = 1) {t : L} (ht : Valued.v (t - 1) < 1) :
    Tendsto (fun n => newtonSqrt t n ^ 2) atTop (𝓝 t) := by
  have h0 : Tendsto (fun n => newtonSqrt t n ^ 2 - t) atTop (𝓝 0) := by
    rw [(Valued.hasBasis_nhds_zero L Γ₀).tendsto_right_iff]
    intro γ _
    filter_upwards [eventually_pow_small ht γ] with n hn
    refine restrict_lt_of_le ?_ hn
    refine (newtonSqrt_invariant h2 ht n).2.trans ?_
    rw [map_pow]
    exact pow_le_pow_right_of_le_one' ht.le (Nat.le_succ n)
  simpa using h0.add_const t

/-- **Hensel for square roots.** In a complete valued field (archimedean value group) in which
`2` is a unit, every principal unit is a square. -/
theorem isSquare_of_val_sub_one_lt [CompleteSpace L] [T2Space L] (h2 : Valued.v (2 : L) = 1)
    {t : L} (ht : Valued.v (t - 1) < 1) : IsSquare t := by
  obtain ⟨s, hs⟩ := cauchySeq_tendsto_of_complete (newtonSqrt_cauchy h2 ht)
  have h1 : Tendsto (fun n => newtonSqrt t n ^ 2) atTop (𝓝 (s ^ 2)) := hs.pow 2
  have := tendsto_nhds_unique h1 (newtonSqrt_sq_tendsto h2 ht)
  exact ⟨s, by rw [← this, sq]⟩

end Newton

section NumberField

open IsDedekindDomain NumberField

variable {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

/-- At a finite place not above `2`, `2` is a unit of the completion. -/
lemma adicCompletion_val_two (hv2 : (2 : 𝓞 K) ∉ v.asIdeal) :
    Valued.v (2 : v.adicCompletion K) = 1 := by
  have h : Valued.v (2 : v.adicCompletion K) = v.valuation K (algebraMap (𝓞 K) K 2) := by
    rw [← map_ofNat (algebraMap (𝓞 K) (v.adicCompletion K)) 2]
    exact HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v (algebraMap (𝓞 K) K 2)
  rw [h,HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
  exact hv2

/-- **Principal units are squares in `K_v`, `v ∤ 2`.** Discharges lane 8's `hsq`. -/
theorem adicCompletion_isSquare_of_val_sub_one_lt (hv2 : (2 : 𝓞 K) ∉ v.asIdeal)
    (t : v.adicCompletion K) (ht : Valued.v (t - 1) < 1) : IsSquare t :=
  isSquare_of_val_sub_one_lt (adicCompletion_val_two v hv2) ht

end NumberField

end ManinKP.TauHilbert

