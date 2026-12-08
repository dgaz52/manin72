module

public import Mathproof.Manin72Full.ZywinaKill
public import Mathproof.Manin72Full.ZywinaSelmerPhi
public import Mathproof.Manin72Full.KPTwistSelmerLocal
public import Mathproof.Manin72Full.TauHilbertLocal

@[expose] public section

/-! # Odd-place Hilbert symbols and Zywina Lemma 3.7 (lane 14)

Zywina, arXiv 2505.16960, Lemma 3.7, with the Hilbert symbol `(a, b)_v = 1` read as lane 9
`HilbertSolvable (v.adicCompletion K) a b` (the conic `aX² + bY² = Z²` has a nontrivial point).

* Abstract (any field with a valuation `ν`, `1 + 𝔪 ⊆ □`): `hilbertSolvable_unit_odd_iff`
  ((unit, odd) = 1 iff the unit is a square), and, given the residue input `hres`,
  `hilbertSolvable_of_units`, `hilbertSolvable_unit_even`, `hilbertSolvable_unit_iff`.
* `v.adicCompletion K`, `v ∤ 2`: `adic_hres` (finite residue field of odd order,
  `FiniteField.exists_root_sum_quadratic`, density of `𝓞 K`), and the four symbol facts
  `adic_hilbertSolvable_of_units`, `adic_hilbertSolvable_unit_odd_iff`,
  `adic_hilbertSolvable_unit_even`, `adic_hilbertSolvable_unit_iff` (Hensel = lane 12).
* `zywina_lemma37` : `QuadraticReciprocityK` gives `π₁ ∉ K_{q₃}^{×2}`; `hP_of_lemma37` gives lane 9 `hP`.
* `card_selPhi_eq_two_zywina` : lane 9 `card_selPhi_eq_two_of_data` with Zywina exact `S₃`.
-/

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Polynomial

namespace ManinKP.ZywinaKill

open ManinKP.ZywinaSelmer ManinKP.TwistSelmer

section Field

variable {L : Type*} [Field L]

theorem hilbertSolvable_comm {a b : L} : HilbertSolvable L a b ↔ HilbertSolvable L b a := by
  constructor <;> rintro ⟨x, y, z, h0, h⟩ <;>
    exact ⟨y, x, z, by tauto, by rw [← h]; ring⟩

theorem hilbertSolvable_of_isSquare_left {a b : L} (h : IsSquare a) : HilbertSolvable L a b := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨1, 0, c, Or.inl one_ne_zero, by ring⟩

theorem hilbertSolvable_mul_sq_right {a b c : L} (hc : c ≠ 0) (h : HilbertSolvable L a b) :
    HilbertSolvable L a (b * c ^ 2) := by
  obtain ⟨x, y, z, h0, h⟩ := h
  refine ⟨x, y / c, z, ?_, ?_⟩
  · rcases h0 with h0 | h0 | h0
    · exact Or.inl h0
    · exact Or.inr (Or.inl (div_ne_zero h0 hc))
    · exact Or.inr (Or.inr h0)
  · rw [← h]; field_simp

end Field

section Valued

variable {L : Type*} [Field L] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
  (ν : Valuation L Γ₀) (hsq : ∀ t : L, ν (t - 1) < 1 → IsSquare t)
include hsq

/-- For a non-square unit `u` (with `1 + 𝔪 ⊆ □`), the norm form `z² - u x²` only takes values of
even valuation. -/
theorem evenVal_sq_sub_unit_mul_sq {u : L} (hu : ν u = 1) (hns : ¬ IsSquare u) (x z : L) :
    EvenVal ν (z ^ 2 - u * x ^ 2) := by
  by_cases hx : x = 0
  · exact ⟨z, by simp [hx]⟩
  set s := z / x with hs
  have hz : z = s * x := (div_mul_cancel₀ z hx).symm
  have key : ∃ r, ν (s ^ 2 - u) = ν r ^ 2 := by
    rcases lt_trichotomy (ν s) 1 with h | h | h
    · refine ⟨1, ?_⟩
      have : ν (s ^ 2) < ν u := by rw [hu, map_pow]; exact pow_lt_one₀ zero_le' h two_ne_zero
      rw [Valuation.map_sub_eq_of_lt_right _ this, hu]; simp
    · refine ⟨1, ?_⟩
      have hle : ν (s ^ 2 - u) ≤ 1 := by
        refine (Valuation.map_sub _ _ _).trans (max_le ?_ hu.le)
        rw [map_pow, h, one_pow]
      rcases hle.lt_or_eq with hlt | heq
      · exfalso; apply hns
        exact (isSquare_iff_residue ν hsq hu).2 ⟨s, by rw [Valuation.map_sub_swap]; exact hlt⟩
      · rw [heq]; simp
    · refine ⟨s, ?_⟩
      have : ν u < ν (s ^ 2) := by rw [hu, map_pow]; exact one_lt_pow₀ h two_ne_zero
      rw [Valuation.map_sub_eq_of_lt_left _ this, map_pow]
  obtain ⟨r, hr⟩ := key
  refine ⟨x * r, ?_⟩
  have : z ^ 2 - u * x ^ 2 = x ^ 2 * (s ^ 2 - u) := by rw [hz]; ring
  rw [this, map_mul, hr, map_pow, map_mul, mul_pow]

/-- **(unit, odd) symbol.** For a unit `u` and `b` of odd valuation, `(u, b) = 1 ⇔ u ∈ □`. -/
theorem hilbertSolvable_unit_odd_iff {u b : L} (hu : ν u = 1) (hb : ¬ EvenVal ν b) :
    HilbertSolvable L u b ↔ IsSquare u := by
  refine ⟨fun h => ?_, hilbertSolvable_of_isSquare_left⟩
  by_contra hns
  obtain ⟨x, y, z, h0, h⟩ := h
  by_cases hy : y = 0
  · subst hy
    have hx : x ≠ 0 := by
      rintro rfl
      have hz : z = 0 := by
        have : z ^ 2 = 0 := by rw [← h]; ring
        exact pow_eq_zero_iff (two_ne_zero) |>.1 this
      rcases h0 with h0 | h0 | h0
      · exact h0 rfl
      · exact h0 rfl
      · exact h0 hz
    apply hns
    refine ⟨z / x, ?_⟩
    field_simp
    linear_combination h
  · obtain ⟨w, hw⟩ := evenVal_sq_sub_unit_mul_sq ν hsq hu hns x z
    apply hb
    refine ⟨w / y, ?_⟩
    have : b = (z ^ 2 - u * x ^ 2) / y ^ 2 := by
      field_simp
      linear_combination h
    rw [this, map_div₀, hw, map_div₀, div_pow, map_pow]

variable (hres : ∀ u w : L, ν u = 1 → ν w = 1 → ∃ x y : L, ν (u * x ^ 2 + w * y ^ 2 - 1) < 1)
include hres

/-- **(unit, unit) symbol is trivial** (given the residue-field input `hres`). -/
theorem hilbertSolvable_of_units {u w : L} (hu : ν u = 1) (hw : ν w = 1) :
    HilbertSolvable L u w := by
  obtain ⟨x, y, hxy⟩ := hres u w hu hw
  obtain ⟨z, hz⟩ := hsq _ hxy
  refine ⟨x, y, z, ?_, by rw [hz, sq]⟩
  by_contra hne
  push_neg at hne
  rw [hne.1, hne.2.1] at hxy
  simp at hxy

/-- **(unit, even) symbol is trivial.** -/
theorem hilbertSolvable_unit_even {u b : L} (hu : ν u = 1) (hb0 : b ≠ 0) (hb : EvenVal ν b) :
    HilbertSolvable L u b := by
  obtain ⟨s, hs⟩ := hb
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp only [map_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Valuation.zero_iff] at hs
    exact hb0 hs
  have hw : ν (b / s ^ 2) = 1 := by
    rw [map_div₀, hs, map_pow, div_self (pow_ne_zero 2 ((Valuation.ne_zero_iff ν).2 hs0))]
  have := hilbertSolvable_mul_sq_right hs0 (hilbertSolvable_of_units ν hsq hres hu hw)
  rwa [div_mul_cancel₀ _ (pow_ne_zero 2 hs0)] at this

/-- **The (unit, ·) symbol**: for a unit `u` and `b ≠ 0`, `(u, b) = 1 ⇔ u ∈ □ ∨ v(b)` even. -/
theorem hilbertSolvable_unit_iff {u b : L} (hu : ν u = 1) (hb0 : b ≠ 0) :
    HilbertSolvable L u b ↔ IsSquare u ∨ EvenVal ν b := by
  by_cases hb : EvenVal ν b
  · exact ⟨fun _ => Or.inr hb, fun _ => hilbertSolvable_unit_even ν hsq hres hu hb0 hb⟩
  · rw [hilbertSolvable_unit_odd_iff ν hsq hu hb]
    exact ⟨Or.inl, fun h => h.resolve_right hb⟩

end Valued

end ManinKP.ZywinaKill

namespace ManinKP.ZywinaKill

open ManinKP.ZywinaSelmer ManinKP.TwistSelmer

section Adic

variable {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

theorem adic_val_coe (k : K) :
    Valued.v (algebraMap K (v.adicCompletion K) k) = v.valuation K k :=
  HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v k

theorem adic_val_int (r : 𝓞 K) :
    Valued.v (algebraMap (𝓞 K) (v.adicCompletion K) r) = v.intValuation r := by
  rw [IsScalarTower.algebraMap_apply (𝓞 K) K (v.adicCompletion K), adic_val_coe,
    HeightOneSpectrum.valuation_of_algebraMap]

theorem adic_val_int_le_one (r : 𝓞 K) :
    Valued.v (algebraMap (𝓞 K) (v.adicCompletion K) r) ≤ 1 := by
  rw [adic_val_int]; exact v.intValuation_le_one r

theorem adic_val_int_lt_one_iff (r : 𝓞 K) :
    Valued.v (algebraMap (𝓞 K) (v.adicCompletion K) r) < 1 ↔ r ∈ v.asIdeal := by
  rw [adic_val_int]; exact v.intValuation_lt_one_iff_mem r

/-- Integral elements of `K_v` are congruent to elements of `𝓞 K` modulo `𝔪_v`. -/
theorem adic_exists_int_approx (u : v.adicCompletion K) (hu : Valued.v u ≤ 1) :
    ∃ r : 𝓞 K, Valued.v (u - algebraMap (𝓞 K) (v.adicCompletion K) r) < 1 := by
  obtain ⟨y, hy, k, rfl⟩ := mem_closure_iff_nhds.1
    (HeightOneSpectrum.denseRange_algebraMap (K := K) v u)
    {y | Valued.v (y - u) < (1 : WithZero (Multiplicative ℤ))}
    (Valued.mem_nhds.2 ⟨1, fun y hy => by
      simp only [Set.mem_setOf_eq, Units.val_one, Valuation.restrict_lt_iff_lt_embedding,
        map_one] at hy ⊢
      exact hy⟩)
  simp only [Set.mem_setOf_eq] at hy
  have hk : v.valuation K k ≤ 1 := by
    rw [← adic_val_coe]
    have : algebraMap K (v.adicCompletion K) k = (algebraMap K _ k - u) + u := by ring
    rw [this]
    exact (Valuation.map_add _ _ _).trans (max_le hy.le hu)
  obtain ⟨a, ha⟩ := HeightOneSpectrum.exists_valuation_sub_lt_of_integer v hk 1
  refine ⟨a, ?_⟩
  have e : u - algebraMap (𝓞 K) (v.adicCompletion K) a =
      -(algebraMap K (v.adicCompletion K) k - u) -
        algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K a - k) := by
    rw [map_sub, ← IsScalarTower.algebraMap_apply]; ring
  rw [e, sub_eq_add_neg]
  refine Valuation.map_add_lt _ (by rw [Valuation.map_neg]; exact hy) ?_
  rw [Valuation.map_neg, adic_val_coe]
  simpa using ha

/-- **Residue-field input at `v ∤ 2`**: `ū X² + w̄ Y² = 1` is solvable mod `𝔪_v` for units `u, w`
(the residue field `𝓞 K / v` is finite of odd order; Chevalley–Warning for two quadrics). -/
theorem adic_hres (hv2 : (2 : 𝓞 K) ∉ v.asIdeal) (u w : v.adicCompletion K)
    (hu : Valued.v u = 1) (hw : Valued.v w = 1) :
    ∃ x y : v.adicCompletion K, Valued.v (u * x ^ 2 + w * y ^ 2 - 1) < 1 := by
  classical
  obtain ⟨r, hr⟩ := adic_exists_int_approx v u hu.le
  obtain ⟨s, hs⟩ := adic_exists_int_approx v w hw.le
  have hrv : r ∉ v.asIdeal := by
    rw [← adic_val_int_lt_one_iff]
    have : algebraMap (𝓞 K) (v.adicCompletion K) r =
        u - (u - algebraMap (𝓞 K) (v.adicCompletion K) r) := by ring
    rw [this, Valuation.map_sub_eq_of_lt_left _ (by rw [hu]; exact hr), hu]
    exact lt_irrefl _
  have hsv : s ∉ v.asIdeal := by
    rw [← adic_val_int_lt_one_iff]
    have : algebraMap (𝓞 K) (v.adicCompletion K) s =
        w - (w - algebraMap (𝓞 K) (v.adicCompletion K) s) := by ring
    rw [this, Valuation.map_sub_eq_of_lt_left _ (by rw [hw]; exact hs), hw]
    exact lt_irrefl _
  haveI : v.asIdeal.IsMaximal := v.isMaximal
  letI : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field _
  haveI : Finite (𝓞 K ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot
  letI : Fintype (𝓞 K ⧸ v.asIdeal) := Fintype.ofFinite _
  have hodd : Fintype.card (𝓞 K ⧸ v.asIdeal) % 2 = 1 := by
    apply FiniteField.odd_card_of_char_ne_two
    intro hc
    apply hv2
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_ofNat]
    have := ringChar.spec (𝓞 K ⧸ v.asIdeal) 2
    rw [hc] at this
    exact_mod_cast this.2 dvd_rfl
  set mk := Ideal.Quotient.mk v.asIdeal
  have hr0 : mk r ≠ 0 := fun h => hrv (Ideal.Quotient.eq_zero_iff_mem.1 h)
  have hs0 : mk s ≠ 0 := fun h => hsv (Ideal.Quotient.eq_zero_iff_mem.1 h)
  obtain ⟨a, b, hab⟩ := FiniteField.exists_root_sum_quadratic
    (f := C (mk r) * X ^ 2 + C 0 * X + C 0) (g := C (mk s) * X ^ 2 + C 0 * X + C (-1))
    (degree_quadratic hr0) (degree_quadratic hs0) hodd
  obtain ⟨α, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨β, rfl⟩ := Ideal.Quotient.mk_surjective b
  have hmem : r * α ^ 2 + s * β ^ 2 - 1 ∈ v.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, zero_mul, add_zero] at hab
    simp only [map_sub, map_add, map_mul, map_pow, map_one, mk]
    linear_combination hab
  set i := algebraMap (𝓞 K) (v.adicCompletion K)
  refine ⟨i α, i β, ?_⟩
  have e : u * i α ^ 2 + w * i β ^ 2 - 1 =
      (u - i r) * i α ^ 2 + (w - i s) * i β ^ 2 + i (r * α ^ 2 + s * β ^ 2 - 1) := by
    simp only [map_sub, map_add, map_mul, map_pow, map_one]; ring
  rw [e]
  have hmul : ∀ c d : v.adicCompletion K, Valued.v c < 1 → Valued.v d ≤ 1 →
      Valued.v (c * d) < 1 := fun c d hc hd => by
    rw [map_mul]
    exact (mul_le_mul' le_rfl hd).trans_lt (by rwa [mul_one])
  refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_
  · exact hmul _ _ hr (by rw [map_pow]; exact pow_le_one₀ zero_le' (adic_val_int_le_one v α))
  · exact hmul _ _ hs (by rw [map_pow]; exact pow_le_one₀ zero_le' (adic_val_int_le_one v β))
  · exact (adic_val_int_lt_one_iff v _).2 hmem

/-! ### The local Hilbert symbol at `v ∤ 2` (solvability of `a X² + b Y² = Z²` in `K_v`) -/

variable (hv2 : (2 : 𝓞 K) ∉ v.asIdeal)
include hv2

/-- `(u, w)_v = 1` for units `u, w` of `K_v`, `v ∤ 2`. -/
theorem adic_hilbertSolvable_of_units {u w : v.adicCompletion K} (hu : Valued.v u = 1)
    (hw : Valued.v w = 1) : HilbertSolvable (v.adicCompletion K) u w :=
  hilbertSolvable_of_units Valued.v
    (ManinKP.TauHilbert.adicCompletion_isSquare_of_val_sub_one_lt v hv2) (adic_hres v hv2) hu hw

/-- `(u, b)_v = 1 ⇔ u ∈ □` for a unit `u` and `b` of odd valuation, `v ∤ 2` (e.g. `b` a
uniformizer). -/
theorem adic_hilbertSolvable_unit_odd_iff {u b : v.adicCompletion K} (hu : Valued.v u = 1)
    (hb : ¬ EvenVal Valued.v b) : HilbertSolvable (v.adicCompletion K) u b ↔ IsSquare u :=
  hilbertSolvable_unit_odd_iff Valued.v
    (ManinKP.TauHilbert.adicCompletion_isSquare_of_val_sub_one_lt v hv2) hu hb

/-- `(u, b)_v = 1` for a unit `u` and `b ≠ 0` of even valuation, `v ∤ 2`. -/
theorem adic_hilbertSolvable_unit_even {u b : v.adicCompletion K} (hu : Valued.v u = 1)
    (hb0 : b ≠ 0) (hb : EvenVal Valued.v b) : HilbertSolvable (v.adicCompletion K) u b :=
  hilbertSolvable_unit_even Valued.v
    (ManinKP.TauHilbert.adicCompletion_isSquare_of_val_sub_one_lt v hv2) (adic_hres v hv2)
    hu hb0 hb

/-- `(u, b)_v = 1 ⇔ u ∈ □ ∨ v(b)` even, for a unit `u` and `b ≠ 0`, `v ∤ 2`. -/
theorem adic_hilbertSolvable_unit_iff {u b : v.adicCompletion K} (hu : Valued.v u = 1)
    (hb0 : b ≠ 0) : HilbertSolvable (v.adicCompletion K) u b ↔ IsSquare u ∨ EvenVal Valued.v b :=
  hilbertSolvable_unit_iff Valued.v
    (ManinKP.TauHilbert.adicCompletion_isSquare_of_val_sub_one_lt v hv2) (adic_hres v hv2) hu hb0

end Adic

end ManinKP.ZywinaKill

namespace ManinKP.ZywinaKill

open ManinKP.ZywinaSelmer ManinKP.TwistSelmer

section Exponents

variable {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

/-- An element of `K` of even `v`-adic exponent has even valuation in `K_v`. -/
theorem adic_evenVal_of_exp (x : K) (m : ℤ) (hm : Even m)
    (h : v.valuation K x = WithZero.exp m) :
    EvenVal Valued.v (algebraMap K (v.adicCompletion K) x) := by
  obtain ⟨ϖ, hϖ⟩ := v.valuation_exists_uniformizer K
  obtain ⟨k, rfl⟩ := hm
  refine ⟨algebraMap K _ (ϖ ^ (-k)), ?_⟩
  rw [adic_val_coe, adic_val_coe, h, map_zpow₀, hϖ, ← WithZero.exp_zsmul, sq,
    ← WithZero.exp_add]
  congr 1
  simp only [smul_eq_mul]
  ring

/-- An element of `K_v` of odd exponent does not have even valuation. -/
theorem adic_not_evenVal_of_exp_odd (y : v.adicCompletion K) (m : ℤ) (hm : Odd m)
    (h : Valued.v y = WithZero.exp m) : ¬ EvenVal Valued.v y := by
  rintro ⟨s, hs⟩
  rw [h] at hs
  have hs0 : Valued.v s ≠ 0 := by
    intro h0
    rw [h0] at hs
    simp at hs
  rw [← WithZero.exp_log hs0, ← WithZero.exp_nsmul, WithZero.exp_inj] at hs
  exact (Int.not_even_iff_odd.2 hm) ⟨_, by rw [hs, two_nsmul]⟩

end Exponents

section Lemma37

open Classical in
/-- **Zywina, Lemma 3.7** (Hilbert-reciprocity form). Let `π, x ∈ Kˣ` and distinct primes `p, q`
not above `2`, and a finite set `E` of primes avoiding `p, q`, with
* `π` a square at every infinite place;
* at `p`: `v_p(π)` odd, `x` a unit; at `q`: `π` a unit, `v_q(x)` odd;
* at `v ∈ E`: `π` a square in `K_v`, or (`v ∤ 2`, `π` a unit, `v(x)` odd);
* at every other `v`: `π` a square in `K_v`, or (`v ∤ 2`, `π` a unit, `v(x)` even);
* the sign condition: `x` is a square in `K_p` iff the number of `v ∈ E` with `π ∉ K_v^{×2}` is odd.
Then `π` is not a square in `K_q`.

Zywina's dictionary: `π = π₁`, `p = (π₁)`, `x = (a - b)π₁`, `q = q₃`,
`E = (S₁ ∪ S₂ ∪ S₃) \ {(π₁)}` (at `S₀ ∪ S₁ ∪ S_∞` `π₁` is a square, Lemma 3.2; at `S₂ \ {(π₁)}`
`v(x) = -1`, at `S₃` `v(x) = 1`). The count `#{v ∈ E : π₁ ∉ K_v^{×2}}` does not depend on `(a, b)`,
so the sign condition is Zywina's choice of `η ∈ {±1}`: the region `U_{(π₁)}` asks
`(a - b)π₁ ∈ K_{(π₁)}^{×2}` exactly when that count is odd (`η = +1`). -/
theorem zywina_lemma37 (hQR : QuadraticReciprocityK) {K : Type} [Field K] [NumberField K]
    (π x : K) (hπ : π ≠ 0) (hx : x ≠ 0) (p q : HeightOneSpectrum (𝓞 K)) (hpq : p ≠ q)
    (E : Finset (HeightOneSpectrum (𝓞 K))) (hpE : p ∉ E) (hqE : q ∉ E)
    (hinf : ∀ w : InfinitePlace K, IsInfSq w π)
    (hp2 : (2 : 𝓞 K) ∉ p.asIdeal) (hpπ : ∃ m : ℤ, Odd m ∧ p.valuation K π = WithZero.exp m)
    (hpx : p.valuation K x = 1)
    (hq2 : (2 : 𝓞 K) ∉ q.asIdeal) (hqπ : q.valuation K π = 1)
    (hqx : ∃ m : ℤ, Odd m ∧ q.valuation K x = WithZero.exp m)
    (hE : ∀ v ∈ E, IsLocSq v π ∨ ((2 : 𝓞 K) ∉ v.asIdeal ∧ v.valuation K π = 1 ∧
      ∃ m : ℤ, Odd m ∧ v.valuation K x = WithZero.exp m))
    (hgen : ∀ v, v ∉ E → v ≠ p → v ≠ q → IsLocSq v π ∨ ((2 : 𝓞 K) ∉ v.asIdeal ∧
      v.valuation K π = 1 ∧ ∃ m : ℤ, Even m ∧ v.valuation K x = WithZero.exp m))
    (hη : IsLocSq p x ↔ Odd (E.filter (fun v => ¬ IsLocSq v π)).card) :
    ¬ IsLocSq q π := by
  classical
  intro hqsq
  obtain ⟨Sf, Si, hSf, hSi, hev⟩ := hQR K π x hπ hx
  have hSi0 : Si = ∅ := Finset.eq_empty_of_forall_notMem fun w hw =>
    (hSi w).1 hw (hilbertSolvable_of_isSquare_left (hinf w))
  have hx0 : ∀ v : HeightOneSpectrum (𝓞 K), algebraMap K (v.adicCompletion K) x ≠ 0 :=
    fun v => (_root_.map_ne_zero _).2 hx
  have hloc : ∀ v, v ∈ Sf ↔ (v ∈ E ∧ ¬ IsLocSq v π) ∨ (v = p ∧ ¬ IsLocSq p x) := by
    intro v
    rw [hSf]
    by_cases hvp : v = p
    · subst hvp
      obtain ⟨m, hm, hvm⟩ := hpπ
      have : HilbertSolvable (v.adicCompletion K) (algebraMap K _ π) (algebraMap K _ x) ↔
          IsLocSq v x := by
        rw [hilbertSolvable_comm]
        exact adic_hilbertSolvable_unit_odd_iff v hp2 (by rw [adic_val_coe, hpx])
          (adic_not_evenVal_of_exp_odd v _ m hm (by rw [adic_val_coe, hvm]))
      rw [this]
      simp [hpE]
    by_cases hvq : v = q
    · subst hvq
      obtain ⟨m, hm, hvm⟩ := hqx
      have : HilbertSolvable (v.adicCompletion K) (algebraMap K _ π) (algebraMap K _ x) ↔
          IsLocSq v π :=
        adic_hilbertSolvable_unit_odd_iff v hq2 (by rw [adic_val_coe, hqπ])
          (adic_not_evenVal_of_exp_odd v _ m hm (by rw [adic_val_coe, hvm]))
      rw [this]
      simp [hqE, hvp, hqsq]
    by_cases hvE : v ∈ E
    · rcases hE v hvE with hsq | ⟨h2, hπ1, m, hm, hxm⟩
      · have : HilbertSolvable (v.adicCompletion K) (algebraMap K _ π) (algebraMap K _ x) :=
          hilbertSolvable_of_isSquare_left hsq
        simp [this, hsq, hvp]
      · have : HilbertSolvable (v.adicCompletion K) (algebraMap K _ π) (algebraMap K _ x) ↔
            IsLocSq v π :=
          adic_hilbertSolvable_unit_odd_iff v h2 (by rw [adic_val_coe, hπ1])
            (adic_not_evenVal_of_exp_odd v _ m hm (by rw [adic_val_coe, hxm]))
        rw [this]
        simp [hvE, hvp]
    · rcases hgen v hvE hvp hvq with hsq | ⟨h2, hπ1, m, hm, hxm⟩
      · have : HilbertSolvable (v.adicCompletion K) (algebraMap K _ π) (algebraMap K _ x) :=
          hilbertSolvable_of_isSquare_left hsq
        simp [this, hvE, hvp]
      · have : HilbertSolvable (v.adicCompletion K) (algebraMap K _ π) (algebraMap K _ x) :=
          adic_hilbertSolvable_unit_even v h2 (by rw [adic_val_coe, hπ1]) (hx0 v)
            (adic_evenVal_of_exp v x m hm hxm)
        simp [this, hvE, hvp]
  rw [hSi0, Finset.card_empty, add_zero] at hev
  by_cases hpx' : IsLocSq p x
  · have hS : Sf = E.filter (fun v => ¬ IsLocSq v π) := by
      ext v
      rw [hloc, Finset.mem_filter]
      constructor
      · rintro (h | ⟨-, h⟩)
        · exact h
        · exact absurd hpx' h
      · exact Or.inl
    rw [hS] at hev
    exact (Nat.not_even_iff_odd.2 (hη.1 hpx')) hev
  · have hS : Sf = insert p (E.filter (fun v => ¬ IsLocSq v π)) := by
      ext v
      rw [hloc, Finset.mem_insert, Finset.mem_filter]
      constructor
      · rintro (h | ⟨h, -⟩)
        · exact Or.inr h
        · exact Or.inl h
      · rintro (h | h)
        · exact Or.inr ⟨h, hpx'⟩
        · exact Or.inl h
    have hpF : p ∉ E.filter (fun v => ¬ IsLocSq v π) := fun h => hpE (Finset.mem_filter.1 h).1
    rw [hS, Finset.card_insert_of_notMem hpF] at hev
    have heven : Even (E.filter (fun v => ¬ IsLocSq v π)).card :=
      Nat.not_odd_iff_even.1 (fun h => hpx' (hη.2 h))
    exact Nat.not_even_iff_odd.2 heven.add_one hev

/-- **Lane 9's `hP` from Lemma 3.7**: with `P = [π₁]`, every Selmer class locally trivial at `q₃`
(Lemma 2.2(ii)) and `π₁ ∉ K_{q₃}^{×2}` (`zywina_lemma37`), `P ∈ Sel → P = 1`. -/
theorem hP_of_lemma37 {K : Type} [Field K] [NumberField K] (π : Kˣ) (q : HeightOneSpectrum (𝓞 K))
    (h37 : ¬ IsLocSq q (π : K)) (Sel : Subgroup (Units.modPow K 2))
    (hSel₃ : ∀ σ ∈ Sel, locRes q σ = 1) :
    (QuotientGroup.mk π : Units.modPow K 2) ∈ Sel → (QuotientGroup.mk π : Units.modPow K 2) = 1 :=
  hP_of_q₃ Sel _ q hSel₃ (by rw [Ne, locRes_mk_eq_one_iff]; exact h37)

end Lemma37

end ManinKP.ZywinaKill

namespace ManinKP.ZywinaKill

open ManinKP.ZywinaSelmer ManinKP.ZywinaPhiHat

/-- **Zywina, Lemma 3.10 for lane 10's `selPhi`, with Zywina's exact `S₃`**: lane 9's
`card_selPhi_eq_two_of_data` with `P = [π₁]`, `hkill` from Lemma 3.4 (`hkill_of_lemma34`) and `hP`
from Lemma 3.7 (`hP_of_lemma37`). Inputs: `hV` is the conclusion of `zywina_lemma34` for
`V = V_d`; `hSelV`: Selmer classes in `K(T,2)` lie in `V_d`; `hSel₃`: Selmer classes are locally
trivial on `S₃` (Lemma 3.6); `hSelq₃`: and at `q₃` (Lemma 2.2(ii)); `h37`: `zywina_lemma37`. -/
theorem card_selPhi_eq_two_zywina {K : Type} [Field K] [NumberField K] (a b d : K)
    (T : Set (HeightOneSpectrum (𝓞 K))) (q₁ q₂ q₃ p₀ : HeightOneSpectrum (𝓞 K))
    (hq₁ : q₁ ∉ T) (hq₂ : q₂ ∉ T) (A g : Units.modPow K 2) (π : Kˣ)
    (S₃ : Finset (HeightOneSpectrum (𝓞 K))) (V : Subgroup (Units.modPow K 2))
    (hSel : selPhi (zA a b d) (zB a b d) ≤
      selmerGroup (R := 𝓞 K) (K := K) (S := T ∪ {q₁, q₂}) (n := 2))
    (hA : A ∈ selmerGroup (R := 𝓞 K) (K := K) (S := T ∪ {q₁, q₂}) (n := 2))
    (hA₁ : q₁.valuationOfNeZeroMod 2 A = Multiplicative.ofAdd 1)
    (hA₂ : q₂.valuationOfNeZeroMod 2 A = 1)
    (hg : g ∈ selPhi (zA a b d) (zB a b d))
    (hg₂ : q₂.valuationOfNeZeroMod 2 g = Multiplicative.ofAdd 1)
    (hT₀ : ∀ τ ∈ selmerGroup (R := 𝓞 K) (K := K) (S := T) (n := 2), locRes p₀ τ = 1)
    (hA₀ : locRes p₀ A ≠ 1) (hSel₀ : ∀ σ ∈ selPhi (zA a b d) (zB a b d), locRes p₀ σ = 1)
    (hV : ∀ τ ∈ V, (∀ p ∈ S₃, locRes p τ = 1) → τ = 1 ∨ τ = QuotientGroup.mk π)
    (hSelV : ∀ τ ∈ selmerGroup (R := 𝓞 K) (K := K) (S := T) (n := 2),
      τ ∈ selPhi (zA a b d) (zB a b d) → τ ∈ V)
    (hSel₃ : ∀ σ ∈ selPhi (zA a b d) (zB a b d), ∀ p ∈ S₃, locRes p σ = 1)
    (hSelq₃ : ∀ σ ∈ selPhi (zA a b d) (zB a b d), locRes q₃ σ = 1)
    (h37 : ¬ IsLocSq q₃ (π : K)) (hg1 : g ≠ 1) :
    Nat.card (selPhi (zA a b d) (zB a b d)) = 2 :=
  card_selPhi_eq_two_of_data a b d T q₁ q₂ p₀ hq₁ hq₂ A g (QuotientGroup.mk π) hSel hA hA₁ hA₂
    hg hg₂ hT₀ hA₀ hSel₀ (hkill_of_lemma34 T _ V _ S₃ hV hSelV hSel₃)
    (hP_of_lemma37 π q₃ h37 _ hSelq₃) hg1

end ManinKP.ZywinaKill

