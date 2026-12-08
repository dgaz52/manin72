module

public import Mathproof.Manin72Full.ZywinaRegionsGood

@[expose] public section

/-! # Lane 15: dyadic Hensel and finiteness of local square classes (Zywina Lemma 3.1, part 1)

Zywina, arXiv 2505.16960, proof of Lemma 3.1 ("key topological observation").

* `isSquare_of_val_sub_one_lt_four` : complete valued field, archimedean value group:
  `v (t - 1) < v 4 → IsSquare t` (Newton iteration from 1; adapts lane 12's odd-place proof).
* `adicCompletion_isSquare_of_close` : the same in `K_v` for EVERY finite place, dyadic included.
* `HenselFour L`, `sqClass_eq_of_close`, `ball_mem_nhds`, `sqClass_eventually_eq` : squares are open.
* `finite_sqCl` : `Finite (SqCl (v.adicCompletion K))` at every finite place.
-/

namespace ManinKP.ZywinaDyadic

open Filter Topology ManinKP.TauHilbert

section Newton

variable {L : Type*} [Field L] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
  [hv : Valued L Γ₀]

lemma val_two_le_one : Valued.v (2 : L) ≤ 1 := by
  rw [show (2 : L) = 1 + 1 by norm_num]
  exact (Valuation.map_add _ _ _).trans (by simp)

lemma val_four_eq : Valued.v (4 : L) = Valued.v (2 : L) * Valued.v (2 : L) := by
  rw [← map_mul]; norm_num

lemma val_four_le_one : Valued.v (4 : L) ≤ 1 := by
  rw [val_four_eq]; exact mul_le_one' val_two_le_one val_two_le_one

lemma four_ne_zero_of_lt {t : L} (ht : Valued.v (t - 1) < Valued.v (4 : L)) : (4 : L) ≠ 0 := by
  intro h; rw [h, map_zero] at ht; exact absurd ht (not_lt_zero')

lemma two_ne_zero_of_lt {t : L} (ht : Valued.v (t - 1) < Valued.v (4 : L)) : (2 : L) ≠ 0 := by
  intro h; apply four_ne_zero_of_lt ht
  rw [show (4 : L) = 2 * 2 by norm_num, h, zero_mul]

lemma ratio_lt_one {t : L} (ht : Valued.v (t - 1) < Valued.v (4 : L)) :
    Valued.v ((t - 1) / 4) < 1 := by
  have h4 := four_ne_zero_of_lt ht
  rw [map_div₀]
  exact (div_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 h4))).2 ht

/-- Dyadic Newton invariant: with `c = (t - 1)/4`, `v (xₙ) = 1` and `v ((xₙ² - t)/4) ≤ v(c)^(n+1)`. -/
lemma newton4_invariant {t : L} (ht : Valued.v (t - 1) < Valued.v (4 : L)) (n : ℕ) :
    Valued.v (newtonSqrt t n) = 1 ∧
      Valued.v ((newtonSqrt t n ^ 2 - t) / 4) ≤ Valued.v ((t - 1) / 4) ^ (n + 1) := by
  have h4 := four_ne_zero_of_lt ht
  have h2 := two_ne_zero_of_lt ht
  have hc := ratio_lt_one ht
  induction n with
  | zero =>
    refine ⟨by simp [newtonSqrt], ?_⟩
    simp only [newtonSqrt, one_pow, zero_add, pow_one]
    rw [show (1 - t) / 4 = -((t - 1) / 4) by ring, Valuation.map_neg]
  | succ n ih =>
    obtain ⟨hy, he⟩ := ih
    set y := newtonSqrt t n with hy_def
    have hy0 : y ≠ 0 := by intro h; rw [h, map_zero] at hy; exact zero_ne_one hy
    have hc1 : Valued.v ((t - 1) / 4) ^ (n + 1) ≤ Valued.v ((t - 1) / 4) := by
      calc Valued.v ((t - 1) / 4) ^ (n + 1) ≤ Valued.v ((t - 1) / 4) ^ 1 :=
            pow_le_pow_right_of_le_one' hc.le (by omega)
        _ = _ := pow_one _
    have hes : Valued.v ((y ^ 2 - t) / 4) < 1 := lt_of_le_of_lt (he.trans hc1) hc
    have hstep : newtonSqrt t (n + 1) - y = 2 * (-((y ^ 2 - t) / 4) / y) := by
      simp only [newtonSqrt, ← hy_def]; field_simp; ring
    have hstepv : Valued.v (newtonSqrt t (n + 1) - y) ≤ Valued.v ((y ^ 2 - t) / 4) := by
      rw [hstep, map_mul, map_div₀, Valuation.map_neg, hy, div_one]
      calc Valued.v (2 : L) * Valued.v ((y ^ 2 - t) / 4) ≤ 1 * Valued.v ((y ^ 2 - t) / 4) :=
            mul_le_mul_left val_two_le_one _
        _ = _ := one_mul _
    refine ⟨?_, ?_⟩
    · have : newtonSqrt t (n + 1) = y + (newtonSqrt t (n + 1) - y) := by ring
      rw [this, Valuation.map_add_eq_of_lt_left, hy]
      rw [hy]; exact lt_of_le_of_lt hstepv hes
    · have hid : (newtonSqrt t (n + 1) ^ 2 - t) / 4 = ((y ^ 2 - t) / 4) ^ 2 / y ^ 2 := by
        simp only [newtonSqrt, ← hy_def]; field_simp; ring
      rw [hid, map_div₀, map_pow, map_pow, hy, one_pow, div_one, pow_succ _ (n + 1), sq]
      exact mul_le_mul' he (he.trans hc1)

lemma newton4_step {t : L} (ht : Valued.v (t - 1) < Valued.v (4 : L)) (n : ℕ) :
    Valued.v (newtonSqrt t (n + 1) - newtonSqrt t n) ≤ Valued.v ((t - 1) / 4) ^ (n + 1) := by
  obtain ⟨hy, he⟩ := newton4_invariant ht n
  have hy0 : newtonSqrt t n ≠ 0 := by intro h; rw [h, map_zero] at hy; exact zero_ne_one hy
  have h4 := four_ne_zero_of_lt ht
  have h2 := two_ne_zero_of_lt ht
  have hstep : newtonSqrt t (n + 1) - newtonSqrt t n =
      2 * (-((newtonSqrt t n ^ 2 - t) / 4) / newtonSqrt t n) := by
    simp only [newtonSqrt]; field_simp; ring
  rw [hstep, map_mul, map_div₀, Valuation.map_neg, hy, div_one]
  calc Valued.v (2 : L) * Valued.v ((newtonSqrt t n ^ 2 - t) / 4)
      ≤ 1 * Valued.v ((newtonSqrt t n ^ 2 - t) / 4) := mul_le_mul_left val_two_le_one _
    _ ≤ _ := by rw [one_mul]; exact he

lemma newton4_telescope {t : L} (ht : Valued.v (t - 1) < Valued.v (4 : L))
    (N k : ℕ) : Valued.v (newtonSqrt t (N + k) - newtonSqrt t N) ≤
      Valued.v ((t - 1) / 4) ^ (N + 1) := by
  have hc := ratio_lt_one ht
  induction k with
  | zero => simp
  | succ k ih =>
    have hmono : Valued.v ((t - 1) / 4) ^ (N + k + 1) ≤ Valued.v ((t - 1) / 4) ^ (N + 1) :=
      pow_le_pow_right_of_le_one' hc.le (by omega)
    have : newtonSqrt t (N + (k + 1)) - newtonSqrt t N =
        (newtonSqrt t (N + k + 1) - newtonSqrt t (N + k)) +
          (newtonSqrt t (N + k) - newtonSqrt t N) := by
      rw [← add_assoc]; ring
    rw [this]
    exact (Valuation.map_add _ _ _).trans
      (max_le ((newton4_step ht (N + k)).trans hmono) ih)

lemma newton4_close {t : L} (ht : Valued.v (t - 1) < Valued.v (4 : L))
    {N m n : ℕ} (hm : N ≤ m) (hn : N ≤ n) :
    Valued.v (newtonSqrt t n - newtonSqrt t m) ≤ Valued.v ((t - 1) / 4) ^ (N + 1) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hn
  have : newtonSqrt t (N + b) - newtonSqrt t (N + a) =
      (newtonSqrt t (N + b) - newtonSqrt t N) - (newtonSqrt t (N + a) - newtonSqrt t N) := by ring
  rw [this]
  exact (Valuation.map_sub _ _ _).trans
    (max_le (newton4_telescope ht N b) (newton4_telescope ht N a))

variable [MulArchimedean Γ₀]

lemma newton4_cauchy {t : L} (ht : Valued.v (t - 1) < Valued.v (4 : L)) :
    CauchySeq (newtonSqrt t) := by
  rw [(Valued.hasBasis_uniformity L Γ₀).cauchySeq_iff]
  intro γ _
  obtain ⟨N, hN⟩ := (eventually_pow_small (ratio_lt_one ht) γ).exists_forall_of_atTop
  refine ⟨N, fun m hm n hn => ?_⟩
  refine restrict_lt_of_le ?_ (hN (N + 1) (by omega))
  rw [map_pow]
  exact newton4_close ht hm hn

lemma newton4_sq_tendsto {t : L} (ht : Valued.v (t - 1) < Valued.v (4 : L)) :
    Tendsto (fun n => newtonSqrt t n ^ 2) atTop (𝓝 t) := by
  have h4 := four_ne_zero_of_lt ht
  have hc := ratio_lt_one ht
  have h0 : Tendsto (fun n => (newtonSqrt t n ^ 2 - t) / 4) atTop (𝓝 0) := by
    rw [(Valued.hasBasis_nhds_zero L Γ₀).tendsto_right_iff]
    intro γ _
    filter_upwards [eventually_pow_small hc γ] with n hn
    refine restrict_lt_of_le ?_ hn
    refine (newton4_invariant ht n).2.trans ?_
    rw [map_pow]
    exact pow_le_pow_right_of_le_one' hc.le (Nat.le_succ n)
  have h1 := (h0.const_mul 4).add_const t
  simp only [mul_zero, zero_add] at h1
  refine h1.congr fun n => ?_
  field_simp; ring

/-- **Dyadic Hensel for square roots.** In a complete valued field with archimedean value group,
every `t` with `v (t - 1) < v 4` is a square. (No assumption on `v 2`: at a dyadic place
`v 4 < 1` and this is the sharp form of the classical criterion `t ∈ 1 + 4𝔪 ⇒ t ∈ □`.) -/
theorem isSquare_of_val_sub_one_lt_four [CompleteSpace L] [T2Space L] {t : L}
    (ht : Valued.v (t - 1) < Valued.v (4 : L)) : IsSquare t := by
  obtain ⟨s, hs⟩ := cauchySeq_tendsto_of_complete (newton4_cauchy ht)
  have h1 : Tendsto (fun n => newtonSqrt t n ^ 2) atTop (𝓝 (s ^ 2)) := hs.pow 2
  have := tendsto_nhds_unique h1 (newton4_sq_tendsto ht)
  exact ⟨s, by rw [← this, sq]⟩

end Newton

section NumberField

open IsDedekindDomain NumberField

variable {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

/-- **Dyadic Hensel in `K_v`, every finite place `v` (including `v ∣ 2`).** -/
theorem adicCompletion_isSquare_of_close (t : v.adicCompletion K)
    (ht : Valued.v (t - 1) < Valued.v (4 : v.adicCompletion K)) : IsSquare t :=
  isSquare_of_val_sub_one_lt_four ht

end NumberField

end ManinKP.ZywinaDyadic

namespace ManinKP.ZywinaDyadic

open Filter Topology ManinKP.ZywinaPhiHat ManinKP.ZywinaRegions

section Close

variable {L : Type*} [Field L] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
  [hv : Valued L Γ₀]

variable (L) in
/-- `1 + 4𝔪 ⊆ L^{×2}`: the conclusion of dyadic Hensel (`isSquare_of_val_sub_one_lt_four`). -/
def HenselFour : Prop := ∀ t : L, Valued.v (t - 1) < Valued.v (4 : L) → IsSquare t

lemma ne_zero_of_close {x y : L} (hx : x ≠ 0)
    (h : Valued.v (y - x) < Valued.v (4 : L) * Valued.v x) : y ≠ 0 := by
  rintro rfl
  rw [zero_sub, Valuation.map_neg] at h
  have : Valued.v (4 : L) * Valued.v x ≤ Valued.v x := by
    calc Valued.v (4 : L) * Valued.v x ≤ 1 * Valued.v x := mul_le_mul_left val_four_le_one _
      _ = _ := one_mul _
  exact absurd (lt_of_lt_of_le h this) (lt_irrefl _)

lemma isSquare_mul_of_close (hsq : HenselFour L) {x y : L} (hx : x ≠ 0)
    (h : Valued.v (y - x) < Valued.v (4 : L) * Valued.v x) : IsSquare (y * x) := by
  have hvx : 0 < Valued.v x := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx)
  have ht : Valued.v (y / x - 1) < Valued.v (4 : L) := by
    rw [show y / x - 1 = (y - x) / x by field_simp, map_div₀, div_lt_iff₀ hvx]
    exact h
  obtain ⟨s, hs⟩ := hsq _ ht
  exact ⟨s * x, by rw [show y * x = (y / x) * x ^ 2 by field_simp, hs]; ring⟩

lemma sqClass_eq_of_close (hsq : HenselFour L) {x y : L} (hx : x ≠ 0)
    (h : Valued.v (y - x) < Valued.v (4 : L) * Valued.v x) : sqClass y = sqClass x :=
  (sqClass_eq_iff (ne_zero_of_close hx h) hx).2 (isSquare_mul_of_close hsq hx h)

/-- Valuation balls of nonzero radius `v c` are neighbourhoods. -/
lemma ball_mem_nhds (x c : L) (hc : c ≠ 0) : {y | Valued.v (y - x) < Valued.v c} ∈ 𝓝 x := by
  have hc' : hv.v.restrict c ≠ 0 := by
    rw [Ne, Valuation.restrict_eq_zero_iff]; exact (Valuation.ne_zero_iff _).2 hc
  refine Valued.mem_nhds.2 ⟨Units.mk0 _ hc', fun y hy => ?_⟩
  simp only [Set.mem_setOf_eq, Units.val_mk0] at hy ⊢
  exact (Valuation.restrict_lt_iff _).1 hy

/-- Square classes are locally constant on `L^×`. -/
lemma sqClass_eventually_eq (hsq : HenselFour L) (h4 : (4 : L) ≠ 0) {x : L} (hx : x ≠ 0) :
    ∀ᶠ y in 𝓝 x, sqClass y = sqClass x := by
  filter_upwards [ball_mem_nhds x (4 * x) (mul_ne_zero h4 hx)] with y hy
  rw [map_mul] at hy
  exact sqClass_eq_of_close hsq hx hy

end Close

end ManinKP.ZywinaDyadic

namespace ManinKP.ZywinaDyadic

open Filter Topology ManinKP.ZywinaPhiHat ManinKP.ZywinaRegions
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField

section Finite

variable {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

theorem henselFour_adic : HenselFour (v.adicCompletion K) :=
  fun t ht => adicCompletion_isSquare_of_close v t ht

theorem four_ne_zero_adic : (4 : v.adicCompletion K) ≠ 0 := by
  have : ((4 : K) : v.adicCompletion K) = 4 := by
    rw [← map_ofNat (algebraMap K (v.adicCompletion K)) 4]; rfl
  rw [← map_ofNat (algebraMap K (v.adicCompletion K)) 4]
  exact (map_ne_zero _).2 (by norm_num)

/-- Every unit of `O_v` is `4𝔪`-close to a global integer. -/
theorem exists_int_close_four (w : v.adicCompletion K) (hw : Valued.v w ≤ 1) :
    ∃ a : 𝓞 K, Valued.v (algebraMap (𝓞 K) (v.adicCompletion K) a - w) <
      Valued.v (4 : v.adicCompletion K) := by
  have h4 := four_ne_zero_adic v
  have hcl : w ∈ closure (Set.range (algebraMap K (v.adicCompletion K))) := by
    rw [(denseRange_algebraMap K v).closure_range]; trivial
  obtain ⟨_, hk, ⟨k, rfl⟩⟩ :=
    mem_closure_iff_nhds.1 hcl _ (ball_mem_nhds w 4 h4)
  simp only [Set.mem_setOf_eq] at hk
  have hk1 : v.valuation K k ≤ 1 := by
    rw [← val_algebraMap]
    have : algebraMap K (v.adicCompletion K) k = w + (algebraMap K _ k - w) := by ring
    rw [this]
    exact (Valuation.map_add _ _ _).trans (max_le hw (hk.le.trans val_four_le_one))
  have h4K : v.valuation K 4 ≠ 0 := by
    rw [Ne, Valuation.zero_iff]; norm_num
  obtain ⟨a, ha⟩ := exists_valuation_sub_lt_of_integer (R := 𝓞 K) v hk1 (Units.mk0 _ h4K)
  refine ⟨a, ?_⟩
  have e : algebraMap (𝓞 K) (v.adicCompletion K) a - w =
      algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K a - k) +
        (algebraMap K _ k - w) := by
    rw [map_sub, ← IsScalarTower.algebraMap_apply]; ring
  have hv4 : Valued.v (4 : v.adicCompletion K) = v.valuation K 4 := by
    rw [← val_algebraMap]; congr 1; exact (map_ofNat (algebraMap K (v.adicCompletion K)) 4).symm
  rw [e]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ hk)
  rw [val_algebraMap, hv4]
  simpa using ha

/-- **`K_v^×/K_v^×²` is finite at every finite place** (dyadic included). -/
theorem finite_sqCl : Finite (SqCl (v.adicCompletion K)) := by
  classical
  set F := v.adicCompletion K
  have hsq := henselFour_adic v
  have h4 := four_ne_zero_adic v
  obtain ⟨π₀, hπ₀⟩ := v.valuation_exists_uniformizer' K
  have hπ0 : (π₀ : 𝓞 K) ≠ 0 := by
    rintro rfl; simp at hπ₀; exact WithZero.exp_ne_zero hπ₀.symm
  set ι := algebraMap (𝓞 K) F
  have hιπ : Valued.v (ι π₀) = WithZero.exp (-1) := by
    rw [IsScalarTower.algebraMap_apply (𝓞 K) K F, val_algebraMap]; exact hπ₀
  set π : F := ι π₀
  have hπF : π ≠ 0 := fun h => by rw [h, map_zero] at hιπ; exact WithZero.zero_ne_coe hιπ
  set J : Ideal (𝓞 K) := Ideal.span {4 * π₀}
  have hJ : J ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact mul_ne_zero (by norm_num) hπ0
  haveI : Finite (𝓞 K ⧸ J) := Ideal.finiteQuotientOfFreeOfNeBot J hJ
  -- elements of `J` are `4𝔪`-small
  have hsmall : ∀ z ∈ J, Valued.v (ι z) < Valued.v (4 : F) := by
    intro z hz
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hz
    have e4 : ι (c * (4 * π₀)) = ι c * (4 * π) := by rw [map_mul, map_mul, map_ofNat]
    rw [e4, map_mul, map_mul, hιπ]
    have hc : Valued.v (ι c) ≤ 1 := by
      rw [val_algebraMap_int]; exact v.intValuation_le_one c
    have h4v : 0 < Valued.v (4 : F) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 h4)
    calc Valued.v (ι c) * (Valued.v (4 : F) * WithZero.exp (-1))
        ≤ 1 * (Valued.v (4 : F) * WithZero.exp (-1)) := mul_le_mul_left hc _
      _ = Valued.v (4 : F) * WithZero.exp (-1) := one_mul _
      _ < Valued.v (4 : F) * 1 := by
          refine mul_lt_mul_of_pos_left ?_ h4v
          rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
      _ = Valued.v (4 : F) := mul_one _
  let g : (𝓞 K ⧸ J) × Bool → SqCl F := fun qb =>
    sqClass (ι (Quotient.out qb.1) * (if qb.2 then π else 1))
  refine Finite.of_surjective g ?_
  intro c
  obtain ⟨x, hx, rfl⟩ := sqClass_surjective c
  have hvx : Valued.v x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  set k : ℤ := WithZero.log (Valued.v x)
  have hk : Valued.v x = WithZero.exp k := (WithZero.exp_log hvx).symm
  obtain ⟨u, hu⟩ : ∃ u : F, u = x * π ^ k := ⟨_, rfl⟩
  have hu1 : Valued.v u = 1 := by
    rw [hu, map_mul, map_zpow₀, hιπ, hk, ← WithZero.exp_zsmul, ← WithZero.exp_add]
    rw [← WithZero.exp_zero]; congr 1; simp
  have hu0 : u ≠ 0 := fun h => by rw [h, map_zero] at hu1; exact zero_ne_one hu1
  obtain ⟨a, ha⟩ := exists_int_close_four v u hu1.le
  set q : 𝓞 K ⧸ J := Ideal.Quotient.mk J a
  have hqa : Quotient.out q - a ∈ J := by
    rw [← Ideal.Quotient.eq]
    exact Quotient.out_eq q
  have hclose : Valued.v (ι (Quotient.out q) - u) < Valued.v (4 : F) * Valued.v u := by
    rw [hu1, mul_one]
    have : ι (Quotient.out q) - u = ι (Quotient.out q - a) + (ι a - u) := by
      rw [map_sub]; ring
    rw [this]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (hsmall _ hqa) ha)
  have hq0 := ne_zero_of_close hu0 hclose
  have hcls : sqClass (ι (Quotient.out q)) = sqClass u := sqClass_eq_of_close hsq hu0 hclose
  have hxu : x = u * π ^ (-k) := by
    rw [hu, mul_assoc, ← zpow_add₀ hπF, add_neg_cancel, zpow_zero, mul_one]
  have hev : ∀ (y : F) (n : ℤ), y ≠ 0 → sqClass (y * π ^ (2 * n)) = sqClass y := by
    intro y n hy
    rw [mul_comm (2 : ℤ) n, zpow_mul, zpow_two, ← sq]
    exact sqClass_mul_sq hy (zpow_ne_zero _ hπF)
  obtain ⟨m, hm | hm⟩ := Int.even_or_odd' k
  · refine ⟨(q, false), ?_⟩
    simp only [g, Bool.false_eq_true, ↓reduceIte, mul_one]
    rw [hcls, hxu, hm, show -(2 * m) = 2 * (-m) by ring, hev u _ hu0]
  · refine ⟨(q, true), ?_⟩
    simp only [g, ↓reduceIte]
    rw [sqClass_mul hq0 hπF, hcls, ← sqClass_mul hu0 hπF, hxu, hm,
      show -(2 * m + 1) = 1 + 2 * (-m - 1) by ring, zpow_add₀ hπF, zpow_one, ← mul_assoc,
      hev _ _ (mul_ne_zero hu0 hπF)]

end Finite

end ManinKP.ZywinaDyadic

