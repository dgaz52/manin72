module

public import Mathproof.Manin72Full.ZywinaRegionsDyadicGlobal
public import Mathproof.Manin72Full.ZywinaAssembly
public import Mathproof.Manin72Full.ZywinaSelmer

@[expose] public section

/-!
# Lane 18: local regions of Zywina section 3.2 and global adic balls

* `exists_global_ball`: a neighbourhood of a local centre in `K_v^2` contains every global pair
  lying in small enough adic balls (`InAdicBall`) around suitable global centres.
* `setS2`, `setEta`, `setS3`, `setNsq`, `setSq`: Zywina conditions at `S2`, at `(pi_1)`, at `S3`,
  at `p0`, and Lemma 3.1(d) at `S0`; each is a neighbourhood of any of its points, and has a point
  (`exists_centreS2`, `exists_centreS3`, `centre13_spec`).
* Global helpers: `vmod_eq_one`, `vmod_eq_ofAdd_one`, `val_generator`, `val_generator_ne`,
  `isUnit_two_integer`.
-/

open IsDedekindDomain NumberField Topology Filter
namespace ManinKP.ZywinaRegion
variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

set_option synthInstance.maxHeartbeats 400000 in
instance contSubAdic : ContinuousSub (v.adicCompletion K) := inferInstance

theorem exists_ball_subset {x : v.adicCompletion K} {t : Set (v.adicCompletion K)} (ht : t ∈ 𝓝 x) :
    ∃ N : ℕ, ∀ y, Valued.v (y - x) ≤ WithZero.exp (-(N : ℤ)) → y ∈ t := by
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds.1 ht
  obtain ⟨c, hc⟩ := MonoidWithZeroHom.ValueGroup₀.restrict₀_surjective _ γ.1
  have hc0 : Valued.v c ≠ 0 := by
    intro h
    have : γ.1 = 0 := by rw [← hc]; exact (MonoidWithZeroHom.ValueGroup₀.restrict₀_eq_zero_iff).2 h
    exact γ.ne_zero this
  obtain ⟨g, hg⟩ := WithZero.ne_zero_iff_exists.mp hc0
  refine ⟨(1 - Multiplicative.toAdd g).toNat, fun y hy => hγ ?_⟩
  show Valued.v.restrict (y - x) < γ.1
  rw [← hc]
  have : Valued.v (y - x) < Valued.v c := by
    refine lt_of_le_of_lt hy ?_
    rw [← hg, show (g : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd g) from rfl,
      WithZero.exp_lt_exp]
    omega
  exact (Valuation.restrict_lt_iff (y := c) _).2 this


theorem exists_close_global (x : v.adicCompletion K) (N : ℕ) :
    ∃ a₀ : K, Valued.v (algebraMap K (v.adicCompletion K) a₀ - x) ≤ WithZero.exp (-(N : ℤ)) := by
  have hc : (ManinKP.ZywinaDyadic.unif v) ^ N ≠ 0 := pow_ne_zero _ (ManinKP.ZywinaDyadic.unif_ne_zero v)
  obtain ⟨_, hy, ⟨a₀, rfl⟩⟩ := mem_closure_iff_nhds.1
    ((HeightOneSpectrum.denseRange_algebraMap K v) x) _
    (ManinKP.ZywinaDyadic.ball_mem_nhds x _ hc)
  refine ⟨a₀, le_of_lt ?_⟩
  have hy' : Valued.v (algebraMap K (v.adicCompletion K) a₀ - x) <
      Valued.v ((ManinKP.ZywinaDyadic.unif v) ^ N) := hy
  rwa [map_pow, ManinKP.ZywinaDyadic.val_unif, ← WithZero.exp_nsmul, smul_neg, nsmul_eq_mul,
    mul_one] at hy'

theorem mem_of_inAdicBall {x : v.adicCompletion K} {t : Set (v.adicCompletion K)} {N : ℕ}
    (ht : ∀ y, Valued.v (y - x) ≤ WithZero.exp (-(N : ℤ)) → y ∈ t) {a₀ : K}
    (ha₀ : Valued.v (algebraMap K (v.adicCompletion K) a₀ - x) ≤ WithZero.exp (-(N : ℤ)))
    {M : ℕ} (hM : N ≤ M) {a : K} (ha : InAdicBall v a₀ a M) :
    algebraMap K (v.adicCompletion K) a ∈ t := by
  apply ht
  have h1 : Valued.v (algebraMap K (v.adicCompletion K) a - algebraMap K _ a₀) ≤
      WithZero.exp (-(N : ℤ)) := by
    rw [← map_sub, ManinKP.ZywinaRegions.val_algebraMap]
    exact ha.trans (WithZero.exp_le_exp.2 (by omega))
  have : algebraMap K (v.adicCompletion K) a - x =
      (algebraMap K (v.adicCompletion K) a - algebraMap K _ a₀) +
        (algebraMap K (v.adicCompletion K) a₀ - x) := by ring
  rw [this]
  exact (Valuation.map_add _ _ _).trans (max_le h1 ha₀)

/-- A neighbourhood of a local centre contains every global pair in small enough adic balls
around suitable global centres. -/
theorem exists_global_ball {U : Set (v.adicCompletion K × v.adicCompletion K)}
    {x : v.adicCompletion K × v.adicCompletion K} (hU : U ∈ 𝓝 x) :
    ∃ (a₀ b₀ : K) (N : ℕ), ∀ M : ℕ, N ≤ M → ∀ a b : K, InAdicBall v a₀ a M →
      InAdicBall v b₀ b M →
        (algebraMap K (v.adicCompletion K) a, algebraMap K (v.adicCompletion K) b) ∈ U := by
  rw [← Prod.mk.eta (p := x), nhds_prod_eq] at hU
  obtain ⟨t₁, ht₁, t₂, ht₂, hsub⟩ := Filter.mem_prod_iff.1 hU
  obtain ⟨N₁, hN₁⟩ := exists_ball_subset v ht₁
  obtain ⟨N₂, hN₂⟩ := exists_ball_subset v ht₂
  obtain ⟨a₀, ha₀⟩ := exists_close_global v x.1 N₁
  obtain ⟨b₀, hb₀⟩ := exists_close_global v x.2 N₂
  refine ⟨a₀, b₀, max N₁ N₂, fun M hM a b ha hb => hsub ⟨?_, ?_⟩⟩
  · exact mem_of_inAdicBall v hN₁ ha₀ ((le_max_left _ _).trans hM) ha
  · exact mem_of_inAdicBall v hN₂ hb₀ ((le_max_right _ _).trans hM) hb


section Sets

open ManinKP.ZywinaPhiHat ManinKP.ZywinaRegions ManinKP.ZywinaDyadic

theorem eventually_val_eq {X : Type*} [TopologicalSpace X] {f : X → v.adicCompletion K}
    (hf : Continuous f) {c : X} (h : f c ≠ 0) :
    ∀ᶠ q in 𝓝 c, Valued.v (f q) = Valued.v (f c) :=
  (hf.tendsto c).eventually (Valued.locally_const ((Valuation.ne_zero_iff _).2 h))

theorem eventually_isSquare_iff {X : Type*} [TopologicalSpace X] {f : X → v.adicCompletion K}
    (hf : Continuous f) {c : X} (h : f c ≠ 0) :
    ∀ᶠ q in 𝓝 c, (IsSquare (f q) ↔ IsSquare (f c)) := by
  have h1 := (hf.tendsto c).eventually
    (sqClass_eventually_eq (henselFour_adic v) (four_ne_zero_adic v) h)
  have h2 := (hf.tendsto c).eventually (isOpen_ne.mem_nhds h)
  filter_upwards [h1, h2] with q hq hq0
  rw [← sqClass_eq_one_iff hq0, ← sqClass_eq_one_iff h, hq]

theorem two_ne_zero_adic : (2 : v.adicCompletion K) ≠ 0 := by
  intro h; apply four_ne_zero_adic v
  rw [show (4 : v.adicCompletion K) = 2 * 2 by norm_num, h, zero_mul]

/-- Zywina's conditions at `p ∈ S₂`: `(v(a), v(a+b), v(a-b)) = (-1, 1, -1)` and `-2a(a+b) ∈ K_p^{×2}`. -/
def setS2 : Set (v.adicCompletion K × v.adicCompletion K) :=
  {q | Valued.v q.1 = WithZero.exp 1 ∧ Valued.v (q.1 + q.2) = WithZero.exp (-1) ∧
    Valued.v (q.1 - q.2) = WithZero.exp 1 ∧ IsSquare (-2 * q.1 * (q.1 + q.2))}

/-- Zywina's sign condition at `(π₁)`: `(a - b)π₁ ∈ K_p^{×2}` iff `η`. -/
def setEta (π : v.adicCompletion K) (η : Prop) : Set (v.adicCompletion K × v.adicCompletion K) :=
  {q | IsSquare ((q.1 - q.2) * π) ↔ η}

/-- Zywina's conditions at `p ∈ S₃`: `(v(a), v(a+b), v(a-b)) = (0, 0, 1)`. -/
def setS3 : Set (v.adicCompletion K × v.adicCompletion K) :=
  {q | Valued.v q.1 = 1 ∧ Valued.v (q.1 + q.2) = 1 ∧ Valued.v (q.1 - q.2) = WithZero.exp (-1)}

/-- Zywina's extra condition at `p₀`: `a ∉ K_p^{×2}`. -/
def setNsq : Set (v.adicCompletion K × v.adicCompletion K) := {q | ¬ IsSquare q.1}

theorem exp_ne_zero' (m : ℤ) : (WithZero.exp m : WithZero (Multiplicative ℤ)) ≠ 0 :=
  WithZero.coe_ne_zero

theorem ne_zero_of_val_eq_exp {x : v.adicCompletion K} {m : ℤ} (h : Valued.v x = WithZero.exp m) :
    x ≠ 0 := by
  rintro rfl; rw [map_zero] at h; exact exp_ne_zero' m h.symm

theorem ne_zero_of_val_eq_one {x : v.adicCompletion K} (h : Valued.v x = 1) : x ≠ 0 := by
  rintro rfl; rw [map_zero] at h; exact zero_ne_one h

theorem setS2_mem_nhds {c : v.adicCompletion K × v.adicCompletion K} (hc : c ∈ setS2 v) :
    setS2 v ∈ 𝓝 c := by
  obtain ⟨h1, h2, h3, h4⟩ := hc
  have hne : -2 * c.1 * (c.1 + c.2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.2 (two_ne_zero_adic v)) (ne_zero_of_val_eq_exp v h1))
      (ne_zero_of_val_eq_exp v h2)
  have hf : Continuous fun q : v.adicCompletion K × v.adicCompletion K => -2 * q.1 * (q.1 + q.2) :=
    (continuous_const.mul continuous_fst).mul (continuous_fst.add continuous_snd)
  filter_upwards [eventually_val_eq v continuous_fst (ne_zero_of_val_eq_exp v h1),
    eventually_val_eq v (continuous_fst.add continuous_snd) (ne_zero_of_val_eq_exp v h2),
    eventually_val_eq v (continuous_fst.sub continuous_snd) (ne_zero_of_val_eq_exp v h3),
    eventually_isSquare_iff v hf hne] with q e1 e2 e3 e4
  exact ⟨e1.trans h1, e2.trans h2, e3.trans h3, e4.2 h4⟩

theorem setEta_mem_nhds {π : v.adicCompletion K} (hπ : π ≠ 0) {η : Prop}
    {c : v.adicCompletion K × v.adicCompletion K} (hc : c ∈ setEta v π η) (hne : c.1 - c.2 ≠ 0) :
    setEta v π η ∈ 𝓝 c := by
  filter_upwards [eventually_isSquare_iff v ((continuous_fst.sub continuous_snd).mul continuous_const)
    (mul_ne_zero hne hπ)] with q hq
  exact hq.trans hc

theorem setS3_mem_nhds {c : v.adicCompletion K × v.adicCompletion K} (hc : c ∈ setS3 v) :
    setS3 v ∈ 𝓝 c := by
  obtain ⟨h1, h2, h3⟩ := hc
  filter_upwards [eventually_val_eq v continuous_fst (ne_zero_of_val_eq_one v h1),
    eventually_val_eq v (continuous_fst.add continuous_snd) (ne_zero_of_val_eq_one v h2),
    eventually_val_eq v (continuous_fst.sub continuous_snd) (ne_zero_of_val_eq_exp v h3)]
    with q e1 e2 e3
  exact ⟨e1.trans h1, e2.trans h2, e3.trans h3⟩

theorem setNsq_mem_nhds {c : v.adicCompletion K × v.adicCompletion K} (hc : c ∈ setNsq v)
    (h0 : c.1 ≠ 0) : setNsq v ∈ 𝓝 c := by
  filter_upwards [eventually_isSquare_iff v continuous_fst h0] with q hq
  exact fun h => hc (hq.1 h)



theorem val_add_of_lt {x y : v.adicCompletion K} (h : Valued.v y < Valued.v x) :
    Valued.v (x + y) = Valued.v x :=
  Valuation.map_add_eq_of_lt_left _ h

theorem centreS2_spec (hv2 : (2 : 𝓞 K) ∉ v.asIdeal) {u ϖ : v.adicCompletion K}
    (hu : Valued.v u = 1) (hϖ : Valued.v ϖ = WithZero.exp (-1)) :
    (u * ϖ⁻¹, -2 * u⁻¹ * ϖ - u * ϖ⁻¹) ∈ setS2 v ∧
      (IsSquare ((u * ϖ⁻¹ - (-2 * u⁻¹ * ϖ - u * ϖ⁻¹)) * ϖ) ↔ IsSquare (2 * u)) := by
  have h2 := ManinKP.TauHilbert.adicCompletion_val_two v hv2
  have hu0 := ne_zero_of_val_eq_one v hu
  have hϖ0 := ne_zero_of_val_eq_exp v hϖ
  have h20 := two_ne_zero_adic v
  have hϖi : Valued.v ϖ⁻¹ = WithZero.exp 1 := by
    rw [map_inv₀, hϖ, ← WithZero.exp_neg, neg_neg]
  have hui : Valued.v u⁻¹ = 1 := by rw [map_inv₀, hu, inv_one]
  have hm2 : Valued.v (-2 : v.adicCompletion K) = 1 := by rw [Valuation.map_neg, h2]
  have e1 : Valued.v (u * ϖ⁻¹) = WithZero.exp 1 := by rw [map_mul, hu, hϖi, one_mul]
  have e2 : u * ϖ⁻¹ + (-2 * u⁻¹ * ϖ - u * ϖ⁻¹) = -2 * u⁻¹ * ϖ := by ring
  have e3 : u * ϖ⁻¹ - (-2 * u⁻¹ * ϖ - u * ϖ⁻¹) = 2 * u * ϖ⁻¹ + 2 * u⁻¹ * ϖ := by ring
  have v3a : Valued.v (2 * u * ϖ⁻¹) = WithZero.exp 1 := by rw [map_mul, map_mul, h2, hu, hϖi]; simp
  have v3b : Valued.v (2 * u⁻¹ * ϖ) = WithZero.exp (-1) := by
    rw [map_mul, map_mul, h2, hui, hϖ]; simp
  refine ⟨⟨e1, ?_, ?_, ?_⟩, ?_⟩
  · show Valued.v (u * ϖ⁻¹ + (-2 * u⁻¹ * ϖ - u * ϖ⁻¹)) = _
    rw [e2, map_mul, map_mul, hm2, hui, hϖ]; simp
  · show Valued.v (u * ϖ⁻¹ - (-2 * u⁻¹ * ϖ - u * ϖ⁻¹)) = _
    rw [e3, val_add_of_lt v (by rw [v3a, v3b]; exact WithZero.exp_lt_exp.2 (by norm_num)), v3a]
  · show IsSquare (-2 * (u * ϖ⁻¹) * (u * ϖ⁻¹ + (-2 * u⁻¹ * ϖ - u * ϖ⁻¹)))
    rw [e2, show -2 * (u * ϖ⁻¹) * (-2 * u⁻¹ * ϖ) = (2 : v.adicCompletion K) * 2 by
      field_simp]
    exact ⟨2, rfl⟩
  · set t : v.adicCompletion K := 1 + u⁻¹ ^ 2 * ϖ ^ 2 with ht
    have hvt : Valued.v (t - 1) < 1 := by
      rw [ht, add_sub_cancel_left, map_mul, map_pow, map_pow, hui, hϖ]
      simp only [one_pow, one_mul]
      rw [← WithZero.exp_nsmul, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
    have htsq := ManinKP.TauHilbert.adicCompletion_isSquare_of_val_sub_one_lt v hv2 t hvt
    have ht0 : t ≠ 0 := by
      intro h0; rw [h0, zero_sub, Valuation.map_neg, map_one] at hvt; exact lt_irrefl _ hvt
    have e5 : (u * ϖ⁻¹ - (-2 * u⁻¹ * ϖ - u * ϖ⁻¹)) * ϖ = 2 * u * t := by
      rw [ht]; field_simp; ring
    have h2u : 2 * u ≠ 0 := mul_ne_zero h20 hu0
    rw [e5, ← sqClass_eq_one_iff (mul_ne_zero h2u ht0), ← sqClass_eq_one_iff h2u,
      sqClass_mul h2u ht0, (sqClass_eq_one_iff ht0).2 htsq, mul_one]

theorem exists_nonsq_unit (hv2 : (2 : 𝓞 K) ∉ v.asIdeal) :
    ∃ w : v.adicCompletion K, Valued.v w = 1 ∧ ¬ IsSquare w := by
  obtain ⟨u, hu, hns⟩ := exists_nonsquare_unit v hv2
  exact ⟨_, (val_eq_one_iff_not_mem v u).2 hu, not_isSquare_of_nonsquare v u hu hns⟩

theorem exists_centreS2 (hv2 : (2 : 𝓞 K) ∉ v.asIdeal) {ϖ : v.adicCompletion K}
    (hϖ : Valued.v ϖ = WithZero.exp (-1)) (η : Prop) :
    ∃ c, c ∈ setS2 v ∧ c ∈ setEta v ϖ η := by
  have h2 := ManinKP.TauHilbert.adicCompletion_val_two v hv2
  by_cases hη : η
  · obtain ⟨hS, hE⟩ := centreS2_spec v hv2 h2 hϖ
    exact ⟨_, hS, show (_ ↔ η) by rw [hE]; exact ⟨fun _ => hη, fun _ => ⟨2, rfl⟩⟩⟩
  · obtain ⟨w, hw, hns⟩ := exists_nonsq_unit v hv2
    have hu : Valued.v (2 * w) = 1 := by rw [map_mul, h2, hw, one_mul]
    obtain ⟨hS, hE⟩ := centreS2_spec v hv2 hu hϖ
    have hw0 := ne_zero_of_val_eq_one v hw
    have key : IsSquare (2 * (2 * w)) → IsSquare w := by
      intro h
      rw [← sqClass_eq_one_iff hw0, ← sqClass_mul_sq hw0 (two_ne_zero_adic v)]
      rw [← sqClass_eq_one_iff (mul_ne_zero (two_ne_zero_adic v)
        (mul_ne_zero (two_ne_zero_adic v) hw0))] at h
      rw [← h]; congr 1; ring
    exact ⟨_, hS, show (_ ↔ η) by
      rw [hE]; exact ⟨fun h => absurd (key h) hns, fun h => absurd h hη⟩⟩

theorem exists_centreS3 (hv2 : (2 : 𝓞 K) ∉ v.asIdeal) :
    ∃ c, c ∈ setS3 v ∧ c ∈ setNsq v ∧ c.1 ≠ 0 := by
  have h2 := ManinKP.TauHilbert.adicCompletion_val_two v hv2
  obtain ⟨t, ht, hns⟩ := exists_nonsq_unit v hv2
  have hϖ := val_unif v
  refine ⟨(t, t - unif v), ⟨ht, ?_, ?_⟩, hns, ne_zero_of_val_eq_one v ht⟩
  · show Valued.v (t + (t - unif v)) = 1
    rw [show t + (t - unif v) = 2 * t + -unif v by ring, val_add_of_lt v, map_mul, h2, ht, one_mul]
    rw [Valuation.map_neg, hϖ, map_mul, h2, ht, one_mul, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num
  · show Valued.v (t - (t - unif v)) = _
    rw [show t - (t - unif v) = unif v by ring, hϖ]


/-- Lemma 3.1(d) in local form at `S₀`: `a + b ∈ K_p^{×2}`. -/
def setSq : Set (v.adicCompletion K × v.adicCompletion K) := {q | IsSquare (q.1 + q.2)}

theorem setSq_mem_nhds {c : v.adicCompletion K × v.adicCompletion K} (hc : c ∈ setSq v)
    (h0 : c.1 + c.2 ≠ 0) : setSq v ∈ 𝓝 c := by
  filter_upwards [eventually_isSquare_iff v (continuous_fst.add continuous_snd) h0] with q hq
  exact hq.2 hc

/-- Zywina's `S₀` centre `(1, 3)`: nondegenerate and `a + b = 4` a square. -/
theorem centre13_spec :
    ((1, 3) : v.adicCompletion K × v.adicCompletion K) ∈ setSq v ∧
      (1 : v.adicCompletion K) ≠ 0 ∧ (1 : v.adicCompletion K) + 3 ≠ 0 ∧
      (1 : v.adicCompletion K) - 3 ≠ 0 := by
  have h2 := two_ne_zero_adic v
  have h4 := four_ne_zero_adic v
  refine ⟨⟨2, by show (1 : v.adicCompletion K) + 3 = 2 * 2; norm_num⟩, one_ne_zero, ?_, ?_⟩
  · rw [show (1 : v.adicCompletion K) + 3 = 4 by norm_num]; exact h4
  · rw [show (1 : v.adicCompletion K) - 3 = -2 by norm_num]; exact neg_ne_zero.2 h2

end Sets

section Global

/-- `v(x) = 1` gives trivial `valuationOfNeZeroMod 2` of the square class. -/
theorem vmod_eq_one {x : K} (hx : x ≠ 0) (h : v.valuation K x = 1) :
    v.valuationOfNeZeroMod 2 (ManinKP.ZywinaPhiHat.sqClass x) = 1 := by
  rw [ManinKP.ZywinaRegions.sqClass_of_ne hx, HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff_stoll]
  have : v.valuationOfNeZero (Units.mk0 x hx) = 1 := by
    apply WithZero.coe_inj.1
    rw [HeightOneSpectrum.valuationOfNeZero_eq]; exact h
  rw [this]; exact dvd_zero _

theorem vmod_eq_ofAdd_one {x : K} (hx : x ≠ 0) {m : ℤ} (hm : Odd m)
    (h : v.valuation K x = WithZero.exp m) :
    v.valuationOfNeZeroMod 2 (ManinKP.ZywinaPhiHat.sqClass x) = Multiplicative.ofAdd 1 := by
  rcases ManinKP.ZywinaSelmer.zmod2_cases (v.valuationOfNeZeroMod 2
    (ManinKP.ZywinaPhiHat.sqClass x)) with h1 | h1
  · exfalso
    rw [ManinKP.ZywinaRegions.sqClass_of_ne hx,
      HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff_stoll] at h1
    have : v.valuationOfNeZero (Units.mk0 x hx) = Multiplicative.ofAdd m := by
      apply WithZero.coe_inj.1
      rw [HeightOneSpectrum.valuationOfNeZero_eq]; exact h
    rw [this, toAdd_ofAdd] at h1
    obtain ⟨k, hk⟩ := hm
    omega
  · exact h1

theorem val_two_K (hv2 : (2 : 𝓞 K) ∉ v.asIdeal) : v.valuation K (2 : K) = 1 := by
  rw [← ManinKP.ZywinaRegions.val_algebraMap, map_ofNat]
  exact ManinKP.TauHilbert.adicCompletion_val_two v hv2

theorem val_generator {π : 𝓞 K} (hp : v.asIdeal = Ideal.span {π}) :
    v.valuation K (π : K) = WithZero.exp (-1) := by
  have hπ : π ≠ 0 := by
    rintro rfl; apply v.ne_bot; rw [hp, Ideal.span_singleton_eq_bot]
  rw [HeightOneSpectrum.valuation_of_algebraMap]
  exact HeightOneSpectrum.intValuation_singleton _ hπ hp

theorem val_generator_ne {p : HeightOneSpectrum (𝓞 K)} {π : 𝓞 K} (hp : p.asIdeal = Ideal.span {π})
    (hvp : v ≠ p) : v.valuation K (π : K) = 1 := by
  rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
  intro hmem
  apply hvp
  have hle : p.asIdeal ≤ v.asIdeal := by
    rw [hp, Ideal.span_le, Set.singleton_subset_iff]; exact hmem
  exact (HeightOneSpectrum.ext ((p.isPrime.isMaximal p.ne_bot).eq_of_le v.isPrime.ne_top hle)).symm

theorem isUnit_two_integer {S : Set (HeightOneSpectrum (𝓞 K))}
    (hS : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S) :
    IsUnit (2 : S.integer K) := by
  have h2 : ∀ v ∉ S, v.valuation K (2 : K) = 1 := fun v hv =>
    val_two_K v (fun h => hv (hS v h))
  refine isUnit_iff_exists_inv.2
    ⟨⟨(2 : K)⁻¹, fun v hv => by rw [map_inv₀, h2 v hv, inv_one]⟩, Subtype.ext ?_⟩
  show (2 : K) * (2 : K)⁻¹ = 1
  exact mul_inv_cancel₀ two_ne_zero

end Global

end ManinKP.ZywinaRegion

