module

public import Mathproof.Manin72Full.Kai.MinorAssemblyRest

@[expose] public section

/-! # F11 (KaiCor92U2 campaign): `MinorArcPrimeBound` from the Type II estimate

**`minorArcPrimeBound_of_typeII : TypeII.TypeIIFinal → MinorArcPrimeBound`.**

The Type I input is `typeICountHalf` (proved). Vaughan's identity (`lam_sum_vaughan_restricted`)
is run with `U = V = (log N)^c`, `c` from `TypeIIFinal`. The Type I level is then
`UV = (log N)^{2c}`, inside the range of `typeICountHalf` for large `N`. Everything is at the one
scale `R = ⌊N⌋`. The non-bilinear terms are `vaughanRest_sum_le`.
-/

set_option linter.unusedSectionVars false

namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField Module Finset Filter Asymptotics

open scoped Classical

lemma majorArc_mono_minor {ι : Type*} [Fintype ι] [DecidableEq ι] {L L' N : ℝ} (hL : L ≤ L')
    (hN : 0 < N) {θ : ι → ℝ} (h : MajorArc L N θ) : MajorArc L' N θ := by
  obtain ⟨q, hq1, hqL, r, hr⟩ := h
  refine ⟨q, hq1, hqL.trans hL, r, fun i => (hr i).trans ?_⟩
  gcongr

lemma rpow_bound {ℓ N : ℝ} (hℓ : 1 ≤ ℓ) (hN : 1 ≤ N) {P e A : ℝ} (he : e + A ≤ P)
    (hP : ℓ ^ P ≤ N) {n : ℕ} (hn : n ≠ 0) : ℓ ^ e ≤ N ^ n * ℓ ^ (-A) := by
  have hℓ0 : 0 < ℓ := by linarith
  have h1 : ℓ ^ e = ℓ ^ (e + A) * ℓ ^ (-A) := by
    rw [← Real.rpow_add hℓ0]; congr 1; ring
  rw [h1]
  have hz : 0 ≤ ℓ ^ (-A) := Real.rpow_nonneg hℓ0.le _
  refine mul_le_mul_of_nonneg_right ?_ hz
  exact ((Real.rpow_le_rpow_of_exponent_le hℓ he).trans hP).trans (le_self_pow₀ hN hn)

set_option maxHeartbeats 3200000 in
/-- **`MinorArcPrimeBound` from the final Type II estimate.** -/
theorem minorArcPrimeBound_of_typeII (hII : TypeII.TypeIIFinal) : MinorArcPrimeBound := by
  intro K _ _ ι _ _ CK hCK a ha β hβ A hA
  obtain ⟨B1, C1, N1, hB1, hI⟩ := typeICountHalf K CK hCK a ha β hβ (A + 1) (by linarith)
  obtain ⟨B2, c, C2, N2, hB2, hc, hIIa⟩ := hII K CK hCK a ha β hβ A (by linarith)
  obtain ⟨Cv, hCv, hvaughan⟩ := TypeII.lam_sum_vaughan_restricted ha β
  obtain ⟨Cg, hCg, hgen⟩ := exists_card_gen_le β
  obtain ⟨C0, hC0, hcard⟩ := TypeII.exists_card_idealsNormLe_le K
  have hn0 : Fintype.card ι ≠ 0 := by
    rw [card_eq_finrank_Q β ha]; exact (Module.finrank_pos).ne'
  -- constants
  obtain ⟨Cβ, hCβ⟩ : ∃ Cβ : ℝ, Cβ = ∑ i, ‖cvec β i‖ := ⟨_, rfl⟩
  have hCβ0 : 0 ≤ Cβ := by rw [hCβ]; exact sum_nonneg fun _ _ => norm_nonneg _
  have hlogβ : 0 ≤ Real.log (1 + Cβ) := Real.log_nonneg (by linarith)
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 1 + Real.log (1 + Cβ) := ⟨_, rfl⟩
  have hκ1 : 1 ≤ κ := by rw [hκ]; linarith
  have hκ0 : 0 ≤ κ := by linarith
  obtain ⟨nK, hnK⟩ : ∃ nK : ℝ, nK = (finrank ℚ K : ℝ) := ⟨_, rfl⟩
  have hnK0 : 0 ≤ nK := by rw [hnK]; exact Nat.cast_nonneg _
  obtain ⟨lNa, hlNa⟩ : ∃ lNa : ℝ, lNa = Real.log (Ideal.absNorm a) := ⟨_, rfl⟩
  have hlNa0 : 0 ≤ lNa := by rw [hlNa]; exact Real.log_natCast_nonneg _
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℝ, K₁ = 3 * nK * (nK * κ) + lNa + c := ⟨_, rfl⟩
  have hK₁0 : 0 ≤ K₁ := by
    rw [hK₁]
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hnK0) (mul_nonneg hnK0 hκ0)
    linarith
  obtain ⟨Kg, hKg⟩ : ∃ Kg : ℝ, Kg = 2 * Cg * κ + 1 := ⟨_, rfl⟩
  have hKg0 : 0 ≤ Kg := by
    rw [hKg]; have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hCg) hκ0; linarith
  obtain ⟨wt, hwt⟩ : ∃ wt : ℝ, wt = (Nat.card (NumberField.Units.torsion K) : ℝ) := ⟨_, rfl⟩
  have hwt0 : 0 ≤ wt := by rw [hwt]; exact Nat.cast_nonneg _
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = NumberField.Units.rank K := ⟨_, rfl⟩
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ, P = 4 * c + B1 + A + 2 + r := ⟨_, rfl⟩
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  obtain ⟨N3, hN3⟩ := eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop P one_pos).bound one_pos)
  refine ⟨max B1 B2, C2 + (K₁ + 2 * c) * (2 * C1 + C0) + c * C0 * wt * Kg ^ r,
    max (max N1 N2) (max N3 (Real.exp 1)), lt_max_of_lt_left hB1, ?_⟩
  intro N hN S hS _ θ hθ
  have hN1 : N1 ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN2 : N2 ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hN3' : N3 ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hNe : Real.exp 1 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hNpos : 0 < N := (Real.exp_pos 1).trans_le hNe
  have hN1' : 1 ≤ N := by linarith [Real.add_one_le_exp (1 : ℝ)]
  obtain ⟨ℓ, hℓdef⟩ : ∃ ℓ : ℝ, ℓ = Real.log N := ⟨_, rfl⟩
  have hℓ : 1 ≤ ℓ := by
    rw [hℓdef, ← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hNe
  have hℓ0 : 0 < ℓ := by linarith
  rw [← hℓdef] at hθ ⊢
  have hP : ℓ ^ P ≤ N := by
    have h := hN3 N hN3'
    rw [← hℓdef, Real.norm_of_nonneg (Real.rpow_nonneg hℓ0.le _), Real.rpow_one,
      Real.norm_of_nonneg hNpos.le, one_mul] at h
    exact h
  -- minor arcs at both levels
  have hθ1 : ¬ MajorArc (ℓ ^ B1) N θ := fun h =>
    hθ (majorArc_mono_minor (Real.rpow_le_rpow_of_exponent_le hℓ (le_max_left _ _)) hNpos h)
  have hθ2 : ¬ MajorArc (ℓ ^ B2) N θ := fun h =>
    hθ (majorArc_mono_minor (Real.rpow_le_rpow_of_exponent_le hℓ (le_max_right _ _)) hNpos h)
  -- the Vaughan parameter
  obtain ⟨U, hUdef⟩ : ∃ U : ℝ, U = ℓ ^ c := ⟨_, rfl⟩
  have hU1 : 1 ≤ U := by rw [hUdef]; exact Real.one_le_rpow hℓ hc.le
  have hU0 : 0 < U := by linarith
  have hUU : U * U = ℓ ^ (2 * c) := by
    rw [hUdef, ← Real.rpow_add hℓ0]; congr 1; ring
  have hUU0 : 0 ≤ U * U := by positivity
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = N ^ Fintype.card ι := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = ℓ ^ (-A) := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hz0 : 0 ≤ z := by rw [hz]; exact Real.rpow_nonneg hℓ0.le _
  have hxz0 : 0 ≤ x * z := mul_nonneg hx0 hz0
  -- Type I at level `U * U`
  have hlevel : (U * U) ^ 2 ≤ (N * ℓ ^ (-B1)) ^ Fintype.card ι := by
    have h1 : (U * U) ^ 2 = ℓ ^ (4 * c) := by
      rw [hUU, ← Real.rpow_natCast, ← Real.rpow_mul hℓ0.le]; congr 1; push_cast; ring
    have h2 : ℓ ^ (4 * c) ≤ N * ℓ ^ (-B1) := by
      have h := rpow_bound hℓ hN1' (P := P) (e := 4 * c) (A := B1)
        (by rw [hPdef]; linarith) hP one_ne_zero
      rwa [pow_one] at h
    have h3 : 1 ≤ N * ℓ ^ (-B1) :=
      (Real.one_le_rpow hℓ (by linarith)).trans h2
    rw [h1]
    exact h2.trans (le_self_pow₀ h3 hn0)
  rw [hℓdef] at hlevel hθ1 hθ2
  obtain ⟨T, hT, hTsum⟩ := hI N hN1 (U * U) hlevel θ hθ1
  rw [← hℓdef] at hTsum
  have hT' : ∀ m ∈ idealsNormLe K (U * U), ∀ S' : Set (ι → ℝ), Convex ℝ S' →
      ‖∑ v ∈ (latticeIn S' ⌊N⌋).filter (fun v => pt β v ∈ m * a), eK (ph θ v)‖ ≤ T m := by
    intro m hm S' hS'
    have h := hT m hm S' hS'
    rw [boxPts_one_zero] at h
    have e : ∀ v : ι → ℤ, eK (ph θ v) = eC (dot θ v) := fun v => by
      rw [eK_eq_eC, ph_eq_dot]
    simp only [e]
    exact h
  have hTnn : ∀ m ∈ idealsNormLe K (U * U), 0 ≤ T m := fun m hm =>
    (norm_nonneg _).trans (hT' m hm S hS)
  -- the box
  have hfloor0 : (0 : ℤ) ≤ ⌊N⌋ := Int.floor_nonneg.mpr hNpos.le
  have hfloor0' : (0 : ℝ) ≤ (⌊N⌋ : ℝ) := by exact_mod_cast hfloor0
  have hfl : (⌊N⌋ : ℝ) ≤ N := Int.floor_le N
  obtain ⟨Rc, hRcdef⟩ : ∃ Rc : ℝ, Rc = (1 + Cβ) * N := ⟨_, rfl⟩
  have hRc1 : 1 ≤ Rc := by
    rw [hRcdef]; have hh := mul_nonneg hCβ0 hNpos.le; linarith
  have hRc : ∀ v ∈ latticeIn S ⌊N⌋, canNorm ((pt β v : 𝓞 K) : K) ≤ Rc := by
    intro v hv
    have hb : ∀ i, |(v i : ℝ)| ≤ (⌊N⌋ : ℝ) := fun i => by
      exact_mod_cast (mem_latticeIn.mp hv).1 i
    have h := TypeII.canNorm_pt_le β v hfloor0' hb
    rw [← hCβ] at h
    rw [hRcdef]
    have hh := mul_le_mul_of_nonneg_left hfl hCβ0; linarith
  have hlogRc0 : 0 ≤ Real.log Rc := Real.log_nonneg hRc1
  have hlogRc : Real.log Rc ≤ κ * ℓ := by
    rw [hRcdef, Real.log_mul (by linarith) hNpos.ne', ← hℓdef, hκ]
    have hh := mul_le_mul_of_nonneg_left hℓ hlogβ; linarith
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = wt * (2 * Cg * Real.log Rc + 1) ^ r := ⟨_, rfl⟩
  have hbase0 : 0 ≤ 2 * Cg * Real.log Rc + 1 := by
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hCg) hlogRc0; linarith
  have hG0 : 0 ≤ G := by rw [hG]; exact mul_nonneg hwt0 (pow_nonneg hbase0 _)
  have hGle : ∀ c' : Ideal (𝓞 K), c' ≠ ⊥ →
      (((latticeIn S ⌊N⌋).filter (fun v => Ideal.span {pt β v} = a * c')).card : ℝ) ≤ G := by
    intro c' hc'
    rw [hG, hwt, hr]
    exact hgen Rc hRc1 (latticeIn S ⌊N⌋) hRc (a * c') (mul_ne_zero ha hc')
  have hrest := vaughanRest_sum_le ha β ⌊N⌋ hS θ hU1 hU1 T hT' Rc hRc1 hRc G hGle
  -- Vaughan and Type II
  have hid := hvaughan ⌊N⌋ hfloor0 S U U (Cv * (⌊N⌋ : ℝ) ^ finrank ℚ K) le_rfl θ
  have hbil := hIIa N hN2 U U (by rw [hUdef, hℓdef]) (by rw [hUdef, hℓdef])
    (Cv * (⌊N⌋ : ℝ) ^ finrank ℚ K) S hS θ hθ2
  rw [← hℓdef, ← hx, ← hz] at hbil
  have hgoal : ∑ v ∈ boxPts N S 1 0, (lam β v : ℂ) * eC (dot θ v) =
      ∑ v ∈ latticeIn S ⌊N⌋, (lam β v : ℂ) * eK (ph θ v) := by
    rw [boxPts_one_zero]
    exact sum_congr rfl fun v _ => by rw [eK_eq_eC]; rfl
  rw [hgoal, hid, ← hx, ← hz]
  refine (norm_add_le _ _).trans ?_
  -- numerics
  have hsub : idealsNormLe K U ⊆ idealsNormLe K (U * U) :=
    TypeII.idealsNormLe_mono hU0.le (le_mul_of_one_le_right hU0.le hU1)
  have hcardUU : ((idealsNormLe K (U * U)).card : ℝ) ≤ C0 * ℓ ^ (2 * c) := by
    rw [← hUU]; exact hcard _ hUU0
  have hcardU : ((idealsNormLe K U).card : ℝ) ≤ C0 * U := hcard _ hU0.le
  obtain ⟨S2, hS2⟩ : ∃ S2 : ℝ, S2 = ∑ m ∈ idealsNormLe K (U * U), (2 * T m + 1) := ⟨_, rfl⟩
  have hS2le : S2 ≤ 2 * (C1 * x * ℓ ^ (-(A + 1))) + C0 * ℓ ^ (2 * c) := by
    rw [hS2, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
    rw [← hx] at hTsum
    linarith
  have hS2nn : 0 ≤ S2 := by
    rw [hS2]; exact sum_nonneg fun m hm => by have := hTnn m hm; linarith
  have hlogℓ : Real.log ℓ ≤ ℓ := by have := Real.log_le_sub_one_of_pos hℓ0; linarith
  have hlogU0 : 0 ≤ Real.log U := Real.log_nonneg hU1
  have hlogU : Real.log U ≤ c * ℓ := by
    rw [hUdef, Real.log_rpow hℓ0]; exact mul_le_mul_of_nonneg_left hlogℓ hc.le
  have hlogUU : Real.log (U * U) ≤ 2 * c * ℓ := by
    rw [Real.log_mul hU0.ne' hU0.ne']; linarith
  have hlogUU0 : 0 ≤ Real.log (U * U) := by
    rw [Real.log_mul hU0.ne' hU0.ne']; linarith
  obtain ⟨Kq, hKq⟩ : ∃ Kq : ℝ, Kq = 3 * (finrank ℚ K : ℝ) * ((finrank ℚ K : ℝ) * Real.log Rc)
      + Real.log (Ideal.absNorm a) + Real.log U := ⟨_, rfl⟩
  rw [← hKq] at hrest
  have hKq' : Kq = 3 * nK * (nK * Real.log Rc) + lNa + Real.log U := by rw [hKq, hnK, hlNa]
  have hKq0 : 0 ≤ Kq := by
    rw [hKq']
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hnK0) (mul_nonneg hnK0 hlogRc0)
    linarith
  have hKqle : Kq ≤ K₁ * ℓ := by
    have a1 : 3 * nK * (nK * Real.log Rc) ≤ 3 * nK * (nK * (κ * ℓ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogRc hnK0)
        (mul_nonneg (by norm_num) hnK0)
    have a2 : lNa ≤ lNa * ℓ := le_mul_of_one_le_right hlNa0 hℓ
    have a3 : K₁ * ℓ = 3 * nK * (nK * (κ * ℓ)) + lNa * ℓ + c * ℓ := by rw [hK₁]; ring
    rw [hKq', a3]; linarith
  -- the Type I parts
  have hP2 : ∑ d ∈ idealsNormLe K U, (2 * T d + 1) * Kq ≤ S2 * Kq := by
    rw [← sum_mul, hS2]
    exact mul_le_mul_of_nonneg_right
      (sum_le_sum_of_subset_of_nonneg hsub fun m hm _ => by have := hTnn m hm; linarith) hKq0
  have hℓz : ℓ * ℓ ^ (-(A + 1)) = z := by
    have h1 : ℓ ^ (1 + (-(A + 1))) = ℓ * ℓ ^ (-(A + 1)) := by
      rw [Real.rpow_add hℓ0, Real.rpow_one]
    rw [hz, ← h1]; congr 1; ring
  have hb : ℓ * ℓ ^ (2 * c) ≤ x * z := by
    have h1 : ℓ * ℓ ^ (2 * c) = ℓ ^ (1 + 2 * c) := by
      rw [Real.rpow_add hℓ0, Real.rpow_one]
    rw [h1, hx, hz]
    exact rpow_bound hℓ hN1' (by rw [hPdef]; linarith) hP hn0
  have hℓS2 : ℓ * S2 ≤ (2 * C1 + C0) * (x * z) := by
    have h1 := mul_le_mul_of_nonneg_left hS2le hℓ0.le
    have e : ℓ * (2 * (C1 * x * ℓ ^ (-(A + 1))) + C0 * ℓ ^ (2 * c)) =
        2 * C1 * x * (ℓ * ℓ ^ (-(A + 1))) + C0 * (ℓ * ℓ ^ (2 * c)) := by ring
    rw [e, hℓz] at h1
    have h2 := mul_le_mul_of_nonneg_left hb hC0.le
    linarith
  have hK2 : 0 ≤ K₁ + 2 * c := by linarith
  have hP23 : ∑ d ∈ idealsNormLe K U, (2 * T d + 1) * Kq + Real.log (U * U) * S2 ≤
      (K₁ + 2 * c) * (2 * C1 + C0) * (x * z) := by
    have h1 : S2 * Kq ≤ S2 * (K₁ * ℓ) := mul_le_mul_of_nonneg_left hKqle hS2nn
    have h2 : Real.log (U * U) * S2 ≤ 2 * c * ℓ * S2 := mul_le_mul_of_nonneg_right hlogUU hS2nn
    have h3 := mul_le_mul_of_nonneg_left hℓS2 hK2
    have e : S2 * (K₁ * ℓ) + 2 * c * ℓ * S2 = (K₁ + 2 * c) * (ℓ * S2) := by ring
    have e' : (K₁ + 2 * c) * ((2 * C1 + C0) * (x * z)) =
        (K₁ + 2 * c) * (2 * C1 + C0) * (x * z) := by ring
    linarith
  -- the `Λ_{≤V}` part
  have hP1 : Real.log U * (((idealsNormLe K U).card : ℝ) * G) ≤
      c * C0 * wt * Kg ^ r * (x * z) := by
    have hbase : 2 * Cg * Real.log Rc + 1 ≤ Kg * ℓ := by
      have h1 : 2 * Cg * Real.log Rc ≤ 2 * Cg * (κ * ℓ) :=
        mul_le_mul_of_nonneg_left hlogRc (mul_nonneg (by norm_num) hCg)
      have e : Kg * ℓ = 2 * Cg * (κ * ℓ) + ℓ := by rw [hKg]; ring
      rw [e]; linarith
    have g1 : G ≤ wt * (Kg * ℓ) ^ r := by
      rw [hG]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbase0 hbase r) hwt0
    have hc3 : ℓ * U * ℓ ^ r ≤ x * z := by
      have h1 : ℓ * U * ℓ ^ r = ℓ ^ (1 + c + (r : ℝ)) := by
        rw [hUdef, ← Real.rpow_natCast ℓ r, Real.rpow_add hℓ0, Real.rpow_add hℓ0,
          Real.rpow_one]
      rw [h1, hx, hz]
      exact rpow_bound hℓ hN1' (by rw [hPdef]; linarith) hP hn0
    have hcℓ : 0 ≤ c * ℓ := mul_nonneg hc.le hℓ0.le
    have hC0U : 0 ≤ C0 * U := mul_nonneg hC0.le hU0.le
    calc Real.log U * (((idealsNormLe K U).card : ℝ) * G)
        ≤ (c * ℓ) * ((C0 * U) * (wt * (Kg * ℓ) ^ r)) :=
          mul_le_mul hlogU (mul_le_mul hcardU g1 hG0 hC0U)
            (mul_nonneg (Nat.cast_nonneg _) hG0) hcℓ
      _ = c * C0 * wt * Kg ^ r * (ℓ * U * ℓ ^ r) := by rw [mul_pow]; ring
      _ ≤ c * C0 * wt * Kg ^ r * (x * z) :=
          mul_le_mul_of_nonneg_left hc3
            (mul_nonneg (mul_nonneg (mul_nonneg hc.le hC0.le) hwt0) (pow_nonneg hKg0 _))
  rw [← hS2] at hrest
  have hfin : C2 * x * z + (c * C0 * wt * Kg ^ r * (x * z)
      + (K₁ + 2 * c) * (2 * C1 + C0) * (x * z)) =
      (C2 + (K₁ + 2 * c) * (2 * C1 + C0) + c * C0 * wt * Kg ^ r) * x * z := by ring
  rw [← hfin, add_comm]
  refine add_le_add hbil (hrest.trans ?_)
  linarith

end ManinKP.Kai
