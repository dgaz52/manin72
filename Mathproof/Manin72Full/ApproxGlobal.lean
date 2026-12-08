module

public import Mathproof.Manin72Full.ApproxLocal
public import Mathproof.Manin72Arithmetic

@[expose] public section

/-!
# Lane 3, part 4: Poonen's approximation lemma, globally

For an integral short Weierstrass curve over a number field `L` and a point `Q`
of infinite order, every integer `j` is approximated modulo every nonzero
integer `m` by a quotient `t(k₁ • Q) / t(k₂ • Q)` written as `b / d` with `d`
coprime to `m`.  This gives `CoprimeFractionApproximation` of Poonen's set.
-/

namespace ManinKP.Approx

open WeierstrassCurve WeierstrassCurve.Affine IsDedekindDomain
open scoped NumberField WithZero

variable {L : Type*} [Field L] [NumberField L]

theorem exists_some_of_ne_zero {W : WeierstrassCurve.Affine L} {P : W.Point} (h : P ≠ 0) :
    ∃ x y : L, ∃ h' : W.Nonsingular x y, P = Point.some x y h' := by
  cases P with
  | zero => exact absurd rfl h
  | some x y h' => exact ⟨x, y, h', rfl⟩

theorem valuation_le_one_of_isIntegral (𝔭 : HeightOneSpectrum (𝓞 L)) {x : L}
    (hx : IsIntegral ℤ x) : 𝔭.valuation L x ≤ 1 := by
  have := 𝔭.valuation_le_one (K := L) (⟨x, hx⟩ : 𝓞 L)
  exact this

theorem valuation_intCast_ne_zero (𝔭 : HeightOneSpectrum (𝓞 L)) {m : ℤ} (hm : m ≠ 0) :
    𝔭.valuation L (m : L) ≠ 0 := by
  rw [Ne, Valuation.zero_iff]; exact_mod_cast hm

theorem valuation_intCast_lt_one (𝔭 : HeightOneSpectrum (𝓞 L)) {m : ℤ}
    (hm : (m : 𝓞 L) ∈ 𝔭.asIdeal) : 𝔭.valuation L (m : L) < 1 := by
  have := (𝔭.valuation_lt_one_iff_mem (K := L) (m : 𝓞 L)).mpr hm
  exact this

/-- Pigeonhole: some positive multiple of a point of infinite order lies in `E1(𝔭)`. -/
theorem exists_nsmul_inE1 [DecidableEq L] (𝔭 : HeightOneSpectrum (𝓞 L))
    {W : WeierstrassCurve.Affine L} (hW : IsShort W)
    (ha : 𝔭.valuation L W.a₄ ≤ 1) (hb : 𝔭.valuation L W.a₆ ≤ 1)
    (hΔ : 4 * (4 * W.a₄ ^ 3 + 27 * W.a₆ ^ 2) ≠ 0) {Q : W.Point}
    (hnt : ∀ k : ℕ, 0 < k → k • Q ≠ 0) :
    ∃ k : ℕ, 0 < k ∧ InE1 (𝔭.valuation L) (k • Q) := by
  classical
  set v := 𝔭.valuation L with hv
  have hD0 : v (4 * (4 * W.a₄ ^ 3 + 27 * W.a₆ ^ 2)) ≠ 0 := by
    rw [Ne, Valuation.zero_iff]; exact hΔ
  obtain ⟨π, hπ, hπ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot 𝔭.ne_bot
  have hvπ : v (algebraMap (𝓞 L) L π) < 1 := (𝔭.valuation_lt_one_iff_mem (K := L) π).mpr hπ
  obtain ⟨n, hn⟩ := exists_pow_le_of_lt_one hvπ hD0
  set c : 𝓞 L := π ^ (n + 1) with hc
  have hc0 : c ≠ 0 := pow_ne_zero _ hπ0
  have hvc : v (algebraMap (𝓞 L) L c) < v (4 * (4 * W.a₄ ^ 3 + 27 * W.a₆ ^ 2)) := by
    rw [hc, map_pow, map_pow, pow_succ]
    calc v (algebraMap (𝓞 L) L π) ^ n * v (algebraMap (𝓞 L) L π)
        < v (algebraMap (𝓞 L) L π) ^ n * 1 := by
          apply mul_lt_mul_of_pos_left hvπ
          apply pow_pos
          rw [Valuation.pos_iff]
          simpa using hπ0
      _ = _ := mul_one _
      _ ≤ _ := hn
  have hvc0 : v (algebraMap (𝓞 L) L c) ≠ 0 := by
    rw [Ne, Valuation.zero_iff]; simpa using hc0
  have hvc1 : v (algebraMap (𝓞 L) L c) ≤ 1 := 𝔭.valuation_le_one c
  let γ : (ℤᵐ⁰)ˣ := Units.mk0 _ hvc0
  have happrox : ∀ z : L, v z ≤ 1 → ∃ r : 𝓞 L, v (algebraMap (𝓞 L) L r - z) < γ :=
    fun z hz => 𝔭.exists_valuation_sub_lt_of_integer (K := L) hz γ
  haveI : Finite (𝓞 L ⧸ Ideal.span {c}) :=
    Ring.HasFiniteQuotients.finiteQuotient (by rwa [Ne, Ideal.span_singleton_eq_bot])
  let res : L → 𝓞 L ⧸ Ideal.span {c} := fun z =>
    if h : v z ≤ 1 then Ideal.Quotient.mk _ (Classical.choose (happrox z h)) else 0
  have hres : ∀ z z' : L, v z ≤ 1 → v z' ≤ 1 → res z = res z' →
      v (z' - z) ≤ v (algebraMap (𝓞 L) L c) := by
    intro z z' hz hz' he
    simp only [res, dif_pos hz, dif_pos hz'] at he
    have h1 := Classical.choose_spec (happrox z hz)
    have h2 := Classical.choose_spec (happrox z' hz')
    set r := Classical.choose (happrox z hz)
    set r' := Classical.choose (happrox z' hz')
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton'] at he
    obtain ⟨w, hw⟩ := he
    have hdiff : z' - z = (algebraMap (𝓞 L) L r - z) - (algebraMap (𝓞 L) L r' - z') -
        algebraMap (𝓞 L) L (r - r') := by rw [map_sub]; ring
    rw [hdiff]
    refine (Valuation.map_sub _ _ _).trans (max_le ((Valuation.map_sub _ _ _).trans
      (max_le h1.le ?_)) ?_)
    · exact h2.le
    · rw [← hw, map_mul, map_mul]
      exact mul_le_of_le_one_left' (𝔭.valuation_le_one w)
  by_contra hno
  push_neg at hno
  -- every positive multiple is an integral point
  have hint : ∀ k : ℕ, 0 < k → ∃ x y : L, ∃ h' : W.Nonsingular x y,
      k • Q = Point.some x y h' ∧ v x ≤ 1 ∧ v y ≤ 1 := by
    intro k hk
    obtain ⟨x, y, h', hP⟩ := exists_some_of_ne_zero (hnt k hk)
    have hy : v y ≤ 1 := by
      have := hno k hk
      rw [hP, inE1_some] at this
      exact not_lt.mp this
    refine ⟨x, y, h', hP, ?_, hy⟩
    by_contra hx
    push_neg at hx
    exact absurd (one_lt_vy_of_one_lt_vx v ha hb (equation_short hW h'.1) hx) (not_lt.mpr hy)
  let xc : W.Point → L := fun P => match P with
    | .zero => 0
    | .some x _ _ => x
  let yc : W.Point → L := fun P => match P with
    | .zero => 0
    | .some _ y _ => y
  let f : ℕ → (𝓞 L ⧸ Ideal.span {c}) × (𝓞 L ⧸ Ideal.span {c}) :=
    fun k => (res (xc ((k + 1) • Q)), res (yc ((k + 1) • Q)))
  have main : ∀ i j : ℕ, i < j → f i = f j → False := by
    intro i j hij hf
    obtain ⟨x₁, y₁, h₁, hP₁, hx₁, hy₁⟩ := hint (i + 1) (Nat.succ_pos i)
    obtain ⟨x₂, y₂, h₂, hP₂, hx₂, hy₂⟩ := hint (j + 1) (Nat.succ_pos j)
    simp only [f, Prod.mk.injEq] at hf
    rw [hP₁, hP₂] at hf
    obtain ⟨hfx, hfy⟩ := hf
    have hdx := hres x₁ x₂ hx₁ hx₂ hfx
    have hdy : v (y₂ - y₁) ≤ v (algebraMap (𝓞 L) L c) := hres y₁ y₂ hy₁ hy₂ hfy
    have hE := diff_inE1_of_close v hW ha hb h₁ h₂ hx₁ hx₂ hvc1 hdx hdy hvc
    rw [← hP₁, ← hP₂, show j + 1 = (j - i) + (i + 1) by omega, add_nsmul, add_sub_cancel_right] at hE
    exact hno _ (by omega) hE
  obtain ⟨i, j, hij, hf⟩ := Finite.exists_ne_map_eq_of_infinite f
  rcases lt_or_gt_of_ne hij with h | h
  · exact main i j h hf
  · exact main j i h hf.symm

/-- At a prime containing `m`, some positive multiple of `Q` lies in `E1(𝔭)`
with `v(t)⁴ ≤ v(m)`. -/
theorem exists_good_multiple [DecidableEq L] (𝔭 : HeightOneSpectrum (𝓞 L))
    {W : WeierstrassCurve.Affine L} (hW : IsShort W)
    (ha : 𝔭.valuation L W.a₄ ≤ 1) (hb : 𝔭.valuation L W.a₆ ≤ 1)
    (hΔ : 4 * (4 * W.a₄ ^ 3 + 27 * W.a₆ ^ 2) ≠ 0) {Q : W.Point}
    (hnt : ∀ k : ℕ, 0 < k → k • Q ≠ 0) {m : ℤ} (hm0 : m ≠ 0) (hm : (m : 𝓞 L) ∈ 𝔭.asIdeal) :
    ∃ M : ℕ, 0 < M ∧ InE1 (𝔭.valuation L) (M • Q) ∧
      𝔭.valuation L (tCoord (M • Q)) ^ 4 ≤ 𝔭.valuation L (m : L) := by
  set v := 𝔭.valuation L with hv
  obtain ⟨k, hk, hkE⟩ := exists_nsmul_inE1 𝔭 hW ha hb hΔ hnt
  have hntk : ∀ n : ℕ, 0 < n → n • (k • Q) ≠ 0 := by
    intro n hn; rw [smul_smul]; exact hnt _ (Nat.mul_pos hn hk)
  have hvm : v (m : L) < 1 := valuation_intCast_lt_one 𝔭 hm
  have hvq : v ((m.natAbs : ℕ) : L) < 1 := by
    rcases Int.natAbs_eq m with h | h
    · rw [h] at hvm; simpa using hvm
    · rw [h, Int.cast_neg, Valuation.map_neg] at hvm; simpa using hvm
  obtain ⟨n, hn, hnE, hnv⟩ := exists_deep_multiple v hW ha hb hkE hntk (Int.natAbs_ne_zero.mpr hm0) hvq
    (valuation_intCast_ne_zero 𝔭 hm0)
  refine ⟨n * k, Nat.mul_pos hn hk, ?_, ?_⟩
  · rw [← smul_smul]; exact hnE
  · rw [← smul_smul]
    have h1 : v (tCoord (n • k • Q)) ≤ 1 := (tCoord_val_lt_one v hW ha hb hnE).le
    exact (pow_le_of_le_one zero_le' h1 (by norm_num)).trans hnv

/-- Local-to-global: an element integral at every prime containing `m` has a
denominator coprime to `m`. -/
theorem exists_coprime_denominator {m : 𝓞 L} (hm : m ≠ 0) (y : L)
    (hy : ∀ 𝔭 : HeightOneSpectrum (𝓞 L), m ∈ 𝔭.asIdeal → 𝔭.valuation L y ≤ 1) :
    ∃ u w : 𝓞 L, IsCoprime m w ∧ y * algebraMap (𝓞 L) L w = algebraMap (𝓞 L) L u := by
  let J : Ideal (𝓞 L) :=
    { carrier := {w | ∃ u : 𝓞 L, y * algebraMap (𝓞 L) L w = algebraMap (𝓞 L) L u}
      add_mem' := by
        rintro a b ⟨u, hu⟩ ⟨u', hu'⟩
        exact ⟨u + u', by rw [map_add, mul_add, hu, hu', map_add]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro c a ⟨u, hu⟩
        refine ⟨c * u, ?_⟩
        simp only [smul_eq_mul, map_mul]
        rw [← hu]; ring }
  have htop : J ⊔ Ideal.span {m} = ⊤ := by
    by_contra h
    obtain ⟨𝔐, hmax, hle⟩ := Ideal.exists_le_maximal _ h
    have hm𝔐 : m ∈ 𝔐 := hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self m))
    have hne : 𝔐 ≠ ⊥ := by
      intro h0; rw [h0, Ideal.mem_bot] at hm𝔐; exact hm hm𝔐
    let 𝔭 : HeightOneSpectrum (𝓞 L) := ⟨𝔐, hmax.isPrime, hne⟩
    obtain ⟨n, ⟨d, hd⟩, hnd⟩ := 𝔭.exists_primeCompl_mul_eq_of_integer (K := L) y (hy 𝔭 hm𝔐)
    have hdJ : d ∈ J := ⟨n, hnd⟩
    exact hd (hle (Ideal.mem_sup_left hdJ))
  have h1 : (1 : 𝓞 L) ∈ J ⊔ Ideal.span {m} := by rw [htop]; trivial
  obtain ⟨w, hw, z, hz, hwz⟩ := Submodule.mem_sup.mp h1
  obtain ⟨α, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  obtain ⟨u, hu⟩ := hw
  exact ⟨u, w, ⟨α, 1, by rw [one_mul, add_comm]; exact hwz⟩, hu⟩

theorem not_isUnit_two : ¬ IsUnit (2 : 𝓞 L) := by
  intro h
  have h' := h.map (Algebra.norm ℤ (S := 𝓞 L))
  rw [show (2 : 𝓞 L) = algebraMap ℤ (𝓞 L) 2 by simp, Algebra.norm_algebraMap] at h'
  rw [isUnit_pow_iff (Module.finrank_pos (R := ℤ) (M := 𝓞 L)).ne'] at h'
  rw [Int.isUnit_iff] at h'
  omega

/-- **Core approximation**, for a modulus that is not a unit. -/
theorem core_approx_nonunit [DecidableEq L] {W : WeierstrassCurve.Affine L} (hW : IsShort W)
    (ha : IsIntegral ℤ W.a₄) (hb : IsIntegral ℤ W.a₆)
    (hΔ : 4 * (4 * W.a₄ ^ 3 + 27 * W.a₆ ^ 2) ≠ 0) {Q : W.Point}
    (hnt : ∀ k : ℕ, 0 < k → k • Q ≠ 0) (j m : ℤ) (hm0 : m ≠ 0)
    (hmu : ¬ IsUnit (m : 𝓞 L)) :
    ∃ k₁ k₂ : ℕ, tCoord (k₁ • Q) ≠ 0 ∧ tCoord (k₂ • Q) ≠ 0 ∧ ∃ b d : 𝓞 L, b ≠ 0 ∧ d ≠ 0 ∧
      algebraMap (𝓞 L) L b / algebraMap (𝓞 L) L d = tCoord (k₁ • Q) / tCoord (k₂ • Q) ∧
      IsCoprime (m : 𝓞 L) d ∧ (m : 𝓞 L) ∣ b - (j : 𝓞 L) * d := by
  classical
  have hm0' : (m : 𝓞 L) ≠ 0 := by exact_mod_cast hm0
  have hPfin : {𝔭 : HeightOneSpectrum (𝓞 L) | (m : 𝓞 L) ∈ 𝔭.asIdeal}.Finite := by
    have := Ring.HasFiniteQuotients.finite_setOfPred_mem (m : 𝓞 L) hm0'
    exact this.preimage (fun a _ b _ h => HeightOneSpectrum.ext h)
  obtain ⟨𝔭₀, h𝔭₀⟩ : ∃ 𝔭 : HeightOneSpectrum (𝓞 L), (m : 𝓞 L) ∈ 𝔭.asIdeal := by
    obtain ⟨𝔐, hmax, hle⟩ := Ideal.exists_le_maximal (Ideal.span {(m : 𝓞 L)})
      (by rwa [Ne, Ideal.span_singleton_eq_top])
    have hm𝔐 := hle (Ideal.mem_span_singleton_self _)
    refine ⟨⟨𝔐, hmax.isPrime, ?_⟩, hm𝔐⟩
    intro h0; rw [h0, Ideal.mem_bot] at hm𝔐; exact hm0' hm𝔐
  have hv1 : ∀ 𝔭 : HeightOneSpectrum (𝓞 L), 𝔭.valuation L W.a₄ ≤ 1 :=
    fun 𝔭 => valuation_le_one_of_isIntegral 𝔭 ha
  have hv2 : ∀ 𝔭 : HeightOneSpectrum (𝓞 L), 𝔭.valuation L W.a₆ ≤ 1 :=
    fun 𝔭 => valuation_le_one_of_isIntegral 𝔭 hb
  have hgood : ∀ 𝔭 : HeightOneSpectrum (𝓞 L), ∃ M : ℕ, 0 < M ∧
      ((m : 𝓞 L) ∈ 𝔭.asIdeal → InE1 (𝔭.valuation L) (M • Q) ∧
        𝔭.valuation L (tCoord (M • Q)) ^ 4 ≤ 𝔭.valuation L (m : L)) := by
    intro 𝔭
    by_cases h : (m : 𝓞 L) ∈ 𝔭.asIdeal
    · obtain ⟨M, hM, h1, h2⟩ := exists_good_multiple 𝔭 hW (hv1 𝔭) (hv2 𝔭) hΔ hnt hm0 h
      exact ⟨M, hM, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨1, one_pos, fun h' => absurd h' h⟩
  choose Mf hMf hMgood using hgood
  set M := ∏ 𝔭 ∈ hPfin.toFinset, Mf 𝔭 with hM
  have hMpos : 0 < M := Finset.prod_pos (fun 𝔭 _ => hMf 𝔭)
  set R := M • Q with hR
  have hntR : ∀ k : ℕ, 0 < k → k • R ≠ 0 := by
    intro k hk; rw [hR, smul_smul]; exact hnt _ (Nat.mul_pos hk hMpos)
  have hRgood : ∀ 𝔭 : HeightOneSpectrum (𝓞 L), (m : 𝓞 L) ∈ 𝔭.asIdeal →
      InE1 (𝔭.valuation L) R ∧ 𝔭.valuation L (tCoord R) ^ 4 ≤ 𝔭.valuation L (m : L) := by
    intro 𝔭 h𝔭
    obtain ⟨hE, hle⟩ := hMgood 𝔭 h𝔭
    have hmem : 𝔭 ∈ hPfin.toFinset := by rw [Set.Finite.mem_toFinset]; exact h𝔭
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem Mf hmem
    have hRc : R = c • (Mf 𝔭 • Q) := by rw [hR, hM, hc, smul_smul, mul_comm]
    have hntM : ∀ k : ℕ, 0 < k → k • (Mf 𝔭 • Q) ≠ 0 := by
      intro k hk; rw [smul_smul]; exact hnt _ (Nat.mul_pos hk (hMf 𝔭))
    rw [hRc]
    exact ⟨(nsmul_congr _ hW (hv1 𝔭) (hv2 𝔭) hE hntM c).1,
      (pow_le_pow_left₀ zero_le' (nsmul_val_le _ hW (hv1 𝔭) (hv2 𝔭) hE hntM c) 4).trans hle⟩
  have hR0 : R ≠ 0 := by simpa using hntR 1 one_pos
  set τ := tCoord R with hτ
  have hτ0 : τ ≠ 0 :=
    tCoord_ne_zero_of_inE1 (𝔭₀.valuation L) hW (hv1 𝔭₀) (hv2 𝔭₀) (hRgood 𝔭₀ h𝔭₀).1 hR0
  -- the integer `k₁ ≡ j (mod m)`, positive
  set K₁ : ℤ := j + (m.natAbs : ℤ) * (|j| + 1) with hK₁
  have hK₁pos : 0 < K₁ := by
    have h1 : (1 : ℤ) ≤ m.natAbs := by have := Int.natAbs_pos.mpr hm0; omega
    have h2 : |j| + 1 ≤ (m.natAbs : ℤ) * (|j| + 1) :=
      le_mul_of_one_le_left (by positivity) h1
    have h3 := neg_abs_le j
    omega
  set k₁ : ℕ := K₁.toNat with hk₁def
  have hk₁ : (k₁ : ℤ) = K₁ := Int.toNat_of_nonneg hK₁pos.le
  have hk₁pos : 0 < k₁ := by omega
  have hdvd : m ∣ (k₁ : ℤ) - j := by
    rw [hk₁, hK₁, add_sub_cancel_left]
    exact (Int.dvd_natAbs.mpr dvd_rfl).mul_right _
  obtain ⟨q, hq⟩ := hdvd
  have hk₁R : InE1 (𝔭₀.valuation L) (k₁ • R) :=
    (nsmul_congr _ hW (hv1 𝔭₀) (hv2 𝔭₀) (hRgood 𝔭₀ h𝔭₀).1 hntR k₁).1
  have ht₁0 : tCoord (k₁ • R) ≠ 0 :=
    tCoord_ne_zero_of_inE1 (𝔭₀.valuation L) hW (hv1 𝔭₀) (hv2 𝔭₀) hk₁R (hntR k₁ hk₁pos)
  set z : L := tCoord (k₁ • R) / τ - j with hz
  have hmL : (m : L) ≠ 0 := by exact_mod_cast hm0
  have hzloc : ∀ 𝔭 : HeightOneSpectrum (𝓞 L), (m : 𝓞 L) ∈ 𝔭.asIdeal →
      𝔭.valuation L (z / m) ≤ 1 := by
    intro 𝔭 h𝔭
    obtain ⟨hE, hle⟩ := hRgood 𝔭 h𝔭
    have hc := (nsmul_congr (𝔭.valuation L) hW (hv1 𝔭) (hv2 𝔭) hE hntR k₁).2
    have hvτ0 : 𝔭.valuation L τ ≠ 0 := by rw [Ne, Valuation.zero_iff]; exact hτ0
    have hvm0 : 𝔭.valuation L (m : L) ≠ 0 := valuation_intCast_ne_zero 𝔭 hm0
    have h1 : 𝔭.valuation L (tCoord (k₁ • R) / τ - k₁) ≤ 𝔭.valuation L (m : L) := by
      have : tCoord (k₁ • R) / τ - k₁ = (tCoord (k₁ • R) - k₁ * τ) / τ := by
        field_simp
      rw [this, map_div₀, div_le_iff₀ (zero_lt_iff.mpr hvτ0)]
      calc 𝔭.valuation L (tCoord (k₁ • R) - k₁ * τ) ≤ 𝔭.valuation L τ ^ 5 := hc
        _ = 𝔭.valuation L τ ^ 4 * 𝔭.valuation L τ := pow_succ _ _
        _ ≤ 𝔭.valuation L (m : L) * 𝔭.valuation L τ := mul_le_mul_left hle _
    have h2 : 𝔭.valuation L (((k₁ : ℤ) : L) - j) ≤ 𝔭.valuation L (m : L) := by
      have : ((k₁ : ℤ) : L) - (j : L) = (m : L) * (q : L) := by exact_mod_cast hq
      rw [this, map_mul]
      exact mul_le_of_le_one_right' (v_intCast_le_one _ q)
    have h3 : 𝔭.valuation L z ≤ 𝔭.valuation L (m : L) := by
      have : z = (tCoord (k₁ • R) / τ - k₁) + (((k₁ : ℤ) : L) - j) := by
        rw [hz]; push_cast; ring
      rw [this]; exact (𝔭.valuation L).map_add_le h1 h2
    rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr hvm0)]
    exact h3
  obtain ⟨u, w, hcop, huw⟩ := exists_coprime_denominator hm0' (z / m) hzloc
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact hmu (isCoprime_zero_right.mp hcop)
  have hW0 : algebraMap (𝓞 L) L w ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 L) L)).mpr hw0
  refine ⟨k₁ * M, M, ?_, ?_, (j : 𝓞 L) * w + (m : 𝓞 L) * u, w, ?_, hw0, ?_, hcop, ?_⟩
  · rw [← smul_smul]; exact ht₁0
  · exact hτ0
  · intro hb0
    have : algebraMap (𝓞 L) L ((j : 𝓞 L) * w + (m : 𝓞 L) * u) = 0 := by rw [hb0, map_zero]
    rw [map_add, map_mul, map_mul, map_intCast, map_intCast, ← huw] at this
    have h' : ((j : L) + z) * algebraMap (𝓞 L) L w = 0 := by
      rw [← this]; field_simp
    rcases mul_eq_zero.mp h' with h | h
    · rw [hz] at h
      have : tCoord (k₁ • R) / τ = 0 := by linear_combination h
      exact (div_ne_zero ht₁0 hτ0) this
    · exact hW0 h
  · rw [← smul_smul, ← hR, map_add, map_mul, map_mul, map_intCast, map_intCast, ← huw]
    rw [div_eq_iff hW0]
    field_simp
    rw [hz]
    ring
  · exact ⟨u, by ring⟩

/-- **Core approximation** (any nonzero modulus). -/
theorem core_approx [DecidableEq L] {W : WeierstrassCurve.Affine L} (hW : IsShort W)
    (ha : IsIntegral ℤ W.a₄) (hb : IsIntegral ℤ W.a₆)
    (hΔ : 4 * (4 * W.a₄ ^ 3 + 27 * W.a₆ ^ 2) ≠ 0) {Q : W.Point}
    (hnt : ∀ k : ℕ, 0 < k → k • Q ≠ 0) (j m : ℤ) (hm0 : m ≠ 0) :
    ∃ k₁ k₂ : ℕ, tCoord (k₁ • Q) ≠ 0 ∧ tCoord (k₂ • Q) ≠ 0 ∧ ∃ b d : 𝓞 L, b ≠ 0 ∧ d ≠ 0 ∧
      algebraMap (𝓞 L) L b / algebraMap (𝓞 L) L d = tCoord (k₁ • Q) / tCoord (k₂ • Q) ∧
      IsCoprime (m : 𝓞 L) d ∧ (m : 𝓞 L) ∣ b - (j : 𝓞 L) * d := by
  have h2m : (2 * m : ℤ) ≠ 0 := by omega
  have hnu : ¬ IsUnit (((2 * m : ℤ)) : 𝓞 L) := by
    intro h
    push_cast at h
    exact not_isUnit_two (isUnit_of_mul_isUnit_left h)
  obtain ⟨k₁, k₂, h1, h2, b, d, hb0, hd0, he, hcop, hdvd⟩ :=
    core_approx_nonunit hW ha hb hΔ hnt j (2 * m) h2m hnu
  refine ⟨k₁, k₂, h1, h2, b, d, hb0, hd0, he, ?_, ?_⟩
  · push_cast at hcop; exact hcop.of_mul_left_right
  · push_cast at hdvd; exact (dvd_mul_left _ _).trans hdvd

end ManinKP.Approx
