module

public import Mathproof.Manin72Full.KPBlueprint
public import Mathproof.Manin72Full.GlueManin72
public import Mathproof.Manin72Full.GlueStollWeakMordellWeil
import all Mathproof.Manin72Full.GlueStollWeakMordellWeil
public import Mathproof.Manin72Full.GlueStollSelmerGroup
import all Mathproof.Manin72Full.GlueStollSelmerGroup

@[expose] public section

/-! # Zywina route, Lane E: assembly (Manin 7.2 full, lane 11)

Source: D. Zywina, *Rank one elliptic curves and rank stability*, arXiv 2505.16960 (v1), §3 (proof
of Thm 1.5) and §4 (Lemma 4.1, proof of Thm 1.2); W. Kai, *Linear patterns of prime elements in
number fields*, arXiv 2306.16983, Prop. 13.2. Blueprint: KP-BLUEPRINT.md §5 "Lane E".

* `PrimeAP3NumberField`: Kai Prop 13.2 specialised to `t = 3`, `e = (0, 1, -1)`, real-place data
  `λ_v = 1/2`, `σ_v = +1`, global centres for the `p`-adic targets, complex-place conditions
  dropped (each change only weakens Kai's statement). CLASSICAL hypothesis (complexity 1).
* `ZywinaTheorem15`: Zywina Thm 1.5, with each open `U_p` replaced by a ball around a global point
  (implied by Thm 1.5 since `K` is dense in `K_p`).
* `zywinaCore_of_theorem15` = Zywina Lemma 4.1 + §4 (PROVED).
* `ZywinaTwoDescentCounts` = Zywina (3.17); `zywinaTheorem15_of_twoDescentCounts` = (3.18) + the
  2-torsion computation `E_d(K)[2] = {0,(0,0)}` (PROVED).
* Square-class facts for the 2-descent (`ZywinaPrimeData.not_isSquare_*`) and
  `E'_d(K)[2] = ℤ/2` (`zywinaIsogenous_card_ker_two`), for lanes 7, 9, 10.
* `manin72_zywina`: Manin 7.2 from `PrimeAP3NumberField` and `ZywinaTwoDescentCounts`.
-/

namespace ManinKP

open IsDedekindDomain NumberField WeierstrassCurve

/-- `x` lies in the `p`-adic ball of radius `N(p)^{-N}` around the global point `x₀`:
`v_p(x - x₀) ≥ N`. -/
def InAdicBall {K : Type*} [Field K] [NumberField K] (p : HeightOneSpectrum (𝓞 K))
    (x₀ x : K) (N : ℕ) : Prop :=
  p.valuation K (x - x₀) ≤ WithZero.exp (-(N : ℤ))

/-- `a - b, a, a + b` are prime elements of `O_{K,S}`, no two associate. -/
def PrimeAP3Triple {K : Type*} [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K)))
    (a b : S.integer K) : Prop :=
  Prime a ∧ Prime (a + b) ∧ Prime (a - b) ∧
    ¬ Associated a (a + b) ∧ ¬ Associated a (a - b) ∧ ¬ Associated (a + b) (a - b)

def PrimeAP3NumberField : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))
    (a₀ b₀ : HeightOneSpectrum (𝓞 K) → K) (N : ℕ) (ε : ℝ), 0 < ε →
    ∃ a b : (S : Set (HeightOneSpectrum (𝓞 K))).integer K, a ≠ 0 ∧ b ≠ 0 ∧
      (∀ p ∈ S, InAdicBall p (a₀ p) (a : K) N ∧ InAdicBall p (b₀ p) (b : K) N) ∧
      (∀ (w : InfinitePlace K) (hw : w.IsReal),
        |InfinitePlace.embedding_of_isReal hw (a : K) / InfinitePlace.embedding_of_isReal hw (b : K)
            - 1 / 2| < ε ∧
          0 < InfinitePlace.embedding_of_isReal hw (b : K)) ∧
      PrimeAP3Triple (S : Set (HeightOneSpectrum (𝓞 K))) a b

def ZywinaTheorem15 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] (D : K), ¬ IsSquare D →
    ∃ (S : Finset (HeightOneSpectrum (𝓞 K))) (a₀ b₀ : HeightOneSpectrum (𝓞 K) → K) (N : ℕ),
      ∀ a b : (S : Set (HeightOneSpectrum (𝓞 K))).integer K,
        PrimeAP3Triple (S : Set (HeightOneSpectrum (𝓞 K))) a b →
        (∀ p ∈ S, InAdicBall p (a₀ p) (a : K) N ∧ InAdicBall p (b₀ p) (b : K) N) →
        (∀ (w : InfinitePlace K) (hw : w.IsReal),
          0 < InfinitePlace.embedding_of_isReal hw (a : K) ∧
            InfinitePlace.embedding_of_isReal hw (a : K) <
              InfinitePlace.embedding_of_isReal hw (b : K)) →
        Module.finrank ℤ (zywinaCurve (a : K) (b : K) 1).toAffine.Point = 1 ∧
          Module.finrank ℤ (zywinaCurve (a : K) (b : K) D).toAffine.Point = 0

theorem real_order_of_ratio_near_half {x y : ℝ} (h : |x / y - 1 / 2| < 1 / 2) (hy : 0 < y) :
    0 < x ∧ x < y := by
  rw [abs_sub_lt_iff] at h
  have h1 : 0 < x / y := by linarith
  have h2 : x / y < 1 := by linarith
  refine ⟨(div_pos_iff_of_pos_right hy).mp h1, ?_⟩
  rwa [div_lt_one hy] at h2

theorem zywinaCore_of_theorem15 (hAP : PrimeAP3NumberField) (h15 : ZywinaTheorem15) :
    ZywinaCore := by
  intro K _ _ _ D hD
  obtain ⟨S, a₀, b₀, N, h⟩ := h15 K D hD
  obtain ⟨a, b, -, hb0, hball, hreal, hP⟩ := hAP K S a₀ b₀ N (1 / 2) (by norm_num)
  have hr := h a b hP hball (fun w hw =>
    real_order_of_ratio_near_half (hreal w hw).1 (hreal w hw).2)
  have hne : ∀ x : (S : Set (HeightOneSpectrum (𝓞 K))).integer K, Prime x → (x : K) ≠ 0 :=
    fun x hx h0 => hx.ne_zero (Subtype.ext h0)
  have ha := hne a hP.1
  have hp := hne _ hP.2.1
  have hm := hne _ hP.2.2.1
  have hb : (b : K) ≠ 0 := fun h0 => hb0 (Subtype.ext h0)
  push_cast at hp hm
  refine ⟨a, b, mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hp) hm, ?_, hr.2⟩
  rw [hr.1]
  exact Nat.one_pos

theorem koymansPaganoRankStability_of_theorem15 (hAP : PrimeAP3NumberField)
    (h15 : ZywinaTheorem15) : KoymansPaganoRankStability :=
  koymansPaganoRankStability_of_zywinaCore (zywinaCore_of_theorem15 hAP h15)

theorem manin72_zywina15 (hAP : PrimeAP3NumberField) (h15 : ZywinaTheorem15) :
    ∀ {m n p : ℕ} (B : (Fin m → ℤ) →ₗ[ℤ] (Fin n → ℤ) →ₗ[ℤ] (Fin p → ℤ)), B ≠ 0 →
      ¬ ComputablePred (ManinBilinear.rawSat B) :=
  manin72 (koymansPaganoRankStability_of_theorem15 hAP h15)

end ManinKP

namespace ManinKP

open IsDedekindDomain NumberField WeierstrassCurve

section SquareClasses

variable {K : Type*} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}

theorem mem_integer_of_sq_mem {c : K} (h : c ^ 2 ∈ S.integer K) : c ∈ S.integer K := by
  intro v hv
  have h' := h v hv
  rw [map_pow] at h'
  exact (pow_le_one_iff two_ne_zero).mp h'

/-- A prime element times a cofactor it does not divide is not a square in `K`. -/
theorem not_isSquare_coe_mul_of_prime {π u : S.integer K} (hπ : Prime π) (hu : ¬ π ∣ u) :
    ¬ IsSquare ((π * u : S.integer K) : K) := by
  rintro ⟨c, hc⟩
  have hc2 : c ^ 2 ∈ S.integer K := by rw [sq, ← hc]; exact (π * u).2
  set c' : S.integer K := ⟨c, mem_integer_of_sq_mem hc2⟩
  have hcc : π * u = c' * c' := Subtype.ext (by rw [hc]; rfl)
  have hdvd : π ∣ c' := by
    rcases hπ.dvd_or_dvd (show π ∣ c' * c' from hcc ▸ dvd_mul_right π u) with h | h <;> exact h
  obtain ⟨e, he⟩ := hdvd
  apply hu
  refine ⟨e * e, ?_⟩
  have : π * u = π * (π * (e * e)) := by rw [hcc, he]; ring
  exact mul_left_cancel₀ hπ.ne_zero this

theorem prime_not_dvd_of_unit_mul {π u v : S.integer K} (hπ : Prime π) (hu : IsUnit u)
    (hv : Prime v) (hπv : ¬ Associated π v) : ¬ π ∣ u * v := by
  intro h
  rcases hπ.dvd_or_dvd h with h | h
  · exact hπ.not_unit (isUnit_of_dvd_unit h hu)
  · exact hπv (hπ.associated_of_dvd hv h)

/-- The prime-AP3 data with `2` an `S`-unit: Zywina's square-class facts
(the valuations at `q₁ = (a)` and `q₂ = (a+b)` are `1`). -/
structure ZywinaPrimeData (S : Set (HeightOneSpectrum (𝓞 K))) (a b : S.integer K) : Prop where
  two_unit : IsUnit (2 : S.integer K)
  pa : Prime a
  pp : Prime (a + b)
  pm : Prime (a - b)
  ap : ¬ Associated a (a + b)
  am : ¬ Associated a (a - b)
  pmm : ¬ Associated (a + b) (a - b)

variable {a b : S.integer K}

@[simp] theorem coe_two_integer : ((2 : S.integer K) : K) = 2 := rfl
@[simp] theorem coe_four_integer : ((4 : S.integer K) : K) = 4 := rfl

theorem ZywinaPrimeData.not_isSquare_two_a_plus (h : ZywinaPrimeData S a b) :
    ¬ IsSquare (2 * (a : K) * ((a : K) + b)) := by
  have := not_isSquare_coe_mul_of_prime h.pa
    (prime_not_dvd_of_unit_mul h.pa h.two_unit h.pp h.ap)
  convert this using 2
  push_cast; simp only [coe_two_integer, coe_four_integer]; ring

theorem ZywinaPrimeData.not_isSquare_two_a_minus (h : ZywinaPrimeData S a b) :
    ¬ IsSquare (2 * (a : K) * ((a : K) - b)) := by
  have := not_isSquare_coe_mul_of_prime h.pa
    (prime_not_dvd_of_unit_mul h.pa h.two_unit h.pm h.am)
  convert this using 2
  push_cast; simp only [coe_two_integer, coe_four_integer]; ring

theorem ZywinaPrimeData.not_isSquare_neg_two_a_plus (h : ZywinaPrimeData S a b) :
    ¬ IsSquare (-2 * (a : K) * ((a : K) + b)) := by
  have := not_isSquare_coe_mul_of_prime h.pa
    (prime_not_dvd_of_unit_mul h.pa h.two_unit.neg h.pp h.ap)
  convert this using 2
  push_cast; simp only [coe_two_integer, coe_four_integer]; ring

/-- `2a(a-b) · (-2a(a+b))` is not a square (valuation `1` at `(a+b)`): the classes of
`δ̂(P₀)` and `δ̂(P₁)` are independent (Zywina, proof of Lemma 3.11). -/
theorem ZywinaPrimeData.not_isSquare_prod (h : ZywinaPrimeData S a b) :
    ¬ IsSquare (2 * (a : K) * ((a : K) - b) * (-2 * (a : K) * ((a : K) + b))) := by
  have hpa : ¬ (a + b) ∣ a := fun hd => h.ap (h.pp.associated_of_dvd h.pa hd).symm
  have hpm : ¬ (a + b) ∣ (a - b) := fun hd => h.pmm (h.pp.associated_of_dvd h.pm hd)
  have h4 : IsUnit (-4 : S.integer K) := by
    have : (-4 : S.integer K) = -(2 * 2) := by norm_num
    rw [this]; exact (h.two_unit.mul h.two_unit).neg
  have hu : ¬ (a + b) ∣ (-4) * (a * a) * (a - b) := by
    intro hd
    rcases h.pp.dvd_or_dvd hd with hd | hd
    · rcases h.pp.dvd_or_dvd hd with hd | hd
      · exact h.pp.not_unit (isUnit_of_dvd_unit hd h4)
      · rcases h.pp.dvd_or_dvd hd with hd | hd <;> exact hpa hd
    · exact hpm hd
  have := not_isSquare_coe_mul_of_prime h.pp hu
  convert this using 2
  push_cast; simp only [coe_two_integer, coe_four_integer]; ring

/-- Unit-twisted version: `π · u · D` with `D` an `S`-unit. -/
theorem not_isSquare_coe_mul_unit_of_prime {π u D : S.integer K} (hπ : Prime π)
    (hu : ¬ π ∣ u) (hD : IsUnit D) : ¬ IsSquare ((π * (u * D) : S.integer K) : K) := by
  refine not_isSquare_coe_mul_of_prime hπ fun hd => hu ?_
  obtain ⟨D', hD'⟩ := hD.exists_right_inv
  have := dvd_mul_of_dvd_left hd D'
  rwa [mul_assoc, hD', mul_one] at this

end SquareClasses

section TwoTorsion

variable {K : Type*} [Field K]

theorem isSquare_of_isSquare_mul_sq {x y : K} (hy : y ≠ 0) (h : IsSquare (x * y ^ 2)) :
    IsSquare x := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c / y, by field_simp; linear_combination hc⟩

/-- `y² = x(x² + A x + B)` with `A² - 4B` not a square has exactly the two `2`-torsion points
`0, (0,0)`. -/
theorem card_ker_two_eq_two [DecidableEq K] (W : Affine K) [W.IsCharNeTwoNF] [W.IsElliptic]
    (h6 : W.a₆ = 0) (hns : ¬ IsSquare (W.a₂ ^ 2 - 4 * W.a₄)) :
    Nat.card (nsmulAddMonoidHom (α := W.Point) 2).ker = 2 := by
  rw [WeierstrassCurve.Affine.card_ker_nsmul_two (W := W)]
  have : Nat.card {x : K // W.f.eval x = 0} = 1 := by
    rw [Nat.card_eq_one_iff_exists]
    refine ⟨⟨0, by simp [WeierstrassCurve.Affine.f, h6]⟩, fun ⟨y, hy⟩ => Subtype.ext ?_⟩
    simp only [WeierstrassCurve.Affine.f, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, h6, add_zero] at hy
    by_contra hy0
    have hq : y ^ 2 + W.a₂ * y + W.a₄ = 0 := by
      have : y * (y ^ 2 + W.a₂ * y + W.a₄) = 0 := by linear_combination hy
      exact (mul_eq_zero.mp this).resolve_left hy0
    exact hns ⟨2 * y + W.a₂, by linear_combination (-4) * hq⟩
  rw [this]

variable [CharZero K] [DecidableEq K]

/-- `E_d(K)[2] = {0, (0,0)}` when `2a(a+b)` is not a square (Zywina, end of §3.3). -/
theorem zywinaCurve_card_ker_two {a b d : K} (hab : a * b * (a + b) * (a - b) ≠ 0) (hd : d ≠ 0)
    (hns : ¬ IsSquare (2 * a * (a + b))) :
    haveI := zywinaCurve_isElliptic hab hd
    haveI : (zywinaCurve a b d).toAffine.IsCharNeTwoNF := ⟨rfl, rfl⟩
    Nat.card (nsmulAddMonoidHom (α := (zywinaCurve a b d).toAffine.Point) 2).ker = 2 := by
  haveI := zywinaCurve_isElliptic hab hd
  haveI : (zywinaCurve a b d).toAffine.IsCharNeTwoNF := ⟨rfl, rfl⟩
  have hp : a + b ≠ 0 := fun h => hab (by rw [h]; ring)
  refine card_ker_two_eq_two _ rfl fun hsq => hns (isSquare_of_isSquare_mul_sq
    (y := 2 * (a + b) * d) (by simp [hp, hd]) ?_)
  convert hsq using 1
  simp only [zywinaCurve, WeierstrassCurve.toAffine]
  ring

/-- `E'_d(K)[2] = {0, (0,0)}` for `E'_d : y² = x³ - 8a(a+b)d x² + 8a(a+b)³d² x` (any model
with these coefficients) when `2a(a-b)` is not a square. -/
theorem zywinaIsogenous_card_ker_two {a b d : K} (W : Affine K) [W.IsCharNeTwoNF] [W.IsElliptic]
    (h2 : W.a₂ = -8 * a * (a + b) * d) (h4 : W.a₄ = 8 * a * (a + b) ^ 3 * d ^ 2) (h6 : W.a₆ = 0)
    (hp : a + b ≠ 0) (hd : d ≠ 0) (hns : ¬ IsSquare (2 * a * (a - b))) :
    Nat.card (nsmulAddMonoidHom (α := W.Point) 2).ker = 2 := by
  refine card_ker_two_eq_two W h6 fun hsq => hns (isSquare_of_isSquare_mul_sq
    (y := 4 * (a + b) * d) (by simp [hp, hd]) ?_)
  convert hsq using 1
  rw [h2, h4]
  ring

end TwoTorsion

end ManinKP
namespace ManinKP

open IsDedekindDomain NumberField WeierstrassCurve

/-- Fidelity: in a domain, "`x` generates a nonzero prime ideal" is `Prime x`, and two prime
elements generate the same ideal iff they are associated. So `PrimeAP3Triple` is literally
"`a, a+b, a-b` generate distinct nonzero prime ideals of `O_{K,S}`" (Zywina Thm 1.5). -/
theorem prime_iff_span_isPrime_ne_bot {R : Type*} [CommRing R] [IsDomain R] (x : R) :
    Prime x ↔ (Ideal.span {x}).IsPrime ∧ Ideal.span {x} ≠ ⊥ := by
  constructor
  · intro hx
    exact ⟨(Ideal.span_singleton_prime hx.ne_zero).mpr hx,
      by rw [Ne, Ideal.span_singleton_eq_bot]; exact hx.ne_zero⟩
  · rintro ⟨h1, h2⟩
    have hx : x ≠ 0 := by rintro rfl; exact h2 (by simp)
    exact (Ideal.span_singleton_prime hx).mp h1

theorem associated_iff_span_eq {R : Type*} [CommRing R] [IsDomain R] (x y : R) :
    Associated x y ↔ Ideal.span {x} = Ideal.span {y} :=
  Ideal.span_singleton_eq_span_singleton.symm

section Counts

variable {K : Type*} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}

theorem PrimeAP3Triple.coe_ne_zero {a b : S.integer K} (h : PrimeAP3Triple S a b) :
    (a : K) * b * (a + b) * (a - b) ≠ 0 := by
  have hne : ∀ x : S.integer K, Prime x → (x : K) ≠ 0 :=
    fun x hx h0 => hx.ne_zero (Subtype.ext h0)
  have ha := hne a h.1
  have hp := hne _ h.2.1
  have hm := hne _ h.2.2.1
  have hb : (b : K) ≠ 0 := by
    intro hb0
    have : b = 0 := Subtype.ext hb0
    exact h.2.2.2.1 (by rw [this, add_zero])
  push_cast at hp hm
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hp) hm

theorem PrimeAP3Triple.zywinaPrimeData {a b : S.integer K} (h : PrimeAP3Triple S a b)
    (h2 : IsUnit (2 : S.integer K)) : ZywinaPrimeData S a b :=
  ⟨h2, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

end Counts

/-- Zywina (3.18): for `E(K)` finitely generated with `E(K)[2] = ℤ/2`,
`#E(K)/2E(K) = 2^(rk + 1)`. -/
theorem index_two_eq_of_card_ker_two {K : Type*} [Field K] [NumberField K] [DecidableEq K]
    (W : Affine K) [W.IsElliptic]
    (hker : Nat.card (nsmulAddMonoidHom (α := W.Point) 2).ker = 2) :
    (nsmulAddMonoidHom (α := W.Point) 2).range.index = 2 ^ (Module.finrank ℤ W.Point + 1) := by
  haveI : AddGroup.FG W.Point := WeierstrassCurve.Affine.fg_point_of_numberField (W := W)
  rw [AddSubgroup.index_range_nsmul_of_fg_stoll W.Point two_ne_zero, hker, pow_succ]

/-- **Zywina (3.17)**, the output of the 2-descent of §3.3 (Lemmas 3.9–3.11):
there are `S` (containing the primes above `2`) and `p`-adic balls around global points such
that for every admissible `(a, b)`, `#E₁(K)/2E₁(K) = 4` and `#E_D(K)/2E_D(K) = 2`. This is the
joint deliverable of lanes 7 (`rank_add_two_eq`/`ker_isoKummer`), 8 (local images),
9 (`phiSelmer_eq`) and 10 (φ̂ side). -/
def ZywinaTwoDescentCounts : Prop :=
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
        (nsmulAddMonoidHom (α := (zywinaCurve (a : K) (b : K) 1).toAffine.Point) 2).range.index
            = 4 ∧
          (nsmulAddMonoidHom (α := (zywinaCurve (a : K) (b : K) D).toAffine.Point) 2).range.index
            = 2

/-- Rank from the 2-descent count, for Zywina's curves (end of §3.3). -/
theorem zywinaCurve_finrank_of_index {K : Type*} [Field K] [NumberField K] [DecidableEq K]
    {S : Set (HeightOneSpectrum (𝓞 K))} {a b : S.integer K} (h : ZywinaPrimeData S a b)
    (hab : (a : K) * b * (a + b) * (a - b) ≠ 0) {d : K} (hd : d ≠ 0) {r : ℕ}
    (hidx : (nsmulAddMonoidHom (α := (zywinaCurve (a : K) (b : K) d).toAffine.Point) 2).range.index
      = 2 ^ (r + 1)) :
    Module.finrank ℤ (zywinaCurve (a : K) (b : K) d).toAffine.Point = r := by
  haveI := zywinaCurve_isElliptic hab hd
  have hk := zywinaCurve_card_ker_two hab hd h.not_isSquare_two_a_plus
  rw [index_two_eq_of_card_ker_two _ hk] at hidx
  exact Nat.succ_injective (Nat.pow_right_injective (le_refl 2) hidx)

theorem zywinaTheorem15_of_twoDescentCounts (h : ZywinaTwoDescentCounts) : ZywinaTheorem15 := by
  intro K _ _ _ D hD
  obtain ⟨S, a₀, b₀, N, h2, hS⟩ := h K D hD
  refine ⟨S, a₀, b₀, N, fun a b hP hball hreal => ?_⟩
  obtain ⟨i1, iD⟩ := hS a b hP hball hreal
  have hZ := hP.zywinaPrimeData h2
  have hab := hP.coe_ne_zero
  have hD0 : D ≠ 0 := by rintro rfl; exact hD ⟨0, by ring⟩
  exact ⟨zywinaCurve_finrank_of_index hZ hab one_ne_zero (r := 1) (by rw [i1]; norm_num),
    zywinaCurve_finrank_of_index hZ hab hD0 (r := 0) (by rw [iD]; norm_num)⟩

theorem zywinaCore_of_twoDescentCounts (hAP : PrimeAP3NumberField)
    (h : ZywinaTwoDescentCounts) : ZywinaCore :=
  zywinaCore_of_theorem15 hAP (zywinaTheorem15_of_twoDescentCounts h)

/-- **Manin's Conjecture 7.2 via Zywina** (arXiv 2505.16960, Thm 1.2 = Thm 1.5 + Lemma 4.1):
from Kai's prime-AP3 theorem and the 2-descent counts (3.17). -/
theorem manin72_zywina (hAP : PrimeAP3NumberField) (h : ZywinaTwoDescentCounts) :
    ∀ {m n p : ℕ} (B : (Fin m → ℤ) →ₗ[ℤ] (Fin n → ℤ) →ₗ[ℤ] (Fin p → ℤ)), B ≠ 0 →
      ¬ ComputablePred (ManinBilinear.rawSat B) :=
  manin72 (koymansPaganoRankStability_of_zywinaCore (zywinaCore_of_twoDescentCounts hAP h))

end ManinKP

