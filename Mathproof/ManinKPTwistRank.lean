module

public import Mathproof.ManinKPEllipticFixed
public import Mathlib.GroupTheory.FiniteAbelian.Basic

@[expose] public section

namespace ManinKP

open WeierstrassCurve.Affine
open scoped WeierstrassCurve.Affine

section QuadraticTwist

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [DecidableEq K] [DecidableEq L]
variable (W : WeierstrassCurve.Affine K)

/-- The quadratic twist in a model with no mixed or linear (y)-terms. -/
def shortQuadraticTwist (d : K) : WeierstrassCurve.Affine K :=
  ⟨0, d * W.a₂, 0, d ^ 2 * W.a₄, d ^ 3 * W.a₆⟩

def pointCoordinates {F : Type*} [Field F] {V : WeierstrassCurve.Affine F}
    (P : V.Point) : Option (F × F) :=
  match P with
  | .zero => none
  | .some x y _ => some (x, y)

theorem pointCoordinates_injective {F : Type*} [Field F]
    {V : WeierstrassCurve.Affine F} :
    Function.Injective (pointCoordinates (V := V)) := by
  intro P Q h
  cases P <;> cases Q <;> simp_all [pointCoordinates]

omit [DecidableEq L] in
theorem scalePointCoordinates_injective (t : L) (ht : t ≠ 0) :
    Function.Injective
      (Option.map (fun p : L × L => (t ^ 2 * p.1, t ^ 3 * p.2))) := by
  rintro (_ | ⟨x, y⟩) (_ | ⟨a, b⟩) h
  any_goals rfl
  all_goals simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
  · contradiction
  · contradiction
  · rw [mul_right_inj' (pow_ne_zero 2 ht), mul_right_inj' (pow_ne_zero 3 ht)] at h
    simp [h.1, h.2]

omit [DecidableEq K] in
/-- Every anti-invariant point injects into the quadratic twist's base-field
points. Only coordinate injectivity is required for the rank-zero application. -/
theorem ellipticAnti_injects_twist [FiniteDimensional K L] [IsGalois K L]
    (h1 : W.a₁ = 0) (h3 : W.a₃ = 0)
    (d : K) (t : L) (ht : t ≠ 0) (ht2 : t ^ 2 = algebraMap K L d)
    (hd : Module.finrank K L = 2) (s : L ≃ₐ[K] L) (hs : s ≠ 1) (hst : s t = -t)
    [((shortQuadraticTwist W d)⁄K).IsElliptic] :
    Nonempty (involutionAnti (ellipticGaloisAction W s) ↪
      ((shortQuadraticTwist W d)⁄K).Point) := by
  classical
  let D := shortQuadraticTwist W d
  let f := algebraMap K L
  let sc (p : L × L) := (t ^ 2 * p.1, t ^ 3 * p.2)
  let ec (p : K × K) := (f p.1, f p.2)
  have fixed := mem_range_of_quadraticAut_fixed hd s hs
  have hQ (P : involutionAnti (ellipticGaloisAction W s)) :
      ∃ Q : (D⁄K).Point, Option.map ec (pointCoordinates Q) =
        Option.map sc (pointCoordinates P.val) := by
    obtain ⟨P, hP⟩ := P
    have ha : ellipticGaloisAction W s P = -P :=
      eq_neg_of_add_eq_zero_left (show ellipticGaloisAction W s P + P = 0 from hP)
    cases P with
    | zero => exact ⟨0, rfl⟩
    | some x y hxy =>
      have he : (W⁄L).negY x y = -y := by
        change -y - f W.a₁ * x - f W.a₃ = -y
        simp [h1, h3]
      have hxy' : s.toAlgHom x = x ∧ s.toAlgHom y = (W⁄L).negY x y := by
        change Point.map s.toAlgHom (Point.some x y hxy) = -Point.some x y hxy at ha
        simpa only [Point.map_some, Point.neg_some, Point.some.injEq] using ha
      have hx : s x = x := hxy'.1
      have hy : s y = -y := hxy'.2.trans he
      have hsx : s (t ^ 2 * x) = t ^ 2 * x := by
        rw [map_mul, map_pow, hst, hx]
        ring
      have hsy : s (t ^ 3 * y) = t ^ 3 * y := by
        rw [map_mul, map_pow, hst, hy]
        ring
      obtain ⟨a, ha⟩ := fixed _ hsx
      obtain ⟨b, hb⟩ := fixed _ hsy
      have old : y ^ 2 = x ^ 3 + f W.a₂ * x ^ 2 + f W.a₄ * x + f W.a₆ := by
        have h := ((W⁄L).equation_iff x y).mp hxy.1
        change y ^ 2 + f W.a₁ * x * y + f W.a₃ * y =
          x ^ 3 + f W.a₂ * x ^ 2 + f W.a₄ * x + f W.a₆ at h
        simpa [h1, h3] using h
      have new : (D⁄L).Equation (f a) (f b) := by
        rw [(D⁄L).equation_iff, ha, hb]
        change (t ^ 3 * y) ^ 2 + f 0 * (t ^ 2 * x) * (t ^ 3 * y) +
          f 0 * (t ^ 3 * y) =
          (t ^ 2 * x) ^ 3 + f (d * W.a₂) * (t ^ 2 * x) ^ 2 +
            f (d ^ 2 * W.a₄) * (t ^ 2 * x) + f (d ^ 3 * W.a₆)
        simp only [map_zero, zero_mul, add_zero, map_mul, map_pow]
        have htd : f d = t ^ 2 := ht2.symm
        rw [htd]
        calc
          (t ^ 3 * y) ^ 2 = t ^ 6 * y ^ 2 := by ring
          _ = _ := by rw [old]; ring
      have hab := (D.baseChange_equation (Algebra.ofId K L).injective a b).mp new
      exact ⟨Point.some a b ((D⁄K).equation_iff_nonsingular.mp hab), by
        exact congrArg some (Prod.ext ha hb)⟩
  choose g hg using hQ
  refine ⟨⟨g, fun P Q h => Subtype.ext (pointCoordinates_injective ?_)⟩⟩
  exact scalePointCoordinates_injective t ht ((hg P).symm.trans ((congrArg
    (fun X => Option.map ec (pointCoordinates X)) h).trans (hg Q)))

/-- A rank-zero twist over the base field certifies rank stability over the
quadratic field. The proof only uses finite generation of the two point
groups and coordinate scaling on the anti-invariant set. -/
theorem elliptic_rank_stable_of_twist_rank_zero [FiniteDimensional K L] [IsGalois K L]
    [Module.Finite ℤ (W⁄L).Point]
    (h1 : W.a₁ = 0) (h3 : W.a₃ = 0)
    (d : K) (t : L) (ht : t ≠ 0) (ht2 : t ^ 2 = algebraMap K L d)
    (hd : Module.finrank K L = 2) (s : L ≃ₐ[K] L) (hs : s ≠ 1) (hst : s t = -t)
    [((shortQuadraticTwist W d)⁄K).IsElliptic]
    [Module.Finite ℤ ((shortQuadraticTwist W d)⁄K).Point]
    (hrank : Module.finrank ℤ ((shortQuadraticTwist W d)⁄K).Point = 0) :
    Module.finrank ℤ (W⁄K).Point = Module.finrank ℤ (W⁄L).Point := by
  classical
  let A := involutionAnti (ellipticGaloisAction W s)
  have htors := Module.finrank_eq_zero_iff_isTorsion.mp hrank
  let : Finite ((shortQuadraticTwist W d)⁄K).Point := by
    apply Module.finite_of_fg_torsion
    exact htors
  obtain ⟨g⟩ := ellipticAnti_injects_twist W h1 h3 d t ht ht2 hd s hs hst
  let : Finite A := Finite.of_injective g g.injective
  let : Fintype A := Fintype.ofFinite A
  apply (elliptic_finrank_quadratic_eq_iff W hd s hs).mpr
  intro P
  refine ⟨⟨(Fintype.card A : ℤ), mem_nonZeroDivisors_of_ne_zero ?_⟩, ?_⟩
  · exact_mod_cast Fintype.card_ne_zero
  · change (Fintype.card A : ℤ) • P = 0
    exact_mod_cast (card_nsmul_eq_zero : Fintype.card A • P = 0)

/-- A nonsquare twist parameter and any of its square roots in the
quadratic extension supply the required action on the root. -/
theorem elliptic_rank_stable_of_nonsquare_twist_rank_zero [FiniteDimensional K L] [IsGalois K L]
    [Module.Finite ℤ (W⁄L).Point]
    (h1 : W.a₁ = 0) (h3 : W.a₃ = 0)
    (d : K) (hdns : ¬ IsSquare d) (t : L) (ht2 : t ^ 2 = algebraMap K L d)
    (hd : Module.finrank K L = 2)
    [((shortQuadraticTwist W d)⁄K).IsElliptic]
    [Module.Finite ℤ ((shortQuadraticTwist W d)⁄K).Point]
    (hrank : Module.finrank ℤ ((shortQuadraticTwist W d)⁄K).Point = 0) :
    Module.finrank ℤ (W⁄K).Point = Module.finrank ℤ (W⁄L).Point := by
  have hc := (IsGalois.card_aut_eq_finrank K L).trans hd
  obtain ⟨s, hs, _⟩ := (Nat.card_eq_two_iff' (1 : L ≃ₐ[K] L)).mp hc
  have ht : t ≠ 0 := by
    intro h
    apply hdns
    have hz : algebraMap K L d = algebraMap K L 0 := by simpa [h] using ht2.symm
    exact ⟨0, by simpa using (algebraMap K L).injective hz⟩
  have hs2 : (s t) ^ 2 = t ^ 2 := by
    rw [← map_pow, ht2, AlgEquiv.commutes]
  have hst : s t = -t := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs2 with hx | hx
    · exfalso
      obtain ⟨a, ha⟩ := mem_range_of_quadraticAut_fixed hd s hs t hx
      apply hdns
      rw [← ha, ← map_pow] at ht2
      exact (isSquare_iff_exists_sq d).2 ⟨a, ((algebraMap K L).injective ht2).symm⟩
    · exact hx
  exact elliptic_rank_stable_of_twist_rank_zero W h1 h3 d t ht ht2 hd s hs hst hrank

end QuadraticTwist

end ManinKP


