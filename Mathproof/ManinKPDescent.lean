module

public import Mathproof.ManinKPAnalytic
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.Algebra.MvPolynomial.Eval

@[expose] public section

open scoped BigOperators NumberField
open NumberField

namespace ManinKP

section Descent

universe u
variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]

/-- Applying a linear map coefficientwise after substitution commutes with
evaluating at base-ring inputs. -/
theorem eval_linear_coefficients {σ : Type u} (t : A →ₗ[R] R)
    (q : MvPolynomial σ A) (w : σ → R) :
    MvPolynomial.eval w
      (∑ s ∈ q.support, MvPolynomial.monomial s (t (q.coeff s))) =
    t (MvPolynomial.eval (algebraMap R A ∘ w) q) := by
  classical
  calc
    _ = ∑ s ∈ q.support, t (q.coeff s) * s.prod (fun i e => w i ^ e) := by
      simp [MvPolynomial.eval_monomial]
    _ = t (∑ s ∈ q.support, q.coeff s *
        s.prod (fun i e => (algebraMap R A ∘ w) i ^ e)) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro s _
      have he : s.prod (fun i e => (algebraMap R A ∘ w) i ^ e) =
          algebraMap R A (s.prod fun i e => w i ^ e) := by
        simp [Finsupp.prod]
      rw [he, mul_comm (q.coeff s), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
    _ = _ := by congr 1

/-- Finite existential polynomial systems descend along a ring map when the
extension has a finite spanning family and finitely many linear zero tests. -/
theorem systemDiophantine_preimage_of_linear_tests
    {I J : Type u} [Fintype I] [Finite J]
    (b : I → A) (t : J → A →ₗ[R] R)
    (hb : Function.Surjective (fun c : I → R => ∑ i, c i • b i))
    (ht : ∀ z : A, (∀ j, t j z = 0) → z = 0)
    {S : Set A} (h : SystemDiophantine.{u,u} S) :
    SystemDiophantine.{u,u} ((algebraMap R A) ⁻¹' S) := by
  classical
  obtain ⟨m, n, hm, hn, p, hp⟩ := h
  let : Finite m := hm
  let : Finite n := hn
  let σ := Unit ⊕ (n × I)
  let g : Unit ⊕ n → MvPolynomial σ A :=
    Sum.elim (fun _ => MvPolynomial.X (Sum.inl ())) fun k =>
      ∑ i, MvPolynomial.C (b i) * MvPolynomial.X (Sum.inr (k, i))
  let q (l : m) := MvPolynomial.eval₂ MvPolynomial.C g (p l)
  let Q (j : m × J) : MvPolynomial σ R :=
    ∑ s ∈ (q j.1).support, MvPolynomial.monomial s (t j.2 ((q j.1).coeff s))
  let lift (w : n × I → R) (k : n) : A := ∑ i, w (k, i) • b i
  let ev (x : R) (w : n × I → R) : σ → R := Sum.elim (fun _ => x) w
  have he (x : R) (w : n × I → R) (j : m × J) :
      MvPolynomial.eval (ev x w) (Q j) =
      t j.2 (MvPolynomial.eval (Sum.elim (fun _ => algebraMap R A x) (lift w)) (p j.1)) := by
    rw [show Q j = _ from rfl, eval_linear_coefficients]
    congr 1
    change MvPolynomial.eval (algebraMap R A ∘ ev x w)
      (MvPolynomial.eval₂ MvPolynomial.C g (p j.1)) = _
    rw [← MvPolynomial.eval_assoc]
    congr 2
    funext v
    cases v with
    | inl e => cases e; simp [g, ev, Function.comp_apply]
    | inr k =>
      simp [g, ev, lift, Function.comp_apply, Algebra.smul_def, mul_comm]
  refine ⟨m × J, n × I, inferInstance, inferInstance, Q, fun x => ?_⟩
  constructor
  · intro hx
    obtain ⟨w, hw⟩ := (hp (algebraMap R A x)).mp hx
    choose c hc using fun k => hb (w k)
    let w' : n × I → R := fun k => c k.1 k.2
    have hw' : lift w' = w := funext hc
    exact ⟨w', fun j => by
      change MvPolynomial.eval (ev x w') (Q j) = 0
      rw [he, hw', hw, map_zero]⟩
  · rintro ⟨w, hw⟩
    apply (hp (algebraMap R A x)).mpr
    refine ⟨lift w, fun l => ht _ fun j => ?_⟩
    exact (he x w (l,j)).symm.trans (hw (l,j))

end Descent

section NumberRings

universe u
variable (K L : Type u) [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L]

noncomputable def integerTrace (v : 𝓞 L) : 𝓞 L →ₗ[𝓞 K] 𝓞 K where
  toFun x := ⟨Algebra.trace K L ((x : L) * (v : L)), by
    let : IsScalarTower ℤ K L := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
    exact Algebra.isIntegral_trace ((x : 𝓞 L).property.mul v.property)⟩
  map_add' x y := Subtype.ext (by
    change Algebra.trace K L (((x : L) + (y : L)) * (v : L)) =
      Algebra.trace K L ((x : L) * (v : L)) + Algebra.trace K L ((y : L) * (v : L))
    rw [add_mul, map_add])
  map_smul' c x := Subtype.ext (by
    change Algebra.trace K L
      (algebraMap K L (c : K) * (x : L) * (v : L)) =
        (c : K) * Algebra.trace K L ((x : L) * (v : L))
    rw [mul_assoc]
    simpa only [Algebra.smul_def, smul_eq_mul, Algebra.algebraMap_self_apply] using (Algebra.trace K L).map_smul (c : K) ((x : L) * (v : L)))

theorem integerTrace_separates (x : 𝓞 L)
    (hx : ∀ i, integerTrace K L (RingOfIntegers.basis L i) x = 0) : x = 0 := by
  let : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let t := (Algebra.traceForm K L (x : L)).restrictScalars ℚ
  have ht : t = 0 := by
    apply (NumberField.integralBasis L).ext
    intro i
    change Algebra.traceForm K L (x : L) (NumberField.integralBasis L i) = 0
    rw [NumberField.integralBasis_apply, Algebra.traceForm_apply]
    exact congrArg Subtype.val (hx i)
  exact Subtype.ext ((traceForm_nondegenerate K L).1 _ fun y =>
    LinearMap.congr_fun ht y)

/-- Restrict a Diophantine set over a larger number ring to its preimage in
a smaller number ring. The relative ring of integers need not be free. -/
theorem systemDiophantine_ringOfIntegers_algebraMap_preimage {S : Set (𝓞 L)}
    (h : SystemDiophantine.{u,u} S) :
    SystemDiophantine.{u,u} ((algebraMap (𝓞 K) (𝓞 L)) ⁻¹' S) := by
  classical
  let I := Module.Free.ChooseBasisIndex ℤ (𝓞 L)
  let : Fintype I := Fintype.ofFinite I
  let b := RingOfIntegers.basis L
  apply systemDiophantine_preimage_of_linear_tests b (fun i => integerTrace K L (b i))
  · intro x
    refine ⟨fun i => (b.repr x i : 𝓞 K), ?_⟩
    simp only [Int.cast_smul_eq_zsmul]
    exact b.sum_repr x
  · exact integerTrace_separates K L
  · exact h

omit [Algebra K L] in
/-- A ring-hom formulation of restriction for later field descent. -/
theorem systemDiophantine_ringOfIntegers_preimage (f : K →+* L) {S : Set (𝓞 L)}
    (h : SystemDiophantine.{u,u} S) :
    SystemDiophantine.{u,u} (RingOfIntegers.mapRingHom f ⁻¹' S) := by
  let : Algebra K L := f.toAlgebra
  exact systemDiophantine_ringOfIntegers_algebraMap_preimage K L h

end NumberRings
end ManinKP

