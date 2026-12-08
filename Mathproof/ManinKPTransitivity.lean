module

public import Mathproof.ManinKPAnalytic
public import Mathlib.Algebra.MvPolynomial.Eval

@[expose] public section

namespace ManinKP

universe u v w
variable {A : Type u} {B : Type v} [CommRing A] [CommRing B]

/-- An existential polynomial definition over a smaller ring transfers to a larger
ring by imposing membership in the smaller ring on each input and witness. -/
theorem systemDiophantine_image (f : A →+* B) (hf : Function.Injective f)
    (hR : SystemDiophantine.{v,w} (Set.range f)) {S : Set A}
    (hS : SystemDiophantine.{u,w} S) : SystemDiophantine.{v,w} (f '' S) := by
  classical
  obtain ⟨m, n, hm, hn, p, hp⟩ := hS
  obtain ⟨r, s, hr, hs, q, hq⟩ := hR
  let := hm
  let := hn
  let := hr
  let := hs
  let W := n ⊕ ((Unit ⊕ n) × s)
  let j : Unit ⊕ n → Unit ⊕ W := Sum.map id Sum.inl
  let k (a : Unit ⊕ n) : Unit ⊕ s → Unit ⊕ W :=
    Sum.elim (fun _ => j a) (fun i => Sum.inr (Sum.inr (a, i)))
  let pol : m ⊕ ((Unit ⊕ n) × r) → MvPolynomial (Unit ⊕ W) B :=
    Sum.elim (fun i => MvPolynomial.rename j (MvPolynomial.map f (p i)))
      (fun z => MvPolynomial.rename (k z.1) (q z.2))
  refine ⟨m ⊕ ((Unit ⊕ n) × r), W, inferInstance, inferInstance, pol, fun b => ?_⟩
  let atB (b : B) (z : W → B) : Unit ⊕ W → B := Sum.elim (fun _ => b) z
  have hj (z : W → B) : atB b z ∘ j =
      Sum.elim (fun _ => b) (fun i => z (Sum.inl i)) := by
    funext a
    cases a <;> rfl
  have hk (z : W → B) (a : Unit ⊕ n) : atB b z ∘ k a =
      Sum.elim (fun _ => (atB b z ∘ j) a) (fun i => z (Sum.inr (a, i))) := by
    funext i
    cases i <;> rfl
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨y, hy⟩ := (hp a).mp ha
    let x : Unit ⊕ n → A := Sum.elim (fun _ => a) y
    have hs (i : Unit ⊕ n) := (hq (f (x i))).mp ⟨x i, rfl⟩
    choose w hw using hs
    let z : W → B := Sum.elim (f ∘ y) (fun i => w i.1 i.2)
    have he : atB (f a) z ∘ j = f ∘ x := by
      funext i
      cases i <;> rfl
    refine ⟨z, fun i => ?_⟩
    change MvPolynomial.eval (atB (f a) z) (pol i) = 0
    cases i with
    | inl i =>
      change MvPolynomial.eval (atB (f a) z)
        (MvPolynomial.rename j (MvPolynomial.map f (p i))) = 0
      rw [MvPolynomial.eval_rename, he, ← MvPolynomial.map_eval, hy i, map_zero]
    | inr i =>
      change MvPolynomial.eval (atB (f a) z) (MvPolynomial.rename (k i.1) (q i.2)) = 0
      rw [MvPolynomial.eval_rename]
      have hk' : atB (f a) z ∘ k i.1 =
          Sum.elim (fun _ => f (x i.1)) (w i.1) := by
        funext t
        cases t with
        | inl t => exact congrFun he i.1
        | inr t => rfl
      rw [hk']
      exact hw i.1 i.2
  · rintro ⟨z, hz⟩
    have hmem (i : Unit ⊕ n) : (atB b z ∘ j) i ∈ Set.range f := by
      apply (hq _).mpr
      refine ⟨fun t => z (Sum.inr (i, t)), fun l => ?_⟩
      have h := hz (Sum.inr (i, l))
      change MvPolynomial.eval (atB b z) (MvPolynomial.rename (k i) (q l)) = 0 at h
      rwa [MvPolynomial.eval_rename, hk] at h
    choose x hx using hmem
    let a : A := x (Sum.inl ())
    let y : n → A := x ∘ Sum.inr
    have he : atB b z ∘ j = f ∘ (Sum.elim (fun _ => a) y) := by
      funext i
      cases i with
      | inl i => cases i; exact (hx _).symm
      | inr i => exact (hx _).symm
    refine ⟨a, (hp a).mpr ⟨y, fun i => ?_⟩, hx (Sum.inl ())⟩
    have h := hz (Sum.inl i)
    change MvPolynomial.eval (atB b z)
      (MvPolynomial.rename j (MvPolynomial.map f (p i))) = 0 at h
    rw [MvPolynomial.eval_rename, he, ← MvPolynomial.map_eval, ← map_zero f] at h
    exact hf h

def integerImage (R : Type*) [CommRing R] : Set R := Set.range fun z : ℤ => (z : R)

theorem systemDiophantine_integerImage_of_range (f : A →+* B)
    (hf : Function.Injective f)
    (hR : SystemDiophantine.{v,w} (Set.range f))
    (hZ : SystemDiophantine.{u,w} (integerImage A)) :
    SystemDiophantine.{v,w} (integerImage B) := by
  have h := systemDiophantine_image f hf hR hZ
  have he : f '' integerImage A = integerImage B := by
    ext b
    constructor
    · rintro ⟨a, ⟨z, rfl⟩, rfl⟩
      exact ⟨z, (map_intCast f z).symm⟩
    · rintro ⟨z, rfl⟩
      exact ⟨(z : A), ⟨z, rfl⟩, map_intCast f z⟩
  rwa [he] at h

end ManinKP


