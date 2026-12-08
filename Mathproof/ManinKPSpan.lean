module

public import Mathproof.ManinKPAnalytic

@[expose] public section

namespace ManinKP

open scoped BigOperators NumberField
open NumberField

universe u v

section LinearCombination

variable {R : Type u} [CommRing R] {ι : Type v} [Fintype ι]

/-- Finite linear combinations with coefficients in a Diophantine set are
Diophantine. The coefficient equations receive separate witness variables. -/
theorem systemDiophantine_linearCombination (b : ι → R) {S : Set R}
    (hS : SystemDiophantine.{u, v} S) :
    SystemDiophantine.{u, v}
      {x | ∃ c : ι → R, (∀ i, c i ∈ S) ∧ ∑ i, c i * b i = x} := by
  classical
  obtain ⟨m, n, hm, hn, p, hp⟩ := hS
  let : Finite m := hm
  let : Finite n := hn
  let W := ι ⊕ (ι × n)
  let r (i : ι) : Unit ⊕ n → Unit ⊕ W :=
    Sum.elim (fun _ => Sum.inr (Sum.inl i)) (fun j => Sum.inr (Sum.inr (i, j)))
  let q : Unit ⊕ (ι × m) → MvPolynomial (Unit ⊕ W) R :=
    Sum.elim
      (fun _ => (∑ i, MvPolynomial.X (Sum.inr (Sum.inl i)) * MvPolynomial.C (b i)) -
        MvPolynomial.X (Sum.inl ()))
      (fun j => MvPolynomial.rename (r j.1) (p j.2))
  refine ⟨Unit ⊕ (ι × m), W, inferInstance, inferInstance, q, fun x => ?_⟩
  let val (w : W → R) : Unit ⊕ W → R := Sum.elim (fun _ => x) w
  have hsum (w : W → R) :
      MvPolynomial.eval (val w) (q (.inl ())) = (∑ i, w (.inl i) * b i) - x := by
    simp [q, val]
  have hcoeff (w : W → R) (i : ι) (j : m) :
      MvPolynomial.eval (val w) (q (.inr (i, j))) =
        MvPolynomial.eval (Sum.elim (fun _ : Unit => w (.inl i)) (fun k => w (.inr (i, k))))
          (p j) := by
    change MvPolynomial.eval (val w) (MvPolynomial.rename (r i) (p j)) = _
    rw [MvPolynomial.eval_rename]
    have he : val w ∘ r i =
        Sum.elim (fun _ : Unit => w (.inl i)) (fun k => w (.inr (i, k))) := by
      funext a
      cases a <;> rfl
    rw [he]
  change (∃ c : ι → R, (∀ i, c i ∈ S) ∧ ∑ i, c i * b i = x) ↔
    ∃ w : W → R, ∀ j, MvPolynomial.eval (val w) (q j) = 0
  constructor
  · rintro ⟨c, hc, hx⟩
    have hWitness (i : ι) := (hp (c i)).mp (hc i)
    choose w hw using hWitness
    refine ⟨Sum.elim c (fun j => w j.1 j.2), ?_⟩
    rintro (_ | ⟨i, j⟩)
    · rw [hsum]
      exact sub_eq_zero.mpr hx
    · rw [hcoeff]
      exact hw i j
  · rintro ⟨w, hw⟩
    refine ⟨fun i => w (.inl i), fun i => (hp _).mpr ?_, ?_⟩
    · refine ⟨fun k => w (.inr (i, k)), fun j => ?_⟩
      rw [← hcoeff]
      exact hw (.inr (i, j))
    · apply sub_eq_zero.mp
      rw [← hsum]
      exact hw (.inl ())

end LinearCombination

/-- The finite spanning step of Poonen's relative definition. A Diophantine
set containing the integers and lying in the image of the smaller number
ring gives a definition of the whole image using an integral basis. -/
theorem systemDiophantine_ringOfIntegers_of_integer_subset
    {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    (f : K →+* L) {S : Set (𝓞 L)} (hS : SystemDiophantine.{u, v} S)
    (hInt : Set.range (Int.cast : ℤ → 𝓞 L) ⊆ S)
    (hSub : S ⊆ Set.range (RingOfIntegers.mapRingHom f)) :
    SystemDiophantine.{u, v} (Set.range (RingOfIntegers.mapRingHom f)) := by
  classical
  let g := RingOfIntegers.mapRingHom f
  let I := ULift.{v} (Fin (Module.finrank ℤ (𝓞 K)))
  let b : Module.Basis I ℤ (𝓞 K) :=
    (Module.finBasis ℤ (𝓞 K)).reindex Equiv.ulift.symm
  let v := fun i => g (b i)
  have hspan :
      {x | ∃ c : I → 𝓞 L, (∀ i, c i ∈ S) ∧ ∑ i, c i * v i = x} = Set.range g := by
    ext x
    change (∃ c : I → 𝓞 L, (∀ i, c i ∈ S) ∧ ∑ i, c i * v i = x) ↔ x ∈ Set.range g
    constructor
    · rintro ⟨c, hc, hx⟩
      have hpre i := hSub (hc i)
      choose w hw using hpre
      refine ⟨∑ i, w i * b i, ?_⟩
      rw [map_sum, ← hx]
      change ∀ i : I, g (w i) = c i at hw
      simp only [map_mul, hw, v]
    · rintro ⟨y, rfl⟩
      refine ⟨fun i => ((b.repr y i : ℤ) : 𝓞 L),
        fun i => hInt ⟨b.repr y i, rfl⟩, ?_⟩
      have hsum := congrArg g (b.sum_repr y)
      simpa [map_sum, map_zsmul, zsmul_eq_mul, v] using hsum
  exact hspan ▸ systemDiophantine_linearCombination v hS

end ManinKP

