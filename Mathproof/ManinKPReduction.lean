module

public import Mathproof.ManinKPIntegerOrders
public import Mathproof.ManinKPGateCompiler
public import Mathproof.ManinKPOrders
public import Mathproof.ManinKPDPRM
public import Mathproof.ManinBilinearReduction
public import Mathlib.LinearAlgebra.Dimension.Free

@[expose] public section

open scoped BigOperators

namespace ManinBilinear

noncomputable def basisEncode {A : Type*} [CommRing A] {m : ℕ}
    (a : Module.Basis (Fin m) ℤ A) (x : A) : List ℤ :=
  List.ofFn fun i => a.repr x i

@[simp] theorem basisDecode_basisEncode {A : Type*} [CommRing A] {m : ℕ}
    (a : Module.Basis (Fin m) ℤ A) (x : A) : basisDecode a (basisEncode a x) = x := by
  simpa [basisDecode,basisEncode,List.getElem?_ofFn] using a.sum_repr x

theorem pr_finiteIntSum {X : Type*} [Primcodable X]
    {n : ℕ} {f : Fin n → X → ℤ} (hf : ∀ i, Primrec (f i)) :
    Primrec (fun x => ∑ i, f i x) := by
  induction n with
  | zero =>
    simp only [Fin.sum_univ_zero]
    exact Primrec.const (0 : ℤ)
  | succ n ih =>
    simp only [Fin.sum_univ_succ]
    exact Ripple.BoundedUniversality.BGP.primrec2_int_add.comp (hf 0) (ih (fun i => hf i.succ))

theorem primrec_basisEncode_scaledDecode {A : Type*} [CommRing A] {m n : ℕ}
    (a : Module.Basis (Fin m) ℤ A) (num : Fin n → A) :
    Primrec (fun c => basisEncode a (scaledDecode num c)) := by
  unfold basisEncode
  apply Primrec.list_ofFn
  intro i
  have he (c : List ℤ) :
      a.repr (scaledDecode num c) i =
        ∑ j : Fin n, c[j.val]?.getD 0 * a.repr (num j) i := by
    simp only [scaledDecode,map_sum,map_zsmul,Finsupp.finsetSum_apply,
      Finsupp.smul_apply,Int.zsmul_eq_mul]
  apply Primrec.of_eq (pr_finiteIntSum (f := fun j c =>
    c[j.val]?.getD 0 * a.repr (num j) i) ?_) (fun c => (he c).symm)
  intro j
  exact Ripple.BoundedUniversality.BGP.primrec2_int_mul.comp
    ((Primrec.list_getD (0 : ℤ)).comp Primrec.id (Primrec.const j.val))
    (Primrec.const (a.repr (num j) i))

/-- Undecidability passes to a domain that contains a common nonzero
multiple of a fixed integral basis of the larger ring. -/
theorem not_computablePred_gateSat_of_scaled_basis
    {A S : Type*} [CommRing A] [CommRing S] [IsDomain S] {m n : ℕ}
    (F : A →+* S) (hF : Function.Injective F) (a : Module.Basis (Fin m) ℤ A)
    (b : Module.Basis (Fin n) ℤ S) (scale : A) (hscale : F scale ≠ 0)
    (num : Fin n → A) (hnum : ∀ i, F (num i) = F scale * b i)
    (hS : ¬ ComputablePred (gateSat (basisDecode b))) :
    ¬ ComputablePred (gateSat (basisDecode a)) := by
  let enc (c : List ℤ) := basisEncode a (scaledDecode num c)
  let trans := compileScaledGates (basisEncode a 0) (basisEncode a scale)
    (basisEncode a ∘ num) enc
  have hcomp : Computable trans :=
    (primrec_compileScaledGates _ _ _ enc (primrec_basisEncode_scaledDecode a num)).to_comp
  have hc (gs : List (Gate (List ℤ))) :
      gateSat (basisDecode b) gs ↔ gateSat (basisDecode a) (trans gs) := by
    rw [gateSat_compileScaled_iff _ _ _ _ _ (basisDecode_basisEncode a 0)]
    have he : basisDecode a ∘ enc = scaledDecode num :=
      funext fun c => basisDecode_basisEncode a _
    simpa only [he, Function.comp_apply, basisDecode_basisEncode] using
      gateSat_iff_scaled F hF scale hscale b num hnum gs
  exact fun hA => hS (computablePred_pullback hcomp hc hA)

/-- Exact number-ring arithmetic contract in the verified gate syntax. -/
def KoymansPaganoNumberRings : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ)
    (b : Module.Basis (Fin n) ℤ (NumberField.RingOfIntegers K)),
    ¬ ComputablePred (gateSat (basisDecode b))

theorem koymansPaganoFiniteFreeDomain_of_numberRings
    (h : KoymansPaganoNumberRings) : KoymansPaganoFiniteFreeDomain := by
  intro A _ _ m a
  let : Module.Finite ℤ A := Module.Finite.of_basis a
  let : Module.Free ℤ A := Module.Free.of_basis a
  let : HasUniqueDiv A := Module.isTorsionFree_int_iff_hasUniqueDiv.mp inferInstance
  let : CharZero A := CharZero.of_hasUniqueDiv A A
  let K := FractionRing A
  let : NumberField K := finiteOrder_numberField A
  let b := Module.finBasis ℤ (NumberField.RingOfIntegers K)
  obtain ⟨d, num, hd, hn⟩ := order_clear_denominators A b
  have hF := orderToIntegers_injective A
  exact not_computablePred_gateSat_of_scaled_basis (orderToIntegers A) hF a b d
    (fun he => hd (hF (he.trans (map_zero _).symm))) num hn (h K _ b)

theorem koymansPaganoFiniteFree_iff_numberRings :
    KoymansPaganoFiniteFree ↔ KoymansPaganoNumberRings := by
  constructor
  · intro h K _ _ n b
    exact h (NumberField.RingOfIntegers K) n b
  · intro h
    exact koymansPaganoFiniteFree_of_domains (koymansPaganoFiniteFreeDomain_of_numberRings h)

theorem manin_bilinear_of_numberRings {m n p : ℕ}
    (B : (Fin m → ℤ) →ₗ[ℤ] (Fin n → ℤ) →ₗ[ℤ] (Fin p → ℤ)) (hB : B ≠ 0)
    (h : KoymansPaganoNumberRings) : ¬ ComputablePred (rawSat B) :=
  manin_bilinear_of_koymans_pagano B hB (koymansPaganoFiniteFree_iff_numberRings.mpr h)

/-- Diophantine definability in the ring of integers of every number field. -/
def NumberRingIntegerDefinitions : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    ∃ (n : ℕ) (P : MvPolynomial (Fin (n+1)) (NumberField.RingOfIntegers K)),
      ∀ a : NumberField.RingOfIntegers K,
        (∃ w : Fin n → NumberField.RingOfIntegers K, MvPolynomial.eval (Fin.cons a w) P = 0) ↔
          ∃ z : ℤ, (z : NumberField.RingOfIntegers K) = a

theorem koymansPaganoNumberRings_of_integerDefinitions
    (hℤ : ¬ ComputablePred (gateSat (id : ℤ → ℤ)))
    (h : NumberRingIntegerDefinitions) : KoymansPaganoNumberRings := by
  intro K _ _ n b
  obtain ⟨_, P, hP⟩ := h K
  exact KPDPRM.not_computablePred_gateSat_of_intGateDefinable b hℤ
    (KPDPRM.intGateDefinable_of_fixed_polynomial _ (basisDecode_surjective b) P hP)

theorem manin_bilinear_of_numberRingIntegerDefinitions {m n p : ℕ}
    (B : (Fin m → ℤ) →ₗ[ℤ] (Fin n → ℤ) →ₗ[ℤ] (Fin p → ℤ)) (hB : B ≠ 0)
    (hℤ : ¬ ComputablePred (gateSat (id : ℤ → ℤ)))
    (h : NumberRingIntegerDefinitions) : ¬ ComputablePred (rawSat B) :=
  manin_bilinear_of_numberRings B hB (koymansPaganoNumberRings_of_integerDefinitions hℤ h)

end ManinBilinear


