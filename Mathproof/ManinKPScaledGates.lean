module

public import Mathproof.ManinBilinearArithmetic
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators

namespace ManinBilinear

variable {A S κ : Type*} [CommRing A] [CommRing S] [IsDomain S]

/-- An arithmetic gate on scaled values. In the multiplication case the
right-hand side acquires an extra factor of the scale. -/
def scaledGateHolds (d : A) (decode : κ → A) (x : ℕ → A) : Gate κ → Prop
  | .inl (i,j,k) => x i + x j = x k
  | .inr (.inl (i,j,k)) => x i * x j = d * x k
  | .inr (.inr (i,c)) => x i = decode c

theorem scaledGateHolds_iff (F : A →+* S) (hF : Function.Injective F)
    (d : A) (hd : F d ≠ 0) (decode : κ → S) (decode' : κ → A)
    (hc : ∀ c, F (decode' c) = F d * decode c)
    (x : ℕ → S) (y : ℕ → A) (hxy : ∀ i, F (y i) = F d * x i) (g : Gate κ) :
    scaledGateHolds d decode' y g ↔ g.Holds decode x := by
  rcases g with ⟨i,j,k⟩ | ⟨i,j,k⟩ | ⟨i,c⟩
  · change (y i + y j = y k) ↔ x i + x j = x k
    rw [← hF.eq_iff, map_add, hxy, hxy, hxy, ← mul_add]
    exact ⟨mul_left_cancel₀ hd, congrArg (F d * ·)⟩
  · change (y i * y j = d * y k) ↔ x i * x j = x k
    rw [← hF.eq_iff, map_mul, map_mul, hxy, hxy, hxy]
    rw [show F d * x i * (F d * x j) = (F d * F d) * (x i * x j) by ring,
      show F d * (F d * x k) = (F d * F d) * x k by ring]
    exact ⟨mul_left_cancel₀ (mul_ne_zero hd hd), congrArg ((F d * F d) * ·)⟩
  · change (y i = decode' c) ↔ x i = decode c
    rw [← hF.eq_iff, hxy, hc]
    exact ⟨mul_left_cancel₀ hd, congrArg (F d * ·)⟩

variable {n : ℕ}

/-- All numerator witnesses, with arbitrary order coefficients, decode to
elements of the larger ring. -/
theorem scaled_span_image (F : A →+* S) (d : A) (base : Fin n → S)
    (num : Fin n → A) (hn : ∀ i, F (num i) = F d * base i) (a : Fin n → A) :
    F (∑ i, a i * num i) = F d * ∑ i, F (a i) * base i := by
  simp only [map_sum, map_mul, hn, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

noncomputable def scaledDecode (num : Fin n → A) (cs : List ℤ) : A :=
  ∑ i : Fin n, cs[i.val]?.getD 0 • num i

omit [IsDomain S] in
theorem scaledDecode_spec (F : A →+* S) (d : A) (b : Module.Basis (Fin n) ℤ S)
    (num : Fin n → A) (hn : ∀ i, F (num i) = F d * b i) (c : List ℤ) :
    F (scaledDecode num c) = F d * basisDecode b c := by
  simp only [scaledDecode, basisDecode, map_sum, map_zsmul, hn, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by simp only [zsmul_eq_mul]; ring)

/-- Gate satisfiability in a finite larger ring has an exact scaled
presentation over the base ring, with linear-span membership witnesses. -/
theorem gateSat_iff_scaled (F : A →+* S) (hF : Function.Injective F)
    (d : A) (hd : F d ≠ 0) (b : Module.Basis (Fin n) ℤ S) (num : Fin n → A)
    (hn : ∀ i, F (num i) = F d * b i) (gs : List (Gate (List ℤ))) :
    gateSat (basisDecode b) gs ↔
    ∃ (y : ℕ → A) (a : ℕ → Fin n → A),
      (∀ i, y i = ∑ j, a i j * num j) ∧
      ∀ g ∈ gs, scaledGateHolds d (scaledDecode num) y g := by
  have hdec := scaledDecode_spec F d b num hn
  constructor
  · rintro ⟨x,hx⟩
    let a (i : ℕ) (j : Fin n) : A := (b.repr (x i) j : ℤ)
    let y (i : ℕ) : A := ∑ j, a i j * num j
    have hy (i : ℕ) : F (y i) = F d * x i := by
      rw [scaled_span_image F d b num hn]
      congr 1
      simpa only [a, map_intCast, zsmul_eq_mul] using b.sum_repr (x i)
    exact ⟨y,a,fun _ => rfl,fun g hg =>
      (scaledGateHolds_iff F hF d hd _ _ hdec x y hy g).mpr (hx g hg)⟩
  · rintro ⟨y,a,ha,hy⟩
    let x (i : ℕ) : S := ∑ j, F (a i j) * b j
    have hx (i : ℕ) : F (y i) = F d * x i := by
      rw [ha, scaled_span_image F d b num hn]
    exact ⟨x,fun g hg => (scaledGateHolds_iff F hF d hd _ _ hdec x y hx g).mp (hy g hg)⟩

end ManinBilinear

