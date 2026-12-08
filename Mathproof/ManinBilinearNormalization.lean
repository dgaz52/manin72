module

public import Mathproof.ManinBilinearInput
public import Mathproof.ManinBilinearFrames
public import Mathlib.Data.List.OfFn

@[expose] public section

namespace ManinBilinear

section NormalizedFrames

variable {U V : Type*} [AddCommGroup U] [AddCommGroup V]
  [Module ℤ U] [Module ℤ V] [Module.Finite ℤ U] [Module.Finite ℤ V] {p : ℕ}
  (B : U →ₗ[ℤ] V →ₗ[ℤ] (Fin p → ℤ))

/-- The coefficient-only frame equations allow exactly the same satisfiability
test as fixed frame vectors: normalize any solution by the inverse frame maps. -/
theorem rawSat_frameEquations_iff {m n : ℕ} (e : Module.Basis (Fin m) ℤ U)
    (f : Module.Basis (Fin n) ℤ V) (hleft : Function.Injective B)
    (hright : Function.Injective B.flip) (S : RawSystem) :
    rawSat B (frameEquations (fun i j => B (e i) (f j)) ++ S) ↔
      ∃ (u : ℕ → U) (v : ℕ → V),
        (∀ i : Fin m, u (frameIndex i) = e i) ∧
        (∀ j : Fin n, v (frameIndex j) = f j) ∧
        ∀ q ∈ S, holdsEquation B u v q := by
  constructor
  · rintro ⟨u, v, huv⟩
    have hframe :=
      (holds_frameEquations B (fun i j => B (e i) (f j)) u v).mp
        (fun q hq => huv q (List.mem_append.mpr (Or.inl hq)))
    obtain ⟨A, D, hA, hD, hpair⟩ :=
      frame_normalization B e f (fun i => u (frameIndex i)) (fun j => v (frameIndex j))
        hleft hright hframe
    refine ⟨A.symm ∘ u, D.symm ∘ v, hA, hD, ?_⟩
    intro q hq
    have hq' := huv q (List.mem_append.mpr (Or.inr hq))
    simpa only [holdsEquation, evalTerms, Function.comp_apply, hpair] using hq'
  · rintro ⟨u, v, hu, hv, hS⟩
    refine ⟨u, v, fun q hq => ?_⟩
    rcases List.mem_append.mp hq with hq | hq
    · exact (holds_frameEquations B (fun i j => B (e i) (f j)) u v).mpr
        (fun i j => by rw [hu i, hv j]) q hq
    · exact hS q hq

end NormalizedFrames

section CoefficientAnchors

variable {M : Type*} [AddCommGroup M] [Module ℤ M] {n : ℕ}

noncomputable def anchorExpr (b : Module.Basis (Fin n) ℤ M) (x : M) : LinExpr :=
  List.ofFn fun i => (b.repr x i, frameIndex i)

theorem evalLinear_anchorExpr (b : Module.Basis (Fin n) ℤ M) (x : M)
    (a : ℕ → M) (ha : ∀ i : Fin n, a (frameIndex i) = b i) :
    evalLinear a (anchorExpr b x) = x := by
  unfold evalLinear anchorExpr
  rw [List.map_ofFn, List.sum_ofFn]
  simp only [Function.comp_apply, ha]
  calc
    _ = ∑ i : Fin n, (inferInstance : Module ℤ M).smul (b.repr x i) (b i) := by
      apply Finset.sum_congr rfl
      intro i _
      exact (int_smul_eq_zsmul (inferInstance : Module ℤ M) _ _).symm
    _ = x := b.sum_repr x

def installColumns (b : Fin n → M) (x : ℕ → Fin n → M) (k : ℕ) : M :=
  if k % 2 = 0 then
    if h : k / 2 < n then b ⟨k / 2, h⟩ else 0
  else
    let z := Nat.unpair (k / 2)
    if h : z.2 < n then x z.1 ⟨z.2, h⟩ else 0

omit [Module ℤ M] in
@[simp] theorem installColumns_frame (b : Fin n → M) (x : ℕ → Fin n → M) (i : Fin n) :
    installColumns b x (frameIndex i) = b i := by
  have hm : (2 * i.val) % 2 = 0 := by omega
  have hd : (2 * i.val) / 2 = i.val := by omega
  simp [installColumns, frameIndex, hm, hd, i.isLt]

omit [Module ℤ M] in
@[simp] theorem installColumns_gate (b : Fin n → M) (x : ℕ → Fin n → M)
    (r : ℕ) (i : Fin n) :
    installColumns b x (gateIndex r i) = x r i := by
  have hd : (2 * Nat.pair r i.val + 1) / 2 = Nat.pair r i.val := by omega
  simp [installColumns, gateIndex, hd, i.isLt, Nat.unpair_pair]

end CoefficientAnchors

end ManinBilinear

