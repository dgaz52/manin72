module

public import Mathproof.ManinKPAnalytic
public import Mathproof.ManinKPDPRM

@[expose] public section

namespace ManinBilinear.KPDPRM

section
variable {R κ : Type*} [CommRing R]

theorem wellOrdered_append_system (G H : List (Gate κ)) (start : ℕ)
    (hG : WellOrdered start G) (hH : WellOrdered (start + G.length) H) :
    WellOrdered start (G ++ H) := by
  induction G generalizing start with
  | nil => simpa using hH
  | cons g G ih =>
    obtain ⟨ho, hr, ht⟩ := hG
    exact ⟨ho, hr, ih (start + 1) ht (by
      convert hH using 1; simp; omega)⟩

theorem evalTape_append_system (decode : κ → R) (G H : List (Gate κ)) (x : ℕ → R) :
    evalTape decode (G ++ H) x = evalTape decode H (evalTape decode G x) := by
  induction G generalizing x with
  | nil => rfl
  | cons g G ih => exact ih _

/-- Append disjoint tapes above the shared input registers. Every polynomial
is evaluated on the original common input, including all witness registers. -/
theorem exists_tape_of_polynomial_list (decode : κ → R)
    (hdecode : Function.Surjective decode) {n : ℕ} (ps : List (MvPolynomial (Fin n) R)) :
    ∀ start ≥ n, ∃ (G : List (Gate κ)) (ks : List ℕ),
      WellOrdered start G ∧ (∀ k ∈ ks, k < start + G.length) ∧
      ∀ x : ℕ → R,
        (∀ k ∈ ks, evalTape decode G x k = 0) ↔
          (∀ p ∈ ps, MvPolynomial.eval (fun i : Fin n => x i) p = 0) := by
  induction ps with
  | nil =>
    intro start _
    exact ⟨[], [], by simp [WellOrdered], by simp, fun x => by simp⟩
  | cons p ps ih =>
    intro start hs
    obtain ⟨G, k, hG, hk, evG⟩ := exists_tape_of_polynomial decode hdecode p start hs
    obtain ⟨H, ks, hH, hks, evH⟩ := ih (start + G.length) (by omega)
    refine ⟨G ++ H, k :: ks, wellOrdered_append_system G H start hG hH, ?_, fun x => ?_⟩
    · intro i hi
      simp only [List.length_append]
      rcases List.mem_cons.mp hi with rfl | hi
      · omega
      · have := hks i hi
        omega
    · have hInputs : (fun i : Fin n => evalTape decode G x i) = fun i : Fin n => x i :=
        funext fun i => evalTape_agrees decode G start hG x i (lt_of_lt_of_le i.isLt hs)
      simp only [List.forall_mem_cons, evalTape_append_system,
        evalTape_agrees decode H _ hH _ k hk, evG, evH, hInputs]

/-- Compile a fixed finite polynomial list, sharing its free variable and all
witness variables, with register zero holding the free variable. -/
theorem exists_gates_of_fixed_polynomial_list (decode : κ → R)
    (hdecode : Function.Surjective decode) {n : ℕ}
    (ps : List (MvPolynomial (Fin (n + 1)) R)) :
    ∃ D : List (Gate κ), ∀ a : R,
      (∃ x : ℕ → R, x 0 = a ∧ ∀ g ∈ D, g.Holds decode x) ↔
      (∃ w : Fin n → R, ∀ p ∈ ps, MvPolynomial.eval (Fin.cons a w) p = 0) := by
  obtain ⟨zero, hz⟩ := hdecode 0
  obtain ⟨G, ks, hG, _, evG⟩ :=
    exists_tape_of_polynomial_list decode hdecode ps (n + 1) le_rfl
  refine ⟨compileTape zero G ks, fun a => ?_⟩
  constructor
  · rintro ⟨x, h0, hx⟩
    have hG' : ∀ g ∈ G, g.Holds decode x :=
      fun g hg => hx g (List.mem_append_left _ hg)
    have hAll : ∀ k ∈ ks, evalTape decode G x k = 0 := by
      intro k hk
      have hlast : (Gate.const k zero).Holds decode x :=
        hx _ (List.mem_append_right _ (List.mem_map.mpr ⟨k, hk, rfl⟩))
      rw [evalTape_eq_of_holds decode G x hG']
      exact hlast.trans hz
    have hInput : Fin.cons a (fun i : Fin n => x i.succ) =
        (fun i : Fin (n + 1) => x i) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using h0.symm
      · simp
    exact ⟨fun i => x i.succ, hInput ▸ (evG x).mp hAll⟩
  · rintro ⟨w, hw⟩
    let v : Fin (n + 1) → R := Fin.cons a w
    let x : ℕ → R := fun i => if h : i < n + 1 then v ⟨i,h⟩ else 0
    have hex : (fun i : Fin (n + 1) => x i) = v := by
      funext i
      simp only [x, dif_pos i.isLt]
    have hAll := (evG x).mpr (show ∀ p ∈ ps,
      MvPolynomial.eval (fun i : Fin (n + 1) => x i) p = 0 by rwa [hex])
    refine ⟨evalTape decode G x, ?_, ?_⟩
    · rw [evalTape_agrees decode G (n + 1) hG _ 0 (by omega)]
      simp [x, v]
    · intro g hg
      unfold compileTape at hg
      rcases List.mem_append.mp hg with hg | hg
      · exact evalTape_holds decode G (n + 1) hG x g hg
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg
        change evalTape decode G x k = decode zero
        rw [hz]
        exact hAll k hk

universe v

/-- Translate a finite existential polynomial system with arbitrary finite
index types to a finite arithmetic-gate formula over the same ring. -/
theorem exists_gates_of_systemDiophantine (decode : κ → R)
    (hdecode : Function.Surjective decode) {S : Set R}
    (hS : ManinKP.SystemDiophantine.{_, v} S) :
    ∃ D : List (Gate κ), ∀ a : R,
      (∃ x : ℕ → R, x 0 = a ∧ ∀ g ∈ D, g.Holds decode x) ↔ a ∈ S := by
  classical
  obtain ⟨m, n, hm, hn, p, hp⟩ := hS
  let : Fintype m := Fintype.ofFinite m
  let : Fintype n := Fintype.ofFinite n
  let em := Fintype.equivFin m
  let en := Fintype.equivFin n
  let r : Unit ⊕ n → Fin (Fintype.card n + 1) :=
    Sum.elim (fun _ => 0) (fun i => (en i).succ)
  let ps := List.ofFn (fun j => MvPolynomial.rename r (p (em.symm j)))
  obtain ⟨D, hD⟩ := exists_gates_of_fixed_polynomial_list decode hdecode ps
  refine ⟨D, fun a => ?_⟩
  rw [hD a, hp a]
  have hInput (w : Fin (Fintype.card n) → R) :
      Fin.cons a w ∘ r = Sum.elim (fun _ : Unit => a) (w ∘ en) := by
    funext i
    cases i <;> simp [r, Function.comp_def]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w ∘ en, fun j => ?_⟩
    have hj : MvPolynomial.rename r (p j) ∈ ps := by
      apply List.mem_ofFn.mpr
      exact ⟨em j, by simp⟩
    simpa only [MvPolynomial.eval_rename, hInput] using hw _ hj
  · rintro ⟨w, hw⟩
    refine ⟨w ∘ en.symm, fun q hq => ?_⟩
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hq
    rw [MvPolynomial.eval_rename, hInput]
    simpa [Function.comp_def] using hw (em.symm j)

/-- An existential polynomial system defining the integer image is already
sufficient for the verified integer-to-ring undecidability transfer. -/
theorem intGateDefinable_of_systemDiophantine (decode : κ → R)
    (hdecode : Function.Surjective decode)
    (h : ManinKP.SystemDiophantine.{_, v} (Set.range (Int.cast : ℤ → R))) :
    IntGateDefinable decode :=
  exists_gates_of_systemDiophantine decode hdecode h

end
end ManinBilinear.KPDPRM

