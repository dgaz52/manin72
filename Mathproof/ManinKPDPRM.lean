module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathproof.ManinBilinearCenterCompiler
public import Mathproof.ManinBilinearIntComputable

@[expose] public section

namespace ManinBilinear

namespace KPDPRM

section General

variable {R κ η : Type*} [Ring R]

/-- A finite gate formula for the embedded integers, with free variable 0. -/
def IntGateDefinable (decode : κ → R) : Prop :=
  ∃ D : List (Gate κ), ∀ a : R,
    (∃ x : ℕ → R, x 0 = a ∧ ∀ g ∈ D, g.Holds decode x) ↔
      ∃ z : ℤ, (z : R) = a

def renameGate (f : ℕ → ℕ) (encode : κ → η) : Gate κ → Gate η
  | .inl (i,j,k) => Gate.add (f i) (f j) (f k)
  | .inr (.inl (i,j,k)) => Gate.mul (f i) (f j) (f k)
  | .inr (.inr (i,c)) => Gate.const (f i) (encode c)

@[simp] theorem holds_renameGate (decode : η → R) (x : ℕ → R)
    (f : ℕ → ℕ) (encode : κ → η) (g : Gate κ) :
    (renameGate f encode g).Holds decode x ↔ g.Holds (decode ∘ encode) (x ∘ f) := by
  rcases g with ⟨i,j,k⟩ | (⟨i,j,k⟩ | ⟨i,c⟩) <;> rfl

theorem holds_of_agree (decode : κ → R) (g : Gate κ)
    (x y : ℕ → R) (h : ∀ i ∈ gateRegisters g, x i = y i) :
    g.Holds decode x ↔ g.Holds decode y := by
  rcases g with ⟨i,j,k⟩ | (⟨i,j,k⟩ | ⟨i,c⟩)
  · change (x i + x j = x k) ↔ y i + y j = y k
    rw [h i (by simp [gateRegisters]), h j (by simp [gateRegisters]), h k (by simp [gateRegisters])]
  · change (x i * x j = x k) ↔ y i * y j = y k
    rw [h i (by simp [gateRegisters]), h j (by simp [gateRegisters]), h k (by simp [gateRegisters])]
  · change (x i = decode c) ↔ y i = decode c
    rw [h i (by simp [gateRegisters])]

def mainRegister (i : ℕ) : ℕ := 2 * i

def witnessRegister (i j : ℕ) : ℕ :=
  if j = 0 then mainRegister i else 2 * Nat.pair i j + 1

@[simp] theorem witnessRegister_zero (i : ℕ) : witnessRegister i 0 = mainRegister i := by
  simp [witnessRegister]

def imposeIntegers (code : ℤ → κ) (D : List (Gate κ)) (S : List (Gate ℤ)) :
    List (Gate κ) :=
  S.map (renameGate mainRegister code) ++
    S.flatMap (fun g => (gateRegisters g).flatMap (fun i =>
      D.map (renameGate (witnessRegister i) id)))

def mergeAssignments (a : ℕ → R) (w : ℕ → ℕ → R) (k : ℕ) : R :=
  if k % 2 = 0 then a (k / 2) else
    w (Nat.unpair (k / 2)).1 (Nat.unpair (k / 2)).2

omit [Ring R] in
@[simp] theorem mergeAssignments_main (a : ℕ → R) (w : ℕ → ℕ → R) (i : ℕ) :
    mergeAssignments a w (mainRegister i) = a i := by
  simp [mergeAssignments, mainRegister]

omit [Ring R] in
@[simp] theorem mergeAssignments_witness (a : ℕ → R) (w : ℕ → ℕ → R)
    (hw : ∀ i, w i 0 = a i) (i j : ℕ) :
    mergeAssignments a w (witnessRegister i j) = w i j := by
  by_cases h : j = 0
  · subst j
    simp [hw]
  · have hd : (2 * Nat.pair i j + 1) / 2 = Nat.pair i j := by omega
    simp [witnessRegister, h, mergeAssignments, hd, Nat.unpair_pair]

theorem holds_intCast_iff [CharZero R] (x : ℕ → ℤ) (g : Gate ℤ) :
    g.Holds (fun z : ℤ => (z : R)) (fun i => (x i : R)) ↔ g.Holds id x := by
  rcases g with ⟨i,j,k⟩ | (⟨i,j,k⟩ | ⟨i,c⟩)
  · change ((x i : R) + (x j : R) = (x k : R)) ↔ x i + x j = x k
    rw [← Int.cast_add, Int.cast_inj]
  · change ((x i : R) * (x j : R) = (x k : R)) ↔ x i * x j = x k
    rw [← Int.cast_mul, Int.cast_inj]
  · exact Int.cast_inj

theorem imposeIntegers_correct [CharZero R] (decode : κ → R) (code : ℤ → κ)
    (hcode : ∀ z, decode (code z) = (z : R)) (D : List (Gate κ))
    (hD : ∀ a : R, (∃ x : ℕ → R, x 0 = a ∧ ∀ g ∈ D, g.Holds decode x) ↔
      ∃ z : ℤ, (z : R) = a) (S : List (Gate ℤ)) :
    gateSat decode (imposeIntegers code D S) ↔ gateSat (id : ℤ → ℤ) S := by
  classical
  have castDecode : decode ∘ code = fun z : ℤ => (z : R) := funext hcode
  constructor
  · rintro ⟨a, ha⟩
    have hint (g : Gate ℤ) (hg : g ∈ S) (i : ℕ) (hi : i ∈ gateRegisters g) :
        ∃ z : ℤ, (z : R) = a (mainRegister i) := by
      apply (hD _).mp
      refine ⟨a ∘ witnessRegister i, by simp, ?_⟩
      intro t ht
      have hmem : renameGate (witnessRegister i) id t ∈ imposeIntegers code D S :=
        List.mem_append_right _ (List.mem_flatMap.mpr ⟨g, hg,
          List.mem_flatMap.mpr ⟨i, hi, List.mem_map.mpr ⟨t, ht, rfl⟩⟩⟩)
      exact (holds_renameGate decode a (witnessRegister i) id t).mp (ha _ hmem)
    let z (i : ℕ) : ℤ :=
      if h : ∃ w : ℤ, (w : R) = a (mainRegister i) then Classical.choose h else 0
    refine ⟨z, fun g hg => (holds_intCast_iff (R := R) z g).mp ?_⟩
    apply (holds_of_agree (fun z : ℤ => (z : R)) g _ (a ∘ mainRegister) ?_).mpr
    · rw [← castDecode, ← holds_renameGate]
      exact ha _ (List.mem_append_left _
        (List.mem_map.mpr ⟨g, hg, rfl⟩))
    · intro i hi
      unfold z
      rw [dif_pos (hint g hg i hi)]
      exact Classical.choose_spec (hint g hg i hi)
  · rintro ⟨z, hz⟩
    have existsWitness (i : ℕ) := (hD (z i : R)).mpr ⟨z i, rfl⟩
    let w (i : ℕ) := Classical.choose (existsWitness i)
    have hw (i : ℕ) : w i 0 = (z i : R) ∧ ∀ t ∈ D, t.Holds decode (w i) :=
      Classical.choose_spec (existsWitness i)
    let a := mergeAssignments (fun i => (z i : R)) w
    refine ⟨a, fun t ht => ?_⟩
    rcases List.mem_append.mp ht with ht | ht
    · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp ht
      rw [holds_renameGate, castDecode, show a ∘ mainRegister = (fun i => (z i : R)) from
        funext (fun i => mergeAssignments_main (fun k => (z k : R)) w i)]
      exact (holds_intCast_iff (R := R) z g).mpr (hz g hg)
    · obtain ⟨g,_,ht⟩ := List.mem_flatMap.mp ht
      obtain ⟨i,_,ht⟩ := List.mem_flatMap.mp ht
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
      rw [holds_renameGate, Function.comp_id,
        show a ∘ witnessRegister i = w i from
          funext (fun j => mergeAssignments_witness _ _ (fun k => (hw k).1) i j)]
      exact (hw i).2 q hq

section Effective

variable [Primcodable κ]

theorem primrec_sum_elim {A B C : Type*} [Primcodable A] [Primcodable B]
    [Primcodable C] {f : A → C} {g : B → C} (hf : Primrec f) (hg : Primrec g) :
    Primrec (Sum.elim f g) :=
  (Primrec.sumCasesOn Primrec.id (hf.comp₂ Primrec₂.right)
    (hg.comp₂ Primrec₂.right)).of_eq (fun a => by cases a <;> rfl)

theorem primrec_mainRegister : Primrec mainRegister := Primrec.nat_double

theorem primrec_witnessRegister (j : ℕ) : Primrec (fun i => witnessRegister i j) := by
  by_cases h : j = 0
  · subst j
    simpa only [witnessRegister_zero] using primrec_mainRegister
  · refine (Primrec.nat_double_succ.comp
      (Primrec₂.natPair.comp Primrec.id (Primrec.const j))).of_eq ?_
    intro i
    simp [witnessRegister, h]

theorem primrec_gateRegisters : Primrec (gateRegisters (κ := ℤ)) := by
  have h₁ : Primrec (fun t : ℕ × ℕ × ℕ => [t.1,t.2.1,t.2.2]) :=
    Primrec.list_cons.comp Primrec.fst (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.list_cons.comp (Primrec.snd.comp Primrec.snd) (Primrec.const [])))
  have h₂ : Primrec (fun t : ℕ × ℤ => [t.1]) :=
    Primrec.list_cons.comp Primrec.fst (Primrec.const [])
  exact (primrec_sum_elim h₁ (primrec_sum_elim h₁ h₂)).of_eq (fun g => by
    rcases g with ⟨i,j,k⟩ | (⟨i,j,k⟩ | ⟨i,c⟩) <;> rfl)

theorem primrec_rename_main (code : ℤ → κ) (hcode : Primrec code) :
    Primrec (renameGate mainRegister code) := by
  have ht : Primrec (fun t : ℕ × ℕ × ℕ =>
      (mainRegister t.1, mainRegister t.2.1, mainRegister t.2.2)) :=
    (primrec_mainRegister.comp Primrec.fst).pair
      ((primrec_mainRegister.comp (Primrec.fst.comp Primrec.snd)).pair
        (primrec_mainRegister.comp (Primrec.snd.comp Primrec.snd)))
  have hc : Primrec (fun t : ℕ × ℤ => (mainRegister t.1, code t.2)) :=
    (primrec_mainRegister.comp Primrec.fst).pair (hcode.comp Primrec.snd)
  refine (primrec_sum_elim (Primrec.sumInl.comp ht)
    (primrec_sum_elim (Primrec.sumInr.comp (Primrec.sumInl.comp ht))
      (Primrec.sumInr.comp (Primrec.sumInr.comp hc)))).of_eq ?_
  intro g
  rcases g with ⟨i,j,k⟩ | (⟨i,j,k⟩ | ⟨i,c⟩) <;> rfl

theorem primrec_rename_witness (g : Gate κ) :
    Primrec (fun i => renameGate (witnessRegister i) id g) := by
  rcases g with ⟨i,j,k⟩ | (⟨i,j,k⟩ | ⟨i,c⟩)
  · exact Primrec.sumInl.comp ((primrec_witnessRegister i).pair
      ((primrec_witnessRegister j).pair (primrec_witnessRegister k)))
  · exact Primrec.sumInr.comp (Primrec.sumInl.comp ((primrec_witnessRegister i).pair
      ((primrec_witnessRegister j).pair (primrec_witnessRegister k))))
  · exact Primrec.sumInr.comp (Primrec.sumInr.comp ((primrec_witnessRegister i).pair
      (Primrec.const c)))

theorem primrec_imposeIntegers (code : ℤ → κ) (hcode : Primrec code) (D : List (Gate κ)) :
    Primrec (imposeIntegers code D) := by
  have hd : Primrec (fun i => D.map (renameGate (witnessRegister i) id)) := by
    induction D with
    | nil => exact Primrec.const []
    | cons g D ih => exact Primrec.list_cons.comp (primrec_rename_witness g) ih
  unfold imposeIntegers
  apply Primrec.list_append.comp
  · exact Primrec.list_map Primrec.id ((primrec_rename_main code hcode).comp₂ Primrec₂.right)
  · exact Primrec.list_flatMap Primrec.id
      ((Primrec.list_flatMap primrec_gateRegisters (hd.comp₂ Primrec₂.right)).comp₂ Primrec₂.right)

end Effective

/-- Encode an integer as the coordinates of its image in the chosen basis. -/
noncomputable def encodeInt {d : ℕ} (b : Module.Basis (Fin d) ℤ R) (z : ℤ) : List ℤ :=
  List.ofFn fun i => z * b.repr 1 i

theorem basisDecode_encodeInt {d : ℕ} (b : Module.Basis (Fin d) ℤ R) (z : ℤ) :
    basisDecode b (encodeInt b z) = (z : R) := by
  unfold basisDecode encodeInt
  simp only [List.getElem?_ofFn, Fin.isLt, dif_pos, Option.getD_some, mul_zsmul]
  rw [← Finset.smul_sum, b.sum_repr, zsmul_one]

theorem primrec_encodeInt {d : ℕ} (b : Module.Basis (Fin d) ℤ R) : Primrec (encodeInt b) := by
  unfold encodeInt
  exact Primrec.list_ofFn (fun i =>
    Ripple.BoundedUniversality.BGP.primrec2_int_mul.comp Primrec.id (Primrec.const (b.repr 1 i)))

theorem not_computablePred_gateSat_of_intGateDefinable [CharZero R] {d : ℕ}
    (b : Module.Basis (Fin d) ℤ R)
    (hℤ : ¬ ComputablePred (gateSat (id : ℤ → ℤ)))
    (hDef : IntGateDefinable (basisDecode b)) :
    ¬ ComputablePred (gateSat (basisDecode b)) := by
  obtain ⟨D, hD⟩ := hDef
  intro h
  apply hℤ
  exact computablePred_pullback
    (primrec_imposeIntegers (encodeInt b) (primrec_encodeInt b) D).to_comp
    (fun S => (imposeIntegers_correct (basisDecode b) (encodeInt b)
      (basisDecode_encodeInt b) D hD S).symm) h

/-- The finite-free ring arithmetic interface follows from integer gate
undecidability and Diophantine definability of the embedded integers. -/
theorem koymansPaganoFiniteFree_of_intGateDefinable
    (hℤ : ¬ ComputablePred (gateSat (id : ℤ → ℤ)))
    (hDef : ∀ (R : Type) [CommRing R] [Nontrivial R] (d : ℕ)
      (b : Module.Basis (Fin d) ℤ R), IntGateDefinable (basisDecode b)) :
    KoymansPaganoFiniteFree := by
  intro R _ _ d b
  let : Module.Free ℤ R := Module.Free.of_basis b
  let : CharZero R := charZero_of_inj_zero fun n hn => by
    have h : (n : ℤ) • (1 : R) = (0 : ℤ) • (1 : R) := by simpa using hn
    exact Int.ofNat_eq_zero.mp ((smul_left_injective ℤ (one_ne_zero : (1 : R) ≠ 0)) h)
  exact not_computablePred_gateSat_of_intGateDefinable b hℤ (hDef R d b)

end General

section FixedPolynomial

variable {R κ : Type*} [CommRing R]

theorem wellOrdered_append (G H : List (Gate κ)) (start : ℕ)
    (hG : WellOrdered start G) (hH : WellOrdered (start + G.length) H) :
    WellOrdered start (G ++ H) := by
  induction G generalizing start with
  | nil => simpa using hH
  | cons g G ih =>
    obtain ⟨ho,hr,ht⟩ := hG
    exact ⟨ho,hr,ih (start+1) ht (by
      convert hH using 1 <;> simp <;> omega)⟩

theorem evalTape_append (decode : κ → R) (G H : List (Gate κ)) (x : ℕ → R) :
    evalTape decode (G ++ H) x = evalTape decode H (evalTape decode G x) := by
  induction G generalizing x with
  | nil => rfl
  | cons g G ih => exact ih _

theorem evalTape_last (decode : κ → R) (G : List (Gate κ))
    (x : ℕ → R) (g : Gate κ) :
    evalTape decode (G ++ [g]) x g.output =
      g.value decode (evalTape decode G x) := by
  rw [evalTape_append]
  simp [evalTape]

/-- Any fixed polynomial can be read as a finite tape starting above its inputs. -/
theorem exists_tape_of_polynomial (decode : κ → R) (hdecode : Function.Surjective decode)
    {n : ℕ} (P : MvPolynomial (Fin n) R) :
    ∀ start ≥ n, ∃ (G : List (Gate κ)) (k : ℕ),
      WellOrdered start G ∧ k < start + G.length ∧
      ∀ x : ℕ → R, evalTape decode G x k = MvPolynomial.eval (fun i : Fin n => x i) P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    intro start _
    obtain ⟨v, rfl⟩ := hdecode c
    refine ⟨[Gate.const start v], start, ?_, by simp, ?_⟩
    · simp [WellOrdered, Gate.const, Gate.output, Gate.reads]
    · intro x
      simp [evalTape, Gate.const, Gate.output, Gate.value]
  | add P Q hP hQ =>
    intro start hstart
    obtain ⟨G,i,hG,hi,evG⟩ := hP start hstart
    have hstart' : n ≤ start + G.length := by omega
    obtain ⟨H,j,hH,hj,evH⟩ := hQ (start+G.length) hstart'
    let k := start + (G ++ H).length
    let g : Gate κ := Gate.add i j k
    refine ⟨(G++H)++[g], k,
      wellOrdered_append _ _ _ (wellOrdered_append G H start hG hH) ?_, ?_, ?_⟩
    · simp only [WellOrdered, Gate.add, Gate.output, Gate.reads, and_true, k, g, true_and]
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · simp only [List.length_append]; omega
      · have e : a = j := by simpa using ha
        subst a
        simp only [List.length_append]; omega
    · simp [k]
    · intro x
      have hlast := evalTape_last decode (G++H) x g
      change evalTape decode ((G++H)++[g]) x k = _ at hlast
      rw [hlast]
      change evalTape decode (G++H) x i + evalTape decode (G++H) x j = _
      rw [evalTape_append, evalTape_agrees decode H _ hH _ i hi, evG, evH, map_add]
      have hInputs : (fun a : Fin n => evalTape decode G x a) = fun a : Fin n => x a :=
        funext fun a => evalTape_agrees decode G start hG x a (lt_of_lt_of_le a.isLt hstart)
      rw [hInputs]
  | mul_X P v hP =>
    intro start hstart
    obtain ⟨G,i,hG,hi,evG⟩ := hP start hstart
    let k := start + G.length
    let g : Gate κ := Gate.mul i v k
    refine ⟨G++[g], k, wellOrdered_append _ _ _ hG ?_, ?_, ?_⟩
    · simp only [WellOrdered, Gate.mul, Gate.output, Gate.reads, and_true, k, g, true_and]
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hi
      · have e : a = v.val := by simpa using ha
        subst a
        have hv := v.isLt
        omega
    · simp [k]
    · intro x
      have hlast := evalTape_last decode G x g
      change evalTape decode (G++[g]) x k = _ at hlast
      rw [hlast]
      change evalTape decode G x i * evalTape decode G x v = _
      rw [evG, evalTape_agrees decode G start hG _ v (lt_of_lt_of_le v.isLt hstart),
        map_mul, MvPolynomial.eval_X]

/-- A polynomial definition of the integers with one free variable yields
a gate definition with distinguished register zero. -/
theorem intGateDefinable_of_fixed_polynomial (decode : κ → R)
    (hdecode : Function.Surjective decode) {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) R)
    (hP : ∀ a : R, (∃ w : Fin n → R, MvPolynomial.eval (Fin.cons a w) P = 0) ↔
      ∃ z : ℤ, (z : R) = a) :
    IntGateDefinable decode := by
  obtain ⟨zero,hz⟩ := hdecode 0
  obtain ⟨G,k,hG,_,evG⟩ := exists_tape_of_polynomial decode hdecode P (n+1) le_rfl
  refine ⟨compileTape zero G [k], fun a => ?_⟩
  rw [← hP]
  constructor
  · rintro ⟨x,h0,hx⟩
    have hG' : ∀ g ∈ G, g.Holds decode x :=
      fun g hg => hx g (List.mem_append_left _ hg)
    have hlast : (Gate.const k zero).Holds decode x :=
      hx _ (List.mem_append_right _ (by simp))
    have hek := congrFun (evalTape_eq_of_holds decode G x hG') k
    have hEval : MvPolynomial.eval (fun i : Fin (n+1) => x i) P = 0 := by
      rw [← evG, hek]
      exact hlast.trans hz
    refine ⟨fun i => x i.succ, ?_⟩
    have eq : Fin.cons a (fun i : Fin n => x i.succ) = (fun i : Fin (n+1) => x i) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using h0.symm
      · simp
    rwa [eq]
  · rintro ⟨w,hw⟩
    let v : Fin (n+1) → R := Fin.cons a w
    let x : ℕ → R := fun i => if h : i < n+1 then v ⟨i,h⟩ else 0
    have hex : (fun i : Fin (n+1) => x i) = v := by
      funext i
      simp only [x, dif_pos i.isLt]
    let y := evalTape decode G x
    refine ⟨y, ?_, ?_⟩
    · change evalTape decode G x 0 = a
      rw [evalTape_agrees decode G (n+1) hG _ 0 (by omega)]
      simp [x,v]
    · intro g hg
      unfold compileTape at hg
      rcases List.mem_append.mp hg with hg | hg
      · exact evalTape_holds decode G (n+1) hG x g hg
      · have e : g = Gate.const k zero := by simpa using hg
        subst g
        change evalTape decode G x k = decode zero
        rw [evG, hex, hz]
        exact hw

end FixedPolynomial

end KPDPRM
end ManinBilinear




