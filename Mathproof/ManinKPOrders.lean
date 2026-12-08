module

public import Mathproof.ManinBilinearArithmetic
public import Mathproof.ManinBilinearIntComputable
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.RingTheory.Ideal.Operations

@[expose] public section

/-! Reduction of the finite-free Koymans–Pagano case to finite free domains. -/

namespace ManinBilinear

open scoped BigOperators nonZeroDivisors

section PrimeQuotient

variable {R : Type*} [CommRing R]

theorem exists_prime_quotient_charZero [CharZero R] :
    ∃ I : Ideal R, I.IsPrime ∧ CharZero (R ⧸ I) := by
  let S := (nonZeroDivisors ℤ).map (Int.castRingHom R).toMonoidHom
  have hS : Disjoint ((⊥ : Ideal R) : Set R) S := by
    apply Set.disjoint_left.mpr
    intro x hx hxS
    obtain ⟨z, hz, hzx⟩ := Submonoid.mem_map.mp hxS
    have hx0 : x = 0 := Submodule.mem_bot R |>.mp hx
    have hz0 : z = 0 := Int.cast_injective (α := R) (by simpa [hx0] using hzx)
    exact (mem_nonZeroDivisors_iff_ne_zero.mp hz) hz0
  obtain ⟨I, hI, _, hIS⟩ := Ideal.exists_le_prime_disjoint (⊥ : Ideal R) S hS
  refine ⟨I, hI, ⟨fun {x y} hxy => ?_⟩⟩
  by_contra hne
  have hz : (x : ℤ) - (y : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  have hm : (((x : ℤ) - (y : ℤ) : ℤ) : R) ∈ I := by
    apply (Ideal.Quotient.eq_zero_iff_mem).mp
    simp [hxy]
  exact Set.disjoint_left.mp hIS hm
    (Submonoid.mem_map.mpr ⟨(x : ℤ) - (y : ℤ), mem_nonZeroDivisors_iff_ne_zero.mpr hz, rfl⟩)

theorem exists_free_prime_quotient [Nontrivial R] {d : ℕ}
    (b : Module.Basis (Fin d) ℤ R) :
    ∃ I : Ideal R, I.IsPrime ∧ ∃ k : ℕ, Nonempty (Module.Basis (Fin k) ℤ (R ⧸ I)) := by
  let : Module.Free ℤ R := Module.Free.of_basis b
  let : Module.Finite ℤ R := Module.Finite.of_basis b
  let : HasUniqueDiv R := Module.isTorsionFree_int_iff_hasUniqueDiv.mp inferInstance
  let : CharZero R := CharZero.of_hasUniqueDiv R R
  obtain ⟨I, hI, hchar⟩ := exists_prime_quotient_charZero (R := R)
  let : I.IsPrime := hI
  let : CharZero (R ⧸ I) := hchar
  let : Module.Finite ℤ (R ⧸ I) :=
    Module.Finite.of_surjective (Ideal.Quotient.mk I).toAddMonoidHom.toIntLinearMap
      Ideal.Quotient.mk_surjective
  let B := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := R ⧸ I)
  exact ⟨I, hI, B.1, ⟨B.2⟩⟩

theorem finite_ideal_generators {d : ℕ} (b : Module.Basis (Fin d) ℤ R) (I : Ideal R) :
    ∃ k : ℕ, ∃ c : Fin k → R, Ideal.span (Set.range c) = I := by
  let : Module.Finite ℤ R := Module.Finite.of_basis b
  let : IsNoetherian ℤ R := inferInstance
  obtain ⟨k, c, hc⟩ :=
    Submodule.fg_iff_exists_fin_generating_family.mp
      (IsNoetherian.noetherian (I.restrictScalars ℤ))
  refine ⟨k, c, le_antisymm ?_ ?_⟩
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change c i ∈ I.restrictScalars ℤ
    rw [← hc]
    exact Submodule.subset_span (Set.mem_range_self i)
  · intro x hx
    have h : Submodule.span ℤ (Set.range c) ≤ (Ideal.span (Set.range c)).restrictScalars ℤ :=
      Submodule.span_le.mpr Ideal.subset_span
    exact h (hc.symm ▸ hx)

end PrimeQuotient



section QuotientCompiler

variable {κ κ' : Type*} [Primcodable κ]

/-- The shared variables are even. Each gate has a disjoint odd scratch bank. -/
def qOrig (i : ℕ) := 2 * i
def qAux (g : Gate κ) (i : ℕ) := 2 * Nat.pair (Encodable.encode g) i + 1

def qEmbed : ℕ ⊕ (Gate κ × ℕ) → ℕ
  | .inl i => qOrig i
  | .inr (g,i) => qAux g i

theorem qEmbed_inj : Function.Injective (qEmbed (κ := κ)) := by
  rintro (i | ⟨g,i⟩) (j | ⟨h,j⟩) he
  · congr 1
    change 2 * i = 2 * j at he
    omega
  · change 2 * i = 2 * Nat.pair (Encodable.encode h) j + 1 at he
    omega
  · change 2 * Nat.pair (Encodable.encode g) i + 1 = 2 * j at he
    omega
  · change 2 * Nat.pair (Encodable.encode g) i + 1 =
      2 * Nat.pair (Encodable.encode h) j + 1 at he
    have hp : Nat.pair (Encodable.encode g) i = Nat.pair (Encodable.encode h) j := by omega
    rcases Nat.pair_eq_pair.mp hp with ⟨hg, rfl⟩
    rw [Encodable.encode_injective hg]

def qAcc (i : ℕ) := 4 * i + 1
def qCoef (i : ℕ) := 4 * i + 2
def qMult (i : ℕ) := 4 * i + 3
def qTerm (i : ℕ) := 4 * i + 4

def qFirst (lift : κ → κ') (g : Gate κ) : Gate κ' :=
  match g with
  | .inl (i,j,_) => Gate.add (qOrig i) (qOrig j) (qAux g 0)
  | .inr (.inl (i,j,_)) => Gate.mul (qOrig i) (qOrig j) (qAux g 0)
  | .inr (.inr (_,c)) => Gate.const (qAux g 0) (lift c)

def qStep {k : ℕ} (gen : Fin k → κ') (g : Gate κ) (i : Fin k) : List (Gate κ') :=
  [Gate.const (qAux g (qCoef i)) (gen i),
   Gate.mul (qAux g (qMult i)) (qAux g (qCoef i)) (qAux g (qTerm i)),
   Gate.add (qAux g (qAcc i)) (qAux g (qTerm i)) (qAux g (qAcc (i+1)))]

def qBlock {k : ℕ} (zero : κ') (gen : Fin k → κ') (lift : κ → κ')
    (g : Gate κ) : List (Gate κ') :=
  qFirst lift g :: Gate.const (qAux g (qAcc 0)) zero ::
    Gate.add (qAux g 0) (qAux g (qAcc k)) (qOrig g.output) ::
    (List.ofFn (qStep gen g)).flatten

def compileQuotientGates {k : ℕ} (zero : κ') (gen : Fin k → κ') (lift : κ → κ')
    (gs : List (Gate κ)) : List (Gate κ') :=
  gs.flatMap (qBlock zero gen lift)

theorem qBlock_holds {R : Type*} [Ring R] {k : ℕ} (dec : κ' → R)
    (zero : κ') (gen : Fin k → κ') (lift : κ → κ') (g : Gate κ) (v : ℕ → R) :
    (∀ h ∈ qBlock zero gen lift g, h.Holds dec v) ↔
    (v (qAux g 0) = g.value (dec ∘ lift) (v ∘ qOrig)) ∧
    (v (qAux g (qAcc 0)) = dec zero) ∧
    (v (qAux g 0) + v (qAux g (qAcc k)) = v (qOrig g.output)) ∧
    (∀ i : Fin k, v (qAux g (qCoef i)) = dec (gen i) ∧
      v (qAux g (qMult i)) * v (qAux g (qCoef i)) = v (qAux g (qTerm i)) ∧
      v (qAux g (qAcc i)) + v (qAux g (qTerm i)) = v (qAux g (qAcc (i+1)))) := by
  have hfirst : (qFirst lift g).Holds dec v ↔
      v (qAux g 0) = g.value (dec ∘ lift) (v ∘ qOrig) := by
    rcases g with ⟨i,j,o⟩ | (⟨i,j,o⟩ | ⟨i,c⟩)
    · exact eq_comm
    · exact eq_comm
    · rfl
  rw [qBlock, List.forall_mem_cons, List.forall_mem_cons, List.forall_mem_cons, hfirst]
  change (_ ∧ _ ∧ _ ∧ _) ↔ _
  have hlast : (∀ h ∈ (List.ofFn (qStep gen g)).flatten, h.Holds dec v) ↔
      ∀ i : Fin k, ∀ h ∈ qStep gen g i, h.Holds dec v := by
    constructor
    · intro h i t ht
      exact h t (List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨i,rfl⟩, ht⟩)
    · intro h t ht
      obtain ⟨_, hmem, ht'⟩ := List.mem_flatten.mp ht
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hmem
      exact h i t ht'
  rw [hlast]
  simp only [qStep, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
    and_true]
  rfl


noncomputable def qExtend {R : Type*} [Zero R] (x : ℕ → R)
    (w : Gate κ → ℕ → R) : ℕ → R :=
  Function.extend qEmbed (Sum.elim x (fun p => w p.1 p.2)) (fun _ => 0)

@[simp] theorem qExtend_orig {R : Type*} [Zero R] (x : ℕ → R)
    (w : Gate κ → ℕ → R) (i : ℕ) : qExtend x w (qOrig i) = x i :=
  qEmbed_inj.extend_apply _ _ (.inl i)

@[simp] theorem qExtend_aux {R : Type*} [Zero R] (x : ℕ → R)
    (w : Gate κ → ℕ → R) (g : Gate κ) (i : ℕ) : qExtend x w (qAux g i) = w g i :=
  qEmbed_inj.extend_apply _ _ (.inr (g,i))

def qAt {R : Type*} [Zero R] {k : ℕ} (f : Fin k → R) (i : ℕ) : R :=
  if h : i < k then f ⟨i,h⟩ else 0

@[simp] theorem qAt_coe {R : Type*} [Zero R] {k : ℕ}
    (f : Fin k → R) (i : Fin k) : qAt f i = f i := by
  simp [qAt, i.isLt]

noncomputable def qValues {R : Type*} [Ring R] {k : ℕ}
    (a : R) (gen coef : Fin k → R) (slot : ℕ) : R :=
  if slot = 0 then a else
    let i := (slot-1)/4
    match (slot-1)%4 with
    | 0 => ∑ j ∈ Finset.range i, qAt coef j * qAt gen j
    | 1 => qAt gen i
    | 2 => qAt coef i
    | _ => qAt coef i * qAt gen i

@[simp] theorem qValues_zero {R : Type*} [Ring R] {k : ℕ}
    (a : R) (gen coef : Fin k → R) : qValues a gen coef 0 = a := by
  simp [qValues]

@[simp] theorem qValues_acc {R : Type*} [Ring R] {k : ℕ}
    (a : R) (gen coef : Fin k → R) (i : ℕ) :
    qValues a gen coef (qAcc i) = ∑ j ∈ Finset.range i, qAt coef j * qAt gen j := by
  have h0 : qAcc i ≠ 0 := by unfold qAcc; omega
  have h1 : (qAcc i - 1) % 4 = 0 := by unfold qAcc; omega
  have h2 : (qAcc i - 1) / 4 = i := by unfold qAcc; omega
  simp [qValues, h0, h1, h2]

@[simp] theorem qValues_coef {R : Type*} [Ring R] {k : ℕ}
    (a : R) (gen coef : Fin k → R) (i : ℕ) :
    qValues a gen coef (qCoef i) = qAt gen i := by
  have h0 : qCoef i ≠ 0 := by unfold qCoef; omega
  have h1 : (qCoef i - 1) % 4 = 1 := by unfold qCoef; omega
  have h2 : (qCoef i - 1) / 4 = i := by unfold qCoef; omega
  simp [qValues, h0, h1, h2]

@[simp] theorem qValues_mult {R : Type*} [Ring R] {k : ℕ}
    (a : R) (gen coef : Fin k → R) (i : ℕ) :
    qValues a gen coef (qMult i) = qAt coef i := by
  have h0 : qMult i ≠ 0 := by unfold qMult; omega
  have h1 : (qMult i - 1) % 4 = 2 := by unfold qMult; omega
  have h2 : (qMult i - 1) / 4 = i := by unfold qMult; omega
  simp [qValues, h0, h1, h2]

@[simp] theorem qValues_term {R : Type*} [Ring R] {k : ℕ}
    (a : R) (gen coef : Fin k → R) (i : ℕ) :
    qValues a gen coef (qTerm i) = qAt coef i * qAt gen i := by
  have h0 : qTerm i ≠ 0 := by unfold qTerm; omega
  have h1 : (qTerm i - 1) % 4 = 3 := by unfold qTerm; omega
  have h2 : (qTerm i - 1) / 4 = i := by unfold qTerm; omega
  simp [qValues, h0, h1, h2]

omit [Primcodable κ] in
theorem qValue_map {R S : Type*} [Ring R] [Ring S] (φ : R →+* S)
    (dec : κ' → R) (decQ : κ → S) (lift : κ → κ')
    (hl : ∀ c, φ (dec (lift c)) = decQ c) (x : ℕ → R) (g : Gate κ) :
    φ (g.value (dec ∘ lift) x) = g.value decQ (φ ∘ x) := by
  rcases g with ⟨i,j,o⟩ | (⟨i,j,o⟩ | ⟨i,c⟩)
  · exact map_add φ _ _
  · exact map_mul φ _ _
  · exact hl c

/-- A quotient gate is expressed over the original ring by a correction in the
kernel ideal. Scratch variables for different gate keys are disjoint. -/
theorem gateSat_compileQuotientGates {R S : Type*} [CommRing R] [CommRing S] {k : ℕ}
    (φ : R →+* S) (hφ : Function.Surjective φ) (dec : κ' → R) (decQ : κ → S)
    (zero : κ') (hz : dec zero = 0) (gen : Fin k → κ') (lift : κ → κ')
    (hg : Ideal.span (Set.range (dec ∘ gen)) = RingHom.ker φ)
    (hl : ∀ c, φ (dec (lift c)) = decQ c) (gs : List (Gate κ)) :
    gateSat dec (compileQuotientGates zero gen lift gs) ↔ gateSat decQ gs := by
  classical
  constructor
  · rintro ⟨v,hv⟩
    refine ⟨fun i => φ (v (qOrig i)), fun g hmem => ?_⟩
    obtain ⟨hfirst,hzero,hout,hsteps⟩ :=
      (qBlock_holds dec zero gen lift g v).mp fun h hh =>
        hv h (List.mem_flatMap.mpr ⟨g,hmem,hh⟩)
    have hacc (i : ℕ) (hi : i ≤ k) : φ (v (qAux g (qAcc i))) = 0 := by
      induction i with
      | zero => rw [hzero, hz, map_zero]
      | succ i ih =>
        obtain ⟨hc,hm,ha⟩ := hsteps ⟨i,hi⟩
        change v (qAux g (qCoef i)) = dec (gen ⟨i,hi⟩) at hc
        change v (qAux g (qMult i)) * v (qAux g (qCoef i)) = v (qAux g (qTerm i)) at hm
        change v (qAux g (qAcc i)) + v (qAux g (qTerm i)) =
          v (qAux g (qAcc (i+1))) at ha
        have hgen : φ (dec (gen ⟨i,hi⟩)) = 0 := by
          apply (RingHom.mem_ker (f := φ)).mp
          rw [← hg]
          exact Ideal.subset_span ⟨(⟨i,hi⟩ : Fin k), rfl⟩
        rw [← ha, map_add, ih (Nat.le_of_succ_le hi), ← hm, map_mul, hc, hgen,
          mul_zero, add_zero]
    apply (g.holds_iff_value decQ _).mpr
    have he := congrArg φ hout
    rw [map_add, hacc k le_rfl, add_zero, hfirst, qValue_map φ dec decQ lift hl] at he
    exact he
  · rintro ⟨y,hy⟩
    let x : ℕ → R := fun i => Classical.choose (hφ (y i))
    have hx : φ ∘ x = y := funext fun i => Classical.choose_spec (hφ (y i))
    let value (g : Gate κ) : R := g.value (dec ∘ lift) x
    have hdiff (g : Gate κ) (hmem : g ∈ gs) :
        x g.output - value g ∈ Ideal.span (Set.range (dec ∘ gen)) := by
      rw [hg]
      apply (RingHom.mem_ker (f := φ)).mpr
      rw [map_sub, sub_eq_zero, qValue_map φ dec decQ lift hl, hx,
        (g.holds_iff_value decQ y).mp (hy g hmem)]
      exact congrFun hx g.output
    have hsum (g : Gate κ) (hmem : g ∈ gs) :
        ∃ c : Fin k → R, ∑ i, c i * dec (gen i) = x g.output - value g :=
      Ideal.mem_span_range_iff_exists_fun.mp (hdiff g hmem)
    let coef (g : Gate κ) : Fin k → R :=
      if hmem : g ∈ gs then Classical.choose (hsum g hmem) else 0
    have hcoef (g : Gate κ) (hmem : g ∈ gs) :
        ∑ i, coef g i * dec (gen i) = x g.output - value g := by
      simpa [coef, hmem] using Classical.choose_spec (hsum g hmem)
    let w (g : Gate κ) := qValues (value g) (dec ∘ gen) (coef g)
    refine ⟨qExtend x w, fun h hh => ?_⟩
    obtain ⟨g,hmem,hh'⟩ := List.mem_flatMap.mp hh
    apply (qBlock_holds dec zero gen lift g _).mpr _ h hh'
    have hxx : qExtend x w ∘ qOrig = x := funext fun i => qExtend_orig x w i
    refine ⟨?_, ?_, ?_, fun i => ?_⟩
    · simp [w, value, hxx]
    · simp [w,hz]
    · simp only [qExtend_aux, qExtend_orig, w, qValues_zero, qValues_acc]
      rw [← Fin.sum_univ_eq_sum_range, show
        (∑ i : Fin k, qAt (coef g) i * qAt (dec ∘ gen) i) =
          ∑ i : Fin k, coef g i * dec (gen i) by simp]
      rw [hcoef g hmem, add_sub_cancel]
    · simp only [qExtend_aux, w, qValues_coef, qValues_mult, qValues_term,
        qValues_acc, qAt_coe, Function.comp_apply, true_and]
      rw [Finset.sum_range_succ, qAt_coe, qAt_coe]
      rfl

section Effectivity

variable [Primcodable κ']

theorem qPrAdd {A : Type*} [Primcodable A] {f g h : A → ℕ}
    (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) :
    Primrec (fun a => (Gate.add (f a) (g a) (h a) : Gate κ')) :=
  Primrec.sumInl.comp (hf.pair (hg.pair hh))

theorem qPrMul {A : Type*} [Primcodable A] {f g h : A → ℕ}
    (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) :
    Primrec (fun a => (Gate.mul (f a) (g a) (h a) : Gate κ')) :=
  Primrec.sumInr.comp (Primrec.sumInl.comp (hf.pair (hg.pair hh)))

theorem qPrConst {A : Type*} [Primcodable A] {f : A → ℕ} {c : A → κ'}
    (hf : Primrec f) (hc : Primrec c) :
    Primrec (fun a => Gate.const (f a) (c a)) :=
  Primrec.sumInr.comp (Primrec.sumInr.comp (hf.pair hc))

theorem qPrOrig : Primrec qOrig := Primrec.nat_double

theorem qPrAux (i : ℕ) : Primrec (fun g : Gate κ => qAux g i) :=
  Primrec.nat_double_succ.comp (Primrec₂.natPair.comp Primrec.encode (Primrec.const i))

theorem qPrOutput : Primrec (@Gate.output κ) := by
  let last : (ℕ × ℕ × ℕ) → ℕ := fun t => t.2.2
  have hl : Primrec last := Primrec.snd.comp Primrec.snd
  have hr : Primrec (Sum.elim last (Prod.fst : ℕ × κ → ℕ)) := by
    exact (Primrec.sumCasesOn Primrec.id (hl.comp₂ Primrec₂.right)
      (Primrec.fst.comp₂ Primrec₂.right)).of_eq (fun a => by cases a <;> rfl)
  exact (Primrec.sumCasesOn Primrec.id (hl.comp₂ Primrec₂.right)
    (hr.comp₂ Primrec₂.right)).of_eq (fun a => by rcases a with a | (b | c) <;> rfl)

theorem qPrFirst (lift : κ → κ') (hl : Primrec lift) : Primrec (qFirst lift) := by
  have ha : Primrec₂ (fun g : Gate κ => fun t : ℕ × ℕ × ℕ =>
      (Gate.add (qOrig t.1) (qOrig t.2.1) (qAux g 0) : Gate κ')) := by
    change Primrec (fun p : Gate κ × (ℕ × ℕ × ℕ) =>
      (Gate.add (qOrig p.2.1) (qOrig p.2.2.1) (qAux p.1 0) : Gate κ'))
    exact qPrAdd (qPrOrig.comp (Primrec.fst.comp Primrec.snd))
      (qPrOrig.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
      ((qPrAux 0).comp Primrec.fst)
  let A := Gate κ × ((ℕ × ℕ × ℕ) ⊕ (ℕ × κ))
  have hm : Primrec₂ (fun p : A => fun t : ℕ × ℕ × ℕ =>
      (Gate.mul (qOrig t.1) (qOrig t.2.1) (qAux p.1 0) : Gate κ')) := by
    change Primrec (fun p : A × (ℕ × ℕ × ℕ) =>
      (Gate.mul (qOrig p.2.1) (qOrig p.2.2.1) (qAux p.1.1 0) : Gate κ'))
    exact qPrMul (qPrOrig.comp (Primrec.fst.comp Primrec.snd))
      (qPrOrig.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
      ((qPrAux 0).comp (Primrec.fst.comp Primrec.fst))
  have hc : Primrec₂ (fun p : A => fun t : ℕ × κ =>
      Gate.const (qAux p.1 0) (lift t.2)) := by
    change Primrec (fun p : A × (ℕ × κ) =>
      Gate.const (qAux p.1.1 0) (lift p.2.2))
    exact qPrConst ((qPrAux 0).comp (Primrec.fst.comp Primrec.fst))
      (hl.comp (Primrec.snd.comp Primrec.snd))
  have hr := Primrec.sumCasesOn (Primrec.snd : Primrec (Prod.snd : A → _)) hm hc
  exact (Primrec.sumCasesOn Primrec.id ha hr.to₂).of_eq (fun a => by
    rcases a with a | (b | c) <;> rfl)

theorem qPrStep {k : ℕ} (gen : Fin k → κ') (i : Fin k) :
    Primrec (fun g : Gate κ => qStep gen g i) := by
  unfold qStep
  refine Primrec.list_cons.comp (qPrConst (qPrAux _) (Primrec.const _))
    (Primrec.list_cons.comp (qPrMul (qPrAux _) (qPrAux _) (qPrAux _))
      (Primrec.list_cons.comp (qPrAdd (qPrAux _) (qPrAux _) (qPrAux _))
        (Primrec.const [])))

/-- The quotient interpretation is a primitive-recursive transformation. -/
theorem primrec_compileQuotientGates {k : ℕ} (zero : κ') (gen : Fin k → κ')
    (lift : κ → κ') (hl : Primrec lift) :
    Primrec (compileQuotientGates zero gen lift) := by
  have h : Primrec (qBlock zero gen lift : Gate κ → List (Gate κ')) := by
    unfold qBlock
    refine Primrec.list_cons.comp (qPrFirst lift hl)
      (Primrec.list_cons.comp (qPrConst (qPrAux _) (Primrec.const _))
        (Primrec.list_cons.comp (qPrAdd (qPrAux _) (qPrAux _) (qPrOrig.comp qPrOutput))
          (Primrec.list_flatten.comp (Primrec.list_ofFn (qPrStep gen)))))
  exact Primrec.list_flatMap Primrec.id (h.comp₂ Primrec₂.right)

end Effectivity
end QuotientCompiler

section BasisLift

open Ripple.BoundedUniversality.BGP (primrec2_int_add primrec2_int_mul)

variable {R S : Type*} [CommRing R] [CommRing S] {d k : ℕ}

theorem qDecode_encode (b : Module.Basis (Fin d) ℤ R) (v : R) :
    basisDecode b (List.ofFn (fun i => b.repr v i)) = v := by
  simpa [basisDecode, List.getElem?_ofFn] using b.sum_repr v

noncomputable def qBasisLift (b : Module.Basis (Fin d) ℤ R)
    (lift : Fin k → R) (c : List ℤ) : List ℤ :=
  List.ofFn (fun i => b.repr (∑ j : Fin k, c[j.val]?.getD 0 • lift j) i)

theorem qBasisLift_spec (b : Module.Basis (Fin d) ℤ R)
    (bQ : Module.Basis (Fin k) ℤ S) (φ : R →+* S)
    (lift : Fin k → R) (hl : ∀ j, φ (lift j) = bQ j) (c : List ℤ) :
    φ (basisDecode b (qBasisLift b lift c)) = basisDecode bQ c := by
  rw [qBasisLift, qDecode_encode, map_sum]
  simp only [basisDecode, map_zsmul, hl]

theorem qPrIntSum {A : Type*} [Primcodable A] {n : ℕ} (f : Fin n → A → ℤ)
    (h : ∀ i, Primrec (f i)) : Primrec (fun a => ∑ i : Fin n, f i a) := by
  induction n with
  | zero => exact (Primrec.const (0 : ℤ)).of_eq (by simp)
  | succ n ih =>
    exact (primrec2_int_add.comp (h 0) (ih (fun i => f i.succ) (fun i => h i.succ))).of_eq
      (fun a => (Fin.sum_univ_succ (fun i => f i a)).symm)

theorem qBasisLift_primrec (b : Module.Basis (Fin d) ℤ R) (lift : Fin k → R) :
    Primrec (qBasisLift b lift) := by
  unfold qBasisLift
  apply Primrec.list_ofFn
  intro i
  have h := qPrIntSum (A := List ℤ) (fun j : Fin k => fun c =>
    c[j.val]?.getD 0 * b.repr (lift j) i)
    (fun j => primrec2_int_mul.comp
      (Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.id (Primrec.const j.val))
        (Primrec.const 0))
      (Primrec.const (b.repr (lift j) i)))
  apply h.of_eq
  intro c
  let e : R →ₗ[ℤ] ℤ := (Finsupp.lapply i).comp b.repr.toLinearMap
  change (∑ j : Fin k, c[j.val]?.getD 0 * e (lift j)) =
    e (∑ j : Fin k, c[j.val]?.getD 0 • lift j)
  rw [map_sum]
  simp only [map_smul, Int.zsmul_eq_mul]

end BasisLift

/-- The same undecidability assertion restricted to finite free integral domains. -/
def KoymansPaganoFiniteFreeDomain : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R] (d : ℕ) (b : Module.Basis (Fin d) ℤ R),
    ¬ ComputablePred (gateSat (basisDecode b))

/-- Passing from a finite-free domain result to all finite-free rings is effective. -/
theorem koymansPaganoFiniteFree_of_domains
    (h : KoymansPaganoFiniteFreeDomain) : KoymansPaganoFiniteFree := by
  intro R _ _ d b hdec
  obtain ⟨I,hI,k,⟨bQ⟩⟩ := exists_free_prime_quotient b
  let : I.IsPrime := hI
  let φ := Ideal.Quotient.mk I
  have hφ : Function.Surjective φ := Ideal.Quotient.mk_surjective
  let lift : Fin k → R := fun i => Classical.choose (hφ (bQ i))
  have hl (i : Fin k) : φ (lift i) = bQ i := Classical.choose_spec (hφ (bQ i))
  obtain ⟨l,g,hg⟩ := finite_ideal_generators b I
  let code : Fin l → List ℤ := fun i => List.ofFn (fun j => b.repr (g i) j)
  have hcode : basisDecode b ∘ code = g := funext fun i => qDecode_encode b (g i)
  have hker : Ideal.span (Set.range (basisDecode b ∘ code)) = RingHom.ker φ := by
    rw [hcode, hg]
    change I = RingHom.ker (Ideal.Quotient.mk I)
    ext x
    exact Ideal.Quotient.eq_zero_iff_mem.symm.trans RingHom.mem_ker.symm
  have hz : basisDecode b [] = 0 := by simp [basisDecode]
  let q := compileQuotientGates [] code (qBasisLift b lift)
  have hq : Computable q :=
    (primrec_compileQuotientGates [] code _ (qBasisLift_primrec b lift)).to_comp
  apply h (R ⧸ I) k bQ
  apply computablePred_pullback hq _ hdec
  intro gs
  exact (gateSat_compileQuotientGates φ hφ _ _ [] hz code _ hker
    (qBasisLift_spec b bQ φ lift hl) gs).symm

end ManinBilinear

