module

public import Mathproof.ManinKPFreerPort
public import Mathproof.ManinKPDPRM

@[expose] public section

namespace ManinBilinear.KPDPRM

/-- Register 1 is reserved for zero. Every source register uses an even index. -/
def translateFreerGate : Hilbert10.Gate → Gate ℤ
  | .const o c => Gate.const (2*o) (c : ℤ)
  | .copy o i => Gate.add (2*i) 1 (2*o)
  | .add o i j => Gate.add (2*i) (2*j) (2*o)
  | .mul o i j => Gate.mul (2*i) (2*j) (2*o)

def translateFreerPolynomial (p : Hilbert10.PolynomialCode) : List (Gate ℤ) :=
  let s := Hilbert10.compilePoly p p.arity
  s.gates.map translateFreerGate ++ [Gate.const 1 0, Gate.add (2*s.pos) 1 (2*s.neg)]

theorem translate_holds_iff (g : Hilbert10.Gate) (x : ℕ → ℤ) (y : List ℤ)
    (hz : x 1 = 0) (h : ∀ i ∈ g.out :: g.reads, x (2*i) = y.getD i 0) :
    (translateFreerGate g).Holds id x ↔ g.Holds y := by
  cases g with
  | const o c =>
    have ho := h o (by simp [Hilbert10.Gate.out])
    simp [translateFreerGate, Gate.const, Gate.Holds, Hilbert10.Gate.Holds,
      Hilbert10.Gate.out, Hilbert10.Gate.value, ho]
  | copy o i =>
    have ho := h o (by simp [Hilbert10.Gate.out])
    have hi := h i (by simp [Hilbert10.Gate.reads])
    simp [translateFreerGate, Gate.add, Gate.Holds, Hilbert10.Gate.Holds,
      Hilbert10.Gate.out, Hilbert10.Gate.value, ho, hi, hz, eq_comm]
  | add o i j =>
    have ho := h o (by simp [Hilbert10.Gate.out])
    have hi := h i (by simp [Hilbert10.Gate.reads])
    have hj := h j (by simp [Hilbert10.Gate.reads])
    simp [translateFreerGate, Gate.add, Gate.Holds, Hilbert10.Gate.Holds,
      Hilbert10.Gate.out, Hilbert10.Gate.value, ho, hi, hj, eq_comm]
  | mul o i j =>
    have ho := h o (by simp [Hilbert10.Gate.out])
    have hi := h i (by simp [Hilbert10.Gate.reads])
    have hj := h j (by simp [Hilbert10.Gate.reads])
    simp [translateFreerGate, Gate.mul, Gate.Holds, Hilbert10.Gate.Holds,
      Hilbert10.Gate.out, Hilbert10.Gate.value, ho, hi, hj, eq_comm]

theorem translateFreerPolynomial_correct (p : Hilbert10.PolynomialCode) :
    Hilbert10.IntSolvable p ↔ gateSat (id : ℤ → ℤ) (translateFreerPolynomial p) := by
  let s := Hilbert10.compilePoly p p.arity
  constructor
  · intro h
    obtain ⟨y,hy⟩ := (Hilbert10.intSolvable_iff_systemIntSolvable_quadraticSystem p).mp h
    obtain ⟨hg,he⟩ := (Hilbert10.quadraticSystem_eval_zero_iff p y).mp hy
    let x : ℕ → ℤ := fun i => if i % 2 = 0 then y.getD (i/2) 0 else 0
    have hzero : x 1 = 0 := by simp [x]
    have hx (i : ℕ) : x (2*i) = y.getD i 0 := by simp [x]
    refine ⟨x, fun g hmem => ?_⟩
    rcases List.mem_append.mp hmem with hmem | hmem
    · obtain ⟨g,hg',rfl⟩ := List.mem_map.mp hmem
      exact (translate_holds_iff g x y hzero fun i _ => hx i).mpr (hg g hg')
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · exact hzero
      · change x (2*s.pos) + x 1 = x (2*s.neg)
        simpa [hzero, hx, s] using he
  · rintro ⟨x,hx⟩
    have hzero : x 1 = 0 := hx (Gate.const 1 0) (List.mem_append_right _ (by simp))
    have he : x (2*s.pos) = x (2*s.neg) := by
      have h : x (2*s.pos) + x 1 = x (2*s.neg) :=
        hx (Gate.add (2*s.pos) 1 (2*s.neg)) (List.mem_append_right _ (by simp [s]))
      simpa [hzero] using h
    let y := List.ofFn fun i : Fin s.next => x (2*i.val)
    have hGet (i : ℕ) (hi : i < s.next) : y.getD i 0 = x (2*i) := by
      simp [y, List.getD_eq_getElem?_getD, hi]
    have hg (g : Hilbert10.Gate) (hmem : g ∈ s.gates) : g.Holds y := by
      have hwell := Hilbert10.compilePoly_wellOrdered p p.arity le_rfl
      have hb := hwell.out_lt_and_reads_lt g hmem
      have hout : g.out < s.next := by
        simpa [s, Hilbert10.compilePoly_next] using hb.1
      apply (translate_holds_iff g x y hzero (fun i hi => ?_)).mp
      · exact hx _ (List.mem_append_left _ (List.mem_map.mpr ⟨g,hmem,rfl⟩))
      · rcases List.mem_cons.mp hi with rfl | hi
        · exact (hGet _ hout).symm
        · exact (hGet _ ((hb.2 _ hi).trans hout)).symm
    have hp := hGet s.pos (Hilbert10.compilePoly_pos_lt p p.arity le_rfl)
    have hn := hGet s.neg (Hilbert10.compilePoly_neg_lt p p.arity le_rfl)
    refine ⟨y, ?_⟩
    rw [Hilbert10.compilePoly_sound p p.arity y hg, hp, hn, he, sub_self]

theorem primrec_sum {L R S : Type*} [Primcodable L] [Primcodable R] [Primcodable S]
    {f : L → S} {g : R → S} (hf : Primrec f) (hg : Primrec g) :
    Primrec (Sum.elim f g) :=
  (Primrec.sumCasesOn Primrec.id (hf.comp₂ Primrec₂.right)
    (hg.comp₂ Primrec₂.right)).of_eq (fun a => by cases a <;> rfl)

theorem primrec_translateFreerGate : Primrec translateFreerGate := by
  have d := Primrec.nat_double
  have hconst : Primrec (fun p : ℕ × ℕ => Gate.const (2*p.1) (p.2 : ℤ)) :=
    Primrec.sumInr.comp (Primrec.sumInr.comp ((d.comp Primrec.fst).pair
      (Ripple.BoundedUniversality.BGP.primrec_int_ofNat.comp Primrec.snd)))
  have hcopy : Primrec (fun p : ℕ × ℕ => Gate.add (κ := ℤ) (2*p.2) 1 (2*p.1)) :=
    Primrec.sumInl.comp ((d.comp Primrec.snd).pair
      ((Primrec.const (1 : ℕ)).pair (d.comp Primrec.fst)))
  have htriple : Primrec (fun p : ℕ × ℕ × ℕ => (2*p.2.1,2*p.2.2,2*p.1)) :=
    (d.comp (Primrec.fst.comp Primrec.snd)).pair
      ((d.comp (Primrec.snd.comp Primrec.snd)).pair (d.comp Primrec.fst))
  refine ((primrec_sum hconst (primrec_sum hcopy (primrec_sum (Primrec.sumInl.comp htriple)
    (Primrec.sumInr.comp (Primrec.sumInl.comp htriple))))).comp
    (Primrec.of_equiv (e := Hilbert10.Gate.equivSum))).of_eq ?_
  intro g
  cases g <;> rfl

theorem primrec_translateFreerPolynomial : Primrec translateFreerPolynomial := by
  have hc : Primrec (fun p : Hilbert10.PolynomialCode => Hilbert10.compilePoly p p.arity) :=
    Hilbert10.primrec_compilePoly.comp Primrec.id Hilbert10.PolynomialCode.primrec_arity
  have hs : Primrec (fun p : Hilbert10.PolynomialCode =>
      Hilbert10.CompiledPoly.equivProd (Hilbert10.compilePoly p p.arity)) :=
    (Primrec.of_equiv (e := Hilbert10.CompiledPoly.equivProd)).comp hc
  have hpos : Primrec (fun p : Hilbert10.PolynomialCode =>
      2 * (Hilbert10.compilePoly p p.arity).pos) :=
    Primrec.nat_double.comp ((Primrec.fst.comp Primrec.snd).comp hs)
  have hneg : Primrec (fun p : Hilbert10.PolynomialCode =>
      2 * (Hilbert10.compilePoly p p.arity).neg) :=
    Primrec.nat_double.comp ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).comp hs)
  have hlast : Primrec (fun p : Hilbert10.PolynomialCode =>
      Gate.add (κ := ℤ) (2*(Hilbert10.compilePoly p p.arity).pos) 1
        (2*(Hilbert10.compilePoly p p.arity).neg)) :=
    Primrec.sumInl.comp (hpos.pair ((Primrec.const (1 : ℕ)).pair hneg))
  unfold translateFreerPolynomial
  exact Primrec.list_append.comp
    (Primrec.list_map (Primrec.fst.comp hs) (primrec_translateFreerGate.comp₂ Primrec₂.right))
    (Primrec.list_cons.comp (Primrec.const (Gate.const 1 (0 : ℤ)))
      (Primrec.list_cons.comp hlast (Primrec.const [])))

theorem not_computablePred_integerGateSat :
    ¬ ComputablePred (gateSat (id : ℤ → ℤ)) :=
  fun h => Hilbert10.not_computablePred_intSolvable
    (computablePred_pullback primrec_translateFreerPolynomial.to_comp
      translateFreerPolynomial_correct h)

end ManinBilinear.KPDPRM

