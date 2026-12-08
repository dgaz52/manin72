module

public import Mathproof.ManinKPScaledGates
public import Mathproof.ManinBilinearIntComputable
public import Mathlib.Computability.Primrec.List
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

open scoped BigOperators

namespace ManinBilinear

def scaledId (x tag k : ℕ) : ℕ := Nat.pair x (Nat.pair tag k)

def scaledRegisters : Gate κ → List ℕ
  | .inl (i,j,k) => [i,j,k]
  | .inr (.inl (i,j,k)) => [i,j,k]
  | .inr (.inr (i,_)) => [i]

def scaledBlock {n : ℕ} (zero scale : κ) (nums : Fin n → κ) (x : ℕ) :
    List (Gate κ) :=
  [Gate.const (scaledId x 2 0) scale,
   Gate.const (scaledId x 3 0) zero,
   Gate.mul (scaledId x 2 0) (scaledId x 0 0) (scaledId x 1 0),
   Gate.add (scaledId x 3 n) (scaledId x 3 0) (scaledId x 0 0)] ++
    (List.finRange n).flatMap fun (j : Fin n) =>
      [Gate.const (scaledId x 5 j) (nums j),
       Gate.mul (scaledId x 4 j) (scaledId x 5 j) (scaledId x 6 j),
       Gate.add (scaledId x 3 j) (scaledId x 6 j) (scaledId x 3 (j.val + 1))]

def scaledMain (encode : κ → δ) : Gate κ → Gate δ
  | .inl (i,j,k) => Gate.add (scaledId i 0 0) (scaledId j 0 0) (scaledId k 0 0)
  | .inr (.inl (i,j,k)) => Gate.mul (scaledId i 0 0) (scaledId j 0 0) (scaledId k 1 0)
  | .inr (.inr (i,c)) => Gate.const (scaledId i 0 0) (encode c)

def compileScaledGates {n : ℕ} (zero scale : δ) (nums : Fin n → δ) (encode : κ → δ)
    (gs : List (Gate κ)) : List (Gate δ) :=
  gs.flatMap fun g => (scaledRegisters g).flatMap (scaledBlock zero scale nums) ++ [scaledMain encode g]

def installScaled {A : Type*} [CommRing A] {n : ℕ}
    (d : A) (num : Fin n → A) (y : ℕ → A) (a : ℕ → Fin n → A) (k : ℕ) : A :=
  let t := Nat.unpair k
  let w := Nat.unpair t.2
  let terms (i : ℕ) := if h : i < n then a t.1 ⟨i,h⟩ * num ⟨i,h⟩ else 0
  match w.1 with
  | 0 => y t.1
  | 1 => d * y t.1
  | 2 => d
  | 3 => ∑ i ∈ Finset.range w.2, terms i
  | 4 => if h : w.2 < n then a t.1 ⟨w.2,h⟩ else 0
  | 5 => if h : w.2 < n then num ⟨w.2,h⟩ else 0
  | _ => terms w.2

theorem block_sound {A δ : Type*} [CommRing A] {n : ℕ} (decode : δ → A)
    (zero scale : δ) (nums : Fin n → δ) (hz : decode zero = 0)
    (a : ℕ → A) (x : ℕ) (h : ∀ g ∈ scaledBlock zero scale nums x, g.Holds decode a) :
    (a (scaledId x 0 0) = ∑ j : Fin n, a (scaledId x 4 j) * decode (nums j)) ∧
      a (scaledId x 1 0) = decode scale * a (scaledId x 0 0) := by
  have hscale : a (scaledId x 2 0) = decode scale := h (Gate.const (scaledId x 2 0) scale) (by simp [scaledBlock])
  have hzero : a (scaledId x 3 0) = 0 := by
    have ht : a (scaledId x 3 0) = decode zero := h (Gate.const (scaledId x 3 0) zero) (by simp [scaledBlock])
    exact ht.trans hz
  have hmul : a (scaledId x 2 0) * a (scaledId x 0 0) = a (scaledId x 1 0) :=
    h (Gate.mul (scaledId x 2 0) (scaledId x 0 0) (scaledId x 1 0)) (by simp [scaledBlock])
  have hlast : a (scaledId x 3 n) + a (scaledId x 3 0) = a (scaledId x 0 0) :=
    h (Gate.add (scaledId x 3 n) (scaledId x 3 0) (scaledId x 0 0)) (by simp [scaledBlock])
  have step (j : Fin n) :
      a (scaledId x 3 (j.val+1)) =
        a (scaledId x 3 j) + a (scaledId x 4 j) * decode (nums j) := by
    have hm : ∀ g ∈ [Gate.const (scaledId x 5 j) (nums j),
          Gate.mul (scaledId x 4 j) (scaledId x 5 j) (scaledId x 6 j),
          Gate.add (scaledId x 3 j) (scaledId x 6 j) (scaledId x 3 (j.val+1))],
        g.Holds decode a := by
      intro g hg
      exact h g (List.mem_append_right _ (List.mem_flatMap.mpr ⟨j,by simp,hg⟩))
    have hnum : a (scaledId x 5 j) = decode (nums j) := hm (Gate.const (scaledId x 5 j) (nums j)) (by simp)
    have hp : a (scaledId x 4 j) * a (scaledId x 5 j) = a (scaledId x 6 j) := hm (Gate.mul (scaledId x 4 j) (scaledId x 5 j) (scaledId x 6 j)) (by simp)
    have hs : a (scaledId x 3 j) + a (scaledId x 6 j) = a (scaledId x 3 (j.val+1)) :=
      hm (Gate.add (scaledId x 3 j) (scaledId x 6 j) (scaledId x 3 (j.val+1))) (by simp)
    rw [← hs, ← hp, hnum]
  let term (j : ℕ) := if hj : j < n then a (scaledId x 4 j) * decode (nums ⟨j,hj⟩) else 0
  have accum (k : ℕ) (hk : k ≤ n) :
      a (scaledId x 3 k) = ∑ j ∈ Finset.range k, term j := by
    induction k with
    | zero => simpa using hzero
    | succ k ih =>
      have hk' : k < n := by omega
      rw [step ⟨k,hk'⟩, Finset.sum_range_succ, ih (by omega)]
      simp [term,hk']
  constructor
  · rw [← hlast, hzero, add_zero, accum n le_rfl, ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    simp [term, j.isLt]
  · exact hmul.symm.trans (by rw [hscale])

theorem block_complete {A δ : Type*} [CommRing A] {n : ℕ} (decode : δ → A)
    (zero scale : δ) (nums : Fin n → δ) (hz : decode zero = 0)
    (y : ℕ → A) (a : ℕ → Fin n → A) (hy : ∀ x, y x = ∑ j, a x j * decode (nums j))
    (x : ℕ) (g : Gate δ) (hg : g ∈ scaledBlock zero scale nums x) :
    g.Holds decode (installScaled (decode scale) (decode ∘ nums) y a) := by
  rcases List.mem_append.mp hg with h | h
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · simp [Gate.const,Gate.Holds,installScaled,scaledId,Nat.unpair_pair]
    · simp [Gate.const,Gate.Holds,installScaled,scaledId,Nat.unpair_pair,hz]
    · simp [Gate.mul,Gate.Holds,installScaled,scaledId,Nat.unpair_pair]
    · simp only [Gate.add,Gate.Holds,installScaled,scaledId,Nat.unpair_pair,
        Finset.range_zero,Finset.sum_empty,add_zero,Function.comp_apply]
      rw [hy, ← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro j _
      simp [j.isLt]
  · obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl | rfl
    · simp [Gate.const,Gate.Holds,installScaled,scaledId,Nat.unpair_pair,j.isLt]
    · simp [Gate.mul,Gate.Holds,installScaled,scaledId,Nat.unpair_pair,j.isLt]
    · simp [Gate.add,Gate.Holds,installScaled,scaledId,Nat.unpair_pair,j.isLt,Finset.sum_range_succ]

theorem gateSat_compileScaled_iff {A κ δ : Type*} [CommRing A] {n : ℕ}
    (decode : δ → A) (zero scale : δ) (nums : Fin n → δ) (enc : κ → δ)
    (hz : decode zero = 0) (gs : List (Gate κ)) :
    gateSat decode (compileScaledGates zero scale nums enc gs) ↔
      ∃ (y : ℕ → A) (a : ℕ → Fin n → A),
        (∀ i, y i = ∑ j, a i j * decode (nums j)) ∧
        ∀ g ∈ gs, scaledGateHolds (decode scale) (decode ∘ enc) y g := by
  classical
  constructor
  · rintro ⟨v,hv⟩
    let used (x : ℕ) : Prop := ∃ g ∈ gs, x ∈ scaledRegisters g
    let y (x : ℕ) : A := if used x then v (scaledId x 0 0) else 0
    let a (x : ℕ) (j : Fin n) : A := if used x then v (scaledId x 4 j) else 0
    have hb (x : ℕ) (hx : used x) :=
      block_sound decode zero scale nums hz v x (by
        obtain ⟨g,hg,hx⟩ := hx
        intro q hq
        exact hv q (List.mem_flatMap.mpr ⟨g,hg,
          List.mem_append_left _ (List.mem_flatMap.mpr ⟨x,hx,hq⟩)⟩))
    refine ⟨y,a,?_,?_⟩
    · intro x
      by_cases hx : used x
      · simpa [y,a,hx] using (hb x hx).1
      · simp [y,a,hx]
    · intro g hg
      have hmain := hv (scaledMain enc g) (List.mem_flatMap.mpr ⟨g,hg,List.mem_append_right _ (by simp)⟩)
      rcases g with ⟨i,j,k⟩ | ⟨i,j,k⟩ | ⟨i,c⟩
      · have hi : used i := ⟨_,hg,by simp [scaledRegisters]⟩
        have hj : used j := ⟨_,hg,by simp [scaledRegisters]⟩
        have hk : used k := ⟨_,hg,by simp [scaledRegisters]⟩
        simpa [scaledGateHolds,y,hi,hj,hk,scaledMain,Gate.add,Gate.Holds] using hmain
      · have hi : used i := ⟨_,hg,by simp [scaledRegisters]⟩
        have hj : used j := ⟨_,hg,by simp [scaledRegisters]⟩
        have hk : used k := ⟨_,hg,by simp [scaledRegisters]⟩
        simpa [scaledGateHolds,y,hi,hj,hk,scaledMain,Gate.mul,Gate.Holds,(hb k hk).2] using hmain
      · have hi : used i := ⟨_,hg,by simp [scaledRegisters]⟩
        simpa [scaledGateHolds,y,hi,scaledMain,Gate.const,Gate.Holds] using hmain
  · rintro ⟨y,a,hy,hg⟩
    refine ⟨installScaled (decode scale) (decode ∘ nums) y a,fun q hq => ?_⟩
    obtain ⟨g,hm,hq⟩ := List.mem_flatMap.mp hq
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp hq
      exact block_complete decode zero scale nums hz y a hy x q hx
    · obtain rfl : q = scaledMain enc g := by simpa using hq
      have h := hg g hm
      rcases g with ⟨i,j,k⟩ | ⟨i,j,k⟩ | ⟨i,c⟩
      · simpa [scaledMain,Gate.add,Gate.Holds,installScaled,scaledId,Nat.unpair_pair,
          scaledGateHolds] using h
      · simpa [scaledMain,Gate.mul,Gate.Holds,installScaled,scaledId,Nat.unpair_pair,
          scaledGateHolds] using h
      · simpa [scaledMain,Gate.const,Gate.Holds,installScaled,scaledId,Nat.unpair_pair,
          scaledGateHolds] using h



section EffectiveScaled

variable {κ δ : Type*} [Primcodable κ] [Primcodable δ]

theorem pr_scaledId (tag k : ℕ) : Primrec (fun x => scaledId x tag k) :=
  Primrec₂.natPair.comp Primrec.id (Primrec.const (Nat.pair tag k))

theorem pr_gateConst {X : Type*} [Primcodable X] {i : X → ℕ} {c : X → δ}
    (hi : Primrec i) (hc : Primrec c) : Primrec (fun x => Gate.const (i x) (c x)) :=
  Primrec.sumInr.comp (Primrec.sumInr.comp (hi.pair hc))

theorem pr_gateAdd {X : Type*} [Primcodable X] {i j k : X → ℕ}
    (hi : Primrec i) (hj : Primrec j) (hk : Primrec k) :
    Primrec (fun x => Gate.add (κ := δ) (i x) (j x) (k x)) :=
  Primrec.sumInl.comp (hi.pair (hj.pair hk))

theorem pr_gateMul {X : Type*} [Primcodable X] {i j k : X → ℕ}
    (hi : Primrec i) (hj : Primrec j) (hk : Primrec k) :
    Primrec (fun x => Gate.mul (κ := δ) (i x) (j x) (k x)) :=
  Primrec.sumInr.comp (Primrec.sumInl.comp (hi.pair (hj.pair hk)))

theorem pr_flatMap_const {X T Y : Type*} [Primcodable X] [Primcodable Y]
    (l : List T) (f : T → X → List Y) (hf : ∀ t, Primrec (f t)) :
    Primrec (fun x => l.flatMap (fun t => f t x)) := by
  induction l with
  | nil => exact Primrec.const []
  | cons t l ih => exact Primrec.list_append.comp (hf t) ih

theorem pr_sumElim {L R T : Type*} [Primcodable L] [Primcodable R] [Primcodable T]
    {f : L → T} {g : R → T} (hf : Primrec f) (hg : Primrec g) :
    Primrec (Sum.elim f g) :=
  (Primrec.sumCasesOn Primrec.id (hf.comp₂ Primrec₂.right)
    (hg.comp₂ Primrec₂.right)).of_eq (fun a => by cases a <;> rfl)

theorem primrec_compileScaledGates {n : ℕ} (zero scale : δ) (nums : Fin n → δ)
    (enc : κ → δ) (henc : Primrec enc) :
    Primrec (compileScaledGates zero scale nums enc) := by
  have hb : Primrec (scaledBlock zero scale nums) := by
    unfold scaledBlock
    apply Primrec.list_append.comp
    · exact Primrec.list_cons.comp (pr_gateConst (pr_scaledId 2 0) (Primrec.const scale))
        (Primrec.list_cons.comp (pr_gateConst (pr_scaledId 3 0) (Primrec.const zero))
          (Primrec.list_cons.comp (pr_gateMul (pr_scaledId 2 0) (pr_scaledId 0 0) (pr_scaledId 1 0))
            (Primrec.list_cons.comp (pr_gateAdd (pr_scaledId 3 n) (pr_scaledId 3 0)
              (pr_scaledId 0 0)) (Primrec.const []))))
    · apply pr_flatMap_const
      intro j
      exact Primrec.list_cons.comp (pr_gateConst (pr_scaledId 5 j) (Primrec.const (nums j)))
        (Primrec.list_cons.comp (pr_gateMul (pr_scaledId 4 j) (pr_scaledId 5 j) (pr_scaledId 6 j))
          (Primrec.list_cons.comp (pr_gateAdd (pr_scaledId 3 j) (pr_scaledId 6 j)
            (pr_scaledId 3 (j.val+1))) (Primrec.const [])))
  have hr : Primrec (scaledRegisters (κ := κ)) := by
    have h3 : Primrec (fun x : ℕ × ℕ × ℕ => [x.1,x.2.1,x.2.2]) :=
      Primrec.list_cons.comp Primrec.fst
        (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.list_cons.comp (Primrec.snd.comp Primrec.snd) (Primrec.const [])))
    have h1 : Primrec (fun x : ℕ × κ => [x.1]) :=
      Primrec.list_cons.comp Primrec.fst (Primrec.const [])
    exact (pr_sumElim h3 (pr_sumElim h3 h1)).of_eq (fun g => by
      rcases g with ⟨i,j,k⟩ | ⟨i,j,k⟩ | ⟨i,c⟩ <;> rfl)
  have hm : Primrec (scaledMain enc) := by
    have ha : Primrec (fun x : ℕ × ℕ × ℕ =>
        Gate.add (κ := δ) (scaledId x.1 0 0) (scaledId x.2.1 0 0) (scaledId x.2.2 0 0)) :=
      pr_gateAdd ((pr_scaledId 0 0).comp Primrec.fst)
        ((pr_scaledId 0 0).comp (Primrec.fst.comp Primrec.snd))
        ((pr_scaledId 0 0).comp (Primrec.snd.comp Primrec.snd))
    have hm' : Primrec (fun x : ℕ × ℕ × ℕ =>
        Gate.mul (κ := δ) (scaledId x.1 0 0) (scaledId x.2.1 0 0) (scaledId x.2.2 1 0)) :=
      pr_gateMul ((pr_scaledId 0 0).comp Primrec.fst)
        ((pr_scaledId 0 0).comp (Primrec.fst.comp Primrec.snd))
        ((pr_scaledId 1 0).comp (Primrec.snd.comp Primrec.snd))
    have hc : Primrec (fun x : ℕ × κ => Gate.const (scaledId x.1 0 0) (enc x.2)) :=
      pr_gateConst ((pr_scaledId 0 0).comp Primrec.fst) (henc.comp Primrec.snd)
    exact (pr_sumElim ha (pr_sumElim hm' hc)).of_eq (fun g => by
      rcases g with ⟨i,j,k⟩ | ⟨i,j,k⟩ | ⟨i,c⟩ <;> rfl)
  apply Primrec.list_flatMap Primrec.id
  exact (Primrec.list_append.comp (Primrec.list_flatMap hr (hb.comp₂ Primrec₂.right))
    (Primrec.list_cons.comp hm (Primrec.const []))).comp₂ Primrec₂.right

end EffectiveScaled


end ManinBilinear




