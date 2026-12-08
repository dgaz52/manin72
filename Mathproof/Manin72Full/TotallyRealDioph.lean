module

public import Mathproof.ManinKPAnalytic

@[expose] public section

/-!
# Multivariable finite polynomial systems (lane 1 helper)

`DiophPred P` says that the predicate `P` on assignments `α → R` is cut out by finitely many
polynomial equations with finitely many existentially quantified witnesses. This is the
multivariable form of `ManinKP.SystemDiophantine`; closure under conjunction, finite
existential projection and polynomial equations lets one compile an explicit existential
predicate into the tree's unary `SystemDiophantine` syntax.
-/

namespace Manin72Full.Dioph

open MvPolynomial

variable {R : Type} [CommRing R]

/-- A function of an assignment given by a fixed polynomial. -/
def IsPolyFun {α : Type} (f : (α → R) → R) : Prop :=
  ∃ p : MvPolynomial α R, ∀ v, f v = eval v p

/-- Finite polynomial systems with finitely many witnesses, in several free variables. -/
def DiophPred {α : Type} (P : (α → R) → Prop) : Prop :=
  ∃ (m n : Type) (_ : Finite m) (_ : Finite n) (p : m → MvPolynomial (α ⊕ n) R),
    ∀ v, P v ↔ ∃ w : n → R, ∀ j, eval (Sum.elim v w) (p j) = 0

namespace IsPolyFun

variable {α : Type} {f g : (α → R) → R}

theorem const (c : R) : IsPolyFun (fun _ : α → R => c) := ⟨C c, fun v => by simp⟩

theorem var (i : α) : IsPolyFun (fun v : α → R => v i) := ⟨X i, fun v => by simp⟩

theorem add (hf : IsPolyFun f) (hg : IsPolyFun g) : IsPolyFun (fun v => f v + g v) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p + q, fun v => by simp [hp, hq]⟩

theorem sub (hf : IsPolyFun f) (hg : IsPolyFun g) : IsPolyFun (fun v => f v - g v) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p - q, fun v => by simp [hp, hq]⟩

theorem mul (hf : IsPolyFun f) (hg : IsPolyFun g) : IsPolyFun (fun v => f v * g v) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p * q, fun v => by simp [hp, hq]⟩

theorem neg (hf : IsPolyFun f) : IsPolyFun (fun v => -f v) := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨-p, fun v => by simp [hp]⟩

theorem pow (hf : IsPolyFun f) (k : ℕ) : IsPolyFun (fun v => f v ^ k) := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨p ^ k, fun v => by simp [hp]⟩

theorem comp_inl {β : Type} (hf : IsPolyFun f) :
    IsPolyFun (fun v : (α ⊕ β) → R => f (v ∘ Sum.inl)) := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨rename Sum.inl p, fun v => by rw [eval_rename]; exact hp _⟩

end IsPolyFun

namespace DiophPred

variable {α : Type} {P Q : (α → R) → Prop}

theorem congr (h : ∀ v, P v ↔ Q v) (hP : DiophPred P) : DiophPred Q := by
  obtain ⟨m, n, hm, hn, p, hp⟩ := hP
  exact ⟨m, n, hm, hn, p, fun v => (h v).symm.trans (hp v)⟩

theorem eq_zero {f : (α → R) → R} (hf : IsPolyFun f) : DiophPred (fun v => f v = 0) := by
  obtain ⟨p, hp⟩ := hf
  refine ⟨Unit, Empty, inferInstance, inferInstance, fun _ => rename Sum.inl p, fun v => ?_⟩
  constructor
  · intro h
    refine ⟨fun e => e.elim, fun _ => ?_⟩
    rw [eval_rename, Sum.elim_comp_inl, ← hp, h]
  · rintro ⟨w, hw⟩
    have := hw ()
    rwa [eval_rename, Sum.elim_comp_inl, ← hp] at this

theorem eq {f g : (α → R) → R} (hf : IsPolyFun f) (hg : IsPolyFun g) :
    DiophPred (fun v => f v = g v) :=
  congr (fun v => sub_eq_zero) (eq_zero (hf.sub hg))

theorem and (hP : DiophPred P) (hQ : DiophPred Q) : DiophPred (fun v => P v ∧ Q v) := by
  classical
  obtain ⟨m₁, n₁, hm₁, hn₁, p₁, hp₁⟩ := hP
  obtain ⟨m₂, n₂, hm₂, hn₂, p₂, hp₂⟩ := hQ
  refine ⟨m₁ ⊕ m₂, n₁ ⊕ n₂, inferInstance, inferInstance,
    Sum.elim (fun j => rename (Sum.map id Sum.inl) (p₁ j))
      (fun j => rename (Sum.map id Sum.inr) (p₂ j)), fun v => ?_⟩
  have e₁ (w : n₁ ⊕ n₂ → R) :
      Sum.elim v w ∘ Sum.map id Sum.inl = Sum.elim v (w ∘ Sum.inl) := by
    funext a; cases a <;> rfl
  have e₂ (w : n₁ ⊕ n₂ → R) :
      Sum.elim v w ∘ Sum.map id Sum.inr = Sum.elim v (w ∘ Sum.inr) := by
    funext a; cases a <;> rfl
  show (P v ∧ Q v) ↔ _
  rw [hp₁, hp₂]
  constructor
  · rintro ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩
    refine ⟨Sum.elim w₁ w₂, ?_⟩
    rintro (j | j)
    · simp only [Sum.elim_inl, eval_rename, e₁, Sum.elim_comp_inl]
      exact hw₁ j
    · simp only [Sum.elim_inr, eval_rename, e₂, Sum.elim_comp_inr]
      exact hw₂ j
  · rintro ⟨w, hw⟩
    refine ⟨⟨w ∘ Sum.inl, fun j => ?_⟩, ⟨w ∘ Sum.inr, fun j => ?_⟩⟩
    · have := hw (Sum.inl j)
      simpa only [Sum.elim_inl, eval_rename, e₁] using this
    · have := hw (Sum.inr j)
      simpa only [Sum.elim_inr, eval_rename, e₂] using this

theorem exists_ {β : Type} [Finite β] {P : ((α ⊕ β) → R) → Prop} (hP : DiophPred P) :
    DiophPred (fun v : α → R => ∃ u : β → R, P (Sum.elim v u)) := by
  obtain ⟨m, n, hm, hn, p, hp⟩ := hP
  refine ⟨m, β ⊕ n, hm, inferInstance,
    fun j => rename (Equiv.sumAssoc α β n) (p j), fun v => ?_⟩
  have e (w : β ⊕ n → R) :
      Sum.elim v w ∘ (Equiv.sumAssoc α β n) =
        Sum.elim (Sum.elim v (w ∘ Sum.inl)) (w ∘ Sum.inr) := by
    funext a
    rcases a with (a | b) | c <;> rfl
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨w, hw⟩ := (hp _).mp hu
    refine ⟨Sum.elim u w, fun j => ?_⟩
    rw [eval_rename, e]
    exact hw j
  · rintro ⟨w, hw⟩
    refine ⟨w ∘ Sum.inl, (hp _).mpr ⟨w ∘ Sum.inr, fun j => ?_⟩⟩
    have := hw j
    rwa [eval_rename, e] at this

/-- Substituting a polynomial expression into a unary system. -/
theorem of_unary {Ψ : R → Prop} (hΨ : DiophPred (fun v : Unit → R => Ψ (v ())))
    {g : (α → R) → R} (hg : IsPolyFun g) : DiophPred (fun v => Ψ (g v)) := by
  obtain ⟨m, n, hm, hn, p, hp⟩ := hΨ
  obtain ⟨G, hG⟩ := hg
  let s : Unit ⊕ n → MvPolynomial (α ⊕ n) R :=
    Sum.elim (fun _ => rename Sum.inl G) (fun k => X (Sum.inr k))
  refine ⟨m, n, hm, hn, fun j => bind₁ s (p j), fun v => ?_⟩
  have e (w : n → R) (j : m) : eval (Sum.elim v w) (bind₁ s (p j)) =
      eval (Sum.elim (fun _ => g v) w) (p j) := by
    rw [show eval (Sum.elim v w) (bind₁ s (p j)) =
        eval (fun i => eval (Sum.elim v w) (s i)) (p j) from eval₂Hom_bind₁ _ _ _ _]
    have hfun : (fun i => eval (Sum.elim v w) (s i)) = Sum.elim (fun _ => g v) w := by
      funext i
      rcases i with _ | k
      · simp only [s, Sum.elim_inl, eval_rename, Sum.elim_comp_inl, ← hG]
      · simp [s]
    rw [hfun]
  simp only [e]
  exact hp (fun _ => g v)

/-- The always-true predicate. -/
theorem true_ : DiophPred (fun _ : α → R => True) :=
  congr (fun _ => iff_of_true rfl trivial) (eq_zero (IsPolyFun.const (0 : R)))

/-- A unary multivariable system is a system in the tree's syntax. -/
theorem toSystem {P : (Unit → R) → Prop} (hP : DiophPred P) :
    ManinKP.SystemDiophantine.{0,0} {x : R | P (fun _ => x)} := by
  obtain ⟨m, n, hm, hn, p, hp⟩ := hP
  exact ⟨m, n, hm, hn, p, fun x => hp _⟩

end DiophPred

end Manin72Full.Dioph

