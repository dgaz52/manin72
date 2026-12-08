module

public import Mathproof.Manin72Arithmetic
public import Mathproof.ManinKPEllipticFixed

@[expose] public section

/-!
# Manin 7.2, lane 2: Poonen's set is field-Diophantine and lies in the base field

For a Weierstrass curve `W` over `K`, an extension `L/K` and `N : ℕ`,
`poonenSet W L N = { t(N•R₁) / t(N•R₂) : t(N•R₁), t(N•R₂) ≠ 0 }` with `t(x,y) = x/y`, `t(0) = 0`.

* `ManinKP.poonenSet_subset_range`: if `N • (W⁄L).Point ⊆ image of (W⁄K).Point`, then
  `poonenSet W L N ⊆ range (algebraMap K L)`.
* `ManinKP.fractionSystem_poonenSet`: for `L` a number field, `FractionSystem (poonenSet W L N)`
  (no hypothesis on `N`, any Weierstrass curve).

Method: a small calculus `IsDioph` of field-Diophantine predicates (closed under `∧`, `∨`, `∃`,
`=`, `≠`), points encoded as flagged triples `(e,x,y)`, the group law as a five-case polynomial
relation with a slope witness, and `n • P` by a chain of `n` additions (induction on `n`).
-/

namespace ManinKP

open MvPolynomial

section FieldDioph

variable {L : Type} [Field L]

/-- A function of finitely many field variables given by a polynomial. -/
def IsPolyFn {ι : Type} (f : (ι → L) → L) : Prop :=
  ∃ p : MvPolynomial ι L, ∀ v, f v = eval v p

/-- A predicate on tuples of field elements defined by finitely many polynomial
equations with finitely many existential witnesses in the field. -/
def IsDioph {ι : Type} (A : (ι → L) → Prop) : Prop :=
  ∃ (m n : Type) (_ : Finite m) (_ : Finite n) (P : m → MvPolynomial (ι ⊕ n) L),
    ∀ v, A v ↔ ∃ u : n → L, ∀ i, eval (Sum.elim v u) (P i) = 0

variable {ι : Type}

theorem isPolyFn_const (c : L) : IsPolyFn (fun _ : ι → L => c) :=
  ⟨C c, fun v => by simp⟩

theorem isPolyFn_proj (i : ι) : IsPolyFn (fun v : ι → L => v i) :=
  ⟨X i, fun v => by simp⟩

theorem isPolyFn_add {f g : (ι → L) → L} (hf : IsPolyFn f) (hg : IsPolyFn g) :
    IsPolyFn (fun v => f v + g v) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p + q, fun v => by simp [hp, hq]⟩

theorem isPolyFn_sub {f g : (ι → L) → L} (hf : IsPolyFn f) (hg : IsPolyFn g) :
    IsPolyFn (fun v => f v - g v) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p - q, fun v => by simp [hp, hq]⟩

theorem isPolyFn_mul {f g : (ι → L) → L} (hf : IsPolyFn f) (hg : IsPolyFn g) :
    IsPolyFn (fun v => f v * g v) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p * q, fun v => by simp [hp, hq]⟩

theorem isPolyFn_neg {f : (ι → L) → L} (hf : IsPolyFn f) :
    IsPolyFn (fun v => - f v) := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨-p, fun v => by simp [hp]⟩

theorem isPolyFn_pow {f : (ι → L) → L} (hf : IsPolyFn f) (k : ℕ) :
    IsPolyFn (fun v => f v ^ k) := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨p ^ k, fun v => by simp [hp]⟩

theorem isPolyFn_lift {κ : Type} {f : (ι → L) → L} (hf : IsPolyFn f) :
    IsPolyFn (fun v : ι ⊕ κ → L => f (fun i => v (Sum.inl i))) := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨rename Sum.inl p, fun v => by show f _ = _; rw [hp, eval_rename]; rfl⟩

theorem isDioph_congr {A B : (ι → L) → Prop} (h : ∀ v, A v ↔ B v) (hA : IsDioph A) :
    IsDioph B := by
  obtain ⟨m, n, hm, hn, P, hP⟩ := hA
  exact ⟨m, n, hm, hn, P, fun v => (h v).symm.trans (hP v)⟩

theorem isDioph_eq {f g : (ι → L) → L} (hf : IsPolyFn f) (hg : IsPolyFn g) :
    IsDioph (fun v => f v = g v) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  refine ⟨Unit, Empty, inferInstance, inferInstance, fun _ => rename Sum.inl (p - q),
    fun v => ?_⟩
  simp only [eval_rename, Sum.elim_comp_inl, map_sub, sub_eq_zero, hp, hq]
  simp

theorem isDioph_and {A B : (ι → L) → Prop} (hA : IsDioph A) (hB : IsDioph B) :
    IsDioph (fun v => A v ∧ B v) := by
  obtain ⟨m₁, n₁, _, _, P₁, h₁⟩ := hA
  obtain ⟨m₂, n₂, _, _, P₂, h₂⟩ := hB
  refine ⟨m₁ ⊕ m₂, n₁ ⊕ n₂, inferInstance, inferInstance,
    Sum.elim (fun i => rename (Sum.map id Sum.inl) (P₁ i))
      (fun i => rename (Sum.map id Sum.inr) (P₂ i)), fun v => ?_⟩
  simp only [h₁, h₂, Sum.forall, Sum.elim_inl, Sum.elim_inr, eval_rename, Sum.elim_comp_map,
    Function.comp_id]
  constructor
  · rintro ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩
    exact ⟨Sum.elim u₁ u₂, by simpa using hu₁, by simpa using hu₂⟩
  · rintro ⟨u, hu₁, hu₂⟩
    exact ⟨⟨_, hu₁⟩, ⟨_, hu₂⟩⟩

theorem isDioph_or {A B : (ι → L) → Prop} (hA : IsDioph A) (hB : IsDioph B) :
    IsDioph (fun v => A v ∨ B v) := by
  classical
  obtain ⟨m₁, n₁, _, _, P₁, h₁⟩ := hA
  obtain ⟨m₂, n₂, _, _, P₂, h₂⟩ := hB
  refine ⟨m₁ × m₂, n₁ ⊕ n₂, inferInstance, inferInstance,
    fun ij => rename (Sum.map id Sum.inl) (P₁ ij.1) *
      rename (Sum.map id Sum.inr) (P₂ ij.2), fun v => ?_⟩
  simp only [h₁, h₂, Prod.forall, map_mul, eval_rename, Sum.elim_comp_map,
    Function.comp_id]
  constructor
  · rintro (⟨u₁, hu₁⟩ | ⟨u₂, hu₂⟩)
    · exact ⟨Sum.elim u₁ 0, fun i j => by simp [hu₁ i]⟩
    · exact ⟨Sum.elim 0 u₂, fun i j => by simp [hu₂ j]⟩
  · rintro ⟨u, hu⟩
    by_cases hA' : ∀ i, eval (Sum.elim v (u ∘ Sum.inl)) (P₁ i) = 0
    · exact Or.inl ⟨_, hA'⟩
    · push_neg at hA'
      obtain ⟨i, hi⟩ := hA'
      exact Or.inr ⟨u ∘ Sum.inr, fun j => (mul_eq_zero.mp (hu i j)).resolve_left hi⟩

theorem isDioph_exists {κ : Type} [Finite κ] {B : (ι ⊕ κ → L) → Prop} (h : IsDioph B) :
    IsDioph (fun v : ι → L => ∃ w : κ → L, B (Sum.elim v w)) := by
  obtain ⟨m, n, _, _, P, hP⟩ := h
  refine ⟨m, κ ⊕ n, inferInstance, inferInstance,
    fun i => rename (Equiv.sumAssoc ι κ n) (P i), fun v => ?_⟩
  have key : ∀ u : κ ⊕ n → L, Sum.elim v u ∘ (Equiv.sumAssoc ι κ n) =
      Sum.elim (Sum.elim v (u ∘ Sum.inl)) (u ∘ Sum.inr) := by
    intro u
    funext x
    rcases x with (x | x) | x <;> rfl
  simp only [hP, eval_rename, key]
  constructor
  · rintro ⟨w, u, hu⟩
    exact ⟨Sum.elim w u, by simpa using hu⟩
  · rintro ⟨u, hu⟩
    exact ⟨u ∘ Sum.inl, u ∘ Sum.inr, hu⟩

theorem isDioph_exists1 {A : (ι → L) → L → Prop}
    (h : IsDioph (fun v : ι ⊕ Unit → L => A (fun i => v (Sum.inl i)) (v (Sum.inr ())))) :
    IsDioph (fun v => ∃ ℓ, A v ℓ) := by
  refine isDioph_congr (fun v => ?_) (isDioph_exists h)
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w (), hw⟩
  · rintro ⟨ℓ, hℓ⟩
    exact ⟨fun _ => ℓ, hℓ⟩

theorem isDioph_ne {f g : (ι → L) → L} (hf : IsPolyFn f) (hg : IsPolyFn g) :
    IsDioph (fun v => f v ≠ g v) := by
  refine isDioph_congr (A := fun v => ∃ z, (f v - g v) * z = 1) (fun v => ?_)
    (isDioph_exists1 (isDioph_eq (isPolyFn_mul (isPolyFn_sub (isPolyFn_lift hf)
      (isPolyFn_lift hg)) (isPolyFn_proj _)) (isPolyFn_const 1)))
  constructor
  · rintro ⟨z, hz⟩ h
    simp [h] at hz
  · intro h
    exact ⟨(f v - g v)⁻¹, mul_inv_cancel₀ (sub_ne_zero.2 h)⟩

end FieldDioph

macro "poly_fn" : tactic => `(tactic| repeat' (first
  | assumption
  | exact isPolyFn_const _
  | exact isPolyFn_proj _
  | apply isPolyFn_add
  | apply isPolyFn_sub
  | apply isPolyFn_mul
  | apply isPolyFn_neg
  | apply isPolyFn_pow
  | apply isPolyFn_lift
  | (beta_reduce; apply isPolyFn_lift)))

macro "dioph" : tactic => `(tactic| repeat' (first
  | apply isDioph_and
  | apply isDioph_or
  | apply isDioph_exists1
  | apply isDioph_ne
  | apply isDioph_eq
  | assumption
  | exact isPolyFn_const _
  | exact isPolyFn_proj _
  | apply isPolyFn_add
  | apply isPolyFn_sub
  | apply isPolyFn_mul
  | apply isPolyFn_neg
  | apply isPolyFn_pow
  | apply isPolyFn_lift
  | (beta_reduce; apply isPolyFn_lift)))

example : IsDioph (fun v : Fin 3 → ℚ => (v 0 = 0 ∧ v 1 ≠ v 2) ∨ ∃ ℓ, ℓ * v 0 = v 1 ^ 2 + 3) := by
  dioph

end ManinKP
namespace ManinKP

open WeierstrassCurve.Affine
open scoped WeierstrassCurve.Affine

section EllipticCodes

variable {L : Type} [Field L] [DecidableEq L] (E : WeierstrassCurve.Affine L)

variable {ι : Type}

theorem isPolyFn_negY {f g : (ι → L) → L} (hf : IsPolyFn f) (hg : IsPolyFn g) :
    IsPolyFn (fun v => E.negY (f v) (g v)) := by
  simp only [negY]
  poly_fn

theorem isPolyFn_addX {f g h : (ι → L) → L} (hf : IsPolyFn f) (hg : IsPolyFn g)
    (hh : IsPolyFn h) : IsPolyFn (fun v => E.addX (f v) (g v) (h v)) := by
  simp only [addX]
  poly_fn

theorem isPolyFn_addY {f g h k : (ι → L) → L} (hf : IsPolyFn f) (hg : IsPolyFn g)
    (hh : IsPolyFn h) (hk : IsPolyFn k) :
    IsPolyFn (fun v => E.addY (f v) (g v) (h v) (k v)) := by
  simp only [addY, negAddY, addX, negY]
  poly_fn

/-- `(e, x, y)` encodes the point: `(0,0,0)` for the identity, `(1,x,y)` for an affine point. -/
def IsEnc : E.Point → L → L → L → Prop
  | .zero, e, x, y => e = 0 ∧ x = 0 ∧ y = 0
  | .some x' y' _, e, x, y => e = 1 ∧ x = x' ∧ y = y'

@[simp] theorem isEnc_zero (e x y : L) : IsEnc E 0 e x y ↔ e = 0 ∧ x = 0 ∧ y = 0 := Iff.rfl

@[simp] theorem isEnc_zero' (e x y : L) : IsEnc E .zero e x y ↔ e = 0 ∧ x = 0 ∧ y = 0 :=
  Iff.rfl

@[simp] theorem isEnc_some {x' y' : L} (h : E.Nonsingular x' y') (e x y : L) :
    IsEnc E (.some x' y' h) e x y ↔ e = 1 ∧ x = x' ∧ y = y' := Iff.rfl

theorem exists_isEnc (P : E.Point) : ∃ e x y, IsEnc E P e x y := by
  cases P with
  | zero => exact ⟨0, 0, 0, rfl, rfl, rfl⟩
  | some x y h => exact ⟨1, x, y, rfl, rfl, rfl⟩

theorem isEnc_unique {P Q : E.Point} {e x y : L} (hP : IsEnc E P e x y) (hQ : IsEnc E Q e x y) :
    P = Q := by
  cases P with
  | zero =>
    cases Q with
    | zero => rfl
    | some x' y' h' =>
      exact absurd (hP.1.symm.trans hQ.1) zero_ne_one
  | some x y h =>
    cases Q with
    | zero =>
      exact absurd (hQ.1.symm.trans hP.1) zero_ne_one
    | some x' y' h' =>
      simp only [isEnc_some] at hP hQ
      obtain ⟨-, rfl, rfl⟩ := hP
      obtain ⟨-, h1, h2⟩ := hQ
      subst h1 h2
      rfl

/-- Valid codes. -/
def ValidCode (e x y : L) : Prop :=
  (e = 0 ∧ x = 0 ∧ y = 0) ∨
    (e = 1 ∧ (y ^ 2 + E.a₁ * x * y + E.a₃ * y - (x ^ 3 + E.a₂ * x ^ 2 + E.a₄ * x + E.a₆) = 0 ∧
      (E.a₁ * y - (3 * x ^ 2 + 2 * E.a₂ * x + E.a₄) ≠ 0 ∨ 2 * y + E.a₁ * x + E.a₃ ≠ 0)))

theorem validCode_iff (e x y : L) : ValidCode E e x y ↔ ∃ P, IsEnc E P e x y := by
  constructor
  · rintro (h | ⟨rfl, h⟩)
    · exact ⟨0, h⟩
    · rw [← equation_iff', ← nonsingular_iff'] at h
      exact ⟨.some x y h, by simp⟩
  · rintro ⟨P, hP⟩
    cases P with
    | zero => exact Or.inl hP
    | some x' y' h =>
      obtain ⟨rfl, rfl, rfl⟩ := hP
      refine Or.inr ⟨rfl, ?_⟩
      rw [← equation_iff', ← nonsingular_iff']
      exact h

/-- The addition relation on codes. -/
def AddCode (e₁ x₁ y₁ e₂ x₂ y₂ e₃ x₃ y₃ : L) : Prop :=
  (e₁ = 0 ∧ e₃ = e₂ ∧ x₃ = x₂ ∧ y₃ = y₂) ∨
  (e₁ = 1 ∧ e₂ = 0 ∧ e₃ = 1 ∧ x₃ = x₁ ∧ y₃ = y₁) ∨
  (e₁ = 1 ∧ e₂ = 1 ∧ x₁ = x₂ ∧ y₁ = E.negY x₂ y₂ ∧ e₃ = 0 ∧ x₃ = 0 ∧ y₃ = 0) ∨
  (e₁ = 1 ∧ e₂ = 1 ∧ x₁ ≠ x₂ ∧ ∃ ℓ, ℓ * (x₁ - x₂) = y₁ - y₂ ∧
    e₃ = 1 ∧ x₃ = E.addX x₁ x₂ ℓ ∧ y₃ = E.addY x₁ x₂ y₁ ℓ) ∨
  (e₁ = 1 ∧ e₂ = 1 ∧ x₁ = x₂ ∧ y₁ ≠ E.negY x₂ y₂ ∧ ∃ ℓ, ℓ * (y₁ - E.negY x₁ y₁) =
      3 * x₁ ^ 2 + 2 * E.a₂ * x₁ + E.a₄ - E.a₁ * y₁ ∧
    e₃ = 1 ∧ x₃ = E.addX x₁ x₂ ℓ ∧ y₃ = E.addY x₁ x₂ y₁ ℓ)

theorem addCode_iff {P₁ P₂ : E.Point} {e₁ x₁ y₁ e₂ x₂ y₂ : L}
    (h₁ : IsEnc E P₁ e₁ x₁ y₁) (h₂ : IsEnc E P₂ e₂ x₂ y₂) (e₃ x₃ y₃ : L) :
    AddCode E e₁ x₁ y₁ e₂ x₂ y₂ e₃ x₃ y₃ ↔ IsEnc E (P₁ + P₂) e₃ x₃ y₃ := by
  cases P₁ with
  | zero =>
    obtain ⟨rfl, rfl, rfl⟩ := h₁
    rw [show (Point.zero : E.Point) = 0 from rfl, zero_add]
    cases P₂ with
    | zero =>
      obtain ⟨rfl, rfl, rfl⟩ := h₂
      simp [AddCode]
    | some x y h =>
      obtain ⟨rfl, rfl, rfl⟩ := h₂
      simp [AddCode]
  | some a b ha =>
    obtain ⟨rfl, h1, h2⟩ := h₁
    subst x₁ y₁
    cases P₂ with
    | zero =>
      obtain ⟨rfl, rfl, rfl⟩ := h₂
      rw [show (Point.zero : E.Point) = 0 from rfl, add_zero]
      simp [AddCode]
    | some c d hc =>
      obtain ⟨rfl, h1, h2⟩ := h₂
      subst x₂ y₂
      by_cases hxy : a = c ∧ b = E.negY c d
      · rw [Point.add_of_Y_eq hxy.1 hxy.2]
        simp only [AddCode, isEnc_zero, hxy.1, hxy.2, ne_eq, not_true_eq_false, false_and,
          and_false, false_or, or_false, true_and, one_ne_zero, zero_ne_one]
      · rw [Point.add_some hxy, isEnc_some]
        by_cases hx : a = c
        · subst hx
          have hy : b ≠ E.negY a d := fun h => hxy ⟨rfl, h⟩
          have hbd : b = d := Y_eq_of_Y_ne ha.1 hc.1 rfl hy
          have hden : b - E.negY a b ≠ 0 := by
            rw [sub_ne_zero]; rwa [hbd] at hy ⊢
          simp only [AddCode, hy, ne_eq, not_true_eq_false, not_false_eq_true, false_and,
            and_false, false_or, true_and, one_ne_zero, zero_ne_one]
          rw [slope_of_Y_ne rfl hy]
          constructor
          · rintro ⟨ℓ, hℓ, h3⟩
            have : ℓ = (3 * a ^ 2 + 2 * E.a₂ * a + E.a₄ - E.a₁ * b) / (b - E.negY a b) := by
              rw [eq_div_iff hden]; exact hℓ
            subst this
            exact h3
          · intro h3
            exact ⟨_, div_mul_cancel₀ _ hden, h3⟩
        · have hsub : a - c ≠ 0 := sub_ne_zero.2 hx
          simp only [AddCode, hx, ne_eq, not_false_eq_true, false_and, and_false, false_or,
            true_and, one_ne_zero, zero_ne_one, or_false]
          rw [slope_of_X_ne hx]
          constructor
          · rintro ⟨ℓ, hℓ, h3⟩
            have : ℓ = (b - d) / (a - c) := by
              rw [eq_div_iff hsub]; exact hℓ
            subst this
            exact h3
          · intro h3
            exact ⟨_, div_mul_cancel₀ _ hsub, h3⟩

/-- `MulCode n c d`: `c` encodes a point whose `n`-th multiple is encoded by `d`. -/
def MulCode (n : ℕ) (c₁ c₂ c₃ d₁ d₂ d₃ : L) : Prop :=
  ∃ P : E.Point, IsEnc E P c₁ c₂ c₃ ∧ IsEnc E (n • P) d₁ d₂ d₃

theorem mulCode_zero (c₁ c₂ c₃ d₁ d₂ d₃ : L) :
    MulCode E 0 c₁ c₂ c₃ d₁ d₂ d₃ ↔ ValidCode E c₁ c₂ c₃ ∧ (d₁ = 0 ∧ d₂ = 0 ∧ d₃ = 0) := by
  simp only [MulCode, zero_nsmul, isEnc_zero, validCode_iff]
  constructor
  · rintro ⟨P, h1, h2⟩
    exact ⟨⟨P, h1⟩, h2⟩
  · rintro ⟨⟨P, h1⟩, h2⟩
    exact ⟨P, h1, h2⟩

theorem mulCode_succ (n : ℕ) (c₁ c₂ c₃ d₁ d₂ d₃ : L) :
    MulCode E (n + 1) c₁ c₂ c₃ d₁ d₂ d₃ ↔ ∃ e₁ e₂ e₃,
      MulCode E n c₁ c₂ c₃ e₁ e₂ e₃ ∧ AddCode E e₁ e₂ e₃ c₁ c₂ c₃ d₁ d₂ d₃ := by
  constructor
  · rintro ⟨P, hc, hd⟩
    obtain ⟨e₁, e₂, e₃, he⟩ := exists_isEnc E (n • P)
    refine ⟨e₁, e₂, e₃, ⟨P, hc, he⟩, (addCode_iff E he hc _ _ _).2 ?_⟩
    rwa [← succ_nsmul]
  · rintro ⟨e₁, e₂, e₃, ⟨P, hc, he⟩, hadd⟩
    refine ⟨P, hc, ?_⟩
    rw [succ_nsmul]
    exact (addCode_iff E he hc _ _ _).1 hadd

macro "dioph_ell" : tactic => `(tactic| repeat' (first
  | apply isDioph_and
  | apply isDioph_or
  | apply isDioph_exists1
  | apply isDioph_ne
  | apply isDioph_eq
  | assumption
  | exact isPolyFn_const _
  | exact isPolyFn_proj _
  | apply isPolyFn_addY
  | apply isPolyFn_addX
  | apply isPolyFn_negY
  | apply isPolyFn_add
  | apply isPolyFn_sub
  | apply isPolyFn_mul
  | apply isPolyFn_neg
  | apply isPolyFn_pow
  | apply isPolyFn_lift
  | (beta_reduce; apply isPolyFn_lift)))

theorem isDioph_validCode {f₁ f₂ f₃ : (ι → L) → L} (h₁ : IsPolyFn f₁) (h₂ : IsPolyFn f₂)
    (h₃ : IsPolyFn f₃) : IsDioph (fun v => ValidCode E (f₁ v) (f₂ v) (f₃ v)) := by
  unfold ValidCode
  dioph_ell

theorem isDioph_addCode {f : Fin 9 → (ι → L) → L} (hf : ∀ i, IsPolyFn (f i)) :
    IsDioph (fun v => AddCode E (f 0 v) (f 1 v) (f 2 v) (f 3 v) (f 4 v) (f 5 v)
      (f 6 v) (f 7 v) (f 8 v)) := by
  have := hf 0; have := hf 1; have := hf 2; have := hf 3; have := hf 4; have := hf 5
  have := hf 6; have := hf 7; have := hf 8
  unfold AddCode
  dioph_ell

end EllipticCodes

end ManinKP
namespace ManinKP

open WeierstrassCurve.Affine
open scoped WeierstrassCurve.Affine

/-- The formal parameter `t = x / y` of an affine point, with `t 0 = 0`. -/
def ellipticT {F : Type*} [Field F] {W : WeierstrassCurve.Affine F} : W.Point → F
  | .zero => 0
  | .some x y _ => x / y

/-- Poonen's set: quotients of formal parameters of `N`-th multiples of
points over `L` of the base-changed curve. -/
def poonenSet {K : Type*} [Field K] (W : WeierstrassCurve.Affine K) (L : Type*) [Field L]
    [Algebra K L] [DecidableEq L] (N : ℕ) : Set L :=
  { s | ∃ R₁ R₂ : (W⁄L).Point, ellipticT (N • R₁) ≠ 0 ∧ ellipticT (N • R₂) ≠ 0 ∧
      s = ellipticT (N • R₁) / ellipticT (N • R₂) }

theorem ellipticT_baseChange {K L : Type*} [Field K] [Field L] [Algebra K L]
    [DecidableEq K] [DecidableEq L]
    (W : WeierstrassCurve.Affine K) (P : (W⁄K).Point) :
    ellipticT (Point.baseChange (W' := W) K L P) = algebraMap K L (ellipticT P) := by
  cases P with
  | zero => exact (map_zero (algebraMap K L)).symm
  | some x y h => exact (map_div₀ (algebraMap K L) x y).symm

theorem poonenSet_subset_range {K L : Type*} [Field K] [Field L] [Algebra K L]
    [DecidableEq K] [DecidableEq L]
    (W : WeierstrassCurve.Affine K) (N : ℕ)
    (hN : ∀ R : (W⁄L).Point, ∃ P : (W⁄K).Point, N • R = Point.baseChange (W' := W) K L P) :
    poonenSet W L N ⊆ Set.range (algebraMap K L) := by
  rintro s ⟨R₁, R₂, -, -, rfl⟩
  obtain ⟨P₁, hP₁⟩ := hN R₁
  obtain ⟨P₂, hP₂⟩ := hN R₂
  exact ⟨ellipticT P₁ / ellipticT P₂, by
    rw [map_div₀, hP₁, hP₂, ellipticT_baseChange, ellipticT_baseChange]⟩

end ManinKP
namespace ManinKP

open MvPolynomial WeierstrassCurve.Affine
open scoped NumberField WeierstrassCurve.Affine

section MulCodes

variable {L : Type} [Field L] [DecidableEq L] (E : WeierstrassCurve.Affine L)

theorem isEnc_one {P : E.Point} {x y : L} (h : IsEnc E P 1 x y) :
    ∃ hP : E.Nonsingular x y, P = .some x y hP := by
  cases P with
  | zero => exact absurd h.1.symm zero_ne_one
  | some x' y' h' =>
    obtain ⟨-, rfl, rfl⟩ := h
    exact ⟨h', rfl⟩

theorem isDioph_addCode' {ι : Type} {f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ f₉ : (ι → L) → L}
    (h₁ : IsPolyFn f₁) (h₂ : IsPolyFn f₂) (h₃ : IsPolyFn f₃) (h₄ : IsPolyFn f₄)
    (h₅ : IsPolyFn f₅) (h₆ : IsPolyFn f₆) (h₇ : IsPolyFn f₇) (h₈ : IsPolyFn f₈)
    (h₉ : IsPolyFn f₉) :
    IsDioph (fun v => AddCode E (f₁ v) (f₂ v) (f₃ v) (f₄ v) (f₅ v) (f₆ v)
      (f₇ v) (f₈ v) (f₉ v)) := by
  unfold AddCode
  dioph_ell

theorem isDioph_mulCode (n : ℕ) : ∀ {ι : Type} {c₁ c₂ c₃ d₁ d₂ d₃ : (ι → L) → L},
    IsPolyFn c₁ → IsPolyFn c₂ → IsPolyFn c₃ → IsPolyFn d₁ → IsPolyFn d₂ → IsPolyFn d₃ →
    IsDioph (fun v => MulCode E n (c₁ v) (c₂ v) (c₃ v) (d₁ v) (d₂ v) (d₃ v)) := by
  induction n with
  | zero =>
    intro ι c₁ c₂ c₃ d₁ d₂ d₃ h₁ h₂ h₃ h₄ h₅ h₆
    refine isDioph_congr (fun v => (mulCode_zero E _ _ _ _ _ _).symm) ?_
    exact isDioph_and (isDioph_validCode E h₁ h₂ h₃) (by dioph_ell)
  | succ n ih =>
    intro ι c₁ c₂ c₃ d₁ d₂ d₃ h₁ h₂ h₃ h₄ h₅ h₆
    refine isDioph_congr (fun v => (mulCode_succ E n _ _ _ _ _ _).symm) ?_
    apply isDioph_exists1
    apply isDioph_exists1
    apply isDioph_exists1
    have l : ∀ {f : (ι → L) → L}, IsPolyFn f →
        IsPolyFn (fun v : ((ι ⊕ Unit) ⊕ Unit) ⊕ Unit → L =>
          f (fun i => v (Sum.inl (Sum.inl (Sum.inl i))))) :=
      fun hf => isPolyFn_lift (isPolyFn_lift (isPolyFn_lift hf))
    apply isDioph_and
    · exact ih (l h₁) (l h₂) (l h₃) (by poly_fn) (by poly_fn) (by poly_fn)
    · exact isDioph_addCode' E (by poly_fn) (by poly_fn) (by poly_fn) (l h₁) (l h₂) (l h₃)
        (l h₄) (l h₅) (l h₆)

end MulCodes

section PoonenFraction

theorem mem_poonenSet_iff {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L]
    (W : WeierstrassCurve.Affine K) (N : ℕ) (s : L) :
    s ∈ poonenSet W L N ↔ ∃ x₁ y₁ x₂ y₂ : L, x₁ ≠ 0 ∧ y₁ ≠ 0 ∧ x₂ ≠ 0 ∧ y₂ ≠ 0 ∧
      s * (x₂ * y₁) = x₁ * y₂ ∧
      (∃ c₁ c₂ c₃, MulCode (W⁄L) N c₁ c₂ c₃ 1 x₁ y₁) ∧
      (∃ c₁ c₂ c₃, MulCode (W⁄L) N c₁ c₂ c₃ 1 x₂ y₂) := by
  constructor
  · rintro ⟨R₁, R₂, h₁, h₂, rfl⟩
    obtain ⟨c₁, c₂, c₃, hc⟩ := exists_isEnc (W⁄L) R₁
    obtain ⟨c₄, c₅, c₆, hc'⟩ := exists_isEnc (W⁄L) R₂
    generalize hQ₁ : N • R₁ = Q₁ at h₁ ⊢
    generalize hQ₂ : N • R₂ = Q₂ at h₂ ⊢
    cases Q₁ with
    | zero => exact absurd rfl h₁
    | some x₁ y₁ hp₁ =>
      cases Q₂ with
      | zero => exact absurd rfl h₂
      | some x₂ y₂ hp₂ =>
        change x₁ / y₁ ≠ 0 at h₁
        change x₂ / y₂ ≠ 0 at h₂
        obtain ⟨hx₁, hy₁⟩ := div_ne_zero_iff.mp h₁
        obtain ⟨hx₂, hy₂⟩ := div_ne_zero_iff.mp h₂
        refine ⟨x₁, y₁, x₂, y₂, hx₁, hy₁, hx₂, hy₂, ?_, ⟨c₁, c₂, c₃, R₁, hc, ?_⟩,
          ⟨c₄, c₅, c₆, R₂, hc', ?_⟩⟩
        · change x₁ / y₁ / (x₂ / y₂) * (x₂ * y₁) = x₁ * y₂
          field_simp
        · rw [hQ₁]; simp
        · rw [hQ₂]; simp
  · rintro ⟨x₁, y₁, x₂, y₂, hx₁, hy₁, hx₂, hy₂, hs, ⟨c₁, c₂, c₃, R₁, -, hR₁⟩,
      ⟨c₄, c₅, c₆, R₂, -, hR₂⟩⟩
    obtain ⟨hp₁, e₁⟩ := isEnc_one (W⁄L) hR₁
    obtain ⟨hp₂, e₂⟩ := isEnc_one (W⁄L) hR₂
    refine ⟨R₁, R₂, ?_, ?_, ?_⟩
    · rw [e₁]; exact div_ne_zero hx₁ hy₁
    · rw [e₂]; exact div_ne_zero hx₂ hy₂
    · rw [e₁, e₂]
      change s = x₁ / y₁ / (x₂ / y₂)
      field_simp
      linear_combination hs

theorem isDioph_poonenSet {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L]
    (W : WeierstrassCurve.Affine K) (N : ℕ) :
    IsDioph (fun v : Unit → L => v () ∈ poonenSet W L N) := by
  refine isDioph_congr (fun v => (mem_poonenSet_iff W N (v ())).symm) ?_
  repeat' (first
    | apply isDioph_and
    | apply isDioph_exists1
    | apply isDioph_ne
    | apply isDioph_eq
    | apply isDioph_mulCode
    | exact isPolyFn_const _
    | exact isPolyFn_proj _
    | apply isPolyFn_mul)

end PoonenFraction

end ManinKP
namespace ManinKP

open MvPolynomial
open scoped NumberField BigOperators

section FractionPolynomial

variable {R L σ : Type*} [CommRing R] [IsDomain R] [Field L]
  [Algebra R L] [IsFractionRing R L]

/-- A field polynomial evaluated at fractions has a polynomial numerator and
denominator over the original domain. The denominator is nonzero everywhere
on the simultaneous nonzero-denominator locus. -/
theorem polynomial_fractionPresentation (p : MvPolynomial σ L) :
    ∃ N D : MvPolynomial (σ ⊕ σ) R,
      ∀ (b d : σ → R), (∀ j, d j ≠ 0) →
        algebraMap R L (eval (Sum.elim b d) D) ≠ 0 ∧
          eval (fun j => algebraMap R L (b j) / algebraMap R L (d j)) p =
            algebraMap R L (eval (Sum.elim b d) N) /
              algebraMap R L (eval (Sum.elim b d) D) := by
  classical
  have hn (a : R) (h : a ≠ 0) : algebraMap R L a ≠ 0 :=
    fun hz => h ((IsFractionRing.injective R L) (by simpa using hz))
  induction p using MvPolynomial.induction_on with
  | C c =>
    obtain ⟨x, y, hy, hc⟩ := IsFractionRing.div_surjective R c
    refine ⟨C x, C y, fun _ _ _ => ⟨?_, ?_⟩⟩
    · simpa only [eval_C] using
        (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := L) hy)
    · simpa only [eval_C] using hc.symm
  | add p q ihp ihq =>
    obtain ⟨N, D, hND⟩ := ihp
    obtain ⟨M, E, hME⟩ := ihq
    refine ⟨N * E + D * M, D * E, fun b d hd => ?_⟩
    obtain ⟨hD, hp⟩ := hND b d hd
    obtain ⟨hE, hq⟩ := hME b d hd
    simp only [map_add, map_mul]
    exact ⟨mul_ne_zero hD hE, (congrArg₂ (· + ·) hp hq).trans (div_add_div _ _ hD hE)⟩
  | mul_X p j ih =>
    obtain ⟨N, D, hND⟩ := ih
    refine ⟨N * X (.inl j), D * X (.inr j), fun b d hd => ?_⟩
    obtain ⟨hD, hp⟩ := hND b d hd
    simp only [map_mul, eval_X, Sum.elim_inl, Sum.elim_inr]
    exact ⟨mul_ne_zero hD (hn _ (hd j)), by rw [hp, div_mul_div_comm]⟩

end FractionPolynomial

/-- Any subset of the number field defined by finitely many polynomial equations
with existential witnesses in the field has a finite polynomial definition on
its pairs of integral representatives. -/
theorem fractionSystem_of_fieldPolynomialSystem
    {L : Type} [Field L] [NumberField L] {S : Set L}
    {m n : Type} [Finite m] [Finite n] (P : m → MvPolynomial (Unit ⊕ n) L)
    (hP : ∀ s : L, s ∈ S ↔
      ∃ u : n → L, ∀ i, eval (Sum.elim (fun _ => s) u) (P i) = 0) :
    FractionSystem S := by
  classical
  let : Fintype n := Fintype.ofFinite n
  choose N D h using fun i => polynomial_fractionPresentation (R := 𝓞 L) (P i)
  let W := (n ⊕ n) ⊕ Bool
  let V := Fin 2 ⊕ W
  let key : (Unit ⊕ n) ⊕ (Unit ⊕ n) → V
    | .inl (.inl _) => .inl 0
    | .inr (.inl _) => .inl 1
    | .inl (.inr j) => .inr (.inl (.inl j))
    | .inr (.inr j) => .inr (.inl (.inr j))
  let Z : MvPolynomial V (𝓞 L) :=
    X (.inl 1) * ∏ j : n, X (.inr (.inl (.inr j)))
  let x : MvPolynomial V (𝓞 L) := X (.inr (.inr false))
  let y : MvPolynomial V (𝓞 L) := X (.inr (.inr true))
  let Q : m ⊕ Unit → MvPolynomial V (𝓞 L) :=
    Sum.elim (fun i => rename key (N i)) (fun _ => (2*x-1)*(3*x-1) - y*Z)
  refine ⟨m ⊕ Unit, W, inferInstance, inferInstance, Q, ?_⟩
  intro b d
  let ν (u : W → 𝓞 L) : V → 𝓞 L := Sum.elim ![b,d] u
  let numerator (u : W → 𝓞 L) : Unit ⊕ n → 𝓞 L :=
    Sum.elim (fun _ => b) (fun j => u (.inl (.inl j)))
  let denominator (u : W → 𝓞 L) : Unit ⊕ n → 𝓞 L :=
    Sum.elim (fun _ => d) (fun j => u (.inl (.inr j)))
  have hv (u : W → 𝓞 L) :
      ν u ∘ key = Sum.elim (numerator u) (denominator u) := by
    ext k
    rcases k with (k | k) | (k | k) <;> rfl
  have hDen (u : W → 𝓞 L) :
      (∀ j, denominator u j ≠ 0) ↔ eval (ν u) Z ≠ 0 := by
    simp only [Z, map_mul, map_prod, eval_X]
    simp only [ν, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_one,
      Matrix.cons_val_zero, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies]
    constructor
    · intro hd
      exact ⟨hd (.inl ()), fun j => hd (.inr j)⟩
    · rintro ⟨hd, hu⟩ (j | j)
      · exact hd
      · exact hu j
  have hEq (u : W → 𝓞 L) (du : ∀ j, denominator u j ≠ 0) (i : m) :
      eval (ν u) (Q (.inl i)) = 0 ↔
        eval (fun j => algebraMap (𝓞 L) L (numerator u j) /
          algebraMap (𝓞 L) L (denominator u j)) (P i) = 0 := by
    change eval (ν u) (rename key (N i)) = 0 ↔ _
    rw [eval_rename, hv, (h i (numerator u) (denominator u) du).2,
      div_eq_zero_iff]
    have hne := (h i (numerator u) (denominator u) du).1
    simp [hne]
  constructor
  · rintro ⟨hd, hmem⟩
    obtain ⟨s, hs⟩ := (hP _).mp hmem
    choose c e he hce using fun j => IsFractionRing.div_surjective (𝓞 L) (s j)
    have hn j : e j ≠ 0 := nonZeroDivisors.ne_zero (he j)
    obtain ⟨a, a', ha⟩ := (numberRing_ne_zero_iff_guard L (d * ∏ j, e j)).mp
      (mul_ne_zero hd (Finset.prod_ne_zero_iff.mpr (fun j _ => hn j)))
    let u : W → 𝓞 L := Sum.elim (Sum.elim c e) (fun j => if j then a' else a)
    have du : ∀ j, denominator u j ≠ 0 := by
      rintro (j | j)
      · exact hd
      · exact hn j
    refine ⟨u, ?_⟩
    rintro (i | i)
    · apply (hEq u du i).mpr
      have ha : (fun j => algebraMap (𝓞 L) L (numerator u j) /
            algebraMap (𝓞 L) L (denominator u j)) =
          Sum.elim (fun _ => (b : L) / (d : L)) s := by
        funext j
        rcases j with (j | j)
        · rfl
        · exact hce j
      rw [ha]
      exact hs i
    · simpa [Q, x, y, Z, ν, u, sub_eq_zero] using ha
  · rintro ⟨u, hu⟩
    have hQ : (2 * u (.inr false) - 1) * (3 * u (.inr false) - 1) =
        u (.inr true) * eval (ν u) Z := by
      simpa [Q, x, y, ν, sub_eq_zero] using hu (.inr ())
    have du := (hDen u).mpr
      ((numberRing_ne_zero_iff_guard L _).mpr ⟨_, _, hQ⟩)
    refine ⟨du (.inl ()), (hP _).mpr ⟨fun j =>
      algebraMap (𝓞 L) L (numerator u (.inr j)) /
        algebraMap (𝓞 L) L (denominator u (.inr j)), fun i => ?_⟩⟩
    have ha : Sum.elim (fun _ => (b : L) / (d : L))
          (fun j => algebraMap (𝓞 L) L (numerator u (.inr j)) /
            algebraMap (𝓞 L) L (denominator u (.inr j))) =
        (fun j => algebraMap (𝓞 L) L (numerator u j) /
          algebraMap (𝓞 L) L (denominator u j)) := by
      funext j
      rcases j with (j | j) <;> rfl
    rw [ha]
    exact (hEq u du i).mp (hu (.inl i))

/-- A field-Diophantine subset of a number field is a `FractionSystem`. -/
theorem fractionSystem_of_isDioph {L : Type} [Field L] [NumberField L] {S : Set L}
    (h : IsDioph (fun v : Unit → L => v () ∈ S)) : FractionSystem S := by
  obtain ⟨m, n, _, _, P, hP⟩ := h
  exact fractionSystem_of_fieldPolynomialSystem P (fun s => hP (fun _ => s))

/-- Lane 2 main result: Poonen's set is a `FractionSystem`. -/
theorem fractionSystem_poonenSet {K L : Type} [Field K] [Field L] [NumberField L]
    [Algebra K L] [DecidableEq L] (W : WeierstrassCurve.Affine K) (N : ℕ) :
    FractionSystem (poonenSet W L N) :=
  fractionSystem_of_isDioph (isDioph_poonenSet W N)

end ManinKP

