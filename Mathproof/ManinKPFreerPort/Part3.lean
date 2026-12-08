/-
Adapted from Cameron Freer, Hilbert10 v2.3.0, revision
082fc231a330aa44958d7f6ecf384c8971263d84.
https://github.com/cameronfreer/hilbert10

Apache-2.0. Original module notices are retained below.
The dependency closure is combined into one source. A search lemma uses
the current spelling of Nat.mem_rfind, and one private lemma was renamed
to distinguish it from an identically named lemma in another module.
Part 3 of 3 (the combined source exceeded the 10,000-line file limit).
-/
module

public import Mathlib.Computability.Reduce
public import Mathlib.Computability.RE
public import Mathlib.Data.List.Basic
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Data.PFun
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Computability.PartrecCode
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.NumberTheory.Dioph
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.Data.List.GetD
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Computability.Primrec.List
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Computability.Primrec.Basic
public import Mathlib.Computability.Partrec
public import Mathlib.Tactic.Push
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.NumberTheory.SumFourSquares
public import Mathlib.Computability.Halting
public import Mathproof.ManinKPFreerPort.Part1
public import Mathproof.ManinKPFreerPort.Part2

@[expose] public section


/- Source: Hilbert10.Internal.SelectorMask, Hilbert10 v2.3.0, Apache-2.0. -/
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/

/-!
# Selector packing: global identities read blockwise

The packing algebra the selector encoding is built on, and the answer to the question #49 was
opened to decide. `Aggregation` is a bounded conjunction over block indices, bundled with a guard
mask and a program-length bound; the question was whether it can instead be expressed by finitely
many global identities. It can, and the lemmas here are why.

Originally a time-boxed probe under `Spike/`. It moved out when the general theorem came to
depend on it: `SelectorRegs`, `SelectorRegsGlobal` and `SelectorRegsDioph` are the load-bearing
chain, while the fixed-program and one-register developments stay under `Spike/` as the evidence
that decided the route.

## The distinction that decides it

A condition on a packed number is acceptable if the equivalence

> global identity between numbers  ⟺  the same identity in every block

is a **theorem proved by induction on the block index**, and unacceptable if it is a
*Diophantine condition* that itself needs representing. The circularity trap in
`Spike/Sequences.lean` is the second kind: coding partial products and requiring
`p (i + 1) = p i * h i` reproduces the bounded conjunction one level down.

Every primitive below is of the first kind. That is the content of the probe: `fieldsCode` is
linear, so sums, scalar multiples and pointwise-bounded differences of packed numbers are
blockwise for free; equality of two in-range packings is blockwise by base uniqueness; and a
submask condition is blockwise by peeling one block at a time.

## The intended encoding

Per *register lane*, not per configuration: `Xpc, X₀, …, X_k`, each packing `n + 1` values.

**All lanes use the same outer base as the packed run**, `B = 2 ^ (w * (k + 1) + 1)`. This is
deliberately wasteful — a lane block spends `w * (k + 1) + 1` bits carrying a `w`-bit value —
and it is what keeps the connection to #47's `R` a single global identity,

```
R = Xpc + 2 ^ w * X₀ + 2 ^ (2 * w) * X₁ + ⋯
```

blockwise, since a configuration code is below `2 ^ (w * (k + 1))` and so below `B`. Lanes at
their own tight base `2 ^ (w + 1)` would have forced a second packed-run development alongside
#47 and #48; at base `B` those two are reused unchanged.

The data mask for a lane is `M = (2 ^ w - 1) * geom B (n + 1)`: one `w`-bit field per block,
guard bits clear.

For a fixed program of `m` instructions, selectors `S₀, …, S_{m-1}` pack `n` bits, and each
`dec` selector splits as `S⁺ₚ + S⁰ₚ`. The conditions are then, all global:

* `IsBinarySubmask Sₚ (geom B n)` — each selector is one bit per block;
* `∑ₚ Sₚ = geom B n` — exactly one instruction runs per step, carry-free because
  `P.length < 2 ^ w` is part of `Aggregation`'s bundle;
* `Xpc % Bⁿ = ∑ₚ p · Sₚ` — the selector agrees with the program counter;
* `Xpc / B = ∑ₚ targetₚ · Sₚ^branch` — the jump;
* `X_r / B + ∑_{dec r} S⁺ₚ = X_r % Bⁿ + ∑_{inc r} Sₚ` — the register update, subtraction-free;
* for each instruction, the bound on the target it *selects*:
  `Sₚ = 0 ∨ jₚ < 2 ^ w` for an `inc`, and `S⁺ₚ = 0 ∨ jposₚ < 2 ^ w`,
  `S⁰ₚ = 0 ∨ jzeroₚ < 2 ^ w` for a `dec`;
* for each `dec` instruction `p` reading register `r`:
  `S⁰ₚ + S⁺ₚ = Sₚ`, both submasked by `geom B n`;
  `IsBinarySubmask (S⁰ₚ · (2 ^ w - 1)) (M % Bⁿ - X_r % Bⁿ)` — the zero branch;
  `X_r % Bⁿ = X''ₚ + S⁺ₚ` **together with** `IsBinarySubmask X''ₚ (M % Bⁿ)` — the positive
  branch.

That last mask is load-bearing, not decoration. Without it the equation is unsound blockwise,
because the addition may carry: at `B = 8`, `X = 8`, `S⁺ = 1`, `X'' = 7` satisfies `X = X'' + S⁺`
while block `0` of `X` is zero and block `0` of `S⁺` is one. Bounding each block of `X''` below
`2 ^ w` rules the carry out.

The selected-target bounds are load-bearing for the same reason, one level up.
`P.length < 2 ^ w` bounds instruction *indices*, but a `Program` may carry jump targets far
larger than either `P.length` or `2 ^ w`, and `targetₚ · Sₚ` is blockwise only while
`targetₚ < B`. Without them a large target carries between selector blocks and the jump equation
can be satisfied spuriously. They are stated per branch, and as disjunctions, because
`EncodedStep` bounds only the target it selects: requiring every target in the program to fit
would be strictly stronger, and wrong, since an unreachable branch need not fit. Because a
target is a *constant*, the bounded universal `∀ i < n, sₚ,ᵢ = 1 → jₚ < 2 ^ w` collapses to the
disjunction `Sₚ = 0 ∨ jₚ < 2 ^ w`, which is one `ExpDioph.or`.

Several instructions may read the same register: give each `dec` its own `S⁰ₚ` and `S⁺ₚ`, and the
global selector partition puts their conditions on disjoint blocks.

## Status

The primitives are proved. The **acceptance slice** is **not built**, and until it is, the
encoding above is an argument rather than a theorem. This file discharges nothing of
`Aggregation`.

The slice must exercise four cases: `n = 0`; an increment; both branches of a decrement; and an
*unselected* branch whose target exceeds `2 ^ w`, confirming that the encoding does not
accidentally demand that every target fit. A second decrement reading the same register belongs
in a separate regression rather than the minimal slice.
-/

namespace Hilbert10

namespace RegisterMachine

variable {W : ℕ}

/-! ### Blockwise arithmetic

`fieldsCode` is a `∑ᵢ fᵢ · Bⁱ`, so it is linear. That is why sums and scalar multiples of
packed numbers need no hypotheses at all: the bounds enter only when *recovering* the blocks. -/

theorem fieldsCode_add (W : ℕ) : ∀ {n : ℕ} (a c : Fin n → ℕ),
    fieldsCode W a + fieldsCode W c = fieldsCode W fun i => a i + c i
  | 0, _, _ => rfl
  | n + 1, a, c => by
    rw [fieldsCode_succ, fieldsCode_succ, fieldsCode_succ,
      show ((fun i => a i + c i) ∘ Fin.succ) = (fun i => (a ∘ Fin.succ) i + (c ∘ Fin.succ) i) from
        rfl,
      ← fieldsCode_add W (a ∘ Fin.succ) (c ∘ Fin.succ)]
    ring

theorem fieldsCode_smul (W m : ℕ) : ∀ {n : ℕ} (a : Fin n → ℕ),
    m * fieldsCode W a = fieldsCode W fun i => m * a i
  | 0, _ => by simp [fieldsCode]
  | n + 1, a => by
    rw [fieldsCode_succ, fieldsCode_succ,
      show ((fun i => m * a i) ∘ Fin.succ) = (fun i => m * (a ∘ Fin.succ) i) from rfl,
      ← fieldsCode_smul W m (a ∘ Fin.succ)]
    ring

/-- Base-`2 ^ W` uniqueness, in packing form. -/
theorem fieldsCode_injective {n : ℕ} {a c : Fin n → ℕ} (ha : ∀ i, a i < 2 ^ W)
    (hc : ∀ i, c i < 2 ^ W) (h : fieldsCode W a = fieldsCode W c) : a = c := by
  funext i
  rw [← field_fieldsCode ha i, ← field_fieldsCode hc i, h]

/-- **The primitive the probe turns on.** A single equation between packed numbers *is* the
family of equations between their blocks, provided nothing overflows a block. Proved by
induction; nothing here is a Diophantine condition. -/
theorem fieldsCode_add_eq_iff {n : ℕ} {a c d : Fin n → ℕ} (h : ∀ i, a i + c i < 2 ^ W)
    (hd : ∀ i, d i < 2 ^ W) :
    fieldsCode W a + fieldsCode W c = fieldsCode W d ↔ ∀ i, a i + c i = d i := by
  rw [fieldsCode_add]
  constructor
  · intro heq i
    exact congrFun (fieldsCode_injective h hd heq) i
  · intro heq
    exact congrArg _ (funext heq)

/-- The same for a sum of scalar multiples, which is the shape of the selector conditions
`Xpc % Bⁿ = ∑ₚ p · Sₚ` and the jump equation. -/
theorem fieldsCode_smul_add_eq_iff {n m₁ m₂ : ℕ} {a c d : Fin n → ℕ}
    (h : ∀ i, m₁ * a i + m₂ * c i < 2 ^ W) (hd : ∀ i, d i < 2 ^ W) :
    m₁ * fieldsCode W a + m₂ * fieldsCode W c = fieldsCode W d ↔
      ∀ i, m₁ * a i + m₂ * c i = d i := by
  rw [fieldsCode_smul, fieldsCode_smul]
  exact fieldsCode_add_eq_iff h hd

/-! ### Finite sums of lanes

Every selector condition is a sum over the program's instructions, so the two-term lemmas are
not enough. `Finset` induction lifts them. -/

theorem fieldsCode_sum {ι : Type} (W : ℕ) {n : ℕ} (s : Finset ι) (g : ι → Fin n → ℕ) :
    ∑ p ∈ s, fieldsCode W (g p) = fieldsCode W fun i => ∑ p ∈ s, g p i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert p s hp ih =>
    rw [Finset.sum_insert hp, ih, fieldsCode_add]
    exact congrArg _ (funext fun i => (Finset.sum_insert (f := fun q => g q i) hp).symm)

/-- Three scaled packings added, which is the shape every selector equation takes. -/
theorem fieldsCode_three (W : ℕ) {n : ℕ} (a b c : ℕ) (f g h : Fin n → ℕ) :
    a * fieldsCode W f + b * fieldsCode W g + c * fieldsCode W h
      = fieldsCode W fun i => a * f i + b * g i + c * h i := by
  rw [fieldsCode_smul, fieldsCode_smul, fieldsCode_smul, fieldsCode_add, fieldsCode_add]

theorem fieldsCode_sum_smul {ι : Type} (W : ℕ) {n : ℕ} (s : Finset ι)
    (m : ι → ℕ) (g : ι → Fin n → ℕ) :
    ∑ p ∈ s, m p * fieldsCode W (g p) = fieldsCode W fun i => ∑ p ∈ s, m p * g p i := by
  rw [← fieldsCode_sum]
  exact Finset.sum_congr rfl fun p _ => fieldsCode_smul W (m p) (g p)

/-- The selector-condition shape: one global equation between a scaled sum of lanes and a lane
is the family of its block equations. -/
theorem fieldsCode_sum_smul_eq_iff {ι : Type} {W n : ℕ} {s : Finset ι}
    {m : ι → ℕ} {g : ι → Fin n → ℕ} {d : Fin n → ℕ}
    (h : ∀ i, ∑ p ∈ s, m p * g p i < 2 ^ W) (hd : ∀ i, d i < 2 ^ W) :
    ∑ p ∈ s, m p * fieldsCode W (g p) = fieldsCode W d ↔ ∀ i, ∑ p ∈ s, m p * g p i = d i := by
  rw [fieldsCode_sum_smul]
  constructor
  · intro heq i
    exact congrFun (fieldsCode_injective h hd heq) i
  · intro heq
    exact congrArg _ (funext heq)

/-- **Only selected scalars have to fit.** A scaled sum of selectors is blockwise exactly when
every selector that is used *somewhere* carries a scalar below the block bound; a selector that
is identically zero imposes nothing at all.

This is the mechanism behind the disjunctions `Sₚ = 0 ∨ targetₚ < 2 ^ w` in the condition list.
It is what stops an oversized target on an unreachable branch from being required to fit, and it
is why the bound must be stated per branch rather than over the whole program. -/
theorem fieldsCode_selected_smul_eq_iff {ι : Type} {W n : ℕ} {s : Finset ι} {m : ι → ℕ}
    {sel : ι → Fin n → ℕ} {d : Fin n → ℕ}
    (hone : ∀ i, ∑ p ∈ s, sel p i = 1)
    (hfit : ∀ p ∈ s, (∀ i, sel p i = 0) ∨ m p < 2 ^ W)
    (hd : ∀ i, d i < 2 ^ W) :
    ∑ p ∈ s, m p * fieldsCode W (sel p) = fieldsCode W d ↔
      ∀ i, ∑ p ∈ s, m p * sel p i = d i := by
  classical
  refine fieldsCode_sum_smul_eq_iff (fun i => ?_) hd
  -- exactly one selector is `1` at block `i`, so the block value is that selector's scalar
  obtain ⟨p₀, hp₀s, hp₀⟩ : ∃ p ∈ s, sel p i ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_and, ne_eq, not_not] at hcon
    have h1 := hone i
    rw [Finset.sum_congr rfl fun p hp => hcon p hp] at h1
    simp at h1
  have hle : sel p₀ i ≤ ∑ p ∈ s, sel p i :=
    Finset.single_le_sum (f := fun p => sel p i) (fun _ _ => Nat.zero_le _) hp₀s
  rw [hone i] at hle
  have hp₀one : sel p₀ i = 1 := by omega
  have hsplit : sel p₀ i + ∑ p ∈ s.erase p₀, sel p i = 1 :=
    (Finset.add_sum_erase s (fun p => sel p i) hp₀s).trans (hone i)
  have hzero : ∑ p ∈ s.erase p₀, sel p i = 0 := by omega
  have herase : ∑ p ∈ s.erase p₀, m p * sel p i = 0 :=
    Finset.sum_eq_zero fun p hp => by rw [Finset.sum_eq_zero_iff.mp hzero p hp, mul_zero]
  have hval : ∑ p ∈ s, m p * sel p i = m p₀ := by
    rw [← Finset.add_sum_erase s (fun p => m p * sel p i) hp₀s, herase, hp₀one, mul_one]
    omega
  rw [hval]
  rcases hfit p₀ hp₀s with h | h
  · exact absurd (h i) hp₀
  · exact h

/-! ### Lane masks

A lane's blocks hold `w`-bit values inside `w * (k + 1) + 1`-bit blocks, so the lane data mask is
*narrower* than `BlockPacking`'s `guardMask` and is not an instance of it. These two lemmas are
the ones the globalisation step demands: the mask is a constant packing, and it characterises
both the range and the per-block bound. -/

theorem fieldsCode_const (W v : ℕ) : ∀ {t : ℕ},
    fieldsCode W (fun _ : Fin t => v) = v * geom (2 ^ W) t
  | 0 => by simp [fieldsCode, geom]
  | t + 1 => by
    rw [fieldsCode_succ,
      show ((fun _ : Fin (t + 1) => v) ∘ Fin.succ) = fun _ : Fin t => v from rfl,
      fieldsCode_const W v, geom_succ]
    ring

/-- **The lane mask says exactly what it should.** Being a submask of `(2 ^ v - 1)` repeated in
every block is being below `(2 ^ W) ^ t` with every block below `2 ^ v`. Mirrors
`isBinarySubmask_guardMask_iff`, which is the same statement at `v = W - 1`. -/
theorem isBinarySubmask_constMask_iff {W v : ℕ} (hv : v ≤ W) : ∀ {t X : ℕ},
    Nat.IsBinarySubmask X ((2 ^ v - 1) * geom (2 ^ W) t) ↔
      X < (2 ^ W) ^ t ∧ ∀ i < t, configField W X i < 2 ^ v := by
  intro t
  induction t with
  | zero =>
    intro X
    simp only [geom, Finset.range_zero, Finset.sum_empty, mul_zero, pow_zero, Nat.lt_one_iff,
      Nat.isBinarySubmask_zero_iff]
    exact ⟨fun h => ⟨h, by omega⟩, fun h => h.1⟩
  | succ t ih =>
    intro X
    have hlow : 2 ^ v - 1 < 2 ^ W := by
      have h1 : (2 : ℕ) ^ v ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hv
      have h2 : 0 < (2 : ℕ) ^ v := Nat.two_pow_pos v
      omega
    have hB : 0 < (2 : ℕ) ^ W := Nat.two_pow_pos W
    rw [geom_succ, Nat.mul_add, mul_one,
      show (2 ^ v - 1) * (2 ^ W * geom (2 ^ W) t) = 2 ^ W * ((2 ^ v - 1) * geom (2 ^ W) t) by ring,
      Nat.isBinarySubmask_add_mul_two_pow_iff hlow,
      Nat.isBinarySubmask_two_pow_sub_one_iff, ih]
    constructor
    · rintro ⟨hmod, hlt, hblk⟩
      refine ⟨?_, fun i hi => ?_⟩
      · rw [pow_succ]
        exact (Nat.div_lt_iff_lt_mul hB).mp hlt
      · cases i with
        | zero => rwa [configField_zero]
        | succ i => rw [configField_succ]; exact hblk i (by omega)
    · rintro ⟨hlt, hblk⟩
      refine ⟨by have := hblk 0 (by omega); rwa [configField_zero] at this, ?_,
        fun i hi => ?_⟩
      · refine (Nat.div_lt_iff_lt_mul hB).mpr ?_
        rwa [← pow_succ]
      · have := hblk (i + 1) (by omega)
        rwa [configField_succ] at this

/-- **Normalising a packed witness.** Every masked number is the packing of its own fields, with
each field bounded. This is the first move in every soundness argument: apply it once per
witness, and afterwards work only with `Fin t` functions. -/
theorem packed_eq_fieldsCode {W v t X : ℕ} (hv : v ≤ W)
    (h : Nat.IsBinarySubmask X ((2 ^ v - 1) * geom (2 ^ W) t)) :
    X = fieldsCode W (fun i : Fin t => configField W X i) ∧
      ∀ i : Fin t, configField W X i < 2 ^ v := by
  obtain ⟨hlt, hblk⟩ := (isBinarySubmask_constMask_iff hv).mp h
  exact ⟨(fieldsCode_configField hlt).symm, fun i => hblk i i.isLt⟩

/-! ### The lane decomposition

Why lanes are packed at the *outer* base `B` rather than at their own tight base: the packed run
of #47 is then a scaled sum of the lanes, one global identity, and #47 and #48 are reused
unchanged. -/

theorem fieldsCode_eq_sum (W : ℕ) : ∀ {n : ℕ} (f : Fin n → ℕ),
    fieldsCode W f = ∑ i : Fin n, (2 ^ W) ^ (i : ℕ) * f i := by
  intro n
  induction n with
  | zero => simp [fieldsCode]
  | succ n ih =>
    intro f
    rw [fieldsCode_succ, ih (f ∘ Fin.succ), Fin.sum_univ_succ, Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, Function.comp_apply]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring

/-- **`R` is the scaled sum of its lanes.** The identity that lets the selector encoding talk
about registers separately while #47's packed run stays exactly as it is. -/
theorem fieldsCode_configCode_eq_lanes {k : ℕ} (w : ℕ) {n : ℕ} (cs : Fin n → Config k) :
    fieldsCode (w * (k + 1) + 1) (fun i => configCode w (cs i))
      = ∑ j : Fin (k + 1), (2 ^ w) ^ (j : ℕ) *
          fieldsCode (w * (k + 1) + 1)
            (fun i => (@Fin.cons k (fun _ => ℕ) (cs i).pc (cs i).regs) j) := by
  rw [fieldsCode_sum_smul]
  exact congrArg _ (funext fun i => fieldsCode_eq_sum w _)

/-! ### Truncation

`X % Bⁿ` drops the last block: it is what restricts a lane of `n + 1` values to the `n` steps
that have a successor. -/

theorem fieldsCode_snoc (W : ℕ) : ∀ {n : ℕ} (f : Fin (n + 1) → ℕ),
    fieldsCode W f = fieldsCode W (Fin.init f) + (2 ^ W) ^ n * f (Fin.last n) := by
  intro n
  induction n with
  | zero =>
    intro f
    rw [fieldsCode_succ]
    simp [fieldsCode]
  | succ n ih =>
    intro f
    have h2 : ((Fin.init f) ∘ Fin.succ) = Fin.init (f ∘ Fin.succ) := by
      funext i
      exact congrArg f (Fin.ext (by simp))
    have h3 : (f ∘ Fin.succ) (Fin.last n) = f (Fin.last (n + 1)) :=
      congrArg f (Fin.ext (by simp))
    rw [fieldsCode_succ, fieldsCode_succ W n (Fin.init f), h2, ih (f ∘ Fin.succ), h3,
      show (Fin.init f) 0 = f 0 from congrArg f (Fin.ext (by simp))]
    ring

theorem fieldsCode_mod_pow {W n : ℕ} {f : Fin (n + 1) → ℕ} (hf : ∀ i, f i < 2 ^ W) :
    fieldsCode W f % (2 ^ W) ^ n = fieldsCode W (Fin.init f) := by
  rw [fieldsCode_snoc, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (fieldsCode_lt fun i => hf _)

/-! ### Blockwise masking

The other half: a submask condition between packed numbers is the family of submask conditions
between their blocks. This is the one that decides whether *selector validity* is cheap, since
every selector is constrained by a mask rather than an equation. -/

theorem fieldsCode_mod_base (W : ℕ) {n : ℕ} (f : Fin (n + 1) → ℕ) (h0 : f 0 < 2 ^ W) :
    fieldsCode W f % 2 ^ W = f 0 := by
  rw [fieldsCode_succ, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]

theorem fieldsCode_div (W : ℕ) {n : ℕ} (f : Fin (n + 1) → ℕ) (h0 : f 0 < 2 ^ W) :
    fieldsCode W f / 2 ^ W = fieldsCode W (f ∘ Fin.succ) := by
  rw [fieldsCode_succ, Nat.add_mul_div_left _ _ (Nat.two_pow_pos W), Nat.div_eq_of_lt h0,
    Nat.zero_add]

/-- **A submask condition is blockwise too.** This is the lemma that decides the probe: every
selector is constrained by a mask rather than an equation, so if selector validity were to
recreate a bounded universal, it would have to happen here. It does not — the peeling step is
`Nat.isBinarySubmask_add_mul_two_pow_iff`, and the recursion is on the number of blocks. -/
theorem isBinarySubmask_fieldsCode_iff : ∀ {n : ℕ} {a c : Fin n → ℕ}, (∀ i, a i < 2 ^ W) →
    (∀ i, c i < 2 ^ W) →
      (Nat.IsBinarySubmask (fieldsCode W a) (fieldsCode W c) ↔
        ∀ i, Nat.IsBinarySubmask (a i) (c i)) := by
  intro n
  induction n with
  | zero =>
    intro a c _ _
    exact ⟨fun _ i => i.elim0, fun _ => Nat.isBinarySubmask_refl 0⟩
  | succ n ih =>
    intro a c ha hc
    rw [show fieldsCode W c = c 0 + 2 ^ W * fieldsCode W (c ∘ Fin.succ) from fieldsCode_succ W n c,
      Nat.isBinarySubmask_add_mul_two_pow_iff (hc 0), fieldsCode_mod_base W a (ha 0),
      fieldsCode_div W a (ha 0),
      ih (a := a ∘ Fin.succ) (c := c ∘ Fin.succ) (fun i => ha i.succ) (fun i => hc i.succ)]
    constructor
    · rintro ⟨h0, hs⟩ i
      exact Fin.cases h0 (fun j => hs j) i
    · intro h
      exact ⟨h 0, fun j => h j.succ⟩

/-! ### Sums against a one-hot family -/

/-- A sum against an index indicator collapses to one term. -/
theorem sum_indicator {L m : ℕ} (h : m < L) (f : Fin L → ℕ) :
    ∑ p : Fin L, (if (p : ℕ) = m then f p else 0) = f ⟨m, h⟩ := by
  rw [Finset.sum_congr rfl (g := fun p : Fin L => if p = ⟨m, h⟩ then f p else 0) fun p _ => ?_]
  · simp
  · by_cases hp : (p : ℕ) = m
    · rw [if_pos hp, if_pos (Fin.ext hp)]
    · rw [if_neg hp, if_neg (fun he : p = ⟨m, h⟩ => hp (by rw [he]))]

/-- A sum whose family vanishes off one index collapses to that index. -/
theorem sum_eq_of_vanishing {L : ℕ} {g : Fin L → ℕ} {q : Fin L} (h : ∀ p, p ≠ q → g p = 0) :
    ∑ p : Fin L, g p = g q :=
  Finset.sum_eq_single q (fun p _ hp => h p hp) (fun hq => absurd (Finset.mem_univ q) hq)

/-- A family of naturals summing to `1` is `1` at one index and `0` everywhere else. -/
theorem exists_unique_of_sum_eq_one {L : ℕ} {g : Fin L → ℕ} (h : ∑ p : Fin L, g p = 1) :
    ∃ q, g q = 1 ∧ ∀ p, p ≠ q → g p = 0 := by
  obtain ⟨q, -, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ p : Fin L, g p ≠ 0)
  have hsplit : g q + ∑ p ∈ Finset.univ.erase q, g p = 1 := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ q)]; exact h
  refine ⟨q, by omega, fun p hp => ?_⟩
  have hz : ∑ p ∈ Finset.univ.erase q, g p = 0 := by omega
  exact (Finset.sum_eq_zero_iff.mp hz) p (Finset.mem_erase.mpr ⟨hp, Finset.mem_univ p⟩)

end RegisterMachine

end Hilbert10


/- Source: Hilbert10.Internal.SelectorRegs, Hilbert10 v2.3.0, Apache-2.0. -/
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/

/-!
# The selector encoding for many registers: the blockwise layer

#49, phase 4. `Spike/SelectorProgram` and its two successors proved `Aggregation 1`. The
remaining scaling question is the register count, and this file is its blockwise layer: the same
selector vocabulary for an arbitrary `P : Program (k + 1)`.

## What becomes register-indexed

The selectors do not. There is still one ordinary and one zero selector per instruction, and
they are still one-hot across the whole program. What becomes indexed by `Fin (k + 1)` is the
*coefficients* and the *residuals*:

* `gainAt r` and `lossAt r` pick out the instructions that increment or decrement register `r`,
  so each register gets its own subtraction-free update equation;
* the positive residual becomes one per register;
* the zero branch is tested at the decremented register, so its selector sub-sum is
  `∑ p, lossAt r (P.get p) * Z p` — the decrements *on `r`* that took their zero branch.

## Why the sub-sums do not carry

Every one of those sums is bounded by `1`, even when many instructions mention the same
register, because each is a sub-sum of the global one-hot family: `lossAt r I ≤ 1` and
`A p ≤ A p + Z p`. `subSum_le_one` is that fact, proved once and used by every register
equation. It is what keeps the register equations carry-free at the layer above, and it is the
only place the register count could have introduced a new bound.

## Scope

`blockStepK_iff` only. Globalising the lanes is `SelectorRegsGlobal`, and packaging them into
`Aggregation (k + 1)` is `SelectorRegsDioph`. The one-register development is left untouched, as
regression evidence for the route.
-/

namespace Hilbert10

namespace RegisterMachine

variable {k : ℕ}

/-! ### Per-instruction coefficients, register-indexed where they must be -/

namespace Instr

/-- The target of the ordinary branch. -/
def jumpPos : Instr k → ℕ
  | .inc _ j => j
  | .dec _ jpos _ => jpos

/-- The target of the zero branch; an increment has none. -/
def jumpZero : Instr k → ℕ
  | .inc _ _ => 0
  | .dec _ _ jzero => jzero

/-- Whether a zero branch exists at all. -/
def branches : Instr k → ℕ
  | .inc _ _ => 0
  | .dec _ _ _ => 1

/-- The register the instruction acts on, and whose value its branch tests. -/
def testReg : Instr k → Fin k
  | .inc r _ => r
  | .dec r _ _ => r

/-- What the ordinary branch adds to register `r`. -/
def gainAt [DecidableEq (Fin k)] (r : Fin k) : Instr k → ℕ
  | .inc r' _ => if r' = r then 1 else 0
  | .dec _ _ _ => 0

/-- What the ordinary branch removes from register `r`; also which decrements test `r`. -/
def lossAt [DecidableEq (Fin k)] (r : Fin k) : Instr k → ℕ
  | .inc _ _ => 0
  | .dec r' _ _ => if r' = r then 1 else 0

theorem gainAt_le_one (r : Fin k) (I : Instr k) : gainAt r I ≤ 1 := by
  unfold gainAt; split <;> [split; skip] <;> omega

theorem lossAt_le_one (r : Fin k) (I : Instr k) : lossAt r I ≤ 1 := by
  unfold lossAt; split <;> [skip; split] <;> omega

end Instr

/-- Two configurations agreeing on the program counter and every register are equal. -/
theorem config_ext {c₁ c₂ : Config k} (hpc : c₁.pc = c₂.pc) (hr : ∀ r, c₁.regs r = c₂.regs r) :
    c₁ = c₂ := by
  obtain ⟨p₁, r₁⟩ := c₁
  obtain ⟨p₂, r₂⟩ := c₂
  simp only [Config.mk.injEq]
  exact ⟨hpc, funext hr⟩

/-- **The sub-sums stay one-hot.** A coefficient family bounded by `1`, summed against either
selector of a one-hot pair, is itself at most `1`. Every register equation below is an instance,
which is why no register equation can carry. -/
theorem subSum_le_one {L : ℕ} {A Z g : Fin L → ℕ} (hg : ∀ p, g p ≤ 1)
    (hone : (∑ p : Fin L, (A p + Z p)) = 1) :
    (∑ p : Fin L, g p * A p) ≤ 1 ∧ (∑ p : Fin L, g p * Z p) ≤ 1 := by
  constructor
  · calc (∑ p : Fin L, g p * A p) ≤ ∑ p : Fin L, (A p + Z p) :=
          Finset.sum_le_sum fun p _ => by
            calc g p * A p ≤ 1 * A p := Nat.mul_le_mul_right _ (hg p)
              _ = A p := one_mul _
              _ ≤ A p + Z p := Nat.le_add_right _ _
      _ = 1 := hone
  · calc (∑ p : Fin L, g p * Z p) ≤ ∑ p : Fin L, (A p + Z p) :=
          Finset.sum_le_sum fun p _ => by
            calc g p * Z p ≤ 1 * Z p := Nat.mul_le_mul_right _ (hg p)
              _ = Z p := one_mul _
              _ ≤ A p + Z p := Nat.le_add_left _ _
      _ = 1 := hone

/-! ### The blockwise conditions -/

/-- **The selector conditions at one step, for an arbitrary program on `k + 1` registers.**

Read in order: the selectors are one-hot; the program counter names the selected instruction and
jumps to its target; every register has its own subtraction-free update equation; only a
decrement may take a zero branch, and a zero branch on `r` forces `r` to vanish; every register
has a positive residual; and each selected target fits. -/
def BlockStepK (P : Program (k + 1)) (w pcHere pcNext : ℕ)
    (regsHere regsNext res : Fin (k + 1) → ℕ) (A Z : Fin P.length → ℕ) : Prop :=
  (∑ p : Fin P.length, (A p + Z p)) = 1 ∧
  pcHere = ∑ p : Fin P.length, (p : ℕ) * (A p + Z p) ∧
  pcNext = ∑ p : Fin P.length, ((P.get p).jumpPos * A p + (P.get p).jumpZero * Z p) ∧
  (∀ r, regsNext r + ∑ p : Fin P.length, (P.get p).lossAt r * A p
    = regsHere r + ∑ p : Fin P.length, (P.get p).gainAt r * A p) ∧
  (∀ p, Z p ≤ (P.get p).branches) ∧
  (∀ r, (∑ p : Fin P.length, (P.get p).lossAt r * Z p) = 1 → regsHere r = 0) ∧
  (∀ r, regsHere r = res r + ∑ p : Fin P.length, (P.get p).lossAt r * A p) ∧
  (∀ r, res r < 2 ^ w) ∧
  (∀ p, A p = 1 → (P.get p).jumpPos < 2 ^ w) ∧
  (∀ p, Z p = 1 → (P.get p).jumpZero < 2 ^ w) ∧
  pcNext < 2 ^ w ∧ (∀ r, regsNext r < 2 ^ w)

/-- The ordinary selector of a configuration: the instruction at the program counter is selected
unless it is a decrement whose tested register has run out. -/
def ordFlagK (P : Program (k + 1)) (c : Config (k + 1)) (p : Fin P.length) : ℕ :=
  if (P.get p).branches = 1 ∧ c.regs ((P.get p).testReg) = 0 then 0 else 1

theorem ordFlagK_le_one (P : Program (k + 1)) (c : Config (k + 1)) (p : Fin P.length) :
    ordFlagK P c p ≤ 1 := by
  unfold ordFlagK; split <;> omega

/-- **The blockwise equivalence, for an arbitrary program on `k + 1` registers.** -/
theorem blockStepK_iff (P : Program (k + 1)) (w n : ℕ) (cs : ℕ → Config (k + 1))
    (hfit : ∀ i, FitsConfig w (cs i)) :
    (∀ i < n, EncodedStep P w (configCode w (cs i)) (configCode w (cs (i + 1)))) ↔
      ∃ A Z : ℕ → Fin P.length → ℕ, ∃ res : ℕ → Fin (k + 1) → ℕ, ∀ i < n,
        BlockStepK P w (cs i).pc (cs (i + 1)).pc (cs i).regs (cs (i + 1)).regs (res i)
          (A i) (Z i) := by
  constructor
  · intro h
    refine ⟨fun i p => if (p : ℕ) = (cs i).pc then ordFlagK P (cs i) p else 0,
      fun i p => if (p : ℕ) = (cs i).pc then 1 - ordFlagK P (cs i) p else 0,
      fun i r => (cs i).regs r - ∑ p : Fin P.length, (P.get p).lossAt r *
        (if (p : ℕ) = (cs i).pc then ordFlagK P (cs i) p else 0), ?_⟩
    intro i hi
    dsimp only
    have hstep := h i hi
    have hpc : (cs i).pc < P.length := by
      have := configField_zero_lt_of_encodedStep hstep
      rwa [field_configCode_zero (hfit i)] at this
    obtain ⟨hfits, hz⟩ := (encodedStep_iff (hfit i) hpc).mp hstep
    have hnext : cs (i + 1) = step P (cs i) :=
      configCode_injective (hfit (i + 1)) hfits hz
    set q : Fin P.length := ⟨(cs i).pc, hpc⟩ with hq
    have hget : step P (cs i) = (P.get q).exec (cs i).regs :=
      step_of_getElem? (by simp [hq])
    -- every sum collapses to the selected instruction
    have hsumA : ∀ f : Fin P.length → ℕ,
        (∑ p : Fin P.length, f p * (if (p : ℕ) = (cs i).pc then ordFlagK P (cs i) p else 0))
          = f q * ordFlagK P (cs i) q := by
      intro f
      have e : (fun p : Fin P.length =>
          f p * (if (p : ℕ) = (cs i).pc then ordFlagK P (cs i) p else 0))
          = fun p : Fin P.length =>
            if (p : ℕ) = (cs i).pc then f p * ordFlagK P (cs i) p else 0 := by
        funext p
        by_cases hp : (p : ℕ) = (cs i).pc
        · rw [if_pos hp, if_pos hp]
        · rw [if_neg hp, if_neg hp, Nat.mul_zero]
      rw [show (∑ p : Fin P.length,
          f p * (if (p : ℕ) = (cs i).pc then ordFlagK P (cs i) p else 0))
          = ∑ p : Fin P.length,
            (if (p : ℕ) = (cs i).pc then f p * ordFlagK P (cs i) p else 0) from by rw [e],
        sum_indicator hpc]
    have hsumZ : ∀ f : Fin P.length → ℕ,
        (∑ p : Fin P.length, f p * (if (p : ℕ) = (cs i).pc then 1 - ordFlagK P (cs i) p else 0))
          = f q * (1 - ordFlagK P (cs i) q) := by
      intro f
      have e : (fun p : Fin P.length =>
          f p * (if (p : ℕ) = (cs i).pc then 1 - ordFlagK P (cs i) p else 0))
          = fun p : Fin P.length =>
            if (p : ℕ) = (cs i).pc then f p * (1 - ordFlagK P (cs i) p) else 0 := by
        funext p
        by_cases hp : (p : ℕ) = (cs i).pc
        · rw [if_pos hp, if_pos hp]
        · rw [if_neg hp, if_neg hp, Nat.mul_zero]
      rw [show (∑ p : Fin P.length,
          f p * (if (p : ℕ) = (cs i).pc then 1 - ordFlagK P (cs i) p else 0))
          = ∑ p : Fin P.length,
            (if (p : ℕ) = (cs i).pc then f p * (1 - ordFlagK P (cs i) p) else 0) from by rw [e],
        sum_indicator hpc]
    have hsum1 : (∑ p : Fin P.length,
        ((if (p : ℕ) = (cs i).pc then ordFlagK P (cs i) p else 0)
          + (if (p : ℕ) = (cs i).pc then 1 - ordFlagK P (cs i) p else 0))) = 1 := by
      have e : (fun p : Fin P.length =>
          (if (p : ℕ) = (cs i).pc then ordFlagK P (cs i) p else 0)
            + (if (p : ℕ) = (cs i).pc then 1 - ordFlagK P (cs i) p else 0))
          = fun p : Fin P.length => if (p : ℕ) = (cs i).pc then 1 else 0 := by
        funext p
        by_cases hp : (p : ℕ) = (cs i).pc
        · have hle := ordFlagK_le_one P (cs i) p
          rw [if_pos hp, if_pos hp, if_pos hp]
          omega
        · rw [if_neg hp, if_neg hp, if_neg hp]
      rw [show (∑ p : Fin P.length,
          ((if (p : ℕ) = (cs i).pc then ordFlagK P (cs i) p else 0)
            + (if (p : ℕ) = (cs i).pc then 1 - ordFlagK P (cs i) p else 0)))
          = ∑ p : Fin P.length, (if (p : ℕ) = (cs i).pc then 1 else 0) from by rw [e]]
      simpa using sum_indicator hpc (fun _ => 1)
    have hsumPc : (∑ p : Fin P.length, (p : ℕ) *
        ((if (p : ℕ) = (cs i).pc then ordFlagK P (cs i) p else 0)
          + (if (p : ℕ) = (cs i).pc then 1 - ordFlagK P (cs i) p else 0))) = (cs i).pc := by
      have e : (fun p : Fin P.length => (p : ℕ) *
          ((if (p : ℕ) = (cs i).pc then ordFlagK P (cs i) p else 0)
            + (if (p : ℕ) = (cs i).pc then 1 - ordFlagK P (cs i) p else 0)))
          = fun p : Fin P.length => if (p : ℕ) = (cs i).pc then (p : ℕ) else 0 := by
        funext p
        by_cases hp : (p : ℕ) = (cs i).pc
        · have hle := ordFlagK_le_one P (cs i) p
          rw [if_pos hp, if_pos hp, if_pos hp,
            show ordFlagK P (cs i) p + (1 - ordFlagK P (cs i) p) = 1 from by omega, Nat.mul_one]
        · rw [if_neg hp, if_neg hp, if_neg hp]
          simp
      rw [show (∑ p : Fin P.length, (p : ℕ) *
          ((if (p : ℕ) = (cs i).pc then ordFlagK P (cs i) p else 0)
            + (if (p : ℕ) = (cs i).pc then 1 - ordFlagK P (cs i) p else 0)))
          = ∑ p : Fin P.length, (if (p : ℕ) = (cs i).pc then (p : ℕ) else 0) from by rw [e],
        sum_indicator hpc (fun p => (p : ℕ))]
    have hbr : ∀ r, (cs i).regs r < 2 ^ w := (hfit i).2
    have hb0 : (cs (i + 1)).pc < 2 ^ w := (hfit (i + 1)).1
    have hb1 : ∀ r, (cs (i + 1)).regs r < 2 ^ w := (hfit (i + 1)).2
    rcases hinstr : (P.get q) with ⟨r, j⟩ | ⟨r, jpos, jzero⟩
    · -- an increment
      have hord : ordFlagK P (cs i) q = 1 := by
        unfold ordFlagK
        rw [hinstr]
        simp [Instr.branches]
      have hexec : cs (i + 1) = ⟨j, Function.update (cs i).regs r ((cs i).regs r + 1)⟩ := by
        rw [hnext, hget, hinstr]
        rfl
      have hpcn : (cs (i + 1)).pc = j := by rw [hexec]
      have hrn : ∀ s, (cs (i + 1)).regs s
          = (cs i).regs s + (if r = s then 1 else 0) := by
        intro s
        rw [hexec]
        by_cases hs : s = r
        · subst hs; simp
        · simp [Function.update_of_ne hs, Ne.symm hs]
      refine ⟨hsum1, hsumPc.symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega, ?_⟩ <;>
        (try dsimp only)
      · rw [Finset.sum_add_distrib, hsumA (fun p => (P.get p).jumpPos),
          hsumZ (fun p => (P.get p).jumpZero), hord, hinstr]
        simp [Instr.jumpPos, hpcn]
      · intro s
        rw [hsumA (fun p => (P.get p).lossAt s), hsumA (fun p => (P.get p).gainAt s), hord,
          hinstr, hrn s]
        simp only [Instr.lossAt, Instr.gainAt, Nat.mul_one]
        split <;> omega
      · intro p
        by_cases hp : (p : ℕ) = (cs i).pc
        · have hpq : p = q := Fin.ext hp
          rw [if_pos hp, hpq, hord]
          simp
        · simp [hp]
      · intro s hzs
        exfalso
        rw [hsumZ (fun p => (P.get p).lossAt s), hord] at hzs
        simp at hzs
      · intro s
        rw [hsumA (fun p => (P.get p).lossAt s), hord, hinstr]
        simp [Instr.lossAt]
      · intro s
        rw [hsumA (fun p => (P.get p).lossAt s), hord, hinstr]
        simp only [Instr.lossAt, Nat.mul_one, Nat.sub_zero]
        exact hbr s
      · intro p hA
        by_cases hp : (p : ℕ) = (cs i).pc
        · have hpq : p = q := Fin.ext hp
          rw [hpq, hinstr]
          simpa [Instr.jumpPos, hpcn] using hb0
        · rw [if_neg hp] at hA; omega
      · intro p hZ
        by_cases hp : (p : ℕ) = (cs i).pc
        · rw [if_pos hp, show p = q from Fin.ext hp, hord] at hZ; omega
        · rw [if_neg hp] at hZ; omega
      · exact hb1
    · -- a decrement
      rcases eq_or_ne ((cs i).regs r) 0 with hz0 | hz0
      · -- the zero branch
        have hord : ordFlagK P (cs i) q = 0 := by
          unfold ordFlagK
          rw [hinstr]
          simp [Instr.branches, Instr.testReg, hz0]
        have hexec : cs (i + 1) = ⟨jzero, (cs i).regs⟩ := by
          rw [hnext, hget, hinstr]
          simp only [Instr.exec]
          rw [if_pos hz0]
        have hpcn : (cs (i + 1)).pc = jzero := by rw [hexec]
        have hrn : ∀ s, (cs (i + 1)).regs s = (cs i).regs s := by intro s; rw [hexec]
        refine ⟨hsum1, hsumPc.symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega, ?_⟩ <;>
          (try dsimp only)
        · rw [Finset.sum_add_distrib, hsumA (fun p => (P.get p).jumpPos),
            hsumZ (fun p => (P.get p).jumpZero), hord, hinstr]
          simp [Instr.jumpZero, hpcn]
        · intro s
          rw [hsumA (fun p => (P.get p).lossAt s), hsumA (fun p => (P.get p).gainAt s), hord,
            hrn s]
          simp
        · intro p
          by_cases hp : (p : ℕ) = (cs i).pc
          · have hpq : p = q := Fin.ext hp
            rw [if_pos hp, hpq, hord, hinstr]
            simp [Instr.branches]
          · simp [hp]
        · intro s hzs
          rw [hsumZ (fun p => (P.get p).lossAt s), hord, hinstr] at hzs
          simp only [Instr.lossAt, Nat.sub_zero, Nat.mul_one] at hzs
          by_cases hs : r = s
          · subst hs; exact hz0
          · rw [if_neg hs] at hzs; omega
        · intro s
          rw [hsumA (fun p => (P.get p).lossAt s), hord]
          simp
        · intro s
          rw [hsumA (fun p => (P.get p).lossAt s), hord]
          simpa using hbr s
        · intro p hA
          by_cases hp : (p : ℕ) = (cs i).pc
          · rw [if_pos hp, show p = q from Fin.ext hp, hord] at hA; omega
          · rw [if_neg hp] at hA; omega
        · intro p hZ
          by_cases hp : (p : ℕ) = (cs i).pc
          · have hpq : p = q := Fin.ext hp
            rw [hpq, hinstr]
            simpa [Instr.jumpZero, hpcn] using hb0
          · rw [if_neg hp] at hZ; omega
        · exact hb1
      · -- the positive branch
        have hord : ordFlagK P (cs i) q = 1 := by
          unfold ordFlagK
          rw [hinstr]
          simp [Instr.branches, Instr.testReg, hz0]
        have hexec : cs (i + 1)
            = ⟨jpos, Function.update (cs i).regs r ((cs i).regs r - 1)⟩ := by
          rw [hnext, hget, hinstr]
          simp only [Instr.exec]
          rw [if_neg hz0]
        have hpcn : (cs (i + 1)).pc = jpos := by rw [hexec]
        have hpos : 0 < (cs i).regs r := Nat.pos_of_ne_zero hz0
        have hrn : ∀ s, (cs (i + 1)).regs s + (if r = s then 1 else 0) = (cs i).regs s := by
          intro s
          rw [hexec]
          by_cases hs : s = r
          · subst hs; simp; omega
          · simp [Function.update_of_ne hs, Ne.symm hs]
        refine ⟨hsum1, hsumPc.symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega, ?_⟩ <;>
          (try dsimp only)
        · rw [Finset.sum_add_distrib, hsumA (fun p => (P.get p).jumpPos),
            hsumZ (fun p => (P.get p).jumpZero), hord, hinstr]
          simp [Instr.jumpPos, hpcn]
        · intro s
          rw [hsumA (fun p => (P.get p).lossAt s), hsumA (fun p => (P.get p).gainAt s), hord,
            hinstr]
          simp only [Instr.lossAt, Instr.gainAt, Nat.mul_one, Nat.add_zero]
          exact hrn s
        · intro p
          by_cases hp : (p : ℕ) = (cs i).pc
          · have hpq : p = q := Fin.ext hp
            rw [if_pos hp, hpq, hord, hinstr]
            simp [Instr.branches]
          · simp [hp]
        · intro s hzs
          exfalso
          rw [hsumZ (fun p => (P.get p).lossAt s), hord] at hzs
          simp at hzs
        · intro s
          rw [hsumA (fun p => (P.get p).lossAt s), hord, hinstr]
          simp only [Instr.lossAt, Nat.mul_one]
          have := hrn s
          by_cases hs : r = s
          · subst hs; rw [if_pos rfl] at this ⊢; omega
          · rw [if_neg hs] at this ⊢; omega
        · intro s
          rw [hsumA (fun p => (P.get p).lossAt s), hord, hinstr]
          simp only [Instr.lossAt, Nat.mul_one]
          have := hbr s
          omega
        · intro p hA
          by_cases hp : (p : ℕ) = (cs i).pc
          · have hpq : p = q := Fin.ext hp
            rw [hpq, hinstr]
            simpa [Instr.jumpPos, hpcn] using hb0
          · rw [if_neg hp] at hA; omega
        · intro p hZ
          by_cases hp : (p : ℕ) = (cs i).pc
          · rw [if_pos hp, show p = q from Fin.ext hp, hord] at hZ; omega
          · rw [if_neg hp] at hZ; omega
        · exact hb1
  · rintro ⟨A, Z, res, h⟩ i hi
    obtain ⟨hone, hpcH, hpcN, hupd, hzb, hzero, hres, hresb, htA, htZ, hpb, hrb⟩ := h i hi
    obtain ⟨q, hq1, hq0⟩ := exists_unique_of_sum_eq_one hone
    have hcollapse : ∀ f : Fin P.length → ℕ,
        (∑ p : Fin P.length, f p * (A i p + Z i p)) = f q * (A i q + Z i q) :=
      fun f => sum_eq_of_vanishing fun p hp => by
        have := hq0 p hp; rw [show A i p + Z i p = 0 from by omega, Nat.mul_zero]
    have hpcq : (cs i).pc = (q : ℕ) := by
      rw [hpcH, show (∑ p : Fin P.length, (p : ℕ) * (A i p + Z i p))
        = (q : ℕ) * (A i q + Z i q) from hcollapse _, hq1, mul_one]
    have hpcLt : (cs i).pc < P.length := by rw [hpcq]; exact q.isLt
    have hAZ : (A i q = 1 ∧ Z i q = 0) ∨ (A i q = 0 ∧ Z i q = 1) := by omega
    have hsumA : ∀ f : Fin P.length → ℕ,
        (∑ p : Fin P.length, f p * A i p) = f q * A i q :=
      fun f => sum_eq_of_vanishing fun p hp => by
        have := hq0 p hp; rw [show A i p = 0 from by omega, Nat.mul_zero]
    have hsumZ : ∀ f : Fin P.length → ℕ,
        (∑ p : Fin P.length, f p * Z i p) = f q * Z i q :=
      fun f => sum_eq_of_vanishing fun p hp => by
        have := hq0 p hp; rw [show Z i p = 0 from by omega, Nat.mul_zero]
    have hget : step P (cs i) = (P.get ⟨(cs i).pc, hpcLt⟩).exec (cs i).regs :=
      step_of_getElem? (by simp)
    have hqe : (⟨(cs i).pc, hpcLt⟩ : Fin P.length) = q := Fin.ext hpcq
    rw [hqe] at hget
    have hnext : cs (i + 1) = step P (cs i) := by
      rw [hget]
      rcases hinstr : (P.get q) with ⟨r, j⟩ | ⟨r, jpos, jzero⟩
      · -- an increment: the zero selector is forced off
        have hZq : Z i q = 0 := by
          have := hzb q
          rw [hinstr] at this
          simpa [Instr.branches] using this
        have hAq : A i q = 1 := by omega
        have hpcn : (cs (i + 1)).pc = j := by
          rw [hpcN, Finset.sum_add_distrib, hsumA (fun p => (P.get p).jumpPos),
            hsumZ (fun p => (P.get p).jumpZero), hAq, hZq, hinstr]
          simp [Instr.jumpPos]
        have hrn : ∀ s, (cs (i + 1)).regs s
            = (cs i).regs s + (if r = s then 1 else 0) := by
          intro s
          have hu := hupd s
          rw [hsumA (fun p => (P.get p).lossAt s), hsumA (fun p => (P.get p).gainAt s), hAq,
            hinstr] at hu
          simp only [Instr.lossAt, Instr.gainAt, Nat.mul_one, Nat.add_zero] at hu
          exact hu
        simp only [Instr.exec]
        refine config_ext (by simpa using hpcn) fun s => ?_
        change (cs (i + 1)).regs s = Function.update (cs i).regs r ((cs i).regs r + 1) s
        rcases eq_or_ne s r with rfl | hs
        · rw [Function.update_self]
          have h1 := hrn s
          rw [if_pos rfl] at h1
          omega
        · rw [Function.update_of_ne hs]
          have h1 := hrn s
          rw [if_neg (Ne.symm hs)] at h1
          omega
      · rcases hAZ with ⟨hAq, hZq⟩ | ⟨hAq, hZq⟩
        · -- the positive branch
          have hloss : (∑ p : Fin P.length, (P.get p).lossAt r * A i p) = 1 := by
            rw [hsumA (fun p => (P.get p).lossAt r), hAq, hinstr]
            simp [Instr.lossAt]
          have hpos : 0 < (cs i).regs r := by have := hres r; omega
          have hpcn : (cs (i + 1)).pc = jpos := by
            rw [hpcN, Finset.sum_add_distrib, hsumA (fun p => (P.get p).jumpPos),
              hsumZ (fun p => (P.get p).jumpZero), hAq, hZq, hinstr]
            simp [Instr.jumpPos]
          have hrn : ∀ s, (cs (i + 1)).regs s + (if r = s then 1 else 0) = (cs i).regs s := by
            intro s
            have hu := hupd s
            rw [hsumA (fun p => (P.get p).lossAt s), hsumA (fun p => (P.get p).gainAt s), hAq,
              hinstr] at hu
            simp only [Instr.lossAt, Instr.gainAt, Nat.mul_one, Nat.add_zero] at hu
            exact hu
          simp only [Instr.exec]
          rw [if_neg (by omega : ¬ (cs i).regs r = 0)]
          refine config_ext (by simpa using hpcn) fun s => ?_
          change (cs (i + 1)).regs s = Function.update (cs i).regs r ((cs i).regs r - 1) s
          rcases eq_or_ne s r with rfl | hs
          · rw [Function.update_self]
            have h1 := hrn s
            rw [if_pos rfl] at h1
            omega
          · rw [Function.update_of_ne hs]
            have h1 := hrn s
            rw [if_neg (Ne.symm hs)] at h1
            omega
        · -- the zero branch
          have hzsum : (∑ p : Fin P.length, (P.get p).lossAt r * Z i p) = 1 := by
            rw [hsumZ (fun p => (P.get p).lossAt r), hZq, hinstr]
            simp [Instr.lossAt]
          have hr0 : (cs i).regs r = 0 := hzero r hzsum
          have hpcn : (cs (i + 1)).pc = jzero := by
            rw [hpcN, Finset.sum_add_distrib, hsumA (fun p => (P.get p).jumpPos),
              hsumZ (fun p => (P.get p).jumpZero), hAq, hZq, hinstr]
            simp [Instr.jumpZero]
          have hrn : ∀ s, (cs (i + 1)).regs s = (cs i).regs s := by
            intro s
            have hu := hupd s
            rw [hsumA (fun p => (P.get p).lossAt s), hsumA (fun p => (P.get p).gainAt s),
              hAq] at hu
            simp only [Nat.mul_zero, Nat.add_zero] at hu
            exact hu
          simp only [Instr.exec]
          rw [if_pos hr0]
          exact config_ext (by simpa using hpcn) fun s => by simpa using hrn s
    have hfits : FitsConfig w (step P (cs i)) := by rw [← hnext]; exact hfit (i + 1)
    have := encodedStep_configCode (hfit i) hfits hpcLt
    rwa [← hnext] at this

end RegisterMachine

end Hilbert10


/- Source: Hilbert10.Internal.SelectorRegsGlobal, Hilbert10 v2.3.0, Apache-2.0. -/
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/

/-!
# The selector encoding for many registers: the global layer

#49, phase 4, second layer. `SelectorRegs` reduced the encoded step relation for an
arbitrary `P : Program (k + 1)` to `BlockStepK`. This file packs the blocks.

## The lane family

A configuration of a `k + 1`-register machine has `k + 2` fields, so the lanes are indexed by
`Fin (k + 2)`: lane `0` is the program counter and lane `r.succ` is register `r`. The data width
is `w * (k + 2)` and the outer guarded block is one bit wider. Reassembly is

```
R = ∑ j : Fin (k + 2), (2 ^ w) ^ (j : ℕ) * X j
```

which is `fieldsCode_configCode_eq_lanes` at register arity `k + 1`. Blockwise it says the block
of `R` is the `fieldsCode` of its lanes' blocks, so the decoder reads each lane off directly —
the one-register file had to do this by hand with a `mod` and a `div`.

The residuals stay indexed by `Fin (k + 1)`: they are per *register*, not per field, since the
program counter has no residual.

## What did not change

The selector family is still one per branch, still one-hot across the program, and still
independent of the register count. Every register equation is bounded by `subSum_le_one`, so no
new carry appears. The masks are the same two constants at the wider block.

## Scope

`globalConditionsK_iff` is the equivalence. Packaging it into `Aggregation (k + 1)` is
`SelectorRegsDioph`, the layer above.
-/

namespace Hilbert10

namespace RegisterMachine

variable {k : ℕ} {P : Program (k + 1)} {w n R : ℕ}

/-! ### Masks at an arbitrary block width -/

/-- The `w`-bit data mask over `t` blocks of width `W`. -/
def laneMaskAt (W w t : ℕ) : ℕ := (2 ^ w - 1) * geom (2 ^ W) t

/-- The one-bit-per-block mask over `t` blocks of width `W`. -/
def bitMaskAt (W t : ℕ) : ℕ := geom (2 ^ W) t

theorem lane_normAt {W w t X : ℕ} (hv : w ≤ W) (h : Nat.IsBinarySubmask X (laneMaskAt W w t)) :
    X = fieldsCode W (fun i : Fin t => configField W X i) ∧
      ∀ i : Fin t, configField W X i < 2 ^ w :=
  packed_eq_fieldsCode hv h

theorem selector_normAt {W t S : ℕ} (hW : 1 ≤ W)
    (h : Nat.IsBinarySubmask S (bitMaskAt W t)) :
    S = fieldsCode W (fun i : Fin t => configField W S i) ∧
      ∀ i : Fin t, configField W S i < 2 := by
  have hb : Nat.IsBinarySubmask S ((2 ^ 1 - 1) * geom (2 ^ W) t) := by
    simpa [bitMaskAt] using h
  have := packed_eq_fieldsCode (v := 1) (W := W) hW hb
  simpa using this

theorem laneOfAt {W w t : ℕ} (hv : w ≤ W) (f : Fin t → ℕ) (hf : ∀ i, f i < 2 ^ w) :
    Nat.IsBinarySubmask (fieldsCode W f) (laneMaskAt W w t) := by
  have hlt : (2 : ℕ) ^ w ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hv
  rw [laneMaskAt]
  refine (isBinarySubmask_constMask_iff hv).mpr
    ⟨fieldsCode_lt (fun i => lt_of_lt_of_le (hf i) hlt), fun i hi => ?_⟩
  rw [field_fieldsCode (fun j => lt_of_lt_of_le (hf j) hlt) ⟨i, hi⟩]
  exact hf ⟨i, hi⟩

theorem bitOfAt {W t : ℕ} (hW : 1 ≤ W) (f : Fin t → ℕ) (hf : ∀ i, f i < 2) :
    Nat.IsBinarySubmask (fieldsCode W f) (bitMaskAt W t) := by
  have hlt : (2 : ℕ) ≤ 2 ^ W := by
    calc (2 : ℕ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW
  rw [bitMaskAt, show geom (2 ^ W) t = (2 ^ 1 - 1) * geom (2 ^ W) t from by norm_num]
  refine (isBinarySubmask_constMask_iff (v := 1) hW).mpr
    ⟨fieldsCode_lt (fun i => lt_of_lt_of_le (hf i) hlt), fun i hi => ?_⟩
  rw [field_fieldsCode (fun j => lt_of_lt_of_le (hf j) hlt) ⟨i, hi⟩]
  simpa using hf ⟨i, hi⟩

/-! ### Branches -/

/-- The instruction index a branch belongs to. -/
def branchIdx (P : Program (k + 1)) : Fin P.length ⊕ Fin P.length → ℕ
  | .inl p => (p : ℕ)
  | .inr p => (p : ℕ)

/-- The target a branch jumps to. -/
def branchTgt (P : Program (k + 1)) : Fin P.length ⊕ Fin P.length → ℕ
  | .inl p => (P.get p).jumpPos
  | .inr p => (P.get p).jumpZero

theorem branchIdx_lt (hlen : P.length < 2 ^ w) (c : Fin P.length ⊕ Fin P.length) :
    branchIdx P c < 2 ^ w := by
  cases c with
  | inl p => exact lt_of_lt_of_le p.isLt (by omega)
  | inr p => exact lt_of_lt_of_le p.isLt (by omega)

/-! ### Carry bounds at the wider block -/

theorem two_pow_lt_block (w k : ℕ) : 2 ^ w < 2 ^ (w * (k + 2) + 1) :=
  Nat.pow_lt_pow_right (by norm_num) (by nlinarith)

theorem two_mul_length_lt_block (hlen : P.length < 2 ^ w) :
    2 * P.length < 2 ^ (w * (k + 2) + 1) := by
  have h1 : (2 : ℕ) ^ (w + 1) ≤ 2 ^ (w * (k + 2) + 1) :=
    Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have h2 : (2 : ℕ) ^ (w + 1) = 2 * 2 ^ w := by rw [pow_succ]; ring
  omega

/-- The zero branch's carry bound at the wider block. -/
theorem zero_carry_block {x s z : ℕ} (hx : x < 2 ^ w) (hs : s ≤ 1) (hz : z < 2 ^ w) :
    x + s * (2 ^ w - 1) + z < 2 ^ (w * (k + 2) + 1) := by
  have hpos : 0 < (2 : ℕ) ^ w := Nat.two_pow_pos w
  have hpos2 : 0 < (2 : ℕ) ^ (w * (k + 2) + 1) := Nat.two_pow_pos _
  have hdouble : (2 : ℕ) ^ (w * (k + 2) + 1) = 2 * 2 ^ (w * (k + 2)) := by rw [pow_succ]; ring
  have hsq : (2 : ℕ) ^ w * 2 ^ w ≤ 2 ^ (w * (k + 2)) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have hsb : s * (2 ^ w - 1) ≤ 2 ^ w - 1 := by
    calc s * (2 ^ w - 1) ≤ 1 * (2 ^ w - 1) := Nat.mul_le_mul_right _ hs
      _ = 2 ^ w - 1 := one_mul _
  rcases Nat.lt_or_ge (2 ^ w) 2 with hsmall | hbig
  · have h1 : (2 : ℕ) ^ w = 1 := by omega
    have hzero : x + s * (2 ^ w - 1) + z = 0 := by rw [h1]; omega
    omega
  · have h4 : 2 * 2 ^ w ≤ 2 ^ w * 2 ^ w := Nat.mul_le_mul_right _ hbig
    omega

/-! ### The global conditions -/

/-- **The global selector conditions for an arbitrary program on `k + 1` registers.**

`X j` is lane `j` of the packed run: `X 0` the program counter, `X r.succ` register `r`.
`S (.inl p)` and `S (.inr p)` are instruction `p`'s two branch lanes, and `Res r`, `Zres r` are
register `r`'s two residual lanes. -/
def GlobalConditionsK (P : Program (k + 1)) (w n R : ℕ) (X : Fin (k + 2) → ℕ)
    (S : Fin P.length ⊕ Fin P.length → ℕ) (Res Zres : Fin (k + 1) → ℕ) : Prop :=
  P.length < 2 ^ w ∧
  (∀ j, Nat.IsBinarySubmask (X j) (laneMaskAt (w * (k + 2) + 1) w (n + 1))) ∧
  R = ∑ j : Fin (k + 2), (2 ^ w) ^ (j : ℕ) * X j ∧
  (∀ c, Nat.IsBinarySubmask (S c) (bitMaskAt (w * (k + 2) + 1) n)) ∧
  (∑ c, S c) = bitMaskAt (w * (k + 2) + 1) n ∧
  X 0 % (2 ^ (w * (k + 2) + 1)) ^ n = ∑ c, branchIdx P c * S c ∧
  X 0 / 2 ^ (w * (k + 2) + 1) = ∑ c, branchTgt P c * S c ∧
  (∀ r, X r.succ / 2 ^ (w * (k + 2) + 1)
      + ∑ p : Fin P.length, (P.get p).lossAt r * S (.inl p)
    = X r.succ % (2 ^ (w * (k + 2) + 1)) ^ n
      + ∑ p : Fin P.length, (P.get p).gainAt r * S (.inl p)) ∧
  (∀ p, (P.get p).branches = 0 → S (.inr p) = 0) ∧
  (∀ r, X r.succ % (2 ^ (w * (k + 2) + 1)) ^ n
      + (∑ p : Fin P.length, (P.get p).lossAt r * S (.inr p)) * (2 ^ w - 1) + Zres r
    = laneMaskAt (w * (k + 2) + 1) w n) ∧
  (∀ r, Nat.IsBinarySubmask (Zres r) (laneMaskAt (w * (k + 2) + 1) w n)) ∧
  (∀ r, X r.succ % (2 ^ (w * (k + 2) + 1)) ^ n
    = Res r + ∑ p : Fin P.length, (P.get p).lossAt r * S (.inl p)) ∧
  (∀ r, Nat.IsBinarySubmask (Res r) (laneMaskAt (w * (k + 2) + 1) w n)) ∧
  (∀ c, S c = 0 ∨ branchTgt P c < 2 ^ w)

/-! ### Soundness -/

/-- **Soundness of the global system.** -/
theorem globalConditionsK_sound {X : Fin (k + 2) → ℕ}
    {S : Fin P.length ⊕ Fin P.length → ℕ} {Res Zres : Fin (k + 1) → ℕ}
    (h : GlobalConditionsK P w n R X S Res Zres) :
    P.length < 2 ^ w ∧
      Nat.IsBinarySubmask R (guardMask (w * (k + 2)) (n + 1)) ∧
      ∀ i < n, EncodedStep P w (configField (w * (k + 2) + 1) R i)
        (configField (w * (k + 2) + 1) R (i + 1)) := by
  obtain ⟨hlen, hmX, hR, hmS, hsum, hpcEq, hjump, hupd, hzb, hzeq, hzm, hres, hresm, htgt⟩ := h
  have hwW : w ≤ w * (k + 2) + 1 := by nlinarith
  have h1W : 1 ≤ w * (k + 2) + 1 := by omega
  have hwlt : (2 : ℕ) ^ w < 2 ^ (w * (k + 2) + 1) := two_pow_lt_block w k
  have hpowmul : ((2 : ℕ) ^ w) ^ (k + 2) = 2 ^ (w * (k + 2)) := by rw [← pow_mul]
  have hstep : (2 : ℕ) ^ (w * (k + 2)) < 2 ^ (w * (k + 2) + 1) :=
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  -- normalise every packed witness once
  have eX : ∀ j, X j = fieldsCode (w * (k + 2) + 1)
      (fun i : Fin (n + 1) => configField (w * (k + 2) + 1) (X j) i) :=
    fun j => (lane_normAt hwW (hmX j)).1
  have bX : ∀ j, ∀ i : Fin (n + 1), configField (w * (k + 2) + 1) (X j) i < 2 ^ w :=
    fun j => (lane_normAt hwW (hmX j)).2
  have eS : ∀ c, S c = fieldsCode (w * (k + 2) + 1)
      (fun i : Fin n => configField (w * (k + 2) + 1) (S c) i) :=
    fun c => (selector_normAt h1W (hmS c)).1
  have bS : ∀ c, ∀ i : Fin n, configField (w * (k + 2) + 1) (S c) i < 2 :=
    fun c => (selector_normAt h1W (hmS c)).2
  have eRes : ∀ r, Res r = fieldsCode (w * (k + 2) + 1)
      (fun i : Fin n => configField (w * (k + 2) + 1) (Res r) i) :=
    fun r => (lane_normAt hwW (hresm r)).1
  have bRes : ∀ r, ∀ i : Fin n, configField (w * (k + 2) + 1) (Res r) i < 2 ^ w :=
    fun r => (lane_normAt hwW (hresm r)).2
  have bZres : ∀ r, ∀ i : Fin n, configField (w * (k + 2) + 1) (Zres r) i < 2 ^ w :=
    fun r => (lane_normAt hwW (hzm r)).2
  have eZres : ∀ r, Zres r = fieldsCode (w * (k + 2) + 1)
      (fun i : Fin n => configField (w * (k + 2) + 1) (Zres r) i) :=
    fun r => (lane_normAt hwW (hzm r)).1
  -- the lanes reassemble `R` blockwise
  have hbd : ∀ i : Fin (n + 1),
      fieldsCode w (fun j : Fin (k + 2) => configField (w * (k + 2) + 1) (X j) i)
        < 2 ^ (w * (k + 2) + 1) := by
    intro i
    have h1 := fieldsCode_lt (w := w) (fun j : Fin (k + 2) => bX j i)
    omega
  have hRe : R = fieldsCode (w * (k + 2) + 1) (fun i : Fin (n + 1) =>
      fieldsCode w (fun j : Fin (k + 2) => configField (w * (k + 2) + 1) (X j) i)) := by
    rw [hR, show (∑ j : Fin (k + 2), (2 ^ w) ^ (j : ℕ) * X j)
        = ∑ j : Fin (k + 2), (2 ^ w) ^ (j : ℕ) * fieldsCode (w * (k + 2) + 1)
          (fun i : Fin (n + 1) => configField (w * (k + 2) + 1) (X j) i) from
      Finset.sum_congr rfl fun j _ => congrArg _ (eX j),
      fieldsCode_sum_smul]
    exact congrArg _ (funext fun i => (fieldsCode_eq_sum w _).symm)
  have hblk : ∀ i : Fin (n + 1), configField (w * (k + 2) + 1) R i
      = fieldsCode w (fun j : Fin (k + 2) => configField (w * (k + 2) + 1) (X j) i) := by
    intro i
    rw [hRe, field_fieldsCode hbd i]
  have hRblk : ∀ i : Fin (n + 1), configField (w * (k + 2) + 1) R i < 2 ^ (w * (k + 2)) := by
    intro i
    rw [hblk i]
    have h1 := fieldsCode_lt (w := w) (fun j : Fin (k + 2) => bX j i)
    omega
  have hRlt : R < (2 ^ (w * (k + 2) + 1)) ^ (n + 1) := by
    rw [hRe]
    exact fieldsCode_lt hbd
  refine ⟨hlen, isBinarySubmask_guardMask_iff.mpr ⟨hRlt, fun i hi => hRblk ⟨i, hi⟩⟩, ?_⟩
  -- decode: each lane is read off directly
  set cs : ℕ → Config (k + 1) :=
    fun i => decodeConfig w (configField (w * (k + 2) + 1) R i) with hcs
  have hcode : ∀ i : Fin (n + 1), configCode w (cs i) = configField (w * (k + 2) + 1) R i :=
    fun i => configCode_decodeConfig (by simpa using hRblk i)
  have hfitcs : ∀ i, FitsConfig w (cs i) := fun _ => fits_decodeConfig
  have hlane : ∀ (i : Fin (n + 1)) (j : Fin (k + 2)),
      configField w (configField (w * (k + 2) + 1) R i) (j : ℕ)
        = configField (w * (k + 2) + 1) (X j) i := by
    intro i j
    rw [hblk i, field_fieldsCode (fun j => bX j i) j]
  have hpcv : ∀ i : Fin (n + 1), (cs i).pc = configField (w * (k + 2) + 1) (X 0) i := by
    intro i
    change configField w (configField (w * (k + 2) + 1) R i) 0 = _
    exact hlane i 0
  have hregv : ∀ (i : Fin (n + 1)) (r : Fin (k + 1)),
      (cs i).regs r = configField (w * (k + 2) + 1) (X r.succ) i := by
    intro i r
    change configField w (configField (w * (k + 2) + 1) R i) ((r : ℕ) + 1) = _
    exact hlane i r.succ
  -- the selectors are one-hot in every block
  have hone : ∀ i : Fin n,
      (∑ c : Fin P.length ⊕ Fin P.length, configField (w * (k + 2) + 1) (S c) i) = 1 := by
    have hbit : bitMaskAt (w * (k + 2) + 1) n
        = fieldsCode (w * (k + 2) + 1) (fun _ : Fin n => 1) := by
      rw [fieldsCode_const]; simp [bitMaskAt]
    have hkey : fieldsCode (w * (k + 2) + 1)
        (fun i : Fin n => ∑ c : Fin P.length ⊕ Fin P.length,
          configField (w * (k + 2) + 1) (S c) i)
        = fieldsCode (w * (k + 2) + 1) (fun _ : Fin n => 1) := by
      rw [← fieldsCode_sum (w * (k + 2) + 1) Finset.univ
        (fun c => fun i : Fin n => configField (w * (k + 2) + 1) (S c) i),
        show (∑ c : Fin P.length ⊕ Fin P.length, fieldsCode (w * (k + 2) + 1)
            (fun i : Fin n => configField (w * (k + 2) + 1) (S c) i))
            = ∑ c : Fin P.length ⊕ Fin P.length, S c from
          Finset.sum_congr rfl fun c _ => (eS c).symm, hsum, hbit]
    have hcard : Fintype.card (Fin P.length ⊕ Fin P.length) = 2 * P.length := by
      rw [Fintype.card_sum, Fintype.card_fin]; ring
    have h2L : 2 * P.length < 2 ^ (w * (k + 2) + 1) := two_mul_length_lt_block hlen
    have hbdd : ∀ i : Fin n,
        (∑ c : Fin P.length ⊕ Fin P.length, configField (w * (k + 2) + 1) (S c) i)
          < 2 ^ (w * (k + 2) + 1) := by
      intro i
      have hle : (∑ c : Fin P.length ⊕ Fin P.length, configField (w * (k + 2) + 1) (S c) i)
          ≤ ∑ _c : Fin P.length ⊕ Fin P.length, 1 :=
        Finset.sum_le_sum fun c _ => by have := bS c i; omega
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, hcard] at hle
      omega
    have hone_lt : (1 : ℕ) < 2 ^ (w * (k + 2) + 1) := by
      calc (1 : ℕ) < 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (w * (k + 2) + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact fun i => congrFun (fieldsCode_injective hbdd (fun _ => hone_lt) hkey) i
  have honeL : ∀ i : Fin n, (∑ p : Fin P.length,
      (configField (w * (k + 2) + 1) (S (.inl p)) i
        + configField (w * (k + 2) + 1) (S (.inr p)) i)) = 1 := by
    intro i
    calc (∑ p : Fin P.length, (configField (w * (k + 2) + 1) (S (.inl p)) i
          + configField (w * (k + 2) + 1) (S (.inr p)) i))
        = (∑ p : Fin P.length, configField (w * (k + 2) + 1) (S (.inl p)) i)
            + ∑ p : Fin P.length, configField (w * (k + 2) + 1) (S (.inr p)) i :=
          Finset.sum_add_distrib
      _ = ∑ c : Fin P.length ⊕ Fin P.length, configField (w * (k + 2) + 1) (S c) i :=
          (Fintype.sum_sum_type (fun c => configField (w * (k + 2) + 1) (S c) i)).symm
      _ = 1 := hone i
  -- truncation and shift, for every lane
  have hmod : ∀ j : Fin (k + 2), X j % (2 ^ (w * (k + 2) + 1)) ^ n
      = fieldsCode (w * (k + 2) + 1)
        (fun i : Fin n => configField (w * (k + 2) + 1) (X j) i) := by
    intro j
    conv_lhs => rw [eX j]
    exact fieldsCode_mod_pow (fun i => lt_trans (bX j i) hwlt)
  have hdiv : ∀ j : Fin (k + 2), X j / 2 ^ (w * (k + 2) + 1)
      = fieldsCode (w * (k + 2) + 1)
        (fun i : Fin n => configField (w * (k + 2) + 1) (X j) ((i : ℕ) + 1)) := by
    intro j
    conv_lhs => rw [eX j]
    exact fieldsCode_div _ _ (lt_trans (bX j 0) hwlt)
  -- the sub-sums, blockwise
  have hsubA : ∀ (g : Fin P.length → ℕ), (∀ p, g p ≤ 1) → ∀ i : Fin n,
      (∑ p : Fin P.length, g p * configField (w * (k + 2) + 1) (S (.inl p)) i) ≤ 1 :=
    fun g hg i => (subSum_le_one hg (honeL i)).1
  have hsubZ : ∀ (g : Fin P.length → ℕ), (∀ p, g p ≤ 1) → ∀ i : Fin n,
      (∑ p : Fin P.length, g p * configField (w * (k + 2) + 1) (S (.inr p)) i) ≤ 1 :=
    fun g hg i => (subSum_le_one hg (honeL i)).2
  have hlossle : ∀ r : Fin (k + 1), ∀ p : Fin P.length, (P.get p).lossAt r ≤ 1 :=
    fun r p => Instr.lossAt_le_one r _
  have hgainle : ∀ r : Fin (k + 1), ∀ p : Fin P.length, (P.get p).gainAt r ≤ 1 :=
    fun r p => Instr.gainAt_le_one r _
  -- the aggregate equations, blockwise
  have hA : ∀ i : Fin n, configField (w * (k + 2) + 1) (X 0) i
      = ∑ p : Fin P.length, (p : ℕ) * (configField (w * (k + 2) + 1) (S (.inl p)) i
        + configField (w * (k + 2) + 1) (S (.inr p)) i) := by
    have heq : (∑ c : Fin P.length ⊕ Fin P.length, branchIdx P c * fieldsCode (w * (k + 2) + 1)
        (fun i : Fin n => configField (w * (k + 2) + 1) (S c) i))
        = fieldsCode (w * (k + 2) + 1)
          (fun i : Fin n => configField (w * (k + 2) + 1) (X 0) i) := by
      rw [← hmod 0, hpcEq]
      exact Finset.sum_congr rfl fun c _ => congrArg _ (eS c).symm
    have hkey := (fieldsCode_selected_smul_eq_iff (m := branchIdx P) hone
      (fun c _ => Or.inr (lt_trans (branchIdx_lt hlen c) hwlt))
      (fun i => lt_trans (bX 0 i.castSucc) hwlt)).mp heq
    intro i
    calc configField (w * (k + 2) + 1) (X 0) i
        = ∑ c : Fin P.length ⊕ Fin P.length,
            branchIdx P c * configField (w * (k + 2) + 1) (S c) i := (hkey i).symm
      _ = (∑ p : Fin P.length,
            branchIdx P (.inl p) * configField (w * (k + 2) + 1) (S (.inl p)) i)
            + ∑ p : Fin P.length,
              branchIdx P (.inr p) * configField (w * (k + 2) + 1) (S (.inr p)) i :=
          Fintype.sum_sum_type (fun c => branchIdx P c * configField (w * (k + 2) + 1) (S c) i)
      _ = ∑ p : Fin P.length, ((p : ℕ) * configField (w * (k + 2) + 1) (S (.inl p)) i
            + (p : ℕ) * configField (w * (k + 2) + 1) (S (.inr p)) i) :=
          Finset.sum_add_distrib.symm
      _ = ∑ p : Fin P.length, (p : ℕ) * (configField (w * (k + 2) + 1) (S (.inl p)) i
            + configField (w * (k + 2) + 1) (S (.inr p)) i) :=
          Finset.sum_congr rfl fun p _ => (Nat.mul_add _ _ _).symm
  have hB : ∀ i : Fin n, configField (w * (k + 2) + 1) (X 0) ((i : ℕ) + 1)
      = ∑ p : Fin P.length, ((P.get p).jumpPos * configField (w * (k + 2) + 1) (S (.inl p)) i
        + (P.get p).jumpZero * configField (w * (k + 2) + 1) (S (.inr p)) i) := by
    have heq : (∑ c : Fin P.length ⊕ Fin P.length, branchTgt P c * fieldsCode (w * (k + 2) + 1)
        (fun i : Fin n => configField (w * (k + 2) + 1) (S c) i))
        = fieldsCode (w * (k + 2) + 1)
          (fun i : Fin n => configField (w * (k + 2) + 1) (X 0) ((i : ℕ) + 1)) := by
      rw [← hdiv 0, hjump]
      exact Finset.sum_congr rfl fun c _ => congrArg _ (eS c).symm
    have hkey := (fieldsCode_selected_smul_eq_iff (m := branchTgt P) hone
      (fun c _ => by
        rcases htgt c with hzero | hfit
        · exact Or.inl fun i => by rw [hzero]; simp [configField]
        · exact Or.inr (lt_trans hfit hwlt))
      (fun i => by
        have h1 : configField (w * (k + 2) + 1) (X 0) ((i : ℕ) + 1) < 2 ^ w :=
          bX 0 ⟨(i : ℕ) + 1, by omega⟩
        exact lt_trans h1 hwlt)).mp heq
    intro i
    calc configField (w * (k + 2) + 1) (X 0) ((i : ℕ) + 1)
        = ∑ c : Fin P.length ⊕ Fin P.length,
            branchTgt P c * configField (w * (k + 2) + 1) (S c) i := (hkey i).symm
      _ = (∑ p : Fin P.length,
            branchTgt P (.inl p) * configField (w * (k + 2) + 1) (S (.inl p)) i)
            + ∑ p : Fin P.length,
              branchTgt P (.inr p) * configField (w * (k + 2) + 1) (S (.inr p)) i :=
          Fintype.sum_sum_type (fun c => branchTgt P c * configField (w * (k + 2) + 1) (S c) i)
      _ = ∑ p : Fin P.length,
            ((P.get p).jumpPos * configField (w * (k + 2) + 1) (S (.inl p)) i
              + (P.get p).jumpZero * configField (w * (k + 2) + 1) (S (.inr p)) i) :=
          Finset.sum_add_distrib.symm
  have hC : ∀ (r : Fin (k + 1)) (i : Fin n),
      configField (w * (k + 2) + 1) (X r.succ) ((i : ℕ) + 1)
        + ∑ p : Fin P.length,
          (P.get p).lossAt r * configField (w * (k + 2) + 1) (S (.inl p)) i
      = configField (w * (k + 2) + 1) (X r.succ) i
        + ∑ p : Fin P.length,
          (P.get p).gainAt r * configField (w * (k + 2) + 1) (S (.inl p)) i := by
    intro r
    have heq : fieldsCode (w * (k + 2) + 1)
        (fun i : Fin n => configField (w * (k + 2) + 1) (X r.succ) ((i : ℕ) + 1)
          + ∑ p : Fin P.length,
            (P.get p).lossAt r * configField (w * (k + 2) + 1) (S (.inl p)) i)
        = fieldsCode (w * (k + 2) + 1)
          (fun i : Fin n => configField (w * (k + 2) + 1) (X r.succ) i
            + ∑ p : Fin P.length,
              (P.get p).gainAt r * configField (w * (k + 2) + 1) (S (.inl p)) i) := by
      rw [← fieldsCode_add, ← fieldsCode_add, ← fieldsCode_sum_smul, ← fieldsCode_sum_smul,
        ← hdiv r.succ, ← hmod r.succ,
        show (∑ p : Fin P.length, (P.get p).lossAt r * fieldsCode (w * (k + 2) + 1)
            (fun i : Fin n => configField (w * (k + 2) + 1) (S (.inl p)) i))
          = ∑ p : Fin P.length, (P.get p).lossAt r * S (.inl p) from
            Finset.sum_congr rfl fun p _ => congrArg _ (eS _).symm,
        show (∑ p : Fin P.length, (P.get p).gainAt r * fieldsCode (w * (k + 2) + 1)
            (fun i : Fin n => configField (w * (k + 2) + 1) (S (.inl p)) i))
          = ∑ p : Fin P.length, (P.get p).gainAt r * S (.inl p) from
            Finset.sum_congr rfl fun p _ => congrArg _ (eS _).symm]
      exact hupd r
    refine fun i => congrFun (fieldsCode_injective (fun i => ?_) (fun i => ?_) heq) i
    · have h1 : configField (w * (k + 2) + 1) (X r.succ) ((i : ℕ) + 1) < 2 ^ w :=
        bX r.succ ⟨(i : ℕ) + 1, by omega⟩
      have h2 := hsubA (fun p => (P.get p).lossAt r) (hlossle r) i
      omega
    · have h1 : configField (w * (k + 2) + 1) (X r.succ) (i : ℕ) < 2 ^ w :=
        bX r.succ i.castSucc
      have h2 := hsubA (fun p => (P.get p).gainAt r) (hgainle r) i
      omega
  have hD : ∀ (r : Fin (k + 1)) (i : Fin n),
      configField (w * (k + 2) + 1) (X r.succ) i
      + (∑ p : Fin P.length,
          (P.get p).lossAt r * configField (w * (k + 2) + 1) (S (.inr p)) i) * (2 ^ w - 1)
      + configField (w * (k + 2) + 1) (Zres r) i = 2 ^ w - 1 := by
    intro r
    have hlaneEq : laneMaskAt (w * (k + 2) + 1) w n
        = fieldsCode (w * (k + 2) + 1) (fun _ : Fin n => 2 ^ w - 1) :=
      (fieldsCode_const _ _).symm
    have heq : fieldsCode (w * (k + 2) + 1)
        (fun i : Fin n => configField (w * (k + 2) + 1) (X r.succ) i
          + (∑ p : Fin P.length,
              (P.get p).lossAt r * configField (w * (k + 2) + 1) (S (.inr p)) i) * (2 ^ w - 1)
          + configField (w * (k + 2) + 1) (Zres r) i)
        = fieldsCode (w * (k + 2) + 1) (fun _ : Fin n => 2 ^ w - 1) := by
      rw [← fieldsCode_add, ← fieldsCode_add, ← hlaneEq, ← hzeq r, ← hmod r.succ, ← eZres r,
        show (fun i : Fin n => (∑ p : Fin P.length,
            (P.get p).lossAt r * configField (w * (k + 2) + 1) (S (.inr p)) i) * (2 ^ w - 1))
          = (fun i : Fin n => (2 ^ w - 1) * ∑ p : Fin P.length,
            (P.get p).lossAt r * configField (w * (k + 2) + 1) (S (.inr p)) i) from
            funext fun i => Nat.mul_comm _ _,
        ← fieldsCode_smul, ← fieldsCode_sum_smul,
        show (∑ p : Fin P.length, (P.get p).lossAt r * fieldsCode (w * (k + 2) + 1)
            (fun i : Fin n => configField (w * (k + 2) + 1) (S (.inr p)) i))
          = ∑ p : Fin P.length, (P.get p).lossAt r * S (.inr p) from
            Finset.sum_congr rfl fun p _ => congrArg _ (eS _).symm]
      rw [Nat.mul_comm (2 ^ w - 1)
        (∑ p : Fin P.length, (P.get p).lossAt r * S (.inr p))]
    refine fun i => congrFun (fieldsCode_injective (fun i => ?_)
      (fun _ => lt_trans (by omega : 2 ^ w - 1 < 2 ^ w) hwlt) heq) i
    have h1 : configField (w * (k + 2) + 1) (X r.succ) (i : ℕ) < 2 ^ w := bX r.succ i.castSucc
    exact zero_carry_block h1 (hsubZ (fun p => (P.get p).lossAt r) (hlossle r) i) (bZres r i)
  have hE : ∀ (r : Fin (k + 1)) (i : Fin n),
      configField (w * (k + 2) + 1) (X r.succ) i
        = configField (w * (k + 2) + 1) (Res r) i
          + ∑ p : Fin P.length,
            (P.get p).lossAt r * configField (w * (k + 2) + 1) (S (.inl p)) i := by
    intro r
    have heq : fieldsCode (w * (k + 2) + 1)
        (fun i : Fin n => configField (w * (k + 2) + 1) (X r.succ) i)
        = fieldsCode (w * (k + 2) + 1)
          (fun i : Fin n => configField (w * (k + 2) + 1) (Res r) i
            + ∑ p : Fin P.length,
              (P.get p).lossAt r * configField (w * (k + 2) + 1) (S (.inl p)) i) := by
      rw [← fieldsCode_add, ← fieldsCode_sum_smul, ← hmod r.succ, ← eRes r,
        show (∑ p : Fin P.length, (P.get p).lossAt r * fieldsCode (w * (k + 2) + 1)
            (fun i : Fin n => configField (w * (k + 2) + 1) (S (.inl p)) i))
          = ∑ p : Fin P.length, (P.get p).lossAt r * S (.inl p) from
            Finset.sum_congr rfl fun p _ => congrArg _ (eS _).symm]
      exact hres r
    refine fun i => congrFun (fieldsCode_injective
      (fun i => lt_trans (show configField (w * (k + 2) + 1) (X r.succ) (i : ℕ) < 2 ^ w from
        bX r.succ i.castSucc) hwlt) (fun i => ?_) heq) i
    have h1 : configField (w * (k + 2) + 1) (Res r) (i : ℕ) < 2 ^ w := bRes r i
    have h2 := hsubA (fun p => (P.get p).lossAt r) (hlossle r) i
    omega
  -- assemble
  intro i hi
  rw [show configField (w * (k + 2) + 1) R i = configCode w (cs i) from (hcode ⟨i, by omega⟩).symm,
    show configField (w * (k + 2) + 1) R (i + 1) = configCode w (cs (i + 1)) from
      (hcode ⟨i + 1, by omega⟩).symm]
  refine (blockStepK_iff P w n cs hfitcs).mpr
    ⟨fun i p => configField (w * (k + 2) + 1) (S (.inl p)) i,
      fun i p => configField (w * (k + 2) + 1) (S (.inr p)) i,
      fun i r => configField (w * (k + 2) + 1) (Res r) i, ?_⟩ i hi
  intro j hj
  dsimp only
  refine ⟨honeL ⟨j, hj⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (cs j).pc = configField (w * (k + 2) + 1) (X 0) j from hpcv ⟨j, by omega⟩]
    exact hA ⟨j, hj⟩
  · rw [show (cs (j + 1)).pc = configField (w * (k + 2) + 1) (X 0) (j + 1) from
      hpcv ⟨j + 1, by omega⟩]
    exact hB ⟨j, hj⟩
  · intro r
    rw [show (cs (j + 1)).regs r = configField (w * (k + 2) + 1) (X r.succ) (j + 1) from
        hregv ⟨j + 1, by omega⟩ r,
      show (cs j).regs r = configField (w * (k + 2) + 1) (X r.succ) j from hregv ⟨j, by omega⟩ r]
    exact hC r ⟨j, hj⟩
  · intro p
    dsimp only
    rcases Nat.eq_zero_or_pos ((P.get p).branches) with hz | hz
    · rw [hzb p hz]
      simp [configField]
    · have h1 : configField (w * (k + 2) + 1) (S (.inr p)) j < 2 := bS (.inr p) ⟨j, hj⟩
      omega
  · intro r hzsum
    have hd := hD r ⟨j, hj⟩
    dsimp only at hd
    rw [hzsum, one_mul] at hd
    rw [show (cs j).regs r = configField (w * (k + 2) + 1) (X r.succ) j from hregv ⟨j, by omega⟩ r]
    have h1 : configField (w * (k + 2) + 1) (X r.succ) j < 2 ^ w :=
      bX r.succ (⟨j, by omega⟩ : Fin (n + 1))
    have h2 : configField (w * (k + 2) + 1) (Zres r) j < 2 ^ w := bZres r (⟨j, hj⟩ : Fin n)
    have h3 : 0 < (2 : ℕ) ^ w := Nat.two_pow_pos w
    omega
  · intro r
    rw [show (cs j).regs r = configField (w * (k + 2) + 1) (X r.succ) j from hregv ⟨j, by omega⟩ r]
    exact hE r ⟨j, hj⟩
  · exact fun r => bRes r ⟨j, hj⟩
  · intro p hA1
    dsimp only at hA1
    rcases htgt (.inl p) with hzero | hfit
    · rw [hzero] at hA1; simp [configField] at hA1
    · exact hfit
  · intro p hZ1
    dsimp only at hZ1
    rcases htgt (.inr p) with hzero | hfit
    · rw [hzero] at hZ1; simp [configField] at hZ1
    · exact hfit
  · exact (hfitcs (j + 1)).1
  · exact (hfitcs (j + 1)).2

/-! ### Completeness -/

/-- **Completeness of the global system.** -/
theorem globalConditionsK_complete (hlen : P.length < 2 ^ w)
    (hmask : Nat.IsBinarySubmask R (guardMask (w * (k + 2)) (n + 1)))
    (hstep : ∀ i < n, EncodedStep P w (configField (w * (k + 2) + 1) R i)
      (configField (w * (k + 2) + 1) R (i + 1))) :
    ∃ (X : Fin (k + 2) → ℕ) (S : Fin P.length ⊕ Fin P.length → ℕ)
      (Res Zres : Fin (k + 1) → ℕ), GlobalConditionsK P w n R X S Res Zres := by
  have hwW : w ≤ w * (k + 2) + 1 := by nlinarith
  have h1W : 1 ≤ w * (k + 2) + 1 := by omega
  have hwlt : (2 : ℕ) ^ w < 2 ^ (w * (k + 2) + 1) := two_pow_lt_block w k
  obtain ⟨hRlt, hRblk⟩ := isBinarySubmask_guardMask_iff.mp hmask
  have hRlt' : R < (2 ^ (w * (k + 2) + 1)) ^ (n + 1) := hRlt
  set cs : ℕ → Config (k + 1) :=
    fun i => decodeConfig w (configField (w * (k + 2) + 1) R i) with hcs
  have hblkR : ∀ i : Fin (n + 1), configField (w * (k + 2) + 1) R i < 2 ^ (w * (k + 2)) :=
    fun i => hRblk i i.isLt
  have hfitcs : ∀ i, FitsConfig w (cs i) := fun _ => fits_decodeConfig
  have hcode : ∀ i : Fin (n + 1), configCode w (cs i) = configField (w * (k + 2) + 1) R i :=
    fun i => configCode_decodeConfig (by simpa using hblkR i)
  have hstep' : ∀ i < n,
      EncodedStep P w (configCode w (cs i)) (configCode w (cs (i + 1))) := by
    intro i hi
    rw [show configCode w (cs i) = configField (w * (k + 2) + 1) R i from hcode ⟨i, by omega⟩,
      show configCode w (cs (i + 1)) = configField (w * (k + 2) + 1) R (i + 1) from
        hcode ⟨i + 1, by omega⟩]
    exact hstep i hi
  obtain ⟨A, Z, res, hbs⟩ := (blockStepK_iff P w n cs hfitcs).mp hstep'
  have hbs' : ∀ i : Fin n, BlockStepK P w (cs (i : ℕ)).pc (cs ((i : ℕ) + 1)).pc
      (cs (i : ℕ)).regs (cs ((i : ℕ) + 1)).regs (res (i : ℕ)) (A (i : ℕ)) (Z (i : ℕ)) :=
    fun i => hbs i i.isLt
  -- the lane family and the selector family
  set lane : Fin (k + 2) → Fin (n + 1) → ℕ :=
    fun j i => (@Fin.cons (k + 1) (fun _ => ℕ) (cs (i : ℕ)).pc (cs (i : ℕ)).regs) j with hlane
  have hlaneb : ∀ (j : Fin (k + 2)) (i : Fin (n + 1)), lane j i < 2 ^ w := by
    intro j i
    refine Fin.cases ?_ ?_ j
    · simpa [hlane] using (hfitcs (i : ℕ)).1
    · intro r; simpa [hlane] using (hfitcs (i : ℕ)).2 r
  have hlane0 : ∀ i : Fin (n + 1), lane 0 i = (cs (i : ℕ)).pc := fun i => by simp [hlane]
  have hlaneS : ∀ (r : Fin (k + 1)) (i : Fin (n + 1)),
      lane r.succ i = (cs (i : ℕ)).regs r := fun r i => by simp [hlane]
  set selv : Fin P.length ⊕ Fin P.length → Fin n → ℕ :=
    Sum.elim (fun p i => A (i : ℕ) p) (fun p i => Z (i : ℕ) p) with hselv
  have hone : ∀ i : Fin n, (∑ c : Fin P.length ⊕ Fin P.length, selv c i) = 1 := by
    intro i
    calc (∑ c : Fin P.length ⊕ Fin P.length, selv c i)
        = (∑ p : Fin P.length, A (i : ℕ) p) + ∑ p : Fin P.length, Z (i : ℕ) p :=
          Fintype.sum_sum_type (fun c => selv c i)
      _ = ∑ p : Fin P.length, (A (i : ℕ) p + Z (i : ℕ) p) := Finset.sum_add_distrib.symm
      _ = 1 := (hbs' i).1
  have hbnd : ∀ (c : Fin P.length ⊕ Fin P.length) (i : Fin n), selv c i < 2 := by
    intro c i
    have hle : selv c i ≤ ∑ c' : Fin P.length ⊕ Fin P.length, selv c' i :=
      Finset.single_le_sum (f := fun c' => selv c' i) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ c)
    rw [hone i] at hle
    omega
  have hbitEq : bitMaskAt (w * (k + 2) + 1) n
      = fieldsCode (w * (k + 2) + 1) (fun _ : Fin n => 1) := by
    rw [fieldsCode_const]; simp [bitMaskAt]
  have hlaneEq : laneMaskAt (w * (k + 2) + 1) w n
      = fieldsCode (w * (k + 2) + 1) (fun _ : Fin n => 2 ^ w - 1) :=
    (fieldsCode_const _ _).symm
  have hmod : ∀ j : Fin (k + 2),
      (fieldsCode (w * (k + 2) + 1) (lane j)) % (2 ^ (w * (k + 2) + 1)) ^ n
        = fieldsCode (w * (k + 2) + 1) (fun i : Fin n => lane j i.castSucc) :=
    fun j => fieldsCode_mod_pow (fun i => lt_trans (hlaneb j i) hwlt)
  have hdiv : ∀ j : Fin (k + 2),
      (fieldsCode (w * (k + 2) + 1) (lane j)) / 2 ^ (w * (k + 2) + 1)
        = fieldsCode (w * (k + 2) + 1) (fun i : Fin n => lane j i.succ) :=
    fun j => fieldsCode_div _ _ (lt_trans (hlaneb j 0) hwlt)
  -- the zero residual, blockwise
  have hzsum : ∀ (r : Fin (k + 1)) (i : Fin n),
      (∑ p : Fin P.length, (P.get p).lossAt r * Z (i : ℕ) p) ≤ 1 :=
    fun r i => (subSum_le_one (fun p => Instr.lossAt_le_one r _) (hbs' i).1).2
  have hzres : ∀ (r : Fin (k + 1)) (i : Fin n),
      (cs (i : ℕ)).regs r
        + (∑ p : Fin P.length, (P.get p).lossAt r * Z (i : ℕ) p) * (2 ^ w - 1)
        + ((2 ^ w - 1) - ((cs (i : ℕ)).regs r
          + (∑ p : Fin P.length, (P.get p).lossAt r * Z (i : ℕ) p) * (2 ^ w - 1)))
      = 2 ^ w - 1 := by
    intro r i
    have h1 : (cs (i : ℕ)).regs r < 2 ^ w := (hfitcs (i : ℕ)).2 r
    have h2 := hzsum r i
    rcases (by omega : (∑ p : Fin P.length, (P.get p).lossAt r * Z (i : ℕ) p) = 0
        ∨ (∑ p : Fin P.length, (P.get p).lossAt r * Z (i : ℕ) p) = 1) with h | h
    · rw [h]; omega
    · rw [h, (hbs' i).2.2.2.2.2.1 r h]; omega
  refine ⟨fun j => fieldsCode (w * (k + 2) + 1) (lane j),
    fun c => fieldsCode (w * (k + 2) + 1) (selv c),
    fun r => fieldsCode (w * (k + 2) + 1)
      (fun i : Fin n => res (i : ℕ) r),
    fun r => fieldsCode (w * (k + 2) + 1) (fun i : Fin n =>
      (2 ^ w - 1) - ((cs (i : ℕ)).regs r
        + (∑ p : Fin P.length, (P.get p).lossAt r * Z (i : ℕ) p) * (2 ^ w - 1))),
    hlen, fun j => laneOfAt hwW _ (hlaneb j), ?_, fun c => bitOfAt h1W _ (hbnd c), ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `R` is the scaled sum of its lanes
    have h1 : fieldsCode (w * (k + 2) + 1)
        (fun i : Fin (n + 1) => configField (w * (k + 2) + 1) R i) = R :=
      fieldsCode_configField hRlt'
    calc R = fieldsCode (w * (k + 2) + 1) (fun i : Fin (n + 1) => configCode w (cs (i : ℕ))) := by
          rw [← h1]
          exact congrArg _ (funext fun i => (hcode i).symm)
      _ = ∑ j : Fin (k + 2), (2 ^ w) ^ (j : ℕ) * fieldsCode (w * (k + 2) + 1) (lane j) :=
          fieldsCode_configCode_eq_lanes w (fun i : Fin (n + 1) => cs (i : ℕ))
  · -- the branches partition every block
    dsimp only
    rw [fieldsCode_sum (w * (k + 2) + 1) Finset.univ selv, hbitEq]
    exact congrArg _ (funext hone)
  · -- program-counter agreement
    dsimp only
    rw [hmod 0, fieldsCode_sum_smul]
    refine congrArg _ (funext fun i => ?_)
    calc lane 0 i.castSucc = (cs (i : ℕ)).pc := hlane0 i.castSucc
      _ = ∑ p : Fin P.length, (p : ℕ) * (A (i : ℕ) p + Z (i : ℕ) p) := (hbs' i).2.1
      _ = ∑ p : Fin P.length, ((p : ℕ) * A (i : ℕ) p + (p : ℕ) * Z (i : ℕ) p) :=
          Finset.sum_congr rfl fun p _ => Nat.mul_add _ _ _
      _ = (∑ p : Fin P.length, (p : ℕ) * A (i : ℕ) p)
            + ∑ p : Fin P.length, (p : ℕ) * Z (i : ℕ) p := Finset.sum_add_distrib
      _ = ∑ c : Fin P.length ⊕ Fin P.length, branchIdx P c * selv c i :=
          (Fintype.sum_sum_type (fun c => branchIdx P c * selv c i)).symm
  · -- the jump
    dsimp only
    rw [hdiv 0, fieldsCode_sum_smul]
    refine congrArg _ (funext fun i => ?_)
    calc lane 0 i.succ = (cs ((i : ℕ) + 1)).pc := hlane0 i.succ
      _ = ∑ p : Fin P.length, ((P.get p).jumpPos * A (i : ℕ) p
            + (P.get p).jumpZero * Z (i : ℕ) p) := (hbs' i).2.2.1
      _ = (∑ p : Fin P.length, (P.get p).jumpPos * A (i : ℕ) p)
            + ∑ p : Fin P.length, (P.get p).jumpZero * Z (i : ℕ) p := Finset.sum_add_distrib
      _ = ∑ c : Fin P.length ⊕ Fin P.length, branchTgt P c * selv c i :=
          (Fintype.sum_sum_type (fun c => branchTgt P c * selv c i)).symm
  · -- the register updates
    intro r
    dsimp only
    rw [hdiv r.succ, hmod r.succ, fieldsCode_sum_smul, fieldsCode_sum_smul, fieldsCode_add,
      fieldsCode_add]
    refine congrArg _ (funext fun i => ?_)
    rw [hlaneS r i.succ, hlaneS r i.castSucc]
    exact (hbs' i).2.2.2.1 r
  · -- only a decrement takes a zero branch
    intro p hp
    dsimp only
    have hz : ∀ i : Fin n, Z (i : ℕ) p = 0 := by
      intro i
      have := (hbs' i).2.2.2.2.1 p
      omega
    rw [show selv (.inr p) = (fun _ : Fin n => 0) from funext hz]
    simp
  · -- the zero branch
    intro r
    dsimp only
    rw [hmod r.succ, fieldsCode_sum_smul, Nat.mul_comm (fieldsCode (w * (k + 2) + 1)
        (fun i : Fin n => ∑ p : Fin P.length,
          (P.get p).lossAt r * selv (.inr p) i)) (2 ^ w - 1),
      fieldsCode_smul, fieldsCode_add, fieldsCode_add, hlaneEq]
    refine congrArg _ (funext fun i => ?_)
    rw [hlaneS r i.castSucc, Nat.mul_comm (2 ^ w - 1)]
    exact hzres r i
  · intro r
    exact laneOfAt hwW _ fun i => by have := (hfitcs (i : ℕ)).2 r; omega
  · -- the positive residuals
    intro r
    dsimp only
    rw [hmod r.succ, fieldsCode_sum_smul, fieldsCode_add]
    refine congrArg _ (funext fun i => ?_)
    rw [hlaneS r i.castSucc]
    exact (hbs' i).2.2.2.2.2.2.1 r
  · intro r
    exact laneOfAt hwW _ fun i => (hbs' i).2.2.2.2.2.2.2.1 r
  · -- each selected target fits
    intro c
    dsimp only
    by_cases hall : ∀ i : Fin n, selv c i = 0
    · left
      rw [show selv c = (fun _ : Fin n => 0) from funext hall]
      simp
    · right
      push Not at hall
      obtain ⟨i, hi⟩ := hall
      have h1 : selv c i = 1 := by have := hbnd c i; omega
      cases c with
      | inl p => exact (hbs' i).2.2.2.2.2.2.2.2.1 p h1
      | inr p => exact (hbs' i).2.2.2.2.2.2.2.2.2.1 p h1

/-- **The global equivalence, for an arbitrary program on `k + 1` registers.** -/
theorem globalConditionsK_iff (P : Program (k + 1)) (w n R : ℕ) :
    (P.length < 2 ^ w ∧ Nat.IsBinarySubmask R (guardMask (w * (k + 2)) (n + 1)) ∧
        ∀ i < n, EncodedStep P w (configField (w * (k + 2) + 1) R i)
          (configField (w * (k + 2) + 1) R (i + 1))) ↔
      ∃ (X : Fin (k + 2) → ℕ) (S : Fin P.length ⊕ Fin P.length → ℕ)
        (Res Zres : Fin (k + 1) → ℕ), GlobalConditionsK P w n R X S Res Zres := by
  constructor
  · rintro ⟨hlen, hmask, hstep⟩
    exact globalConditionsK_complete hlen hmask hstep
  · rintro ⟨_, _, _, _, h⟩
    exact globalConditionsK_sound h

end RegisterMachine

end Hilbert10


/- Source: Hilbert10.Internal.SelectorRegsDioph, Hilbert10 v2.3.0, Apache-2.0. -/
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/

/-!
# `Aggregation (k + 1)`

#49, phase 4, final layer. `SelectorRegsGlobal` reduced the bounded conjunction of encoded
steps, for an arbitrary `P : Program (k + 1)`, to `GlobalConditionsK`. Representing that
discharges `Aggregation` at every register count.

## What scales and what does not

Compared with `Spike/SelectorProgramDioph`, three witness families are indexed rather than
single: the lanes by `Fin (k + 2)`, and the two residual families by `Fin (k + 1)`. The selector
family is unchanged, and so is the number of *kinds* of condition. Everything that grows does so
as an `ExpDioph.fin_and` or an `ExpTerm.sumTerm` over an index type fixed by the program and its
register count — never by the run length `N`, which is the quantifier the obligation is about.

## Main results

* `RegisterMachine.expDioph_stepBundle_regs` — `StepBundle` for every `P : Program (k + 1)`
* `RegisterMachine.aggregation_succ` — `Aggregation (k + 1)`, for every `k`
* `RegisterMachine.dioph_accepts_regs` — acceptance by any register machine is Diophantine
-/

namespace Hilbert10

namespace RegisterMachine

variable {α : Type} {k : ℕ}

/-- The witness block: the lanes, the branch selectors, the two residual families, and the
geometric sum. -/
abbrev RegsWitness (P : Program (k + 1)) :=
  Fin (k + 2) ⊕ (Fin P.length ⊕ Fin P.length) ⊕ Fin (k + 1) ⊕ Fin (k + 1) ⊕ Unit

namespace RegsWitness

/-- Lane `j`. -/
abbrev lane {P : Program (k + 1)} (j : Fin (k + 2)) : RegsWitness P := .inl j
/-- Branch selector `c`. -/
abbrev sel {P : Program (k + 1)} (c : Fin P.length ⊕ Fin P.length) : RegsWitness P :=
  .inr (.inl c)
/-- Register `r`'s positive residual. -/
abbrev pos {P : Program (k + 1)} (r : Fin (k + 1)) : RegsWitness P := .inr (.inr (.inl r))
/-- Register `r`'s zero residual. -/
abbrev zero {P : Program (k + 1)} (r : Fin (k + 1)) : RegsWitness P :=
  .inr (.inr (.inr (.inl r)))
/-- The geometric sum. -/
abbrev geo {P : Program (k + 1)} : RegsWitness P := .inr (.inr (.inr (.inr ())))

end RegsWitness

open RegsWitness in
/-- The body under the witnesses: the geometric sum is pinned, and the rest is
`GlobalConditionsK` verbatim. -/
def regsBody (P : Program (k + 1)) (N W R : ExpTerm α) :
    Set ((α ⊕ RegsWitness P) → ℕ) :=
  {u | u (.inr geo) * 2 ^ ((W.map Sum.inl).eval u * (k + 2) + 1) + 1
        = u (.inr geo)
          + (2 ^ ((W.map Sum.inl).eval u * (k + 2) + 1)) ^ (N.map Sum.inl).eval u ∧
      GlobalConditionsK P ((W.map Sum.inl).eval u) ((N.map Sum.inl).eval u)
        ((R.map Sum.inl).eval u) (fun j => u (.inr (lane j))) (fun c => u (.inr (sel c)))
        (fun r => u (.inr (pos r))) (fun r => u (.inr (zero r)))}

open RegsWitness in
theorem expDioph_regsBody (P : Program (k + 1)) (N W R : ExpTerm α) :
    ExpDioph (regsBody P N W R) := by
  set W' : ExpTerm (α ⊕ RegsWitness P) := W.map Sum.inl with hW'
  set N' : ExpTerm (α ⊕ RegsWitness P) := N.map Sum.inl with hN'
  set R' : ExpTerm (α ⊕ RegsWitness P) := R.map Sum.inl with hR'
  set pw : ExpTerm (α ⊕ RegsWitness P) := .pow (.const 2) W' with hpw
  set B : ExpTerm (α ⊕ RegsWitness P) :=
    .pow (.const 2) (.add (.mul W' (.const (k + 2))) (.const 1)) with hB
  set Bn : ExpTerm (α ⊕ RegsWitness P) := .pow B N' with hBn
  set vX : Fin (k + 2) → ExpTerm (α ⊕ RegsWitness P) :=
    fun j => .var (.inr (lane j)) with hvX
  set vS : Fin P.length ⊕ Fin P.length → ExpTerm (α ⊕ RegsWitness P) :=
    fun c => .var (.inr (sel c)) with hvS
  set vRes : Fin (k + 1) → ExpTerm (α ⊕ RegsWitness P) :=
    fun r => .var (.inr (pos r)) with hvRes
  set vZres : Fin (k + 1) → ExpTerm (α ⊕ RegsWitness P) :=
    fun r => .var (.inr (zero r)) with hvZres
  set vG : ExpTerm (α ⊕ RegsWitness P) := .var (.inr geo) with hvG
  set laneN : ExpTerm (α ⊕ RegsWitness P) := .mul (.sub pw (.const 1)) vG with hlaneN
  set laneS : ExpTerm (α ⊕ RegsWitness P) :=
    .mul (.sub pw (.const 1)) (.add (.const 1) (.mul B vG)) with hlaneS
  -- the conditions, assembled from the last one back
  have c14 : ExpDioph {u : (α ⊕ RegsWitness P) → ℕ |
      ∀ c, u (.inr (sel c)) = 0 ∨ branchTgt P c < 2 ^ W'.eval u} :=
    ExpDioph.fin_and fun c =>
      ExpDioph.or (ExpDioph.of_eq (s := vS c) (t := .const 0))
        (ExpDioph.of_lt (s := .const (branchTgt P c)) (t := pw))
  have c13 : ExpDioph {u : (α ⊕ RegsWitness P) → ℕ |
      ∀ r, Nat.IsBinarySubmask (u (.inr (pos r))) (laneN.eval u)} :=
    ExpDioph.fin_and fun r => ExpDioph.of_isBinarySubmask (vRes r) laneN
  have c12 : ExpDioph {u : (α ⊕ RegsWitness P) → ℕ |
      ∀ r, (ExpTerm.mod (vX r.succ) Bn).eval u
        = (ExpTerm.add (vRes r) (ExpTerm.sumTerm fun p : Fin P.length =>
            .mul (.const ((P.get p).lossAt r)) (vS (.inl p)))).eval u} :=
    ExpDioph.fin_and fun r => ExpDioph.of_eq
      (s := .mod (vX r.succ) Bn)
      (t := .add (vRes r) (ExpTerm.sumTerm fun p : Fin P.length =>
        .mul (.const ((P.get p).lossAt r)) (vS (.inl p))))
  have c11 : ExpDioph {u : (α ⊕ RegsWitness P) → ℕ |
      ∀ r, Nat.IsBinarySubmask (u (.inr (zero r))) (laneN.eval u)} :=
    ExpDioph.fin_and fun r => ExpDioph.of_isBinarySubmask (vZres r) laneN
  have c10 : ExpDioph {u : (α ⊕ RegsWitness P) → ℕ |
      ∀ r, (ExpTerm.add (.add (.mod (vX r.succ) Bn)
          (.mul (ExpTerm.sumTerm fun p : Fin P.length =>
            .mul (.const ((P.get p).lossAt r)) (vS (.inr p))) (.sub pw (.const 1))))
        (vZres r)).eval u = laneN.eval u} :=
    ExpDioph.fin_and fun r => ExpDioph.of_eq
      (s := .add (.add (.mod (vX r.succ) Bn)
        (.mul (ExpTerm.sumTerm fun p : Fin P.length =>
          .mul (.const ((P.get p).lossAt r)) (vS (.inr p))) (.sub pw (.const 1)))) (vZres r))
      (t := laneN)
  have c9 : ExpDioph {u : (α ⊕ RegsWitness P) → ℕ |
      ∀ p, (P.get p).branches = 0 → u (.inr (sel (.inr p))) = 0} :=
    ExpDioph.fin_and (S := fun p => {u : (α ⊕ RegsWitness P) → ℕ |
      (P.get p).branches = 0 → u (.inr (sel (.inr p))) = 0}) fun p => by
      by_cases hp : (P.get p).branches = 0
      · exact (ExpDioph.of_eq (s := vS (.inr p)) (t := .const 0)).congr fun u => by
          simp only [Set.mem_setOf_eq, hvS, ExpTerm.eval]
          exact ⟨fun h _ => h, fun h => h hp⟩
      · exact ExpDioph.of_true.congr fun u => by
          simp only [Set.mem_univ, true_iff]
          exact fun h => absurd h hp
  have c8 : ExpDioph {u : (α ⊕ RegsWitness P) → ℕ |
      ∀ r, (ExpTerm.add (.div (vX r.succ) B) (ExpTerm.sumTerm fun p : Fin P.length =>
          .mul (.const ((P.get p).lossAt r)) (vS (.inl p)))).eval u
        = (ExpTerm.add (.mod (vX r.succ) Bn) (ExpTerm.sumTerm fun p : Fin P.length =>
          .mul (.const ((P.get p).gainAt r)) (vS (.inl p)))).eval u} :=
    ExpDioph.fin_and fun r => ExpDioph.of_eq
      (s := .add (.div (vX r.succ) B) (ExpTerm.sumTerm fun p : Fin P.length =>
        .mul (.const ((P.get p).lossAt r)) (vS (.inl p))))
      (t := .add (.mod (vX r.succ) Bn) (ExpTerm.sumTerm fun p : Fin P.length =>
        .mul (.const ((P.get p).gainAt r)) (vS (.inl p))))
  have c7 := ExpDioph.and (ExpDioph.of_eq (s := .div (vX 0) B)
    (t := ExpTerm.sumTerm fun c => .mul (.const (branchTgt P c)) (vS c)))
    (ExpDioph.and c8 (ExpDioph.and c9 (ExpDioph.and c10
      (ExpDioph.and c11 (ExpDioph.and c12 (ExpDioph.and c13 c14))))))
  have c6 := ExpDioph.and (ExpDioph.of_eq (s := .mod (vX 0) Bn)
    (t := ExpTerm.sumTerm fun c => .mul (.const (branchIdx P c)) (vS c))) c7
  have c5 := ExpDioph.and
    (ExpDioph.of_eq (s := ExpTerm.sumTerm fun c => vS c) (t := vG)) c6
  have c4 : ExpDioph {u : (α ⊕ RegsWitness P) → ℕ |
      ∀ c, Nat.IsBinarySubmask (u (.inr (sel c))) (vG.eval u)} :=
    ExpDioph.fin_and fun c => ExpDioph.of_isBinarySubmask (vS c) vG
  have c3 := ExpDioph.and (ExpDioph.of_eq (s := R')
    (t := ExpTerm.sumTerm fun j : Fin (k + 2) =>
      .mul (.pow pw (.const (j : ℕ))) (vX j))) (ExpDioph.and c4 c5)
  have c2 : ExpDioph {u : (α ⊕ RegsWitness P) → ℕ |
      ∀ j, Nat.IsBinarySubmask (u (.inr (lane j))) (laneS.eval u)} :=
    ExpDioph.fin_and fun j => ExpDioph.of_isBinarySubmask (vX j) laneS
  have c1 := ExpDioph.and (ExpDioph.of_lt (s := .const P.length) (t := pw))
    (ExpDioph.and c2 c3)
  have c0 := ExpDioph.and
    (ExpDioph.of_eq (s := .add (.mul vG B) (.const 1)) (t := .add vG Bn)) c1
  refine ExpDioph.congr c0 ?_
  intro u
  have hb : (2 : ℕ) ≤ 2 ^ (W'.eval u * (k + 2) + 1) := by
    calc (2 : ℕ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (W'.eval u * (k + 2) + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, regsBody, GlobalConditionsK, laneMaskAt,
    bitMaskAt, geom_succ, hlaneN, hlaneS, hpw, hB, hBn, hvX, hvS, hvRes, hvZres, hvG,
    hW', hN', hR', ExpTerm.eval, ExpTerm.eval_sumTerm]
  constructor
  · rintro ⟨hpin, rest⟩
    have hG := geom_unique hb hpin
    refine ⟨hpin, ?_⟩
    rw [← hG]
    exact rest
  · rintro ⟨hpin, rest⟩
    have hG := geom_unique hb hpin
    refine ⟨hpin, ?_⟩
    rw [← hG] at rest
    exact rest

open RegsWitness in
/-- **The obligation, for every program on `k + 1` registers.** -/
theorem expDioph_stepBundle_regs (P : Program (k + 1)) (N W R : ExpTerm α) :
    ExpDioph (StepBundle P N W R) := by
  refine ExpDioph.congr (ExpDioph.ex (expDioph_regsBody P N W R)) fun v => ?_
  simp only [StepBundle, regsBody, Set.mem_setOf_eq, ExpTerm.eval_map, Sum.elim_comp_inl,
    Sum.elim_inr, show k + 1 + 1 = k + 2 from rfl]
  rw [globalConditionsK_iff]
  constructor
  · rintro ⟨u, _, h⟩
    exact ⟨fun j => u (lane j), fun c => u (sel c), fun r => u (pos r), fun r => u (zero r), h⟩
  · rintro ⟨X, S, Res, Zres, h⟩
    refine ⟨Sum.elim X (Sum.elim S (Sum.elim Res (Sum.elim Zres
      (fun _ => geom (2 ^ (W.eval v * (k + 2) + 1)) (N.eval v))))), geom_spec _ _, h⟩

/-- **`Aggregation` at every register count.** -/
theorem aggregation_succ (k : ℕ) : Aggregation (k + 1) :=
  fun P N W R => expDioph_stepBundle_regs P N W R

/-- **Acceptance by any register machine is Diophantine**, unconditionally. -/
theorem expDioph_accepts_regs (P : Program (k + 1)) (X Y : ExpTerm α) :
    ExpDioph {v : α → ℕ | Accepts P (X.eval v) (Y.eval v)} :=
  expDioph_accepts (aggregation_succ k) P X Y

theorem dioph_accepts_regs (P : Program (k + 1)) (X Y : ExpTerm α) :
    Dioph {v : α → ℕ | Accepts P (X.eval v) (Y.eval v)} :=
  (expDioph_accepts_regs P X Y).dioph

end RegisterMachine

end Hilbert10


/- Source: Hilbert10.DPRM, Hilbert10 v2.3.0, Apache-2.0. -/
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/

/-!
# DPRM on `ℕ`: the machine route's endpoint

Issue #23, first part. Two facts are already available and this file only joins them:

* `exists_machine_graph` (#20) compiles a `Nat.Partrec.Code` into a register machine whose
  accepted relation is the graph of `c.eval`;
* `dioph_accepts_regs` (#21, #49) says acceptance by an arbitrary register machine is
  Diophantine.

Composing them gives the graph of any partial recursive function, and projecting the output
gives its domain. A recursively enumerable predicate on `ℕ` is the domain of such a function,
which is the unary case of DPRM.

## Where the register count goes

`exists_machine_graph` produces a machine on `k + 1` registers, and `dioph_accepts_regs` is
stated for `Program (k + 1)`, so the two fit with no side condition: there is no `Aggregation 0`
to discharge, because a compiled machine always has at least one register.

## From `ℕ` to tuples

A machine consumes one number, while an `n`-ary predicate receives a `Fin n → ℕ`. The bridge is
`TupleCoding`, used in both directions: its decoder is computable, which carries a recursively
enumerable predicate on tuples to one on `ℕ`; its encoder's graph is Diophantine, which carries
the resulting condition back.

## The public statements

`REPred.dioph` and `dioph_iff_rePred` mention only `REPred` and `Dioph`. Nothing about register
machines, packed runs, selectors or `ExpDioph` appears in them, and the tuple coding is an
implementation detail of the proof rather than part of the interface.

## Main results

* `Nat.Partrec.graph_dioph`, `Nat.Partrec.dom_dioph`
* `REPred.dioph_nat` — the unary case
* `REPred.dioph`, `dioph_iff_rePred` — **DPRM**
-/

namespace Hilbert10

open Nat.Partrec (Code)
open RegisterMachine

/-- The graph of a `Nat.Partrec.Code` is Diophantine: compile it, then arithmetise the
machine's accepted relation. -/
theorem dioph_code_graph (c : Code) :
    Dioph {v : Fin 2 → ℕ | v 1 ∈ c.eval (v 0)} := by
  obtain ⟨k, P, hP⟩ := exists_machine_graph c
  have hset : {v : Fin 2 → ℕ | v 1 ∈ c.eval (v 0)} = {v : Fin 2 → ℕ | Accepts P (v 0) (v 1)} :=
    Set.ext fun v => (hP (v 0) (v 1)).symm
  rw [hset]
  exact dioph_accepts_regs P (.var 0) (.var 1)

/-- **The graph of a partial recursive function is Diophantine.** -/
theorem Nat.Partrec.graph_dioph {f : ℕ →. ℕ} (hf : _root_.Nat.Partrec f) :
    Dioph {v : Fin 2 → ℕ | v 1 ∈ f (v 0)} := by
  obtain ⟨c, hc⟩ := Code.exists_code.mp hf
  have hset : {v : Fin 2 → ℕ | v 1 ∈ f (v 0)} = {v : Fin 2 → ℕ | v 1 ∈ c.eval (v 0)} := by
    rw [hc]
  rw [hset]
  exact dioph_code_graph c

/-- **The domain of a partial recursive function is Diophantine.** The output is projected out
as a witness, which is one `ExpDioph.ex` rather than a second arithmetisation. -/
theorem Nat.Partrec.dom_dioph {f : ℕ →. ℕ} (hf : _root_.Nat.Partrec f) :
    Dioph {v : Fin 1 → ℕ | (f (v 0)).Dom} := by
  obtain ⟨c, hc⟩ := Code.exists_code.mp hf
  obtain ⟨k, P, hP⟩ := exists_machine_graph c
  refine (ExpDioph.congr (ExpDioph.ex (expDioph_accepts_regs P
    (.var (Sum.inl 0)) (.var (Sum.inr ())))) fun v => ?_).dioph
  simp only [Set.mem_setOf_eq, Part.dom_iff_mem]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w (), by rw [← hc]; exact (hP (v 0) (w ())).mp hw⟩
  · rintro ⟨y, hy⟩
    exact ⟨fun _ => y, (hP (v 0) y).mpr (by rw [hc]; exact hy)⟩

/-- **DPRM on `ℕ`.** A recursively enumerable predicate on the naturals is Diophantine.

The `Unit`-valued witness of `REPred` is turned into a partial function with the same domain,
exactly as in `HaltingComplete`; its domain is then Diophantine. -/
theorem REPred.dioph_nat {R : ℕ → Prop} (h : REPred R) : Dioph {v : Fin 1 → ℕ | R (v 0)} := by
  have hf : Partrec fun a : ℕ =>
      (Part.assert (R a) fun _ => Part.some ()).map fun _ => (0 : ℕ) :=
    h.map (Computable.const (0 : ℕ)).to₂
  set f : ℕ →. ℕ := fun a => (Part.assert (R a) fun _ => Part.some ()).map fun _ => (0 : ℕ)
    with hf_def
  have hdom : ∀ a, (f a).Dom ↔ R a := by
    intro a
    simp [hf_def, Part.assert]
  have hset : {v : Fin 1 → ℕ | R (v 0)} = {v : Fin 1 → ℕ | (f (v 0)).Dom} :=
    Set.ext fun v => (hdom (v 0)).symm
  rw [hset]
  exact Nat.Partrec.dom_dioph (Partrec.nat_iff.mp hf)

/-! ### From `ℕ` to tuples -/

/-- **DPRM.** A recursively enumerable predicate on `Fin n`-tuples is Diophantine.

The tuple is coded into one number, the unary case is applied to the decoded predicate, and the
coding is imposed by its own Diophantine graph. -/
theorem REPred.dioph {n : ℕ} {R : (Fin n → ℕ) → Prop} (h : REPred R) :
    Dioph {x : Fin n → ℕ | R x} := by
  have hRE : REPred fun z : ℕ => R (tupleDecode n z) :=
    Partrec.comp h (computable_tupleDecode n)
  have h1 : Dioph {v : Fin 1 → ℕ | R (tupleDecode n (v 0))} := REPred.dioph_nat hRE
  have h2 : Dioph {u : (Fin n ⊕ Unit) → ℕ | R (tupleDecode n (u (.inr ())))} :=
    Dioph.reindex_dioph (Fin n ⊕ Unit) (fun _ : Fin 1 => (Sum.inr () : Fin n ⊕ Unit)) h1
  have h3 : Dioph {u : (Fin n ⊕ Unit) → ℕ |
      tupleCode (fun i => u (.inl i)) = u (.inr ())} := (expDioph_tupleCode_graph n).dioph
  refine ((h3.inter h2).ex_dioph).ext fun v => ?_
  simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨x, hcode, hR⟩
    rw [← hcode] at hR
    rwa [tupleDecode_tupleCode] at hR
  · intro hv
    exact ⟨fun _ => tupleCode v, rfl, by rwa [tupleDecode_tupleCode]⟩

/-- **The characterisation.** Over the naturals, Diophantine and recursively enumerable coincide
for predicates on tuples. -/
theorem dioph_iff_rePred {n : ℕ} (R : (Fin n → ℕ) → Prop) :
    Dioph {x : Fin n → ℕ | R x} ↔ REPred R :=
  ⟨Dioph.rePred, REPred.dioph⟩

end Hilbert10


/- Source: Hilbert10.Internal.CodeAlgebra, Hilbert10 v2.3.0, Apache-2.0. -/
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/

/-!
# Arithmetic on encoded polynomials

Issue #28, second piece. The two solvability reductions substitute into a code, so they need to
build codes: constants, variables, sums, products, powers. This is the minimum those consumers
ask for, and it is deliberately **internal** — a wire-format algebra, not the polynomial DSL
parked in #29.

## The one real trap

Exponent vectors are ragged: `[2]` and `[0, 3]` are the same polynomial's monomials with
different presentations, and a trailing zero is invisible. So multiplying two monomials means
adding exponent vectors **with zero-extension**, and `List.zipWith` is wrong — it truncates to
the shorter vector, silently discarding the tail of the longer one.

`addExponents` is that operation, and `evalMonomialInt_addExponents` is the theorem everything
else rests on: once monomial multiplication is right, convolution multiplication of codes is
list-sum distributivity.

## One evaluation, two readings

Every law is proved for `evalInt` and then *derived* for `eval` through
`evalInt_map_natCast`, rather than proved twice. The natural evaluation is the integer one at a
cast assignment, so there is nothing separate to check.

## Not here

No general renaming. With the original variables in the first block, extending an assignment
leaves a code's value unchanged, and both consumers can build the variables they need directly
at the indices they want. If a consumer ever asks for a rename, add it then.

## Main definitions

* `Hilbert10.PolynomialCode.addExponents` — zero-extended pointwise addition
* `Hilbert10.PolynomialCode.const`, `X`, `add`, `neg`, `mul`, `pow`
-/

namespace Hilbert10

namespace PolynomialCode

/-! ### Zero-extended exponent addition -/

/-- Pointwise addition of exponent vectors, extending the shorter with zeros. `List.zipWith`
would truncate instead, which drops the longer vector's tail. -/
def addExponents : MonomialCode → MonomialCode → MonomialCode
  | [], f => f
  | e :: es, [] => e :: es
  | a :: es, b :: fs => (a + b) :: addExponents es fs

@[simp] theorem addExponents_nil_left (f : MonomialCode) : addExponents [] f = f := rfl

@[simp] theorem addExponents_nil_right : ∀ e : MonomialCode, addExponents e [] = e
  | [] => rfl
  | _ :: _ => rfl

/-- **Monomial multiplication is exponent addition.** Everything else in this file reduces to
this and list-sum distributivity. -/
theorem evalMonomialInt_addExponents :
    ∀ (e f : MonomialCode) (x : List ℤ),
      evalMonomialInt (addExponents e f) x = evalMonomialInt e x * evalMonomialInt f x
  | [], f, x => by simp [evalMonomialInt]
  | e :: es, [], x => by simp [evalMonomialInt]
  | a :: es, b :: fs, [] => by
    simp only [addExponents, evalMonomialInt, evalMonomialInt_addExponents es fs [], pow_add]
    ring
  | a :: es, b :: fs, v :: vs => by
    simp only [addExponents, evalMonomialInt, evalMonomialInt_addExponents es fs vs, pow_add]
    ring

/-! ### The operations -/

/-- The zero polynomial. -/
def zero : PolynomialCode := ⟨[]⟩

/-- A constant. -/
def const (c : ℤ) : PolynomialCode := ⟨[(c, [])]⟩

/-- The polynomial `1`. -/
def one : PolynomialCode := const 1

/-- The variable with index `i`. -/
def X (i : ℕ) : PolynomialCode := ⟨[(1, List.replicate i 0 ++ [1])]⟩

/-- Sum: sparse representations concatenate. -/
def add (p q : PolynomialCode) : PolynomialCode := ⟨p.terms ++ q.terms⟩

/-- Negation: negate every coefficient. -/
def neg (p : PolynomialCode) : PolynomialCode := ⟨p.terms.map fun t => (-t.1, t.2)⟩

/-- Product: convolution of the term lists, multiplying coefficients and adding exponents. -/
def mul (p q : PolynomialCode) : PolynomialCode :=
  ⟨p.terms.flatMap fun t => q.terms.map fun s => (t.1 * s.1, addExponents t.2 s.2)⟩

/-- Powers, by structural recursion. -/
def npow (p : PolynomialCode) : ℕ → PolynomialCode
  | 0 => one
  | n + 1 => mul p (npow p n)

/-! ### Evaluation laws, at an integer assignment -/

@[simp] theorem evalInt_zero (x : List ℤ) : evalInt zero x = 0 := rfl

@[simp] theorem evalInt_const (c : ℤ) (x : List ℤ) : evalInt (const c) x = c := by
  simp [evalInt, const, evalMonomialInt]

@[simp] theorem evalInt_one (x : List ℤ) : evalInt one x = 1 := by simp [one]

theorem evalMonomialInt_X : ∀ (i : ℕ) (x : List ℤ),
    evalMonomialInt (List.replicate i 0 ++ [1]) x = x.getD i 0
  | 0, [] => by simp [evalMonomialInt]
  | 0, v :: vs => by simp [evalMonomialInt]
  | i + 1, [] => by
    have ih := evalMonomialInt_X i ([] : List ℤ)
    simp only [List.replicate_succ, List.cons_append, evalMonomialInt, ih]
    simp
  | i + 1, v :: vs => by
    have ih := evalMonomialInt_X i vs
    simp only [List.replicate_succ, List.cons_append, evalMonomialInt, ih]
    simp

@[simp] theorem evalInt_X (i : ℕ) (x : List ℤ) : evalInt (X i) x = x.getD i 0 := by
  simp [evalInt, X, evalMonomialInt_X]

@[simp] theorem evalInt_add (p q : PolynomialCode) (x : List ℤ) :
    evalInt (add p q) x = evalInt p x + evalInt q x := by
  simp [evalInt, add]

@[simp] theorem evalInt_neg (p : PolynomialCode) (x : List ℤ) :
    evalInt (neg p) x = -evalInt p x := by
  simp only [evalInt, neg, List.map_map, Function.comp_def]
  induction p.terms with
  | nil => simp
  | cons t ts ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem sum_map_const_mul {α : Type*} (c : ℤ) (l : List α) (h : α → ℤ) :
    (l.map fun s => c * h s).sum = c * (l.map h).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]

@[simp] theorem evalInt_mul (p q : PolynomialCode) (x : List ℤ) :
    evalInt (mul p q) x = evalInt p x * evalInt q x := by
  obtain ⟨ts⟩ := p
  simp only [evalInt, mul]
  induction ts with
  | nil => simp
  | cons t ts ih =>
    have hterm : (List.map (fun s : ℤ × MonomialCode =>
        (t.1 * s.1) * evalMonomialInt (addExponents t.2 s.2) x) q.terms).sum
        = (t.1 * evalMonomialInt t.2 x)
          * (List.map (fun s : ℤ × MonomialCode => s.1 * evalMonomialInt s.2 x) q.terms).sum := by
      rw [← sum_map_const_mul]
      congr 1
      exact List.map_congr_left fun s _ => by
        rw [evalMonomialInt_addExponents]; ring
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_map,
      Function.comp_def, List.map_cons, List.sum_cons, ih, hterm]
    ring

@[simp] theorem evalInt_npow (p : PolynomialCode) : ∀ (n : ℕ) (x : List ℤ),
    evalInt (npow p n) x = evalInt p x ^ n
  | 0, x => by simp [npow]
  | n + 1, x => by simp [npow, evalInt_npow p n x, pow_succ, mul_comm]



/-! ### Arity

Inequalities for multiplication and powers: equality fails for an empty term list, and for
exponent zero. -/

theorem length_addExponents : ∀ e f : MonomialCode,
    (addExponents e f).length = max e.length f.length
  | [], f => by simp
  | e :: es, [] => by simp
  | _ :: es, _ :: fs => by
    simp only [addExponents, List.length_cons, length_addExponents es fs]
    omega

/-- The bound direction of `arity`: it suffices to bound every term's exponent vector. -/
theorem arity_le_of_forall_term_length_le {p : PolynomialCode} {m : ℕ}
    (h : ∀ t ∈ p.terms, t.2.length ≤ m) : p.arity ≤ m := by
  obtain ⟨ts⟩ := p
  simp only [arity]
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.foldr_cons, max_le_iff]
    exact ⟨h t (by simp), ih fun s hs => h s (by simp [hs])⟩

theorem arity_mk_append (s t : List (ℤ × MonomialCode)) :
    arity ⟨s ++ t⟩ = max (arity ⟨s⟩) (arity ⟨t⟩) := by
  simp only [arity, List.map_append]
  induction s with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.cons_append, List.foldr_cons, ih, max_assoc]

@[simp] theorem arity_const (c : ℤ) : (const c).arity = 0 := rfl

@[simp] theorem arity_one : one.arity = 0 := rfl

@[simp] theorem arity_X (i : ℕ) : (X i).arity = i + 1 := by
  simp [arity, X]

@[simp] theorem arity_add (p q : PolynomialCode) :
    (add p q).arity = max p.arity q.arity := arity_mk_append _ _

@[simp] theorem arity_neg (p : PolynomialCode) : (neg p).arity = p.arity := by
  simp only [arity, neg, List.map_map, Function.comp_def]

theorem arity_mul_le (p q : PolynomialCode) : (mul p q).arity ≤ max p.arity q.arity := by
  refine arity_le_of_forall_term_length_le fun t ht => ?_
  simp only [mul, List.mem_flatMap, List.mem_map] at ht
  obtain ⟨a, ha, b, hb, rfl⟩ := ht
  simp only [length_addExponents, max_le_iff]
  exact ⟨le_max_of_le_left (length_le_arity ha), le_max_of_le_right (length_le_arity hb)⟩

theorem arity_npow_le (p : PolynomialCode) : ∀ n : ℕ, (npow p n).arity ≤ p.arity
  | 0 => by simp [npow]
  | n + 1 => by
    refine le_trans (arity_mul_le p (npow p n)) ?_
    simp [arity_npow_le p n]

/-! ### Index presentations, for computability

The structural definitions are the ones every semantic and arity proof uses. For primitive
recursiveness they are matched against index-based presentations, proved equal here once.
`List.zipWith` has no `Primrec` lemma in mathlib, so exponent addition goes through
`List.range` and `List.getD`, both of which do. -/

theorem getD_addExponents : ∀ (e f : MonomialCode) (i : ℕ),
    (addExponents e f).getD i 0 = e.getD i 0 + f.getD i 0
  | [], f, i => by simp
  | e :: es, [], i => by simp
  | a :: es, b :: fs, 0 => by simp [addExponents, List.getD]
  | a :: es, b :: fs, i + 1 => by
    simpa [addExponents, List.getD] using getD_addExponents es fs i

/-- The index presentation of exponent addition. -/
theorem addExponents_eq_range (e f : MonomialCode) :
    addExponents e f
      = (List.range (max e.length f.length)).map fun i => e.getD i 0 + f.getD i 0 := by
  refine List.ext_getElem (by simp [length_addExponents]) fun i h1 h2 => ?_
  have hlen : i < max e.length f.length := by
    simpa [length_addExponents] using h1
  rw [List.getElem_map, List.getElem_range]
  have := getD_addExponents e f i
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some] at this

/-! ### The same laws at a natural assignment

Derived, not reproved: the natural evaluation is the integer one at a cast assignment. -/

theorem eval_eq_evalInt (p : PolynomialCode) (x : List ℕ) :
    eval p x = evalInt p (x.map (Nat.cast : ℕ → ℤ)) := (evalInt_map_natCast p x).symm

@[simp] theorem eval_const (c : ℤ) (x : List ℕ) : eval (const c) x = c := by
  rw [eval_eq_evalInt, evalInt_const]

@[simp] theorem eval_one (x : List ℕ) : eval one x = 1 := by rw [one, eval_const]

@[simp] theorem eval_add (p q : PolynomialCode) (x : List ℕ) :
    eval (add p q) x = eval p x + eval q x := by
  rw [eval_eq_evalInt, eval_eq_evalInt p, eval_eq_evalInt q, evalInt_add]

@[simp] theorem eval_neg (p : PolynomialCode) (x : List ℕ) :
    eval (neg p) x = -eval p x := by
  rw [eval_eq_evalInt, eval_eq_evalInt p, evalInt_neg]

@[simp] theorem eval_mul (p q : PolynomialCode) (x : List ℕ) :
    eval (mul p q) x = eval p x * eval q x := by
  rw [eval_eq_evalInt, eval_eq_evalInt p, eval_eq_evalInt q, evalInt_mul]

@[simp] theorem eval_npow (p : PolynomialCode) (n : ℕ) (x : List ℕ) :
    eval (npow p n) x = eval p x ^ n := by
  rw [eval_eq_evalInt, eval_eq_evalInt p, evalInt_npow]

theorem getD_map_natCast (x : List ℕ) (i : ℕ) :
    (x.map (Nat.cast : ℕ → ℤ)).getD i 0 = ((x.getD i 0 : ℕ) : ℤ) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases x[i]? <;> simp

@[simp] theorem eval_X (i : ℕ) (x : List ℕ) : eval (X i) x = ((x.getD i 0 : ℕ) : ℤ) := by
  rw [eval_eq_evalInt, evalInt_X, getD_map_natCast]

/-! ### Folded sums

Both `fourSquares` and the sum-of-squares transformation build a sum of codes by
`foldr add zero`, so its evaluation and arity laws are stated once. -/

/-- Evaluating a folded sum of codes is the sum of the evaluations. -/
theorem evalInt_foldr_add {α : Type*} (l : List α) (f : α → PolynomialCode) (y : List ℤ) :
    evalInt ((l.map f).foldr add zero) y = (l.map fun i => evalInt (f i) y).sum := by
  induction l with
  | nil => simp [zero]
  | cons a as ih => simp only [List.map_cons, List.foldr_cons, evalInt_add, ih, List.sum_cons]

/-- A folded sum's arity is bounded by any common bound on its summands. -/
theorem arity_foldr_add_le {α : Type*} (l : List α) (f : α → PolynomialCode) (m : ℕ)
    (h : ∀ a ∈ l, (f a).arity ≤ m) : (((l.map f).foldr add zero)).arity ≤ m := by
  induction l with
  | nil => simp [zero, arity]
  | cons a as ih =>
    simp only [List.map_cons, List.foldr_cons, arity_add, max_le_iff]
    exact ⟨h a (by simp), ih fun b hb => h b (by simp [hb])⟩

end PolynomialCode

end Hilbert10


/- Source: Hilbert10.SubUV, Hilbert10 v2.3.0, Apache-2.0. -/
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/

/-!
# The difference substitution `x = u - v`

Issue #28, third piece. An integer root of `p` is a natural root of the code obtained by
replacing every variable `xᵢ` with `uᵢ - vᵢ`, because every integer is a difference of two
naturals. This file builds that code and proves what it evaluates to.

## Layout, frozen in #28

For `n := p.arity`, the transformed code uses `2 * n` variables: indices `0 .. n-1` carry `u` and
indices `n .. 2n-1` carry `v`, so variable `i` becomes `X i - X (n + i)`.

## An indexed structural recursion, not `List.enum`

`subUVMonomialFrom n i es` walks the exponent vector while carrying the index `i` of the variable
it is currently substituting for. Semantics, arity and primitive recursiveness all then follow
from the *same* recursion, which pairing the list with its indices first would obscure.

The helper contracts are strengthened with `i` for that reason: evaluation assumes
`i + es.length ≤ n`, and the arity bound is `n + i + es.length`. At `i = 0` every exponent vector
of `p` has length at most `p.arity`, which gives the frozen `2 * p.arity` bound immediately.

## Public, unlike its computability

`subUV` is one of the two reductions between the natural and integer formulations, and its
evaluation and arity theorems are meaningful on their own — so this file is API. What turns the
transformation into a many-one reduction is `Primrec subUV`, which is unsupported machinery and
stays in `Internal/SubUVComp.lean`, together with the index presentation that exists only to
prove it.

## Main definitions

* `Hilbert10.PolynomialCode.diffList`
* `Hilbert10.PolynomialCode.subUV`

## Main results

* `Hilbert10.PolynomialCode.eval_subUV`
* `Hilbert10.PolynomialCode.arity_subUV_le`
-/

namespace Hilbert10

namespace PolynomialCode

/-- The assignment `x = u - v`, componentwise. -/
def diffList (u v : List ℕ) : List ℤ :=
  List.zipWith (fun a b => (a : ℤ) - (b : ℤ)) u v

@[simp] theorem length_diffList (u v : List ℕ) :
    (diffList u v).length = min u.length v.length := by
  simp [diffList]

@[simp] theorem diffList_cons (a b : ℕ) (u v : List ℕ) :
    diffList (a :: u) (b :: v) = ((a : ℤ) - (b : ℤ)) :: diffList u v := rfl

/-- Peeling one component off the difference assignment. Proved by induction on the index
rather than through `getElem` on a `zipWith`, which simp normalises into an unhelpful shape. -/
theorem drop_diffList : ∀ (i : ℕ) (u v : List ℕ), i < u.length → i < v.length →
    (diffList u v).drop i
      = ((u.getD i 0 : ℤ) - (v.getD i 0 : ℤ)) :: (diffList u v).drop (i + 1)
  | 0, a :: u, b :: v, _, _ => by simp [List.getD]
  | i + 1, a :: u, b :: v, hu, hv => by
    have ih := drop_diffList i u v (by simpa using hu) (by simpa using hv)
    simpa [List.getD] using ih

/-- Every integer assignment is a difference of two natural ones, componentwise. -/
theorem diffList_toNat (y : List ℤ) :
    diffList (y.map Int.toNat) (y.map fun z => (-z).toNat) = y := by
  induction y with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, diffList_cons, ih]
    congr 1
    omega

/-- The variable `xᵢ` after substitution: `uᵢ - vᵢ`, at the frozen block layout. -/
def diffVar (n i : ℕ) : PolynomialCode := add (X i) (neg (X (n + i)))

/-- The substitution applied to one exponent vector, carrying the index of the variable being
substituted for. -/
def subUVMonomialFrom (n : ℕ) : ℕ → MonomialCode → PolynomialCode
  | _, [] => one
  | i, e :: es => mul (npow (diffVar n i) e) (subUVMonomialFrom n (i + 1) es)

/-- **The difference substitution.** Each term's coefficient is kept and its monomial is
substituted; the results are appended, which is what `add` does on this representation. -/
def subUV (p : PolynomialCode) : PolynomialCode :=
  ⟨p.terms.flatMap fun t => (mul (const t.1) (subUVMonomialFrom p.arity 0 t.2)).terms⟩


/-! ### Arity -/

@[simp] theorem arity_diffVar (n i : ℕ) : (diffVar n i).arity = n + i + 1 := by
  simp only [diffVar, arity_add, arity_neg, arity_X]
  omega

theorem arity_subUVMonomialFrom (n : ℕ) : ∀ (i : ℕ) (es : MonomialCode),
    (subUVMonomialFrom n i es).arity ≤ n + i + es.length
  | _, [] => by simp [subUVMonomialFrom]
  | i, e :: es => by
    refine le_trans (arity_mul_le _ _) ?_
    have h1 : (npow (diffVar n i) e).arity ≤ n + i + 1 := by
      refine le_trans (arity_npow_le _ e) ?_
      simp
    have h2 := arity_subUVMonomialFrom n (i + 1) es
    simp only [List.length_cons, max_le_iff]
    omega

/-- **The frozen arity bound.** Every exponent vector of `p` has length at most `p.arity`, so at
`i = 0` the helper bound is `2 * p.arity`. -/
theorem arity_subUV_le (p : PolynomialCode) : (subUV p).arity ≤ 2 * p.arity := by
  refine arity_le_of_forall_term_length_le fun t ht => ?_
  simp only [subUV, List.mem_flatMap] at ht
  obtain ⟨s, hs, hts⟩ := ht
  have hlen : s.2.length ≤ p.arity := length_le_arity hs
  have hb : (mul (const s.1) (subUVMonomialFrom p.arity 0 s.2)).arity ≤ 2 * p.arity := by
    refine le_trans (arity_mul_le _ _) ?_
    have := arity_subUVMonomialFrom p.arity 0 s.2
    simp only [arity_const, max_le_iff]
    omega
  exact le_trans (length_le_arity hts) hb

/-! ### Evaluation -/

theorem eval_diffVar {n i : ℕ} {u v : List ℕ} (hu : u.length = n) (hi : i < n) :
    eval (diffVar n i) (u ++ v) = (u.getD i 0 : ℤ) - (v.getD i 0 : ℤ) := by
  have h1 : (u ++ v).getD i 0 = u.getD i 0 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (hu ▸ hi)]
  have h2 : (u ++ v).getD (n + i) 0 = v.getD i 0 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : u.length ≤ n + i), hu]
  simp only [diffVar, eval_add, eval_neg, eval_X, h1, h2]
  ring

theorem eval_subUVMonomialFrom {n : ℕ} {u v : List ℕ} (hu : u.length = n) (hv : v.length = n) :
    ∀ (i : ℕ) (es : MonomialCode), i + es.length ≤ n →
      eval (subUVMonomialFrom n i es) (u ++ v)
        = evalMonomialInt es ((diffList u v).drop i)
  | _, [], _ => by
    rw [show subUVMonomialFrom n _ [] = one from rfl, eval_one]
    rfl
  | i, e :: es, hle => by
    have hi : i < n := by simp only [List.length_cons] at hle; omega
    have hrec := eval_subUVMonomialFrom (u := u) (v := v) hu hv (i + 1) es
      (by simp only [List.length_cons] at hle; omega)
    have hdrop := drop_diffList i u v (by omega) (by omega)
    rw [show subUVMonomialFrom n i (e :: es)
        = mul (npow (diffVar n i) e) (subUVMonomialFrom n (i + 1) es) from rfl,
      eval_mul, eval_npow, eval_diffVar hu hi, hrec, hdrop, evalMonomialInt]

/-- **The frozen correctness statement.** At the two-block layout, the substituted code evaluates
over `ℕ` to what the original evaluates to over `ℤ` at the difference assignment. -/
theorem eval_subUV (p : PolynomialCode) {u v : List ℕ}
    (hu : u.length = p.arity) (hv : v.length = p.arity) :
    eval (subUV p) (u ++ v) = evalInt p (diffList u v) := by
  simp only [subUV, eval, evalInt, List.flatMap_def, List.map_flatten, List.sum_flatten,
    List.map_map, Function.comp_def]
  congr 1
  refine List.map_congr_left fun t ht => ?_
  have hlen : t.2.length ≤ p.arity := length_le_arity ht
  have h := eval_subUVMonomialFrom (u := u) (v := v) hu hv 0 t.2 (by omega)
  simp only [List.drop_zero] at h
  have := eval_mul (const t.1) (subUVMonomialFrom p.arity 0 t.2) (u ++ v)
  simp only [eval_const] at this
  rw [show ((mul (const t.1) (subUVMonomialFrom p.arity 0 t.2)).terms.map
      fun s => s.1 * evalMonomial s.2 (u ++ v)).sum
      = eval (mul (const t.1) (subUVMonomialFrom p.arity 0 t.2)) (u ++ v) from rfl, this, h]


end PolynomialCode

end Hilbert10


/- Source: Hilbert10.Internal.CodeAlgebraComp, Hilbert10 v2.3.0, Apache-2.0. -/
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/

/-!
# The code algebra is primitive recursive

Issue #28. Both reductions build their transformed code out of the same six operations, and both
need the map on codes to be computable, so the operation-level `Primrec` lemmas live here rather
than in either reduction.

## The integer dependency, certified by the proofs rather than predicted

Only two integer operations are reached:

* `Primrec.int_neg`, for `neg`;
* `Primrec.int_mul`, for the coefficients of a convolution product.

Nothing combines coefficients by integer *addition* — `add` is list append, and `const` merely
transports its coefficient. That is the minimal scope #36 should propose upstream.

## Main results

* `Hilbert10.PolynomialCode.primrec₂_add`, `primrec₂_mul`, `primrec₂_npow` and friends
-/

namespace Hilbert10

namespace PolynomialCode

open Primrec

/-! ### Exponent addition -/

theorem primrec₂_addExponents : Primrec₂ addExponents := by
  have h : Primrec fun q : MonomialCode × MonomialCode =>
      (List.range (max q.1.length q.2.length)).map fun i => q.1.getD i 0 + q.2.getD i 0 := by
    refine Primrec.list_map
      (Primrec.list_range.comp (Primrec₂.comp Primrec.nat_max
        (Primrec.list_length.comp Primrec.fst) (Primrec.list_length.comp Primrec.snd))) ?_
    exact Primrec₂.comp Primrec.nat_add
      (Primrec₂.comp (f := fun (l : MonomialCode) (n : ℕ) => l.getD n 0) (Primrec.list_getD 0)
        (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (Primrec₂.comp (f := fun (l : MonomialCode) (n : ℕ) => l.getD n 0) (Primrec.list_getD 0)
        (Primrec.snd.comp Primrec.fst) Primrec.snd)
  exact h.of_eq fun q => (addExponents_eq_range q.1 q.2).symm

/-! ### The operations -/

theorem primrec_const : Primrec const := by
  have h : Primrec fun c : ℤ => mk [(c, ([] : MonomialCode))] :=
    primrec_mk.comp (Primrec.list_cons.comp
      (Primrec.id.pair (Primrec.const ([] : MonomialCode)))
      (Primrec.const []))
  exact h.of_eq fun c => rfl

theorem primrec_X : Primrec X := by
  have h : Primrec fun i : ℕ => mk [((1 : ℤ), List.replicate i 0 ++ [1])] := by
    have hexp : Primrec fun i : ℕ => List.replicate i (0 : ℕ) ++ [1] :=
      Primrec₂.comp Primrec.list_append Primrec.list_replicate_zero (Primrec.const [1])
    exact primrec_mk.comp (Primrec.list_cons.comp
      ((Primrec.const (1 : ℤ)).pair hexp) (Primrec.const []))
  exact h.of_eq fun i => rfl

theorem primrec₂_add : Primrec₂ add := by
  have h : Primrec fun q : PolynomialCode × PolynomialCode => mk (q.1.terms ++ q.2.terms) :=
    primrec_mk.comp (Primrec₂.comp Primrec.list_append
      (primrec_terms.comp Primrec.fst) (primrec_terms.comp Primrec.snd))
  exact h.of_eq fun q => rfl

theorem primrec_neg : Primrec neg := by
  have h : Primrec fun p : PolynomialCode => mk (p.terms.map fun t => (-t.1, t.2)) := by
    refine primrec_mk.comp (Primrec.list_map primrec_terms ?_)
    exact (Primrec.int_neg.comp (Primrec.fst.comp Primrec.snd)).pair
      (Primrec.snd.comp Primrec.snd)
  exact h.of_eq fun p => rfl

theorem primrec₂_mul : Primrec₂ mul := by
  have h : Primrec fun q : PolynomialCode × PolynomialCode =>
      mk (q.1.terms.flatMap fun t => q.2.terms.map fun s =>
        (t.1 * s.1, addExponents t.2 s.2)) := by
    refine primrec_mk.comp (Primrec.list_flatMap (primrec_terms.comp Primrec.fst) ?_)
    refine Primrec.list_map (primrec_terms.comp (Primrec.snd.comp Primrec.fst)) ?_
    exact (Primrec₂.comp Primrec.int_mul
        (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) (Primrec.fst.comp Primrec.snd)).pair
      (Primrec₂.comp primrec₂_addExponents
        (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) (Primrec.snd.comp Primrec.snd))
  exact h.of_eq fun q => rfl

theorem primrec₂_npow : Primrec₂ npow := by
  have h := Primrec.nat_rec' (f := fun q : PolynomialCode × ℕ => q.2)
    (g := fun _ : PolynomialCode × ℕ => one)
    (h := fun (q : PolynomialCode × ℕ) (r : ℕ × PolynomialCode) => mul q.1 r.2)
    Primrec.snd (Primrec.const one)
    (Primrec₂.comp primrec₂_mul (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
  refine h.of_eq fun q => ?_
  obtain ⟨p, n⟩ := q
  induction n with
  | zero => rfl
  | succ m ih => simp only [npow, ← ih]

end PolynomialCode

end Hilbert10


/- Source: Hilbert10.Internal.SubUVComp, Hilbert10 v2.3.0, Apache-2.0. -/
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/

/-!
# The difference substitution is primitive recursive

Issue #28, third piece, computability half. `IntSolvable ≤₀ NatSolvable` needs a *computable* map
on codes, so this file proves `Primrec subUV`. Everything else about the substitution — semantics
and arity — lives on the structural definitions in `SubUV`; this file works through the index
presentations proved equal to them there.

## One vocabulary

The whole chain uses five list operations, all of which mathlib supplies `Primrec` lemmas for:
`list_range`, `list_map`, `list_getD`, `list_foldr`, `list_flatMap`. Nothing needs truncated
subtraction, and nothing needs a `zipWith` lemma — which mathlib does not have.

The operations of the code algebra are primitive recursive in `CodeAlgebraComp`, which is where
the integer dependency on #36 is certified; this file only assembles them.

## Main results

* `Hilbert10.PolynomialCode.primrec_subUV`
-/

namespace Hilbert10

namespace PolynomialCode

open Primrec

/-! ### Index presentation, for computability

`subUVMonomialFrom` increments its index in the recursive call, so `Primrec.list_foldr` does not
apply to it directly. The equivalent presentation below folds over `List.range`, where the index
is supplied rather than threaded, and it is proved equal to the structural definition once. Every
semantic and arity result stays on the structural one. -/

theorem subUVMonomialFrom_eq_foldr (n : ℕ) : ∀ (i : ℕ) (es : MonomialCode),
    subUVMonomialFrom n i es
      = (((List.range es.length).map fun j => npow (diffVar n (i + j)) (es.getD j 0)).foldr
          mul one)
  | _, [] => by simp [subUVMonomialFrom]
  | i, e :: es => by
    have ih := subUVMonomialFrom_eq_foldr n (i + 1) es
    rw [show subUVMonomialFrom n i (e :: es)
        = mul (npow (diffVar n i) e) (subUVMonomialFrom n (i + 1) es) from rfl, ih]
    simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
      List.foldr_cons, Function.comp_def]
    congr 2
    exact List.map_congr_left fun a _ => by
      rw [show i + 1 + a = i + (a + 1) from by omega]
      simp

/-! ### The substitution -/

theorem primrec_diffVar : Primrec fun q : ℕ × ℕ => diffVar q.1 q.2 := by
  have h : Primrec fun q : ℕ × ℕ => add (X q.2) (neg (X (q.1 + q.2))) :=
    Primrec₂.comp primrec₂_add (primrec_X.comp Primrec.snd)
      (primrec_neg.comp (primrec_X.comp
        (Primrec₂.comp Primrec.nat_add Primrec.fst Primrec.snd)))
  exact h.of_eq fun q => rfl

theorem primrec_subUVMonomialFrom :
    Primrec fun q : (ℕ × ℕ) × MonomialCode => subUVMonomialFrom q.1.1 q.1.2 q.2 := by
  have hfactors : Primrec fun q : (ℕ × ℕ) × MonomialCode =>
      (List.range q.2.length).map fun j => npow (diffVar q.1.1 (q.1.2 + j)) (q.2.getD j 0) := by
    refine Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp Primrec.snd)) ?_
    refine Primrec₂.comp primrec₂_npow ?_ ?_
    · exact primrec_diffVar.comp
        ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
          (Primrec₂.comp Primrec.nat_add
            (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd))
    · exact Primrec₂.comp (f := fun (l : MonomialCode) (n : ℕ) => l.getD n 0)
        (Primrec.list_getD 0) (Primrec.snd.comp Primrec.fst) Primrec.snd
  have h : Primrec fun q : (ℕ × ℕ) × MonomialCode =>
      ((List.range q.2.length).map fun j =>
        npow (diffVar q.1.1 (q.1.2 + j)) (q.2.getD j 0)).foldr mul one := by
    refine Primrec.list_foldr (h := fun _ (r : PolynomialCode × PolynomialCode) => mul r.1 r.2)
      hfactors (Primrec.const one) ?_
    exact Primrec₂.comp primrec₂_mul (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  exact h.of_eq fun q => (subUVMonomialFrom_eq_foldr q.1.1 q.1.2 q.2).symm

/-- **The difference substitution is primitive recursive**, hence computable — which is what the
many-one reduction consumes. -/
theorem primrec_subUV : Primrec subUV := by
  have h : Primrec fun p : PolynomialCode =>
      mk (p.terms.flatMap fun t => (mul (const t.1) (subUVMonomialFrom p.arity 0 t.2)).terms) := by
    refine primrec_mk.comp (Primrec.list_flatMap primrec_terms ?_)
    refine primrec_terms.comp (Primrec₂.comp primrec₂_mul
      (primrec_const.comp (Primrec.fst.comp Primrec.snd)) ?_)
    exact primrec_subUVMonomialFrom.comp
      (((primrec_arity.comp Primrec.fst).pair (Primrec.const 0)).pair
        (Primrec.snd.comp Primrec.snd))
  exact h.of_eq fun p => rfl

theorem computable_subUV : Computable subUV := primrec_subUV.to_comp

end PolynomialCode

end Hilbert10


/- Source: Hilbert10.FourSquares, Hilbert10 v2.3.0, Apache-2.0. -/
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/

/-!
# The four-square constraint transformation

Issue #28, fourth piece. A natural root of `p` is an integer root of

```
p(x)² + Σ_{i < n} (xᵢ - (aᵢ² + bᵢ² + cᵢ² + dᵢ²))²
```

because over `ℤ` a sum of squares vanishes exactly when every summand does, and Lagrange's
theorem says the naturals are exactly the sums of four squares.

## Constraints, not substitution

The original variables are *kept*. Nothing is substituted into `p`, which is why this direction
does not expand every occurrence of every variable — unlike `x = u - v`, where the difference
really has to be substituted. That asymmetry between the two reductions is real and was expected.

## Layout, frozen in #28

For `n := p.arity`, the transformed code uses `5 * n` variables:

* `0 .. n-1` — the original `xᵢ`;
* `n + 4i .. n + 4i + 3` — the four-square witnesses for `xᵢ`.

## Public, unlike its computability

`fourSquares` is one of the two reductions between the natural and integer formulations, and the
square argument below is meaningful on its own — so this file is API. `Primrec fourSquares` is
what turns the transformation into a many-one reduction; it is unsupported machinery and stays in
`Internal/FourSquaresComp.lean`.

## Main definitions

* `Hilbert10.PolynomialCode.fourSq`
* `Hilbert10.PolynomialCode.fourSquares`

## Main results

* `Hilbert10.PolynomialCode.evalInt_fourSquares_eq_zero_iff`
* `Hilbert10.PolynomialCode.arity_fourSquares_le`
-/

namespace Hilbert10

namespace PolynomialCode

/-- The sum of four squares drawn from variable `i`'s witness block. -/
def fourSq (n i : ℕ) : PolynomialCode :=
  add (add (npow (X (n + 4 * i)) 2) (npow (X (n + 4 * i + 1)) 2))
    (add (npow (X (n + 4 * i + 2)) 2) (npow (X (n + 4 * i + 3)) 2))

/-- The constraint forcing `xᵢ` to equal a sum of four squares, as a square so that it is
nonnegative over `ℤ`. -/
def fourSqConstraint (n i : ℕ) : PolynomialCode :=
  npow (add (X i) (neg (fourSq n i))) 2

/-- **The four-square transformation.** -/
def fourSquares (p : PolynomialCode) : PolynomialCode :=
  add (npow p 2)
    (((List.range p.arity).map fun i => fourSqConstraint p.arity i).foldr add zero)

/-! ### Evaluation -/

@[simp] theorem evalInt_fourSq (n i : ℕ) (y : List ℤ) :
    evalInt (fourSq n i) y
      = (y.getD (n + 4 * i) 0) ^ 2 + (y.getD (n + 4 * i + 1) 0) ^ 2
        + ((y.getD (n + 4 * i + 2) 0) ^ 2 + (y.getD (n + 4 * i + 3) 0) ^ 2) := by
  simp [fourSq]

@[simp] theorem evalInt_fourSqConstraint (n i : ℕ) (y : List ℤ) :
    evalInt (fourSqConstraint n i) y
      = (y.getD i 0 - evalInt (fourSq n i) y) ^ 2 := by
  simp only [fourSqConstraint, evalInt_npow, evalInt_add, evalInt_neg, evalInt_X]
  ring

/-- The value of the transformed code: the original squared, plus one square per variable. -/
theorem evalInt_fourSquares (p : PolynomialCode) (y : List ℤ) :
    evalInt (fourSquares p) y
      = (evalInt p y) ^ 2
        + ((List.range p.arity).map fun i =>
            (y.getD i 0 - evalInt (fourSq p.arity i) y) ^ 2).sum := by
  simp only [fourSquares, evalInt_add, evalInt_npow, evalInt_foldr_add,
    evalInt_fourSqConstraint]

/-! ### The square argument, packaged once

Everything about sums of squares happens here, so neither direction of the root equivalence has
to repeat it. -/

theorem sq_nonneg' (a : ℤ) : 0 ≤ a ^ 2 := by
  rw [pow_two, ← Int.natAbs_mul_self]
  exact Int.natCast_nonneg _

theorem sq_eq_zero' {a : ℤ} (h : a ^ 2 = 0) : a = 0 := by
  by_contra hne
  rw [pow_two] at h
  exact mul_ne_zero hne hne h

theorem list_sum_nonneg : ∀ {l : List ℤ}, (∀ x ∈ l, 0 ≤ x) → 0 ≤ l.sum
  | [], _ => by simp
  | a :: as, h => by
    have hrec := list_sum_nonneg (l := as) fun x hx => h x (by simp [hx])
    have ha := h a (by simp)
    simp only [List.sum_cons]
    omega

theorem sum_eq_zero_of_nonneg : ∀ {l : List ℤ}, (∀ x ∈ l, 0 ≤ x) → l.sum = 0 →
    ∀ x ∈ l, x = 0
  | [], _, _ => by simp
  | a :: as, h, hs => by
    have ha : 0 ≤ a := h a (by simp)
    have has : 0 ≤ as.sum := list_sum_nonneg fun x hx => h x (by simp [hx])
    have hsum : a + as.sum = 0 := by simpa using hs
    have ha0 : a = 0 := by omega
    have has0 : as.sum = 0 := by omega
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ha0
    · exact sum_eq_zero_of_nonneg (fun z hz => h z (by simp [hz])) has0 x hx'

/-- A sum of four squares is nonnegative. Stated here so the root proof learns `0 ≤ y.getD i 0`
from the packaged constraint without unfolding `fourSq`. -/
theorem evalInt_fourSq_nonneg (n i : ℕ) (y : List ℤ) : 0 ≤ evalInt (fourSq n i) y := by
  rw [evalInt_fourSq]
  have h1 := sq_nonneg' (y.getD (n + 4 * i) 0)
  have h2 := sq_nonneg' (y.getD (n + 4 * i + 1) 0)
  have h3 := sq_nonneg' (y.getD (n + 4 * i + 2) 0)
  have h4 := sq_nonneg' (y.getD (n + 4 * i + 3) 0)
  omega

/-- **The transformed code vanishes exactly when the original does and every constraint holds.**
A sum of squares over `ℤ` is zero only if every square is. -/
theorem evalInt_fourSquares_eq_zero_iff (p : PolynomialCode) (y : List ℤ) :
    evalInt (fourSquares p) y = 0 ↔
      evalInt p y = 0 ∧
        ∀ i < p.arity, y.getD i 0 = evalInt (fourSq p.arity i) y := by
  rw [evalInt_fourSquares]
  constructor
  · intro h
    have hsq : (0 : ℤ) ≤ (evalInt p y) ^ 2 := sq_nonneg' _
    have hterms : ∀ z ∈ (List.range p.arity).map fun i =>
        (y.getD i 0 - evalInt (fourSq p.arity i) y) ^ 2, (0 : ℤ) ≤ z := by
      intro z hz
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hz
      exact sq_nonneg' _
    have hsum : (0 : ℤ) ≤ ((List.range p.arity).map fun i =>
        (y.getD i 0 - evalInt (fourSq p.arity i) y) ^ 2).sum := list_sum_nonneg hterms
    have h1 : (evalInt p y) ^ 2 = 0 := by omega
    have h2 : ((List.range p.arity).map fun i =>
        (y.getD i 0 - evalInt (fourSq p.arity i) y) ^ 2).sum = 0 := by omega
    refine ⟨sq_eq_zero' h1, fun i hi => ?_⟩
    have hmem : (y.getD i 0 - evalInt (fourSq p.arity i) y) ^ 2 ∈
        (List.range p.arity).map fun i => (y.getD i 0 - evalInt (fourSq p.arity i) y) ^ 2 :=
      List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
    have := sum_eq_zero_of_nonneg hterms h2 _ hmem
    have hz : y.getD i 0 - evalInt (fourSq p.arity i) y = 0 := sq_eq_zero' this
    omega
  · rintro ⟨hp, hc⟩
    rw [hp]
    have : ((List.range p.arity).map fun i =>
        (y.getD i 0 - evalInt (fourSq p.arity i) y) ^ 2) = (List.range p.arity).map fun _ => 0 := by
      refine List.map_congr_left fun i hi => ?_
      rw [hc i (List.mem_range.mp hi)]
      ring
    rw [this]
    simp

/-! ### Arity -/

theorem arity_fourSq_le (n i : ℕ) : (fourSq n i).arity ≤ n + 4 * i + 4 := by
  have h : ∀ k : ℕ, (npow (X k) 2).arity ≤ k + 1 := fun k =>
    le_trans (arity_npow_le _ 2) (by simp)
  simp only [fourSq, arity_add, max_le_iff]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact le_trans (h _) (by omega)
  · exact le_trans (h _) (by omega)
  · exact le_trans (h _) (by omega)
  · exact le_trans (h _) (by omega)

theorem arity_fourSqConstraint_le (n i : ℕ) :
    (fourSqConstraint n i).arity ≤ max (i + 1) (n + 4 * i + 4) := by
  refine le_trans (arity_npow_le _ 2) ?_
  simp only [arity_add, arity_neg, arity_X, max_le_iff]
  exact ⟨le_max_left _ _, le_trans (arity_fourSq_le n i) (le_max_right _ _)⟩

/-- **The frozen arity bound.** -/
theorem arity_fourSquares_le (p : PolynomialCode) : (fourSquares p).arity ≤ 5 * p.arity := by
  simp only [fourSquares, arity_add, max_le_iff]
  refine ⟨le_trans (arity_npow_le _ 2) (by omega), ?_⟩
  refine arity_foldr_add_le _ _ _ fun i hi => ?_
  have hi' : i < p.arity := by simpa using hi
  refine le_trans (arity_fourSqConstraint_le p.arity i) ?_
  simp only [max_le_iff]
  omega

end PolynomialCode

end Hilbert10


/- Source: Hilbert10.Internal.FourSquaresComp, Hilbert10 v2.3.0, Apache-2.0. -/
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/

/-!
# The four-square transformation is primitive recursive

Issue #28, fourth piece, computability half. `NatSolvable ≤₀ IntSolvable` needs a *computable* map
on codes, so this file proves `Primrec fourSquares`. Everything semantic lives in `FourSquares`.

Unlike the difference substitution, nothing here is substituted into `p`: the transformed code is
built from `p` itself, the arity, and one constraint per variable. The only shape that needs work
is the fold over `List.range p.arity`, and the same `list_range`/`list_map`/`list_foldr` vocabulary
covers it. No integer operation beyond the two already certified in `CodeAlgebraComp` is reached.

## Main results

* `Hilbert10.PolynomialCode.primrec_fourSquares`
-/

namespace Hilbert10

namespace PolynomialCode

open Primrec

theorem primrec_npow_X {α : Type*} [Primcodable α] {k : α → ℕ} (hk : Primrec k) :
    Primrec fun a => npow (X (k a)) 2 :=
  Primrec₂.comp primrec₂_npow (primrec_X.comp hk) (Primrec.const 2)

theorem primrec_fourSq : Primrec fun q : ℕ × ℕ => fourSq q.1 q.2 := by
  have hbase : Primrec fun q : ℕ × ℕ => q.1 + 4 * q.2 :=
    Primrec₂.comp Primrec.nat_add Primrec.fst
      (Primrec₂.comp Primrec.nat_mul (Primrec.const 4) Primrec.snd)
  have hoff : ∀ c : ℕ, Primrec fun q : ℕ × ℕ => q.1 + 4 * q.2 + c := fun c =>
    Primrec₂.comp Primrec.nat_add hbase (Primrec.const c)
  have h : Primrec fun q : ℕ × ℕ =>
      add (add (npow (X (q.1 + 4 * q.2)) 2) (npow (X (q.1 + 4 * q.2 + 1)) 2))
        (add (npow (X (q.1 + 4 * q.2 + 2)) 2) (npow (X (q.1 + 4 * q.2 + 3)) 2)) :=
    Primrec₂.comp primrec₂_add
      (Primrec₂.comp primrec₂_add (primrec_npow_X hbase) (primrec_npow_X (hoff 1)))
      (Primrec₂.comp primrec₂_add (primrec_npow_X (hoff 2)) (primrec_npow_X (hoff 3)))
  exact h.of_eq fun q => rfl

theorem primrec_fourSqConstraint :
    Primrec fun q : ℕ × ℕ => fourSqConstraint q.1 q.2 := by
  have h : Primrec fun q : ℕ × ℕ => npow (add (X q.2) (neg (fourSq q.1 q.2))) 2 :=
    Primrec₂.comp primrec₂_npow
      (Primrec₂.comp primrec₂_add (primrec_X.comp Primrec.snd)
        (primrec_neg.comp primrec_fourSq))
      (Primrec.const 2)
  exact h.of_eq fun q => rfl

/-- **The four-square transformation is primitive recursive**, hence computable — which is what
the many-one reduction consumes. -/
theorem primrec_fourSquares : Primrec fourSquares := by
  have hconstraints : Primrec fun p : PolynomialCode =>
      (List.range p.arity).map fun i => fourSqConstraint p.arity i := by
    refine Primrec.list_map (Primrec.list_range.comp primrec_arity) ?_
    exact primrec_fourSqConstraint.comp ((primrec_arity.comp Primrec.fst).pair Primrec.snd)
  have hfold : Primrec fun p : PolynomialCode =>
      (((List.range p.arity).map fun i => fourSqConstraint p.arity i).foldr add zero) := by
    refine Primrec.list_foldr (h := fun _ (r : PolynomialCode × PolynomialCode) => add r.1 r.2)
      hconstraints (Primrec.const zero) ?_
    exact Primrec₂.comp primrec₂_add (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  have h : Primrec fun p : PolynomialCode =>
      add (npow p 2)
        (((List.range p.arity).map fun i => fourSqConstraint p.arity i).foldr add zero) :=
    Primrec₂.comp primrec₂_add
      (Primrec₂.comp primrec₂_npow Primrec.id (Primrec.const 2)) hfold
  exact h.of_eq fun p => rfl

theorem computable_fourSquares : Computable fourSquares := primrec_fourSquares.to_comp

end PolynomialCode

end Hilbert10


/- Source: Hilbert10.IntSolvable, Hilbert10 v2.3.0, Apache-2.0. -/
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/

/-!
# Integer solvability, and its equivalence with the natural version

Issue #28. `IntSolvable` is Hilbert's own question for the encoded wire format: does the coded
polynomial have an **integer** root? This file defines it and proves that it holds exactly when
the difference-substituted code has a natural root.

## Why the equivalence is stated on codes

`intSolvable_iff_natSolvable_subUV` is the mathematical content of the reduction
`IntSolvable ≤₀ NatSolvable`; what the reduction adds is that `subUV` is computable. Keeping the
two apart means the arithmetic can be checked without reading a computability proof, and the
computability proof does not have to re-establish any arithmetic.

## Both directions normalise first

The predicates quantify over arbitrary-length assignments, while the two-block reading needs a
fixed boundary at `p.arity`. Each direction therefore normalises its witness to an exact length
before splitting: integer witnesses through `exists_length_eq_arity_evalInt_eq`, natural ones
through the arity bound `arity_subUV_le` and zero-extension. Skipping that step would let a short
witness make `take` and `drop` describe the wrong blocks.

## Main results

* `Hilbert10.IntSolvable`, `Hilbert10.intSolvable_iff_arity`,
  `Hilbert10.intSolvable_iff_of_denote_eq`
* `Hilbert10.intSolvable_iff_natSolvable_subUV`
* `Hilbert10.intSolvable_manyOneReducible_natSolvable`
* `Hilbert10.natSolvable_iff_intSolvable_fourSquares`
* `Hilbert10.natSolvable_manyOneReducible_intSolvable`
* `Hilbert10.natSolvable_manyOneEquiv_intSolvable`
-/

namespace Hilbert10

open PolynomialCode

/-- **Hilbert's tenth problem over the integers**, for the encoded wire format. -/
def IntSolvable (p : PolynomialCode) : Prop := ∃ x : List ℤ, p.evalInt x = 0

theorem intSolvable_iff (p : PolynomialCode) :
    IntSolvable p ↔ ∃ x : List ℤ, p.evalInt x = 0 := Iff.rfl

/-- An integer root may always be taken to have length exactly `arity`, matching
`natSolvable_iff_arity`. -/
theorem intSolvable_iff_arity (p : PolynomialCode) :
    IntSolvable p ↔ ∃ x : List ℤ, x.length = p.arity ∧ p.evalInt x = 0 := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨y, hy, hyx⟩ := p.exists_length_eq_evalInt_eq x (m := p.arity) le_rfl
    exact ⟨y, hy, hyx.trans hx⟩
  · rintro ⟨x, _, hx⟩
    exact ⟨x, hx⟩

/-- **Integer solvability depends only on the denoted polynomial**, as
`natSolvable_iff_of_denote_eq` says for the natural version. -/
theorem intSolvable_iff_of_denote_eq {p q : PolynomialCode} (h : p.denote = q.denote) :
    IntSolvable p ↔ IntSolvable q :=
  exists_congr fun x => by rw [PolynomialCode.evalInt_eq_of_denote_eq h]

/-- **The reduction, as an equivalence of codes.** An integer root of `p` is exactly a natural
root of the difference-substituted code. -/
theorem intSolvable_iff_natSolvable_subUV (p : PolynomialCode) :
    IntSolvable p ↔ NatSolvable (subUV p) := by
  constructor
  · rintro ⟨x, hx⟩
    -- normalise the integer witness, then split it componentwise
    obtain ⟨y, hylen, hy⟩ := exists_length_eq_arity_evalInt_eq p x
    refine ⟨y.map Int.toNat ++ y.map fun z => (-z).toNat, ?_⟩
    rw [eval_subUV p (by simpa using hylen) (by simpa using hylen), diffList_toNat, hy, hx]
  · rintro ⟨w, hw⟩
    -- normalise the natural witness to exactly `2 * p.arity`, then split it in half
    set n := p.arity with hn
    set w' := (w ++ List.replicate (2 * n) 0).take (2 * n) with hw'
    have hw'len : w'.length = 2 * n := by
      simp only [hw', List.length_take, List.length_append, List.length_replicate]
      omega
    have hw'eval : eval (subUV p) w' = 0 := by
      have hsplit : (w ++ List.replicate (2 * n) 0)
          = w' ++ (w ++ List.replicate (2 * n) 0).drop (2 * n) := by
        simp [hw']
      have hlen : (subUV p).arity ≤ w'.length := by
        rw [hw'len]; exact arity_subUV_le p
      calc eval (subUV p) w'
          = eval (subUV p) (w' ++ (w ++ List.replicate (2 * n) 0).drop (2 * n)) :=
            (eval_append_of_arity_le hlen _).symm
        _ = eval (subUV p) (w ++ List.replicate (2 * n) 0) := by rw [← hsplit]
        _ = eval (subUV p) w := eval_append_replicate_zero _ _ _
        _ = 0 := hw
    refine ⟨diffList (w'.take n) (w'.drop n), ?_⟩
    have hu : (w'.take n).length = n := by
      simp only [List.length_take, hw'len]
      omega
    have hv : (w'.drop n).length = n := by
      simp only [List.length_drop, hw'len]
      omega
    rw [← eval_subUV p hu hv, List.take_append_drop, hw'eval]

/-- **Integer solvability reduces to natural solvability.** The computable map is the difference
substitution; the equivalence above is its correctness. -/
theorem intSolvable_manyOneReducible_natSolvable : IntSolvable ≤₀ NatSolvable :=
  ⟨subUV, computable_subUV, intSolvable_iff_natSolvable_subUV⟩

/-! ### The other direction: four squares

Natural roots become integer roots of the constraint code. Nothing is substituted into `p`; the
original variables are kept and each is forced to be a sum of four integer squares. -/

/-- **The four-square equivalence.** -/
theorem natSolvable_iff_intSolvable_fourSquares (p : PolynomialCode) :
    NatSolvable p ↔ IntSolvable (fourSquares p) := by
  set n := p.arity with hn
  constructor
  · rintro hp
    obtain ⟨x, hxlen, hx⟩ := (natSolvable_iff_arity p).mp hp
    -- Lagrange supplies four witnesses for every coordinate
    choose a b c d hw using fun i : ℕ => Nat.sum_four_squares (x.getD i 0)
    set w : ℕ → ℕ := fun k =>
      if k % 4 = 0 then a (k / 4) else if k % 4 = 1 then b (k / 4)
      else if k % 4 = 2 then c (k / 4) else d (k / 4) with hwdef
    refine ⟨x.map (Nat.cast : ℕ → ℤ)
        ++ (List.range (4 * n)).map fun k => ((w k : ℕ) : ℤ), ?_⟩
    set y : List ℤ := x.map (Nat.cast : ℕ → ℤ)
      ++ (List.range (4 * n)).map fun k => ((w k : ℕ) : ℤ) with hy
    have hfirst : (x.map (Nat.cast : ℕ → ℤ)).length = n := by
      simp only [List.length_map, hxlen, hn]
    -- the original block
    have hx0 : ∀ i < n, y.getD i 0 = ((x.getD i 0 : ℕ) : ℤ) := by
      intro i hi
      rw [hy, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : i < _),
        ← List.getD_eq_getElem?_getD, getD_map_natCast]
    -- the interleaved witness block, stated only at `n + (4 * i + r)`
    have hacc : ∀ i r : ℕ, i < n → r < 4 →
        y.getD (n + (4 * i + r)) 0 = ((w (4 * i + r) : ℕ) : ℤ) := by
      intro i r hi hr
      have hlt : 4 * i + r < 4 * n := by omega
      rw [hy, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by omega : (x.map (Nat.cast : ℕ → ℤ)).length ≤ n + (4 * i + r))]
      rw [hfirst, show n + (4 * i + r) - n = 4 * i + r from by omega,
        List.getElem?_map, List.getElem?_range hlt]
      simp
    refine (evalInt_fourSquares_eq_zero_iff p y).mpr ⟨?_, fun i hi => ?_⟩
    · -- `p` only reads the first block
      have : evalInt p y = evalInt p (x.map (Nat.cast : ℕ → ℤ)) := by
        rw [hy]
        exact evalInt_append_of_arity_le (by rw [hfirst]) _
      rw [this, evalInt_map_natCast, hx]
    · -- each constraint holds by Lagrange
      have e0 := hacc i 0 hi (by omega)
      have e1 := hacc i 1 hi (by omega)
      have e2 := hacc i 2 hi (by omega)
      have e3 := hacc i 3 hi (by omega)
      have hw0 : w (4 * i + 0) = a i := by simp [hwdef]
      have hw1 : w (4 * i + 1) = b i := by
        have hm : (4 * i + 1) % 4 = 1 := by omega
        have hd : (4 * i + 1) / 4 = i := by omega
        simp [hwdef, hm, hd]
      have hw2 : w (4 * i + 2) = c i := by
        have hm : (4 * i + 2) % 4 = 2 := by omega
        have hd : (4 * i + 2) / 4 = i := by omega
        simp [hwdef, hm, hd]
      have hw3 : w (4 * i + 3) = d i := by
        have hm : (4 * i + 3) % 4 = 3 := by omega
        have hd : (4 * i + 3) / 4 = i := by omega
        simp [hwdef, hm, hd]
      rw [hx0 i hi, evalInt_fourSq,
        show n + 4 * i + 3 = n + (4 * i + 3) from by omega,
        show n + 4 * i + 2 = n + (4 * i + 2) from by omega,
        show n + 4 * i + 1 = n + (4 * i + 1) from by omega,
        show n + 4 * i = n + (4 * i + 0) from by omega,
        e0, e1, e2, e3, hw0, hw1, hw2, hw3, ← hw i]
      push_cast
      ring
  · rintro ⟨y₀, hy₀⟩
    -- normalise to the full frozen length, then split off the first block
    obtain ⟨y, hylen, hyval⟩ :=
      exists_length_eq_evalInt_eq (fourSquares p) y₀ (arity_fourSquares_le p)
    have hzero : evalInt (fourSquares p) y = 0 := by rw [hyval, hy₀]
    obtain ⟨hp, hc⟩ := (evalInt_fourSquares_eq_zero_iff p y).mp hzero
    have hnonneg : ∀ i < n, 0 ≤ y.getD i 0 := by
      intro i hi
      rw [hc i hi]
      exact evalInt_fourSq_nonneg _ _ _
    refine (natSolvable_iff_arity p).mpr ⟨(y.take n).map Int.toNat, ?_, ?_⟩
    · simp only [List.length_map, List.length_take, hylen]
      omega
    have hcast : ((y.take n).map Int.toNat).map (Nat.cast : ℕ → ℤ) = y.take n := by
      refine List.ext_getElem (by simp) fun i h1 h2 => ?_
      have hi : i < n := by
        simp only [List.length_take, hylen] at h2
        omega
      have := hnonneg i hi
      simp only [List.getElem_map, List.getElem_take]
      have hy0 : y.getD i 0 = y[i]'(by omega) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
        simp
      rw [hy0] at this
      omega
    rw [eval_eq_evalInt, hcast]
    have hsplit : evalInt p (y.take n) = evalInt p y := by
      have harity : p.arity ≤ (y.take n).length := by
        simp only [List.length_take, hylen]
        omega
      have := evalInt_append_of_arity_le (p := p) (x := y.take n) harity (y.drop n)
      rw [List.take_append_drop] at this
      exact this.symm
    rw [hsplit, hp]

/-- **Natural solvability reduces to integer solvability.** The computable map is the four-square
transformation; the equivalence above is its correctness. With
`intSolvable_manyOneReducible_natSolvable`, the two formulations of Hilbert's tenth problem for
the wire format are many-one equivalent. -/
theorem natSolvable_manyOneReducible_intSolvable : NatSolvable ≤₀ IntSolvable :=
  ⟨fourSquares, computable_fourSquares, natSolvable_iff_intSolvable_fourSquares⟩

/-- **The two formulations have the same many-one degree.** Packaged with mathlib's
`ManyOneEquiv`, so that downstream results can transport reducibility facts along it. -/
theorem natSolvable_manyOneEquiv_intSolvable : ManyOneEquiv NatSolvable IntSolvable :=
  ⟨natSolvable_manyOneReducible_intSolvable, intSolvable_manyOneReducible_natSolvable⟩

/-! ### Zero-arity regression

At `p.arity = 0` the frozen layout has no variables at all and the constraint list is empty, so the
transformation degenerates to `p²`. Both truth values are checked, since an off-by-one in the empty
`List.range` would make the equivalence vacuously true rather than visibly wrong. -/

example : IntSolvable (fourSquares (const 0)) :=
  (natSolvable_iff_intSolvable_fourSquares _).mp ⟨[], by simp⟩

example : ¬ IntSolvable (fourSquares (const 1)) := by
  rw [← natSolvable_iff_intSolvable_fourSquares]
  rintro ⟨x, hx⟩
  simp at hx

end Hilbert10


/- Source: Hilbert10.Endpoints, Hilbert10 v2.3.0, Apache-2.0. -/
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/

/-!
# H10 endpoints: recursively enumerable predicates reduce to `NatSolvable`

Issue #25. DPRM (#23) says a recursively enumerable predicate is Diophantine; #35 says a
represented predicate many-one reduces to `NatSolvable`. This file is the wrapper that composes
them, so the only content here is the shuffle between `R : ℕ → Prop` and the unary tuple
predicate `fun v : Fin 1 → ℕ => R (v 0)` that `Dioph` is stated for.

## The code is fixed per relation

The polynomial is obtained by eliminating an existential inside a proposition, so it is chosen
*for each* `R` and there is no function from predicates to codes here. Nothing in this
development produces a code uniform in `R`, and nothing needs one — the reduction
`fun a => code.instantiate [a]` is computable because `code` is a constant. See
`Specialization.lean` and #1's scope argument.

## Arbitrary domains, including the empty one

`REPred.manyOneReducible_natSolvable'` is the same statement for a predicate on any
`Primcodable` type, with **no `Inhabited` hypothesis**. #26 offered two ways to get there:
carry `[Inhabited α]`, or hand-roll the transported predicate `fun n => ∃ a, encode a = n ∧ R a`.
Neither was needed. Nonemptiness is decided inside the proof: when `α` is inhabited, mathlib's
`toNat` applies and `manyOneReducible_toNat` supplies the reduction; when it is empty, any
computable function is a reduction because the equivalence it has to satisfy is vacuous.

Recording that so it is not re-litigated: the case split costs two lines and keeps the
hypothesis off the statement, which is what a completeness theorem should look like.

## What the endpoints say

`NatSolvable` is **many-one complete among recursively enumerable predicates**: it is itself
recursively enumerable (#14), and every recursively enumerable predicate reduces to it. That is
the computability-theoretic content of Hilbert's tenth problem, and it says more than
undecidability — undecidability is the corollary obtained by reducing the halting problem.

The same holds for the integer formulation Hilbert actually asked about. `NatSolvable` and
`IntSolvable` are many-one equivalent (#28), so completeness and undecidability transfer in both
directions; neither transfer needs computability of integer evaluation.

## Main results

* `Hilbert10.REPred.manyOneReducible_natSolvable`
* `Hilbert10.REPred.manyOneReducible_natSolvable'`
* `Hilbert10.natSolvable_re_complete`
* `Hilbert10.halting_manyOneReducible_natSolvable`
* `Hilbert10.not_computablePred_natSolvable`, `Hilbert10.not_rePred_not_natSolvable`
* `Hilbert10.intSolvable_re_complete`
* `Hilbert10.not_computablePred_intSolvable`, `Hilbert10.not_rePred_not_intSolvable`
-/

namespace Hilbert10

/-- A unary predicate on `ℕ`, read as a predicate on one-element tuples, stays recursively
enumerable: it is the original composed with the computable projection.

Stated as a plain lemma rather than for dot notation, since `REPred` unfolds through `Partrec`
to `Nat.Partrec` and dot notation resolves against that. -/
theorem REPred.fin_one {R : ℕ → Prop} (hR : REPred R) : REPred fun v : Fin 1 → ℕ => R (v 0) :=
  Partrec.comp hR ((Primrec.fin_app.comp Primrec.id (Primrec.const 0)).to_comp)

/-- **Every recursively enumerable predicate on `ℕ` many-one reduces to `NatSolvable`.**

DPRM supplies a Diophantine representation, the normal form turns it into a polynomial, and the
specialisation lemma turns that into a computable reduction. -/
theorem REPred.manyOneReducible_natSolvable {R : ℕ → Prop} (hR : REPred R) :
    R ≤₀ NatSolvable :=
  representsNat_manyOneReducible_natSolvable
    ((dioph_iff_exists_fin_mvPolynomial _).mp (REPred.dioph (REPred.fin_one hR)))

/-- **The same, for a predicate on any `Primcodable` type.** No `Inhabited` hypothesis: the empty
case is handled separately, where the reduction's equivalence is vacuous. -/
theorem REPred.manyOneReducible_natSolvable' {α : Type*} [Primcodable α] {R : α → Prop}
    (hR : REPred R) : R ≤₀ NatSolvable := by
  by_cases hne : Nonempty α
  · obtain ⟨a₀⟩ := hne
    haveI : Inhabited α := ⟨a₀⟩
    have hRE : REPred fun n : ℕ => R ((Encodable.decode (α := α) n).getD default) :=
      Partrec.comp hR (Computable.option_getD Computable.decode (Computable.const default))
    exact manyOneReducible_toNat.trans (REPred.manyOneReducible_natSolvable hRE)
  · exact ⟨fun _ => ⟨[]⟩, Computable.const _, fun a => absurd ⟨a⟩ hne⟩

/-! ### The endpoints

`rePred_natSolvable` is the other half of completeness and lives in `DiophToRE` (#14): evaluating
an encoded polynomial at a witness is computable, so solvability is recursively enumerable. -/

/-- **`NatSolvable` is many-one complete among recursively enumerable predicates.** Together with
`rePred_natSolvable` this is the computability-theoretic form of Hilbert's tenth problem. -/
theorem natSolvable_re_complete {α : Type*} [Primcodable α] {R : α → Prop} (hR : REPred R) :
    R ≤₀ NatSolvable :=
  REPred.manyOneReducible_natSolvable' hR

/-- **The halting problem reduces to `NatSolvable`.** An instance of completeness, and the one
that makes the undecidability corollary immediate. -/
theorem halting_manyOneReducible_natSolvable :
    (fun c : Nat.Partrec.Code => (Nat.Partrec.Code.eval c 0).Dom) ≤₀ NatSolvable :=
  natSolvable_re_complete (ComputablePred.halting_problem_re 0)

/-- **Hilbert's tenth problem over the naturals is undecidable.** -/
theorem not_computablePred_natSolvable : ¬ ComputablePred NatSolvable := fun h =>
  ComputablePred.halting_problem 0
    (ComputablePred.computable_of_manyOneReducible halting_manyOneReducible_natSolvable h)

/-- **Insolubility is not recursively enumerable.** Solvability is (`rePred_natSolvable`), so if
its complement were too the problem would be decidable. This is the precise sense in which a
search for roots cannot be complemented by a search for certificates that none exist. -/
theorem not_rePred_not_natSolvable : ¬ REPred fun p => ¬ NatSolvable p := fun h =>
  not_computablePred_natSolvable
    (ComputablePred.computable_iff_re_compl_re'.2 ⟨rePred_natSolvable, h⟩)

/-! ### The integer formulation

#28. Both reductions live in `IntSolvable`; recursive enumerability transfers backwards along the
one into `NatSolvable` (by `REPred.of_manyOneReducible`, which is deliberately below DPRM in
`Computability`), and completeness forwards along the one out of it. That is why no computability
of integer *evaluation* is needed anywhere. -/

/-- **Integer solvability is recursively enumerable.** Obtained from the reduction rather than
from computability of `evalInt`, which nothing needs. -/
theorem rePred_intSolvable : REPred IntSolvable :=
  REPred.of_manyOneReducible intSolvable_manyOneReducible_natSolvable rePred_natSolvable

/-- **`IntSolvable` is many-one complete among recursively enumerable predicates.** Completeness
travels along the four-square reduction; `rePred_intSolvable` is the other half. -/
theorem intSolvable_re_complete {α : Type*} [Primcodable α] {R : α → Prop} (hR : REPred R) :
    R ≤₀ IntSolvable :=
  (natSolvable_re_complete hR).trans natSolvable_manyOneReducible_intSolvable

/-- **The halting problem reduces to `IntSolvable`.** -/
theorem halting_manyOneReducible_intSolvable :
    (fun c : Nat.Partrec.Code => (Nat.Partrec.Code.eval c 0).Dom) ≤₀ IntSolvable :=
  intSolvable_re_complete (ComputablePred.halting_problem_re 0)

/-- **Hilbert's tenth problem, in the form Hilbert asked it, is undecidable.** No algorithm
decides whether an encoded polynomial has an integer root. -/
theorem not_computablePred_intSolvable : ¬ ComputablePred IntSolvable := fun h =>
  ComputablePred.halting_problem 0
    (ComputablePred.computable_of_manyOneReducible halting_manyOneReducible_intSolvable h)

/-- **Integer insolubility is not recursively enumerable**, for the same reason as the natural
version. -/
theorem not_rePred_not_intSolvable : ¬ REPred fun p => ¬ IntSolvable p := fun h =>
  not_computablePred_intSolvable
    (ComputablePred.computable_iff_re_compl_re'.2 ⟨rePred_intSolvable, h⟩)

end Hilbert10


/- Source: Hilbert10.SumSquares, Hilbert10 v2.3.0, Apache-2.0. -/
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/

/-!
# The sum-of-squares transformation

Issue #53, first layer. A finite system of equations `p₁ = 0, …, pₖ = 0` with one shared
assignment has a solution exactly when the single equation

```
p₁² + ⋯ + pₖ² = 0
```

does, because over `ℤ` a sum of squares vanishes exactly when every summand does. The same
argument carries the natural formulation, since `eval` is `evalInt` restricted along the cast.

## The shared assignment is the contract

`sumSquaresCode` says nothing about relabelling variables: every member of the system reads the
*same* assignment, and a variable index means the same variable in every equation. That is the
point of a system, and it is what distinguishes "one witness for the whole system" from "a
witness for each equation" — see the contradictory pair in `Systems.lean`. Any relabelling or
fresh-variable machinery is a separate consumer's concern (#57).

## Public, unlike its computability

Like `subUV` and `fourSquares`, the transformation is API and its square argument stands alone;
`Primrec sumSquaresCode`, which turns it into a many-one reduction, is in
`Internal/SumSquaresComp.lean`.

## Main definitions

* `Hilbert10.PolynomialCode.sumSquaresCode`
* `Hilbert10.PolynomialCode.systemArity`

## Main results

* `Hilbert10.PolynomialCode.evalInt_sumSquaresCode`, `eval_sumSquaresCode`
* `Hilbert10.PolynomialCode.evalInt_sumSquaresCode_eq_zero_iff`, `eval_sumSquaresCode_eq_zero_iff`
* `Hilbert10.PolynomialCode.arity_sumSquaresCode_le`
-/

namespace Hilbert10

namespace PolynomialCode

/-- The sum of the squares of a list of codes. -/
def sumSquaresCode (ps : List PolynomialCode) : PolynomialCode :=
  (ps.map fun p => mul p p).foldr add zero

/-- The arity of a system: the largest arity of a member, `0` for the empty system. -/
def systemArity (ps : List PolynomialCode) : ℕ := (ps.map arity).foldr max 0

@[simp] theorem sumSquaresCode_nil : sumSquaresCode [] = ⟨[]⟩ := rfl

@[simp] theorem systemArity_nil : systemArity [] = 0 := rfl

@[simp] theorem systemArity_cons (p : PolynomialCode) (ps : List PolynomialCode) :
    systemArity (p :: ps) = max p.arity (systemArity ps) := rfl

theorem arity_le_systemArity {p : PolynomialCode} {ps : List PolynomialCode} (h : p ∈ ps) :
    p.arity ≤ systemArity ps := by
  induction ps with
  | nil => simp at h
  | cons q qs ih =>
    rw [systemArity_cons]
    rcases List.mem_cons.mp h with rfl | h'
    · exact le_max_left _ _
    · exact le_max_of_le_right (ih h')

/-! ### Evaluation -/

/-- **The evaluation formula, over `ℤ`.** -/
theorem evalInt_sumSquaresCode (ps : List PolynomialCode) (x : List ℤ) :
    evalInt (sumSquaresCode ps) x = (ps.map fun p => (evalInt p x) ^ 2).sum := by
  rw [sumSquaresCode, evalInt_foldr_add]
  congr 1
  exact List.map_congr_left fun p _ => by rw [evalInt_mul, sq]

/-- **The evaluation formula, over `ℕ`**, through the cast bridge. -/
theorem eval_sumSquaresCode (ps : List PolynomialCode) (x : List ℕ) :
    eval (sumSquaresCode ps) x = (ps.map fun p => (eval p x) ^ 2).sum := by
  rw [← evalInt_map_natCast, evalInt_sumSquaresCode]
  simp only [evalInt_map_natCast]

/-! ### A sum of squares vanishes exactly when every summand does -/

theorem freerSumSquares_sq_nonneg (a : ℤ) : 0 ≤ a ^ 2 := by
  rw [pow_two, ← Int.natAbs_mul_self]
  exact Int.natCast_nonneg _

theorem sum_map_sq_nonneg {α : Type*} (f : α → ℤ) :
    ∀ l : List α, 0 ≤ (l.map fun a => f a ^ 2).sum
  | [] => le_rfl
  | a :: as => by
    have h := sum_map_sq_nonneg f as
    have ha : 0 ≤ f a ^ 2 := freerSumSquares_sq_nonneg _
    simp only [List.map_cons, List.sum_cons]
    omega

theorem sum_map_sq_eq_zero_iff {α : Type*} (f : α → ℤ) :
    ∀ l : List α, (l.map fun a => f a ^ 2).sum = 0 ↔ ∀ a ∈ l, f a = 0
  | [] => by simp
  | a :: as => by
    have has := sum_map_sq_nonneg f as
    have ha : 0 ≤ f a ^ 2 := freerSumSquares_sq_nonneg _
    rw [List.map_cons, List.sum_cons, List.forall_mem_cons, ← sum_map_sq_eq_zero_iff f as]
    constructor
    · intro h
      have h1 : f a ^ 2 = 0 := by omega
      exact ⟨pow_eq_zero_iff two_ne_zero |>.mp h1, by omega⟩
    · rintro ⟨h1, h2⟩
      rw [h1, h2]
      simp

/-- **The pointwise zero equivalence, over `ℤ`.** -/
theorem evalInt_sumSquaresCode_eq_zero_iff (ps : List PolynomialCode) (x : List ℤ) :
    evalInt (sumSquaresCode ps) x = 0 ↔ ∀ p ∈ ps, evalInt p x = 0 := by
  rw [evalInt_sumSquaresCode]
  exact sum_map_sq_eq_zero_iff _ ps

/-- **The pointwise zero equivalence, over `ℕ`.** -/
theorem eval_sumSquaresCode_eq_zero_iff (ps : List PolynomialCode) (x : List ℕ) :
    eval (sumSquaresCode ps) x = 0 ↔ ∀ p ∈ ps, eval p x = 0 := by
  rw [eval_sumSquaresCode]
  exact sum_map_sq_eq_zero_iff _ ps

/-! ### Arity -/

/-- **The transformation introduces no variables**: its arity is bounded by the system's. -/
theorem arity_sumSquaresCode_le (ps : List PolynomialCode) :
    (sumSquaresCode ps).arity ≤ systemArity ps :=
  arity_foldr_add_le _ _ _ fun p hp =>
    (arity_mul_le p p).trans (by rw [max_self]; exact arity_le_systemArity hp)

end PolynomialCode

end Hilbert10


/- Source: Hilbert10.Degree, Hilbert10 v2.3.0, Apache-2.0. -/
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/

/-!
# A syntactic degree bound

Issue #57, first checkpoint. The quartic result is a statement about *degree*, so the wire format
needs a notion of degree that can be read off a code and checked by `decide`. `degreeBound` is
the largest exponent sum among the terms — conservative, because cancellation is ignored: the
code for `x − x` has bound `1` and denotes `0`. What makes it honest is `totalDegree_denote_le`:
the bound dominates the total degree of the polynomial the code denotes, so "degree at most
four" of a code is a fact about the polynomial, not only about its presentation.

## Main definitions

* `Hilbert10.PolynomialCode.monomialDegree`, `degreeBound`, `systemDegreeBound`

## Main results

* `Hilbert10.PolynomialCode.totalDegree_denote_le`
* `Hilbert10.PolynomialCode.degreeBound_le_iff`, the workhorse for every bound on a construction
-/

namespace Hilbert10

namespace PolynomialCode

/-- The degree of a monomial code: the sum of its exponents. -/
def monomialDegree (e : MonomialCode) : ℕ := e.sum

/-- A conservative syntactic degree bound: the largest monomial degree among the terms, `0` for
the zero code. Cancellation is ignored. -/
def degreeBound (p : PolynomialCode) : ℕ :=
  (p.terms.map fun t => monomialDegree t.2).foldr max 0

/-- The degree bound of a system: the largest bound of a member, `0` when empty. -/
def systemDegreeBound (ps : List PolynomialCode) : ℕ := (ps.map degreeBound).foldr max 0

/-- `foldr max 0` is bounded by `d` exactly when every entry is. -/
theorem foldr_max_le_iff (d : ℕ) : ∀ l : List ℕ, l.foldr max 0 ≤ d ↔ ∀ a ∈ l, a ≤ d
  | [] => by simp
  | a :: as => by
    simp only [List.foldr_cons, max_le_iff, List.forall_mem_cons, foldr_max_le_iff d as]

theorem degreeBound_le_iff (p : PolynomialCode) (d : ℕ) :
    p.degreeBound ≤ d ↔ ∀ t ∈ p.terms, monomialDegree t.2 ≤ d := by
  simp only [degreeBound, foldr_max_le_iff, List.forall_mem_map]

theorem monomialDegree_le_degreeBound {p : PolynomialCode} {t : ℤ × MonomialCode}
    (ht : t ∈ p.terms) : monomialDegree t.2 ≤ p.degreeBound :=
  (degreeBound_le_iff p _).mp le_rfl t ht

theorem systemDegreeBound_le_iff (ps : List PolynomialCode) (d : ℕ) :
    systemDegreeBound ps ≤ d ↔ ∀ p ∈ ps, p.degreeBound ≤ d := by
  simp only [systemDegreeBound, foldr_max_le_iff, List.forall_mem_map]

theorem systemArity_le_iff (ps : List PolynomialCode) (m : ℕ) :
    systemArity ps ≤ m ↔ ∀ p ∈ ps, p.arity ≤ m := by
  simp only [systemArity, foldr_max_le_iff, List.forall_mem_map]

theorem degreeBound_le_systemDegreeBound {p : PolynomialCode} {ps : List PolynomialCode}
    (h : p ∈ ps) : p.degreeBound ≤ systemDegreeBound ps :=
  (systemDegreeBound_le_iff ps _).mp le_rfl p h

@[simp] theorem degreeBound_mk_nil : degreeBound ⟨[]⟩ = 0 := rfl

@[simp] theorem systemDegreeBound_nil : systemDegreeBound [] = 0 := rfl

/-! ### The bound dominates the denotation's total degree -/

open MvPolynomial in
theorem totalDegree_list_sum_le :
    ∀ l : List (MvPolynomial ℕ ℤ), l.sum.totalDegree ≤ (l.map totalDegree).foldr max 0
  | [] => by simp
  | a :: as => by
    simp only [List.sum_cons, List.map_cons, List.foldr_cons]
    exact (totalDegree_add _ _).trans (max_le_max le_rfl (totalDegree_list_sum_le as))

/-- **The syntactic bound dominates the total degree of the denoted polynomial.** -/
theorem totalDegree_denote_le (p : PolynomialCode) : p.denote.totalDegree ≤ p.degreeBound := by
  rw [denote]
  refine (totalDegree_list_sum_le _).trans ?_
  rw [foldr_max_le_iff]
  intro a ha
  simp only [List.map_map, List.mem_map, Function.comp_def] at ha
  obtain ⟨t, ht, rfl⟩ := ha
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, Nat.zero_add]
  exact (totalDegree_denoteMonomial_le t.2).trans (monomialDegree_le_degreeBound ht)

end PolynomialCode

end Hilbert10


/- Source: Hilbert10.Internal.CodeAlgebraDegree, Hilbert10 v2.3.0, Apache-2.0. -/
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/

/-!
# Degree bounds for the code algebra

Issue #57. How `degreeBound` behaves under the six internal operations, stated as bounds
(`≤`) because the bound itself is only an upper estimate. Everything is proved through
`degreeBound_le_iff`, term by term.

## Main results

* `Hilbert10.PolynomialCode.degreeBound_add_le`, `degreeBound_mul_le`, `degreeBound_npow_le`,
  `degreeBound_foldr_add_le` and friends
-/

namespace Hilbert10

namespace PolynomialCode

theorem sum_addExponents : ∀ e f : MonomialCode, (addExponents e f).sum = e.sum + f.sum
  | [], f => by simp [addExponents]
  | e :: es, [] => by simp [addExponents]
  | a :: es, b :: fs => by
    simp only [addExponents, List.sum_cons, sum_addExponents es fs]
    omega

@[simp] theorem degreeBound_zero : zero.degreeBound = 0 := rfl

@[simp] theorem degreeBound_const (c : ℤ) : (const c).degreeBound = 0 := rfl

@[simp] theorem degreeBound_one : one.degreeBound = 0 := rfl

@[simp] theorem degreeBound_X (i : ℕ) : (X i).degreeBound = 1 := by
  simp [degreeBound, X, monomialDegree]

theorem degreeBound_add_le (p q : PolynomialCode) :
    (add p q).degreeBound ≤ max p.degreeBound q.degreeBound := by
  rw [degreeBound_le_iff]
  intro t ht
  rcases List.mem_append.mp ht with h | h
  · exact le_max_of_le_left (monomialDegree_le_degreeBound h)
  · exact le_max_of_le_right (monomialDegree_le_degreeBound h)

theorem degreeBound_neg_le (p : PolynomialCode) : (neg p).degreeBound ≤ p.degreeBound := by
  rw [degreeBound_le_iff]
  intro t ht
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
  exact monomialDegree_le_degreeBound (t := s) hs

theorem degreeBound_mul_le (p q : PolynomialCode) :
    (mul p q).degreeBound ≤ p.degreeBound + q.degreeBound := by
  rw [degreeBound_le_iff]
  intro t ht
  simp only [mul, List.mem_flatMap, List.mem_map] at ht
  obtain ⟨a, ha, b, hb, rfl⟩ := ht
  simp only [monomialDegree, sum_addExponents]
  exact Nat.add_le_add (monomialDegree_le_degreeBound ha) (monomialDegree_le_degreeBound hb)

theorem degreeBound_npow_le (p : PolynomialCode) :
    ∀ n : ℕ, (npow p n).degreeBound ≤ n * p.degreeBound
  | 0 => by simp [npow]
  | n + 1 => by
    refine (degreeBound_mul_le p (npow p n)).trans ?_
    have := degreeBound_npow_le p n
    rw [Nat.succ_mul]
    omega

theorem degreeBound_foldr_add_le {α : Type*} (l : List α) (f : α → PolynomialCode) (m : ℕ)
    (h : ∀ a ∈ l, (f a).degreeBound ≤ m) : ((l.map f).foldr add zero).degreeBound ≤ m := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.foldr_cons]
    refine (degreeBound_add_le _ _).trans (max_le (h a (by simp)) ?_)
    exact ih fun b hb => h b (by simp [hb])

end PolynomialCode

end Hilbert10


/- Source: Hilbert10.QuadraticGates, Hilbert10 v2.3.0, Apache-2.0. -/
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/

/-!
# Elementary gates of degree at most two, and the allocation contract

Issue #57, first checkpoint. Lowering a polynomial equation to a system of quadratic equations
introduces one auxiliary variable per intermediate value, and a *gate* is the single equation
that defines such a variable: a constant, a copy, a sum or a product of variables read earlier.
This module provides the four gate codes, their exact semantics at every assignment, their
degree bounds (`≤ 2`, the point of the exercise) and their arities, together with the contract
the compiler of the next checkpoint must respect.

## The allocation contract

A gate *writes* one variable, its `out`, and *reads* only variables with smaller index. A list of
gates is `WellOrdered n` when the gates write `n, n + 1, …` in order and each reads below what
it writes. That ordering is what makes soundness an induction (`exists_extension`): any
assignment of the first `n` variables extends, gate by gate, to one satisfying every gate — and
it rules out circular "definitions" of intermediate values, which an equation for every
auxiliary variable alone would not.

Gate constants are naturals. Signed coefficients are handled by the compiler keeping positive and
negative contributions in separate accumulators, so that a natural assignment extends to a
natural one (`exists_extension` is stated over any semiring, so it serves `ℕ` and `ℤ` alike).

## Main definitions

* `Hilbert10.PolynomialCode.constGate`, `eqGate`, `addGate`, `mulGate`
* `Hilbert10.Gate`, `Gate.code`, `Gate.Holds`, `Gate.Fresh`, `Hilbert10.WellOrdered`

## Main results

* `Hilbert10.PolynomialCode.evalInt_constGate_eq_zero_iff` and the other three, over `ℤ` and `ℕ`
* `Hilbert10.PolynomialCode.degreeBound_mulGate_le` and the other three
* `Hilbert10.Gate.evalInt_code_eq_zero_iff`, `Gate.eval_code_eq_zero_iff`,
  `Gate.degreeBound_code_le`, `Gate.arity_code_le`
* `Hilbert10.exists_extension`
* `Hilbert10.PolynomialCode.degreeBound_sumSquaresCode_le`
-/

namespace Hilbert10

namespace PolynomialCode

/-! ### The four gate codes -/

/-- `xᵢ − c`. -/
def constGate (i : ℕ) (c : ℤ) : PolynomialCode := add (X i) (const (-c))

/-- `xᵢ − xⱼ`. -/
def eqGate (i j : ℕ) : PolynomialCode := add (X i) (neg (X j))

/-- `xᵢ − (xⱼ + xₖ)`. -/
def addGate (i j k : ℕ) : PolynomialCode := add (X i) (neg (add (X j) (X k)))

/-- `xᵢ − xⱼ xₖ`. -/
def mulGate (i j k : ℕ) : PolynomialCode := add (X i) (neg (mul (X j) (X k)))

/-! ### Semantics over `ℤ` -/

theorem evalInt_constGate_eq_zero_iff (i : ℕ) (c : ℤ) (x : List ℤ) :
    evalInt (constGate i c) x = 0 ↔ x.getD i 0 = c := by
  simp only [constGate, evalInt_add, evalInt_X, evalInt_const, ← sub_eq_add_neg, sub_eq_zero]

theorem evalInt_eqGate_eq_zero_iff (i j : ℕ) (x : List ℤ) :
    evalInt (eqGate i j) x = 0 ↔ x.getD i 0 = x.getD j 0 := by
  simp only [eqGate, evalInt_add, evalInt_X, evalInt_neg, ← sub_eq_add_neg, sub_eq_zero]

theorem evalInt_addGate_eq_zero_iff (i j k : ℕ) (x : List ℤ) :
    evalInt (addGate i j k) x = 0 ↔ x.getD i 0 = x.getD j 0 + x.getD k 0 := by
  simp only [addGate, evalInt_add, evalInt_X, evalInt_neg, ← sub_eq_add_neg, sub_eq_zero]

theorem evalInt_mulGate_eq_zero_iff (i j k : ℕ) (x : List ℤ) :
    evalInt (mulGate i j k) x = 0 ↔ x.getD i 0 = x.getD j 0 * x.getD k 0 := by
  simp only [mulGate, evalInt_add, evalInt_X, evalInt_neg, evalInt_mul, ← sub_eq_add_neg,
    sub_eq_zero]

/-! ### Semantics over `ℕ`, through the cast bridge -/

theorem eval_constGate_eq_zero_iff (i : ℕ) (c : ℤ) (x : List ℕ) :
    eval (constGate i c) x = 0 ↔ ((x.getD i 0 : ℕ) : ℤ) = c := by
  rw [← evalInt_map_natCast, evalInt_constGate_eq_zero_iff, getD_map_natCast]

theorem eval_eqGate_eq_zero_iff (i j : ℕ) (x : List ℕ) :
    eval (eqGate i j) x = 0 ↔ x.getD i 0 = x.getD j 0 := by
  rw [← evalInt_map_natCast, evalInt_eqGate_eq_zero_iff, getD_map_natCast, getD_map_natCast]
  exact Nat.cast_inj

theorem eval_addGate_eq_zero_iff (i j k : ℕ) (x : List ℕ) :
    eval (addGate i j k) x = 0 ↔ x.getD i 0 = x.getD j 0 + x.getD k 0 := by
  rw [← evalInt_map_natCast, evalInt_addGate_eq_zero_iff, getD_map_natCast, getD_map_natCast,
    getD_map_natCast, ← Nat.cast_add]
  exact Nat.cast_inj

theorem eval_mulGate_eq_zero_iff (i j k : ℕ) (x : List ℕ) :
    eval (mulGate i j k) x = 0 ↔ x.getD i 0 = x.getD j 0 * x.getD k 0 := by
  rw [← evalInt_map_natCast, evalInt_mulGate_eq_zero_iff, getD_map_natCast, getD_map_natCast,
    getD_map_natCast, ← Nat.cast_mul]
  exact Nat.cast_inj

/-! ### Degree: the gates are quadratic -/

theorem degreeBound_constGate_le (i : ℕ) (c : ℤ) : (constGate i c).degreeBound ≤ 1 := by
  refine (degreeBound_add_le _ _).trans ?_
  simp

theorem degreeBound_eqGate_le (i j : ℕ) : (eqGate i j).degreeBound ≤ 1 := by
  refine (degreeBound_add_le _ _).trans (max_le (by simp) ?_)
  exact (degreeBound_neg_le _).trans (by simp)

theorem degreeBound_addGate_le (i j k : ℕ) : (addGate i j k).degreeBound ≤ 1 := by
  refine (degreeBound_add_le _ _).trans (max_le (by simp) ?_)
  refine (degreeBound_neg_le _).trans ((degreeBound_add_le _ _).trans ?_)
  simp

theorem degreeBound_mulGate_le (i j k : ℕ) : (mulGate i j k).degreeBound ≤ 2 := by
  refine (degreeBound_add_le _ _).trans (max_le (by simp) ?_)
  refine (degreeBound_neg_le _).trans ((degreeBound_mul_le _ _).trans ?_)
  simp

/-! ### Arity -/

theorem arity_constGate_le (i : ℕ) (c : ℤ) : (constGate i c).arity ≤ i + 1 := by
  simp [constGate]

theorem arity_eqGate_le (i j : ℕ) : (eqGate i j).arity ≤ max (i + 1) (j + 1) := by
  simp [eqGate]

theorem arity_addGate_le (i j k : ℕ) :
    (addGate i j k).arity ≤ max (i + 1) (max (j + 1) (k + 1)) := by
  simp [addGate]

theorem arity_mulGate_le (i j k : ℕ) :
    (mulGate i j k).arity ≤ max (i + 1) (max (j + 1) (k + 1)) := by
  simp only [mulGate, arity_add, arity_neg, arity_X]
  exact max_le_max le_rfl ((arity_mul_le _ _).trans (by simp))

/-! ### The sum of squares at most doubles the degree -/

/-- **`sumSquaresCode` at most doubles the degree bound.** With quadratic members this is the
quartic bound of #57. -/
theorem degreeBound_sumSquaresCode_le (ps : List PolynomialCode) :
    (sumSquaresCode ps).degreeBound ≤ 2 * systemDegreeBound ps := by
  refine degreeBound_foldr_add_le _ _ _ fun p hp => ?_
  refine (degreeBound_mul_le p p).trans ?_
  have := degreeBound_le_systemDegreeBound hp
  omega

end PolynomialCode

/-! ### Gates as data, and the allocation contract -/

/-- An elementary gate: the equation defining variable `out` from variables read earlier. The
constant of a `const` gate is a natural number; signs are the compiler's business. -/
inductive Gate
  /-- `x_out = c`. -/
  | const (out : ℕ) (c : ℕ)
  /-- `x_out = x_i`. -/
  | copy (out i : ℕ)
  /-- `x_out = x_i + x_j`. -/
  | add (out i j : ℕ)
  /-- `x_out = x_i * x_j`. -/
  | mul (out i j : ℕ)
  deriving DecidableEq, Repr

namespace Gate

/-- The variable a gate writes. -/
def out : Gate → ℕ
  | const o _ => o
  | copy o _ => o
  | add o _ _ => o
  | mul o _ _ => o

/-- The variables a gate reads. -/
def reads : Gate → List ℕ
  | const _ _ => []
  | copy _ i => [i]
  | add _ i j => [i, j]
  | mul _ i j => [i, j]

/-- The gate's equation, as a code. -/
def code : Gate → PolynomialCode
  | const o c => PolynomialCode.constGate o c
  | copy o i => PolynomialCode.eqGate o i
  | add o i j => PolynomialCode.addGate o i j
  | mul o i j => PolynomialCode.mulGate o i j

/-- The value a gate computes from an assignment, over any semiring. -/
def value {R : Type*} [Semiring R] : Gate → List R → R
  | const _ c, _ => c
  | copy _ i, x => x.getD i 0
  | add _ i j, x => x.getD i 0 + x.getD j 0
  | mul _ i j, x => x.getD i 0 * x.getD j 0

/-- The gate's equation holds at an assignment: the output variable carries the computed value. -/
def Holds {R : Type*} [Semiring R] (g : Gate) (x : List R) : Prop := x.getD g.out 0 = g.value x

instance {R : Type*} [Semiring R] [DecidableEq R] (g : Gate) (x : List R) :
    Decidable (g.Holds x) := by
  unfold Holds
  infer_instance

/-- The equation holds at a natural assignment exactly when it holds at its cast. -/
theorem holds_map_natCast (g : Gate) (x : List ℕ) :
    g.Holds (x.map (Nat.cast : ℕ → ℤ)) ↔ g.Holds x := by
  cases g <;> simp only [Holds, value, out, PolynomialCode.getD_map_natCast] <;> norm_cast

/-- **A gate's code vanishes exactly when its equation holds**, over `ℤ`. -/
theorem evalInt_code_eq_zero_iff (g : Gate) (x : List ℤ) :
    PolynomialCode.evalInt g.code x = 0 ↔ g.Holds x := by
  cases g <;> simp [code, Holds, out, value, PolynomialCode.evalInt_constGate_eq_zero_iff,
    PolynomialCode.evalInt_eqGate_eq_zero_iff, PolynomialCode.evalInt_addGate_eq_zero_iff,
    PolynomialCode.evalInt_mulGate_eq_zero_iff]

/-- **A gate's code vanishes exactly when its equation holds**, over `ℕ`. -/
theorem eval_code_eq_zero_iff (g : Gate) (x : List ℕ) :
    PolynomialCode.eval g.code x = 0 ↔ g.Holds x := by
  cases g <;> simp [code, Holds, out, value, PolynomialCode.eval_constGate_eq_zero_iff,
    PolynomialCode.eval_eqGate_eq_zero_iff, PolynomialCode.eval_addGate_eq_zero_iff,
    PolynomialCode.eval_mulGate_eq_zero_iff]

/-- **Every gate is quadratic.** -/
theorem degreeBound_code_le (g : Gate) : g.code.degreeBound ≤ 2 := by
  cases g with
  | const o c => exact (PolynomialCode.degreeBound_constGate_le o c).trans one_le_two
  | copy o i => exact (PolynomialCode.degreeBound_eqGate_le o i).trans one_le_two
  | add o i j => exact (PolynomialCode.degreeBound_addGate_le o i j).trans one_le_two
  | mul o i j => exact PolynomialCode.degreeBound_mulGate_le o i j

/-- A gate that reads below what it writes uses no variable beyond its output. -/
theorem arity_code_le (g : Gate) (h : ∀ r ∈ g.reads, r < g.out) : g.code.arity ≤ g.out + 1 := by
  cases g with
  | const o c => exact PolynomialCode.arity_constGate_le o c
  | copy o i =>
    have hi := h i (by simp [reads])
    exact (PolynomialCode.arity_eqGate_le o i).trans (by simp [out] at hi ⊢; omega)
  | add o i j =>
    have hi := h i (by simp [reads])
    have hj := h j (by simp [reads])
    exact (PolynomialCode.arity_addGate_le o i j).trans (by simp [out] at hi hj ⊢; omega)
  | mul o i j =>
    have hi := h i (by simp [reads])
    have hj := h j (by simp [reads])
    exact (PolynomialCode.arity_mulGate_le o i j).trans (by simp [out] at hi hj ⊢; omega)

/-- The value depends only on the variables read. -/
theorem value_congr {R : Type*} [Semiring R] (g : Gate) {x y : List R}
    (h : ∀ r ∈ g.reads, x.getD r 0 = y.getD r 0) : g.value x = g.value y := by
  cases g <;> simp_all [reads, value]

/-- **The allocation contract for one gate**: it writes `n` and reads only below `n`. -/
def Fresh (g : Gate) (n : ℕ) : Prop := g.out = n ∧ ∀ r ∈ g.reads, r < n

end Gate

/-- **The allocation contract for a gate list**: starting at `n`, the gates write `n, n + 1, …`
in order, each reading only original variables (below `n`) or the outputs of earlier gates. -/
def WellOrdered : ℕ → List Gate → Prop
  | _, [] => True
  | n, g :: gs => g.Fresh n ∧ WellOrdered (n + 1) gs

@[simp] theorem wellOrdered_nil (n : ℕ) : WellOrdered n [] := trivial

@[simp] theorem wellOrdered_cons (n : ℕ) (g : Gate) (gs : List Gate) :
    WellOrdered n (g :: gs) ↔ g.Fresh n ∧ WellOrdered (n + 1) gs := Iff.rfl

theorem getD_of_take_eq {R : Type*} [Zero R] {y x : List R} {n : ℕ} (h : y.take n = x)
    {r : ℕ} (hr : r < n) : y.getD r 0 = x.getD r 0 := by
  rw [← h, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hr]

/-- **Soundness of the contract.** An assignment of the first `n` variables extends, along a
well-ordered gate list, to an assignment of `n + gs.length` variables satisfying every gate; the
original variables are preserved as a prefix. Over any semiring, so natural inputs get natural
auxiliary values. -/
theorem exists_extension {R : Type*} [Semiring R] :
    ∀ (gs : List Gate) (n : ℕ), WellOrdered n gs → ∀ x : List R, x.length = n →
      ∃ y : List R, y.length = n + gs.length ∧ y.take n = x ∧ ∀ g ∈ gs, g.Holds y
  | [], n, _, x, hx => ⟨x, by simp [hx], by rw [← hx, List.take_length], by simp⟩
  | g :: gs, n, ⟨⟨hout, hreads⟩, hwo⟩, x, hx => by
    obtain ⟨y, hy, hyx, hgs⟩ :=
      exists_extension gs (n + 1) hwo (x ++ [g.value x]) (by simp [hx])
    have hsplit : y = (x ++ [g.value x]) ++ y.drop (n + 1) := by
      rw [← hyx, List.take_append_drop]
    have hyn : y.take n = x := by
      rw [hsplit, List.append_assoc, List.take_left' hx]
    refine ⟨y, by simp [hy]; omega, hyn, ?_⟩
    rw [List.forall_mem_cons]
    refine ⟨?_, hgs⟩
    have hval : g.value y = g.value x :=
      g.value_congr fun r hr => getD_of_take_eq hyn (hreads r hr)
    have hread : y.getD n 0 = g.value x := by
      rw [hsplit, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hx]), ← hx,
        List.getElem?_concat_length, Option.getD_some]
    change y.getD g.out 0 = g.value y
    rw [hout, hread, hval]

/-! ### Regression examples -/

/-- The degree bounds are computable, and exact on the gates. -/
example : (PolynomialCode.mulGate 2 0 1).degreeBound = 2 := by decide
example : (PolynomialCode.addGate 2 0 1).degreeBound = 1 := by decide
example : (PolynomialCode.constGate 0 7).degreeBound = 1 := by decide
example : (PolynomialCode.eqGate 0 1).degreeBound = 1 := by decide

/-- `x₂ = x₀ · x₁`, then `x₃ = x₂ + x₀`: two original variables, two gates, well ordered. -/
example : WellOrdered 2 [Gate.mul 2 0 1, Gate.add 3 2 0] := by
  simp [WellOrdered, Gate.Fresh, Gate.reads, Gate.out]

/-- A gate that reads what it writes is not fresh: circular definitions are excluded. -/
example : ¬ (Gate.copy 3 3).Fresh 3 := by simp [Gate.Fresh, Gate.reads, Gate.out]

/-- A gate that reads a *later* variable is not fresh either. -/
example : ¬ WellOrdered 2 [Gate.add 2 0 3, Gate.const 3 1] := by
  simp [WellOrdered, Gate.Fresh, Gate.reads, Gate.out]

/-- The extension theorem, instantiated: `[3, 4]` extends to `[3, 4, 12, 15]`. -/
example : ∀ g ∈ [Gate.mul 2 0 1, Gate.add 3 2 0], g.Holds ([3, 4, 12, 15] : List ℕ) := by
  decide

end Hilbert10


/- Source: Hilbert10.Internal.SumSquaresComp, Hilbert10 v2.3.0, Apache-2.0. -/
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/

/-!
# The sum-of-squares transformation is primitive recursive

Issue #53, third layer. `sumSquaresCode` is a `map` of `mul` under a `foldr` of `add`, so its
computability is exactly mathlib's `Primrec.list_map` and `Primrec.list_foldr` applied to the
operation-level lemmas of `Internal/CodeAlgebraComp.lean`. Nothing new about codes is proved.

## Main results

* `Hilbert10.PolynomialCode.primrec_sumSquaresCode`
* `Hilbert10.PolynomialCode.computable_sumSquaresCode`
-/

namespace Hilbert10

namespace PolynomialCode

theorem primrec_sumSquaresCode : Primrec sumSquaresCode := by
  refine (Primrec.list_foldr (f := fun ps : List PolynomialCode => ps.map fun p => mul p p)
    (g := fun _ => zero) (h := fun _ q => add q.1 q.2) ?_ (Primrec.const zero) ?_).of_eq
    fun ps => rfl
  · exact Primrec.list_map (f := fun ps => ps) (g := fun _ p => mul p p) Primrec.id
      (Primrec₂.comp primrec₂_mul Primrec.snd Primrec.snd)
  · exact Primrec₂.comp primrec₂_add (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)

theorem computable_sumSquaresCode : Computable sumSquaresCode := primrec_sumSquaresCode.to_comp

end PolynomialCode

end Hilbert10


/- Source: Hilbert10.Systems, Hilbert10 v2.3.0, Apache-2.0. -/
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/

/-!
# Finite systems of equations with a shared assignment

Issue #53. A *system* is a list of codes, and it is solvable when **one** assignment is a root of
every member. This module defines the two system predicates, proves each equivalent to single
solvability of the sum-of-squares code with *the same witness*, and packages the equivalences
as many-one reductions in both directions. Systems and single equations therefore have the same
many-one degree, over `ℕ` and over `ℤ`.

## One witness for the whole system

The contract is the shared assignment. `x₀ = 0` and `x₀ = 1` are each solvable, but their system
is not, and that pair is the regression test that distinguishes the definition below from "a
witness for each equation". Nothing here relabels variables between equations; a consumer that
needs fresh variables (#57) supplies its own allocation.

## Main definitions

* `Hilbert10.SystemNatSolvable`, `Hilbert10.SystemIntSolvable`

## Main results

* `Hilbert10.systemNatSolvable_iff_natSolvable_sumSquaresCode`,
  `Hilbert10.systemIntSolvable_iff_intSolvable_sumSquaresCode`
* `Hilbert10.natSolvable_manyOneEquiv_systemNatSolvable`,
  `Hilbert10.intSolvable_manyOneEquiv_systemIntSolvable`
-/

namespace Hilbert10

open PolynomialCode

/-- **A system with a natural root**: one assignment at which every member vanishes. -/
def SystemNatSolvable (ps : List PolynomialCode) : Prop :=
  ∃ x : List ℕ, ∀ p ∈ ps, p.eval x = 0

/-- **A system with an integer root**: one assignment at which every member vanishes. -/
def SystemIntSolvable (ps : List PolynomialCode) : Prop :=
  ∃ x : List ℤ, ∀ p ∈ ps, p.evalInt x = 0

theorem systemNatSolvable_iff (ps : List PolynomialCode) :
    SystemNatSolvable ps ↔ ∃ x : List ℕ, ∀ p ∈ ps, p.eval x = 0 := Iff.rfl

theorem systemIntSolvable_iff (ps : List PolynomialCode) :
    SystemIntSolvable ps ↔ ∃ x : List ℤ, ∀ p ∈ ps, p.evalInt x = 0 := Iff.rfl

/-! ### Systems reduce to single equations, with the same witness -/

/-- **A system has a natural root exactly when its sum of squares does**, at the same
assignment. -/
theorem systemNatSolvable_iff_natSolvable_sumSquaresCode (ps : List PolynomialCode) :
    SystemNatSolvable ps ↔ NatSolvable (sumSquaresCode ps) :=
  exists_congr fun x => (eval_sumSquaresCode_eq_zero_iff ps x).symm

/-- **A system has an integer root exactly when its sum of squares does**, at the same
assignment. -/
theorem systemIntSolvable_iff_intSolvable_sumSquaresCode (ps : List PolynomialCode) :
    SystemIntSolvable ps ↔ IntSolvable (sumSquaresCode ps) :=
  exists_congr fun x => (evalInt_sumSquaresCode_eq_zero_iff ps x).symm

/-! ### Single equations are one-element systems -/

theorem natSolvable_iff_systemNatSolvable_singleton (p : PolynomialCode) :
    NatSolvable p ↔ SystemNatSolvable [p] :=
  exists_congr fun _ => by simp

theorem intSolvable_iff_systemIntSolvable_singleton (p : PolynomialCode) :
    IntSolvable p ↔ SystemIntSolvable [p] :=
  exists_congr fun _ => by simp

/-! ### The reductions -/

theorem computable_singleton : Computable fun p : PolynomialCode => [p] :=
  (Primrec₂.comp Primrec.list_cons Primrec.id (Primrec.const [])).to_comp

theorem systemNatSolvable_manyOneReducible_natSolvable : SystemNatSolvable ≤₀ NatSolvable :=
  ⟨sumSquaresCode, computable_sumSquaresCode, systemNatSolvable_iff_natSolvable_sumSquaresCode⟩

theorem natSolvable_manyOneReducible_systemNatSolvable : NatSolvable ≤₀ SystemNatSolvable :=
  ⟨fun p => [p], computable_singleton, natSolvable_iff_systemNatSolvable_singleton⟩

theorem systemIntSolvable_manyOneReducible_intSolvable : SystemIntSolvable ≤₀ IntSolvable :=
  ⟨sumSquaresCode, computable_sumSquaresCode, systemIntSolvable_iff_intSolvable_sumSquaresCode⟩

theorem intSolvable_manyOneReducible_systemIntSolvable : IntSolvable ≤₀ SystemIntSolvable :=
  ⟨fun p => [p], computable_singleton, intSolvable_iff_systemIntSolvable_singleton⟩

/-- **Systems and single equations have the same many-one degree over `ℕ`.** -/
theorem natSolvable_manyOneEquiv_systemNatSolvable : ManyOneEquiv NatSolvable SystemNatSolvable :=
  ⟨natSolvable_manyOneReducible_systemNatSolvable, systemNatSolvable_manyOneReducible_natSolvable⟩

/-- **Systems and single equations have the same many-one degree over `ℤ`.** -/
theorem intSolvable_manyOneEquiv_systemIntSolvable : ManyOneEquiv IntSolvable SystemIntSolvable :=
  ⟨intSolvable_manyOneReducible_systemIntSolvable, systemIntSolvable_manyOneReducible_intSolvable⟩

/-! ### Regression examples

The specification tests for the shared-assignment contract. -/

/-- The empty system is satisfied by the empty assignment. -/
example : SystemNatSolvable [] := ⟨[], by simp⟩
example : SystemIntSolvable [] := ⟨[], by simp⟩

/-- `x₀ = 0`. -/
def xEq0 : PolynomialCode := ⟨[(1, [1])]⟩
/-- `x₀ - 1 = 0`. -/
def xEq1 : PolynomialCode := ⟨[(1, [1]), (-1, [])]⟩

example : NatSolvable xEq0 := ⟨[0], by decide⟩
example : NatSolvable xEq1 := ⟨[1], by decide⟩

/-- **The contradictory pair.** Each equation is solvable; the system is not, because one
assignment must serve both. This is the test that separates "one witness for the whole system"
from "a witness for each equation". -/
example : ¬ SystemNatSolvable [xEq0, xEq1] := by
  rintro ⟨x, hx⟩
  have h0 := hx xEq0 (by simp)
  have h1 := hx xEq1 (by simp)
  cases x with
  | nil => simp [xEq1, eval, evalMonomial] at h1
  | cons a as =>
    simp [xEq0, xEq1, eval, evalMonomial] at h0 h1
    omega

example : ¬ SystemIntSolvable [xEq0, xEq1] := by
  rintro ⟨x, hx⟩
  have h0 := hx xEq0 (by simp)
  have h1 := hx xEq1 (by simp)
  cases x with
  | nil => simp [xEq1, evalInt, evalMonomialInt] at h1
  | cons a as =>
    simp [xEq0, xEq1, evalInt, evalMonomialInt] at h0 h1
    omega

/-- A satisfiable pair genuinely sharing variables: `x₀ + x₁ = 5` and `x₀ - x₁ = 1`, solved by
`[3, 2]`. -/
example : SystemNatSolvable
    [⟨[(1, [1]), (1, [0, 1]), (-5, [])]⟩, ⟨[(1, [1]), (-1, [0, 1]), (-1, [])]⟩] :=
  ⟨[3, 2], by decide⟩

/-- Constant equations: `0 = 0` is satisfied by anything, `1 = 0` by nothing. -/
example : SystemNatSolvable [const 0, const 0] := ⟨[], by simp⟩
example : ¬ SystemNatSolvable [const 1] := by
  rintro ⟨x, hx⟩
  simpa using hx (const 1) (by simp)

/-- Ragged exponent vectors: arities `1` and `3` in one system, one assignment for both. -/
example : SystemNatSolvable [⟨[(1, [1])]⟩, ⟨[(1, [0, 0, 1]), (-1, [])]⟩] :=
  ⟨[0, 0, 1], by decide⟩
example : systemArity [⟨[(1, [1])]⟩, ⟨[(1, [0, 0, 1]), (-1, [])]⟩] = 3 := by decide

end Hilbert10


/- Source: Hilbert10.QuadraticLowering, Hilbert10 v2.3.0, Apache-2.0. -/
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/

/-!
# Quadratic lowering: compiling expressions to well-ordered gate lists

Issue #57, second checkpoint: the transformation from one polynomial equation to a system of
equations of degree at most two. Its first stage is **one monomial**; the second compiles the
**whole polynomial** into two accumulators; the third turns the gates into equations, appends
the terminal equality, and proves root equivalence over `ℕ` and `ℤ` with the bounds.
Compiling an exponent vector returns a gate list, the wire carrying the monomial's value, and
the next unused wire. The contract has three parts, and each later stage (powers, weighted
terms, the two accumulators) composes them without reopening the allocation argument:

* **well-ordering** — the gates are `WellOrdered next`, so `exists_extension` (completeness)
  applies;
* **bookkeeping** — the next unused wire is exactly `next + gates.length`, and the output wire
  lies below it;
* **soundness** — *any* assignment satisfying the gates reads the intended value from the output
  wire. This is the direction well-ordering exists for: existence of a satisfying extension says
  nothing about what a satisfying assignment must contain.

The empty exponent vector compiles to a wire holding `1`; zero exponents allocate nothing.

## Values, generically

`monomialValueFrom j e x` is the monomial's value read off an assignment by `getD`, over any
semiring, so one soundness proof serves `ℤ` and `ℕ`; `evalMonomialInt_eq_monomialValue` and
`evalMonomial_eq_monomialValue` connect it to the wire format's two evaluators.

## Main definitions

* `Hilbert10.Compiled`, `Hilbert10.mulPow`, `Hilbert10.compileMonomial`
* `Hilbert10.CompiledPoly`, `Hilbert10.compileTerm`, `Hilbert10.compilePoly`

## Main results

* `Hilbert10.compileMonomial_wellOrdered`, `compileMonomial_next`, `compileMonomial_out_lt`
* `Hilbert10.compileMonomial_sound`, and its `ℤ` and `ℕ` readings
* `Hilbert10.compilePoly_wellOrdered`, `compilePoly_length` (exact: `1 + Σ (exponent sum + 4)`),
  `compilePoly_next`, `compilePoly_pos_lt`, `compilePoly_neg_lt`
* `Hilbert10.compilePoly_sound` (`evalInt p y = y[pos] − y[neg]` at any satisfying `y`) and
  `compilePoly_sound_nat`
* `Hilbert10.quadraticSystem`, `gateCount`; `quadraticSystem_eval_zero_iff` (pointwise semantics),
  `evalInt_eq_zero_iff_exists_aux` (extension correctness), and the two root equivalences
  `intSolvable_iff_systemIntSolvable_quadraticSystem`,
  `natSolvable_iff_systemNatSolvable_quadraticSystem`
* `Hilbert10.systemDegreeBound_quadraticSystem_le` (`≤ 2`), `systemArity_quadraticSystem_le`
  (`≤ p.arity + gateCount p`), `quadraticSystem_length` (`gateCount p + 1`)
-/

namespace Hilbert10

open PolynomialCode

/-! ### Monomial values, read by `getD` -/

/-- The value of the exponent vector `e`, its first entry referring to variable `j`, at an
assignment, over any semiring. Variables past the end of the assignment read as `0`. -/
def monomialValueFrom {R : Type*} [Semiring R] : ℕ → MonomialCode → List R → R
  | _, [], _ => 1
  | j, a :: es, x => x.getD j 0 ^ a * monomialValueFrom (j + 1) es x

theorem evalMonomialInt_drop_eq (x : List ℤ) :
    ∀ (e : MonomialCode) (i : ℕ), evalMonomialInt e (x.drop i) = monomialValueFrom i e x := by
  intro e
  induction e with
  | nil => intro i; simp [monomialValueFrom]
  | cons a es ih =>
    intro i
    by_cases hi : i < x.length
    · rw [List.drop_eq_getElem_cons hi]
      simp only [evalMonomialInt, monomialValueFrom, List.getD_eq_getElem _ _ hi, ih]
    · have hnil : x.drop i = [] := List.drop_eq_nil_of_le (le_of_not_gt hi)
      have hnil' : x.drop (i + 1) = [] := List.drop_eq_nil_of_le (by omega)
      have h0 : x.getD i 0 = 0 := List.getD_eq_default _ _ (le_of_not_gt hi)
      rw [hnil]
      simp only [evalMonomialInt, monomialValueFrom, h0, ← ih (i + 1), hnil']

/-- The wire format's integer monomial evaluator, in `getD` form. -/
theorem evalMonomialInt_eq_monomialValue (e : MonomialCode) (x : List ℤ) :
    evalMonomialInt e x = monomialValueFrom 0 e x := by
  simpa using evalMonomialInt_drop_eq x e 0

theorem monomialValueFrom_map_natCast (x : List ℕ) :
    ∀ (e : MonomialCode) (j : ℕ),
      monomialValueFrom j e (x.map (Nat.cast : ℕ → ℤ)) = ((monomialValueFrom j e x : ℕ) : ℤ) := by
  intro e
  induction e with
  | nil => intro j; simp [monomialValueFrom]
  | cons a es ih =>
    intro j
    simp only [monomialValueFrom, getD_map_natCast, ih, Nat.cast_mul, Nat.cast_pow]

/-- The wire format's natural monomial evaluator, in `getD` form. -/
theorem evalMonomial_eq_monomialValue (e : MonomialCode) (x : List ℕ) :
    evalMonomial e x = ((monomialValueFrom 0 e x : ℕ) : ℤ) := by
  rw [← evalMonomialInt_map_natCast, evalMonomialInt_eq_monomialValue,
    monomialValueFrom_map_natCast]

/-! ### Well-ordering composes along `++` -/

theorem wellOrdered_append (n : ℕ) :
    ∀ gs₁ gs₂ : List Gate,
      WellOrdered n (gs₁ ++ gs₂) ↔ WellOrdered n gs₁ ∧ WellOrdered (n + gs₁.length) gs₂
  | [], gs₂ => by simp
  | g :: gs₁, gs₂ => by
    simp only [List.cons_append, wellOrdered_cons, List.length_cons, wellOrdered_append (n + 1)
      gs₁ gs₂, and_assoc]
    rw [Nat.add_assoc, Nat.add_comm gs₁.length 1]

/-! ### The output of a compilation -/

/-- A compiled expression: its defining gates, the wire carrying its value, and the next
unused wire. -/
structure Compiled where
  /-- The defining gates, well ordered from the wire the compilation started at. -/
  gates : List Gate
  /-- The wire carrying the expression's value. -/
  out : ℕ
  /-- The next unused wire. -/
  next : ℕ
  deriving DecidableEq, Repr

/-! ### Repeated multiplication by one variable -/

/-- `a` multiplications of wire `acc` by variable `j`, allocating from `next`. -/
def mulPow (j acc next : ℕ) : ℕ → Compiled
  | 0 => ⟨[], acc, next⟩
  | a + 1 =>
    let c := mulPow j next (next + 1) a
    ⟨Gate.mul next acc j :: c.gates, c.out, c.next⟩

theorem mulPow_next (j acc next : ℕ) : ∀ a : ℕ, (mulPow j acc next a).next = next + a
  | 0 => rfl
  | a + 1 => by
    simp only [mulPow, mulPow_next j next (next + 1) a]
    omega

theorem mulPow_length (j acc next : ℕ) : ∀ a : ℕ, (mulPow j acc next a).gates.length = a
  | 0 => rfl
  | a + 1 => by simp [mulPow, mulPow_length j next (next + 1) a]

theorem mulPow_out_lt (j : ℕ) :
    ∀ (a acc next : ℕ), acc < next → (mulPow j acc next a).out < next + a
  | 0, acc, next, h => by simpa [mulPow] using h
  | a + 1, acc, next, _ => by
    have := mulPow_out_lt j a next (next + 1) (Nat.lt_succ_self next)
    simp only [mulPow]
    omega

theorem mulPow_wellOrdered (j : ℕ) :
    ∀ (a acc next : ℕ), acc < next → j < next → WellOrdered next (mulPow j acc next a).gates
  | 0, _, _, _, _ => trivial
  | a + 1, acc, next, hacc, hj => by
    refine ⟨⟨rfl, ?_⟩, mulPow_wellOrdered j a next (next + 1) (Nat.lt_succ_self next) (by omega)⟩
    intro r hr
    simp only [Gate.reads, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> assumption

/-- **Soundness**: any assignment satisfying the gates reads `acc · xⱼᵃ` from the output. -/
theorem mulPow_sound {R : Type*} [Semiring R] (j : ℕ) (x : List R) :
    ∀ (a acc next : ℕ), (∀ g ∈ (mulPow j acc next a).gates, g.Holds x) →
      x.getD (mulPow j acc next a).out 0 = x.getD acc 0 * x.getD j 0 ^ a
  | 0, acc, next, _ => by simp [mulPow]
  | a + 1, acc, next, h => by
    simp only [mulPow, List.forall_mem_cons] at h
    obtain ⟨hg, hrest⟩ := h
    have ih := mulPow_sound j x a next (next + 1) hrest
    simp only [Gate.Holds, Gate.out, Gate.value] at hg
    simp only [mulPow, ih, hg, pow_succ', mul_assoc]

/-! ### One monomial -/

/-- Multiply wire `acc` by the monomial `es` whose first entry refers to variable `j`,
allocating from `next`. -/
def compileMonomialFrom (acc next : ℕ) : ℕ → MonomialCode → Compiled
  | _, [] => ⟨[], acc, next⟩
  | j, a :: es =>
    let c₁ := mulPow j acc next a
    let c₂ := compileMonomialFrom c₁.out c₁.next (j + 1) es
    ⟨c₁.gates ++ c₂.gates, c₂.out, c₂.next⟩

theorem compileMonomialFrom_next :
    ∀ (es : MonomialCode) (acc next j : ℕ),
      (compileMonomialFrom acc next j es).next = next + es.sum
  | [], _, _, _ => by simp [compileMonomialFrom]
  | a :: es, acc, next, j => by
    simp only [compileMonomialFrom, compileMonomialFrom_next es, mulPow_next, List.sum_cons]
    omega

theorem compileMonomialFrom_length :
    ∀ (es : MonomialCode) (acc next j : ℕ),
      (compileMonomialFrom acc next j es).gates.length = es.sum
  | [], _, _, _ => rfl
  | a :: es, acc, next, j => by
    simp [compileMonomialFrom, mulPow_length, compileMonomialFrom_length es]

theorem compileMonomialFrom_out_lt :
    ∀ (es : MonomialCode) (acc next j : ℕ), acc < next →
      (compileMonomialFrom acc next j es).out < next + es.sum
  | [], acc, next, j, h => by simpa [compileMonomialFrom] using h
  | a :: es, acc, next, j, h => by
    have h1 := mulPow_out_lt j a acc next h
    have h2 := compileMonomialFrom_out_lt es (mulPow j acc next a).out (mulPow j acc next a).next
      (j + 1) (by rw [mulPow_next]; exact h1)
    simp only [compileMonomialFrom, mulPow_next, List.sum_cons] at h2 ⊢
    omega

theorem compileMonomialFrom_wellOrdered :
    ∀ (es : MonomialCode) (acc next j : ℕ), acc < next → j + es.length ≤ next →
      WellOrdered next (compileMonomialFrom acc next j es).gates
  | [], _, _, _, _, _ => trivial
  | a :: es, acc, next, j, hacc, hj => by
    simp only [List.length_cons] at hj
    have h1 := mulPow_wellOrdered j a acc next hacc (by omega)
    have h2 := compileMonomialFrom_wellOrdered es (mulPow j acc next a).out
      (mulPow j acc next a).next (j + 1)
      (by rw [mulPow_next]; exact mulPow_out_lt j a acc next hacc) (by rw [mulPow_next]; omega)
    simp only [compileMonomialFrom, wellOrdered_append, mulPow_length]
    simp only [mulPow_next] at h2 ⊢
    exact ⟨h1, h2⟩

/-- **Soundness**: any assignment satisfying the gates reads `acc · (the monomial)` from the
output. -/
theorem compileMonomialFrom_sound {R : Type*} [Semiring R] (x : List R) :
    ∀ (es : MonomialCode) (acc next j : ℕ),
      (∀ g ∈ (compileMonomialFrom acc next j es).gates, g.Holds x) →
        x.getD (compileMonomialFrom acc next j es).out 0 = x.getD acc 0 * monomialValueFrom j es x
  | [], acc, next, j, _ => by simp [compileMonomialFrom, monomialValueFrom]
  | a :: es, acc, next, j, h => by
    simp only [compileMonomialFrom, List.forall_mem_append] at h
    obtain ⟨h1, h2⟩ := h
    have s1 := mulPow_sound j x a acc next h1
    have s2 := compileMonomialFrom_sound x es _ _ (j + 1) h2
    simp only [compileMonomialFrom, monomialValueFrom, s2, s1, mul_assoc]

/-- Compile one monomial, allocating from `next`: a wire holding `1`, then the multiplications.
The empty exponent vector compiles to that single wire. -/
def compileMonomial (e : MonomialCode) (next : ℕ) : Compiled :=
  let c := compileMonomialFrom next (next + 1) 0 e
  ⟨Gate.const next 1 :: c.gates, c.out, c.next⟩

theorem compileMonomial_next (e : MonomialCode) (n : ℕ) :
    (compileMonomial e n).next = n + 1 + e.sum := by
  simp [compileMonomial, compileMonomialFrom_next]

theorem compileMonomial_length (e : MonomialCode) (n : ℕ) :
    (compileMonomial e n).gates.length = 1 + e.sum := by
  simp [compileMonomial, compileMonomialFrom_length]
  omega

theorem compileMonomial_out_lt (e : MonomialCode) (n : ℕ) :
    (compileMonomial e n).out < (compileMonomial e n).next := by
  have := compileMonomialFrom_out_lt e n (n + 1) 0 (Nat.lt_succ_self n)
  simp only [compileMonomial, compileMonomialFrom_next]
  omega

/-- **Well-ordering**, given that the monomial reads only original variables below `n`. -/
theorem compileMonomial_wellOrdered (e : MonomialCode) (n : ℕ) (h : e.length ≤ n) :
    WellOrdered n (compileMonomial e n).gates :=
  ⟨⟨rfl, by simp [Gate.reads]⟩,
    compileMonomialFrom_wellOrdered e n (n + 1) 0 (Nat.lt_succ_self n) (by omega)⟩

/-- **Soundness**: any assignment satisfying the gates reads the monomial's value from the
output wire, over any semiring. -/
theorem compileMonomial_sound {R : Type*} [Semiring R] (e : MonomialCode) (n : ℕ) (x : List R)
    (h : ∀ g ∈ (compileMonomial e n).gates, g.Holds x) :
    x.getD (compileMonomial e n).out 0 = monomialValueFrom 0 e x := by
  simp only [compileMonomial, List.forall_mem_cons] at h
  obtain ⟨h0, hrest⟩ := h
  simp only [Gate.Holds, Gate.out, Gate.value, Nat.cast_one] at h0
  simp only [compileMonomial, compileMonomialFrom_sound x e n (n + 1) 0 hrest, h0, one_mul]

/-- The `ℤ` reading: the output wire carries `evalMonomialInt e x`. -/
theorem compileMonomial_sound_int (e : MonomialCode) (n : ℕ) (x : List ℤ)
    (h : ∀ g ∈ (compileMonomial e n).gates, g.Holds x) :
    x.getD (compileMonomial e n).out 0 = evalMonomialInt e x := by
  rw [compileMonomial_sound e n x h, evalMonomialInt_eq_monomialValue]

/-- The `ℕ` reading: the output wire carries `evalMonomial e x`, up to the cast. -/
theorem compileMonomial_sound_nat (e : MonomialCode) (n : ℕ) (x : List ℕ)
    (h : ∀ g ∈ (compileMonomial e n).gates, g.Holds x) :
    ((x.getD (compileMonomial e n).out 0 : ℕ) : ℤ) = evalMonomial e x := by
  rw [compileMonomial_sound e n x h, evalMonomial_eq_monomialValue]

/-! ### The whole polynomial, with two accumulators

A polynomial is compiled in one pass. The state carries the gates so far, the next unused wire,
and the two accumulator wires: `pos` collects the terms with nonnegative coefficient, `neg` those
with negative coefficient, each as a sum of `|c| · monomial`. Both start at one wire holding
`0`. Zero coefficients are processed like any other; skipping them would be an optimisation
with no role in correctness.

The invariant `evalInt p y = y[pos] − y[neg]` is stated over `ℤ` for *any* satisfying
assignment, and the natural reading is obtained through the cast — never through truncated
subtraction. -/

/-- A partially or fully compiled polynomial. -/
structure CompiledPoly where
  /-- The defining gates so far. -/
  gates : List Gate
  /-- The wire accumulating the terms with nonnegative coefficient. -/
  pos : ℕ
  /-- The wire accumulating the terms with negative coefficient. -/
  neg : ℕ
  /-- The next unused wire. -/
  next : ℕ
  deriving DecidableEq, Repr

/-- The gates one term adds: its monomial, a constant holding `|c|`, their product, and the
addition into the accumulator its sign selects. -/
def termGates (s : CompiledPoly) (t : ℤ × MonomialCode) : List Gate :=
  let cm := compileMonomial t.2 s.next
  cm.gates ++ [Gate.const cm.next t.1.natAbs, Gate.mul (cm.next + 1) cm.out cm.next,
    Gate.add (cm.next + 2) (if 0 ≤ t.1 then s.pos else s.neg) (cm.next + 1)]

/-- Compile one term onto the state. -/
def compileTerm (s : CompiledPoly) (t : ℤ × MonomialCode) : CompiledPoly :=
  let cm := compileMonomial t.2 s.next
  { gates := s.gates ++ termGates s t
    pos := if 0 ≤ t.1 then cm.next + 2 else s.pos
    neg := if 0 ≤ t.1 then s.neg else cm.next + 2
    next := cm.next + 3 }

/-- Compile a term list onto the state, left to right. -/
def compileTerms (s : CompiledPoly) : List (ℤ × MonomialCode) → CompiledPoly
  | [] => s
  | t :: ts => compileTerms (compileTerm s t) ts

/-- **Compile a polynomial**, allocating from `next`: a zero wire that both accumulators start
from, then the terms in order. -/
def compilePoly (p : PolynomialCode) (next : ℕ) : CompiledPoly :=
  compileTerms ⟨[Gate.const next 0], next, next, next + 1⟩ p.terms

theorem termGates_length (s : CompiledPoly) (t : ℤ × MonomialCode) :
    (termGates s t).length = t.2.sum + 4 := by
  simp only [termGates, List.length_append, compileMonomial_length, List.length_cons,
    List.length_nil]
  omega

theorem termGates_wellOrdered (s : CompiledPoly) (t : ℤ × MonomialCode) (hpos : s.pos < s.next)
    (hneg : s.neg < s.next) (he : t.2.length ≤ s.next) : WellOrdered s.next (termGates s t) := by
  have hout := compileMonomial_out_lt t.2 s.next
  have hnext := compileMonomial_next t.2 s.next
  simp only [termGates, wellOrdered_append, compileMonomial_length]
  refine ⟨compileMonomial_wellOrdered _ _ he, ?_⟩
  by_cases hc : 0 ≤ t.1 <;>
    simp only [hc, if_true, if_false, WellOrdered, Gate.Fresh, Gate.out, Gate.reads,
      List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true] <;>
    omega

/-- **Soundness of one term**: any assignment satisfying its gates moves `pos − neg` by exactly
`c · monomial`. -/
theorem termGates_sound (s : CompiledPoly) (t : ℤ × MonomialCode) (y : List ℤ)
    (h : ∀ g ∈ termGates s t, g.Holds y) :
    y.getD (compileTerm s t).pos 0 - y.getD (compileTerm s t).neg 0 =
      y.getD s.pos 0 - y.getD s.neg 0 + t.1 * evalMonomialInt t.2 y := by
  simp only [termGates, List.forall_mem_append, List.forall_mem_cons, List.mem_nil_iff,
    false_implies, implies_true, and_true] at h
  obtain ⟨hm, hk, hmul, hadd⟩ := h
  have hout := compileMonomial_sound_int t.2 s.next y hm
  simp only [Gate.Holds, Gate.out, Gate.value] at hk hmul hadd
  simp only [compileTerm]
  rw [Int.natCast_natAbs] at hk
  by_cases hc : 0 ≤ t.1
  · simp only [hc, if_true] at hadd ⊢
    rw [hadd, hmul, hout, hk, abs_of_nonneg hc]
    ring
  · simp only [hc, if_false] at hadd ⊢
    rw [hadd, hmul, hout, hk, abs_of_neg (lt_of_not_ge hc)]
    ring

theorem mem_gates_compileTerms (s : CompiledPoly) :
    ∀ ts, ∀ g ∈ s.gates, g ∈ (compileTerms s ts).gates
  | [], _, hg => hg
  | t :: ts, g, hg =>
    mem_gates_compileTerms (compileTerm s t) ts g (by simp [compileTerm, hg])

/-- The invariant carried along the fold: well ordered from `n`, exact bookkeeping, and both
accumulators already allocated. -/
structure CompiledPoly.Inv (n : ℕ) (s : CompiledPoly) : Prop where
  wellOrdered : WellOrdered n s.gates
  next_eq : s.next = n + s.gates.length
  pos_lt : s.pos < s.next
  neg_lt : s.neg < s.next

theorem CompiledPoly.Inv.compileTerm {n : ℕ} {s : CompiledPoly} (hs : s.Inv n)
    {t : ℤ × MonomialCode} (he : t.2.length ≤ n) : (Hilbert10.compileTerm s t).Inv n where
  wellOrdered := by
    simp only [Hilbert10.compileTerm, wellOrdered_append]
    rw [← hs.next_eq]
    exact ⟨hs.wellOrdered, termGates_wellOrdered s t hs.pos_lt hs.neg_lt
      (he.trans (by rw [hs.next_eq]; exact Nat.le_add_right n _))⟩
  next_eq := by
    have := compileMonomial_next t.2 s.next
    simp only [Hilbert10.compileTerm, List.length_append, termGates_length, hs.next_eq] at this ⊢
    omega
  pos_lt := by
    have := compileMonomial_next t.2 s.next
    have := hs.pos_lt
    simp only [Hilbert10.compileTerm]
    split_ifs <;> omega
  neg_lt := by
    have := compileMonomial_next t.2 s.next
    have := hs.neg_lt
    simp only [Hilbert10.compileTerm]
    split_ifs <;> omega

theorem CompiledPoly.Inv.compileTerms {n : ℕ} :
    ∀ (ts : List (ℤ × MonomialCode)) {s : CompiledPoly}, s.Inv n → (∀ t ∈ ts, t.2.length ≤ n) →
      (Hilbert10.compileTerms s ts).Inv n
  | [], _, hs, _ => hs
  | t :: ts, s, hs, h =>
    CompiledPoly.Inv.compileTerms ts (hs.compileTerm (h t (by simp)))
      fun u hu => h u (by simp [hu])

theorem compileTerms_length (s : CompiledPoly) :
    ∀ ts : List (ℤ × MonomialCode),
      (compileTerms s ts).gates.length = s.gates.length + (ts.map fun t => t.2.sum + 4).sum
  | [] => by simp [compileTerms]
  | t :: ts => by
    change (compileTerms (compileTerm s t) ts).gates.length = _
    rw [compileTerms_length (compileTerm s t) ts]
    simp only [compileTerm, List.length_append, termGates_length, List.map_cons, List.sum_cons]
    omega

theorem compileTerms_next (s : CompiledPoly) :
    ∀ ts : List (ℤ × MonomialCode),
      (compileTerms s ts).next = s.next + (ts.map fun t => t.2.sum + 4).sum
  | [] => by simp [compileTerms]
  | t :: ts => by
    change (compileTerms (compileTerm s t) ts).next = _
    rw [compileTerms_next (compileTerm s t) ts]
    simp only [compileTerm, compileMonomial_next, List.map_cons, List.sum_cons]
    omega

/-- **Soundness of the fold**: any satisfying assignment moves `pos − neg` by exactly the value
of the terms compiled. -/
theorem compileTerms_sound (y : List ℤ) :
    ∀ (ts : List (ℤ × MonomialCode)) (s : CompiledPoly),
      (∀ g ∈ (compileTerms s ts).gates, g.Holds y) →
        y.getD (compileTerms s ts).pos 0 - y.getD (compileTerms s ts).neg 0 =
          y.getD s.pos 0 - y.getD s.neg 0 + evalInt ⟨ts⟩ y
  | [], s, _ => by simp [compileTerms]
  | t :: ts, s, h => by
    have h1 : ∀ g ∈ termGates s t, g.Holds y := fun g hg =>
      h g (mem_gates_compileTerms _ ts g (by simp [compileTerm, hg]))
    have e1 := termGates_sound s t y h1
    have e2 := compileTerms_sound y ts (compileTerm s t) h
    simp only [compileTerms] at e2 ⊢
    rw [e2, e1, evalInt_mk_cons]
    ring

/-! ### The polynomial-level contracts -/

theorem compilePoly_inv (p : PolynomialCode) (n : ℕ) (h : p.arity ≤ n) :
    (compilePoly p n).Inv n := by
  have h0 : CompiledPoly.Inv n ⟨[Gate.const n 0], n, n, n + 1⟩ :=
    ⟨by simp [WellOrdered, Gate.Fresh, Gate.reads, Gate.out], rfl, Nat.lt_succ_self n,
      Nat.lt_succ_self n⟩
  exact CompiledPoly.Inv.compileTerms p.terms h0 fun t ht => (length_le_arity ht).trans h

/-- **Well-ordering**, given that allocation starts at or above the arity. -/
theorem compilePoly_wellOrdered (p : PolynomialCode) (n : ℕ) (h : p.arity ≤ n) :
    WellOrdered n (compilePoly p n).gates :=
  (compilePoly_inv p n h).wellOrdered

/-- **Exact bookkeeping**: one zero wire, then `exponent sum + 4` gates per term. -/
theorem compilePoly_length (p : PolynomialCode) (n : ℕ) :
    (compilePoly p n).gates.length = 1 + (p.terms.map fun t => t.2.sum + 4).sum := by
  simp [compilePoly, compileTerms_length]

/-- Bookkeeping needs no freshness hypothesis: the next wire is always `n + gates.length`. -/
theorem compilePoly_next (p : PolynomialCode) (n : ℕ) :
    (compilePoly p n).next = n + (compilePoly p n).gates.length := by
  rw [compilePoly_length]
  simp only [compilePoly, compileTerms_next]
  omega

theorem compilePoly_pos_lt (p : PolynomialCode) (n : ℕ) (h : p.arity ≤ n) :
    (compilePoly p n).pos < (compilePoly p n).next :=
  (compilePoly_inv p n h).pos_lt

theorem compilePoly_neg_lt (p : PolynomialCode) (n : ℕ) (h : p.arity ≤ n) :
    (compilePoly p n).neg < (compilePoly p n).next :=
  (compilePoly_inv p n h).neg_lt

/-- **Soundness over `ℤ`**: at any assignment satisfying the gates, the polynomial's value is
the positive accumulator minus the negative one. No freshness hypothesis: this is algebra. -/
theorem compilePoly_sound (p : PolynomialCode) (n : ℕ) (y : List ℤ)
    (h : ∀ g ∈ (compilePoly p n).gates, g.Holds y) :
    evalInt p y = y.getD (compilePoly p n).pos 0 - y.getD (compilePoly p n).neg 0 := by
  have hz : y.getD n 0 = 0 := by
    have := h (Gate.const n 0) (mem_gates_compileTerms _ p.terms _ (by simp))
    simpa [Gate.Holds, Gate.out, Gate.value] using this
  rw [compilePoly, compileTerms_sound y p.terms _ h, hz]
  simp

/-- **Soundness over `ℕ`**, through the cast: never a truncated subtraction. -/
theorem compilePoly_sound_nat (p : PolynomialCode) (n : ℕ) (y : List ℕ)
    (h : ∀ g ∈ (compilePoly p n).gates, g.Holds y) :
    eval p y =
      ((y.getD (compilePoly p n).pos 0 : ℕ) : ℤ) - ((y.getD (compilePoly p n).neg 0 : ℕ) : ℤ) := by
  rw [← evalInt_map_natCast, compilePoly_sound p n (y.map Nat.cast)
    (fun g hg => (Gate.holds_map_natCast g y).mpr (h g hg)), getD_map_natCast, getD_map_natCast]

/-! ### The quadratic system

The defining gates become equations, and one more equation — the terminal equality of the two
accumulators — is appended. That last equation is a *constraint*, not a gate: it allocates no
wire, takes no part in `WellOrdered`, and is exactly what relates the accumulators. Without it
every nonzero constant would be "solvable". -/

/-- The number of auxiliary variables the lowering allocates. -/
def gateCount (p : PolynomialCode) : ℕ := (compilePoly p p.arity).gates.length

/-- **The quadratic system of a polynomial**: its defining gates as equations, then the terminal
equality `pos = neg`. Allocation starts at `p.arity`, so the original variables are a prefix. -/
def quadraticSystem (p : PolynomialCode) : List PolynomialCode :=
  (compilePoly p p.arity).gates.map Gate.code ++
    [eqGate (compilePoly p p.arity).pos (compilePoly p p.arity).neg]

theorem quadraticSystem_length (p : PolynomialCode) :
    (quadraticSystem p).length = gateCount p + 1 := by
  simp [quadraticSystem, gateCount]

/-- **Pointwise semantics over `ℤ`**: the system vanishes at `y` exactly when every defining
gate holds and the two accumulators agree. -/
theorem quadraticSystem_eval_zero_iff (p : PolynomialCode) (y : List ℤ) :
    (∀ q ∈ quadraticSystem p, evalInt q y = 0) ↔
      (∀ g ∈ (compilePoly p p.arity).gates, g.Holds y) ∧
        y.getD (compilePoly p p.arity).pos 0 = y.getD (compilePoly p p.arity).neg 0 := by
  simp only [quadraticSystem, List.forall_mem_append, List.forall_mem_map,
    List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true,
    Gate.evalInt_code_eq_zero_iff, evalInt_eqGate_eq_zero_iff]

/-- **Pointwise semantics over `ℕ`.** -/
theorem quadraticSystem_eval_zero_iff_nat (p : PolynomialCode) (y : List ℕ) :
    (∀ q ∈ quadraticSystem p, eval q y = 0) ↔
      (∀ g ∈ (compilePoly p p.arity).gates, g.Holds y) ∧
        y.getD (compilePoly p p.arity).pos 0 = y.getD (compilePoly p p.arity).neg 0 := by
  simp only [quadraticSystem, List.forall_mem_append, List.forall_mem_map,
    List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true,
    Gate.eval_code_eq_zero_iff, eval_eqGate_eq_zero_iff]

/-! ### Extension correctness

Freshness guarantees the gates can be satisfied; the polynomial's arity guarantees that the
auxiliary suffix is invisible to it. Both are needed, and they are used at different steps. -/

/-- **Extension correctness over `ℤ`**: an exact-arity assignment is a root exactly when some
auxiliary suffix of length `gateCount p` makes the whole system vanish. -/
theorem evalInt_eq_zero_iff_exists_aux (p : PolynomialCode) (x : List ℤ)
    (hx : x.length = p.arity) :
    evalInt p x = 0 ↔
      ∃ aux : List ℤ, aux.length = gateCount p ∧
        ∀ q ∈ quadraticSystem p, evalInt q (x ++ aux) = 0 := by
  have hwo := compilePoly_wellOrdered p p.arity le_rfl
  constructor
  · intro h0
    obtain ⟨y, hy, hyx, hg⟩ := exists_extension _ _ hwo x hx
    refine ⟨y.drop p.arity, ?_, ?_⟩
    · simp [hy, gateCount]
    · have hsplit : x ++ y.drop p.arity = y := by rw [← hyx, List.take_append_drop]
      rw [hsplit, quadraticSystem_eval_zero_iff]
      refine ⟨hg, ?_⟩
      have hs := compilePoly_sound p p.arity y hg
      have hval : evalInt p y = 0 := by
        rw [← hsplit, evalInt_append_of_arity_le (by rw [hx])]
        exact h0
      rw [hval] at hs
      exact sub_eq_zero.mp hs.symm
  · rintro ⟨aux, -, hsys⟩
    rw [quadraticSystem_eval_zero_iff] at hsys
    obtain ⟨hg, heq⟩ := hsys
    have hs := compilePoly_sound p p.arity (x ++ aux) hg
    rw [evalInt_append_of_arity_le (by rw [hx]), heq, sub_self] at hs
    exact hs

/-- **Extension correctness over `ℕ`**: natural inputs get natural auxiliaries. -/
theorem eval_eq_zero_iff_exists_aux (p : PolynomialCode) (x : List ℕ)
    (hx : x.length = p.arity) :
    eval p x = 0 ↔
      ∃ aux : List ℕ, aux.length = gateCount p ∧
        ∀ q ∈ quadraticSystem p, eval q (x ++ aux) = 0 := by
  have hwo := compilePoly_wellOrdered p p.arity le_rfl
  constructor
  · intro h0
    obtain ⟨y, hy, hyx, hg⟩ := exists_extension _ _ hwo x hx
    refine ⟨y.drop p.arity, ?_, ?_⟩
    · simp [hy, gateCount]
    · have hsplit : x ++ y.drop p.arity = y := by rw [← hyx, List.take_append_drop]
      rw [hsplit, quadraticSystem_eval_zero_iff_nat]
      refine ⟨hg, ?_⟩
      have hs := compilePoly_sound_nat p p.arity y hg
      have hval : eval p y = 0 := by
        rw [← hsplit, eval_append_of_arity_le (by rw [hx])]
        exact h0
      rw [hval] at hs
      exact_mod_cast sub_eq_zero.mp hs.symm
  · rintro ⟨aux, -, hsys⟩
    rw [quadraticSystem_eval_zero_iff_nat] at hsys
    obtain ⟨hg, heq⟩ := hsys
    have hs := compilePoly_sound_nat p p.arity (x ++ aux) hg
    rw [eval_append_of_arity_le (by rw [hx]), heq, sub_self] at hs
    exact hs

/-! ### Root equivalence, unrestricted

Forward, the source witness is normalised to exact arity and extended. Backward, the entire
satisfying assignment is the source witness: `compilePoly_sound` holds at any length, and the
polynomial does not see the suffix, so no prefix has to be reconstructed. -/

/-- **A polynomial has an integer root exactly when its quadratic system does.** -/
theorem intSolvable_iff_systemIntSolvable_quadraticSystem (p : PolynomialCode) :
    IntSolvable p ↔ SystemIntSolvable (quadraticSystem p) := by
  constructor
  · intro h
    obtain ⟨x, hx, h0⟩ := (intSolvable_iff_arity p).mp h
    obtain ⟨aux, -, hsys⟩ := (evalInt_eq_zero_iff_exists_aux p x hx).mp h0
    exact ⟨x ++ aux, hsys⟩
  · rintro ⟨y, hy⟩
    rw [quadraticSystem_eval_zero_iff] at hy
    obtain ⟨hg, heq⟩ := hy
    refine ⟨y, ?_⟩
    rw [compilePoly_sound p p.arity y hg, heq, sub_self]

/-- **A polynomial has a natural root exactly when its quadratic system does.** -/
theorem natSolvable_iff_systemNatSolvable_quadraticSystem (p : PolynomialCode) :
    NatSolvable p ↔ SystemNatSolvable (quadraticSystem p) := by
  constructor
  · intro h
    obtain ⟨x, hx, h0⟩ := (natSolvable_iff_arity p).mp h
    obtain ⟨aux, -, hsys⟩ := (eval_eq_zero_iff_exists_aux p x hx).mp h0
    exact ⟨x ++ aux, hsys⟩
  · rintro ⟨y, hy⟩
    rw [quadraticSystem_eval_zero_iff_nat] at hy
    obtain ⟨hg, heq⟩ := hy
    refine ⟨y, ?_⟩
    rw [compilePoly_sound_nat p p.arity y hg, heq, sub_self]

/-! ### Bounds -/

/-- **Every equation of the system is quadratic.** -/
theorem systemDegreeBound_quadraticSystem_le (p : PolynomialCode) :
    systemDegreeBound (quadraticSystem p) ≤ 2 := by
  rw [systemDegreeBound_le_iff]
  simp only [quadraticSystem, List.forall_mem_append, List.forall_mem_map, List.forall_mem_cons,
    List.mem_nil_iff, false_implies, implies_true, and_true]
  exact ⟨fun g _ => Gate.degreeBound_code_le g, (degreeBound_eqGate_le _ _).trans one_le_two⟩

/-- In a well-ordered list starting at `n`, every gate writes below `n + length` and reads below
what it writes. -/
theorem WellOrdered.out_lt_and_reads_lt {n : ℕ} :
    ∀ {gs : List Gate}, WellOrdered n gs →
      ∀ g ∈ gs, g.out < n + gs.length ∧ ∀ r ∈ g.reads, r < g.out
  | [], _, g, hg => by simp at hg
  | g' :: gs, ⟨⟨hout, hreads⟩, hwo⟩, g, hg => by
    rcases List.mem_cons.mp hg with rfl | hg'
    · exact ⟨by simp [hout], by rw [hout]; exact hreads⟩
    · obtain ⟨h1, h2⟩ := WellOrdered.out_lt_and_reads_lt hwo g hg'
      exact ⟨by simp only [List.length_cons]; omega, h2⟩

/-- **The system uses at most `p.arity + gateCount p` variables.** -/
theorem systemArity_quadraticSystem_le (p : PolynomialCode) :
    systemArity (quadraticSystem p) ≤ p.arity + gateCount p := by
  have hwo := compilePoly_wellOrdered p p.arity le_rfl
  have hnext := compilePoly_next p p.arity
  rw [systemArity_le_iff]
  simp only [quadraticSystem, List.forall_mem_append, List.forall_mem_map, List.forall_mem_cons,
    List.mem_nil_iff, false_implies, implies_true, and_true, gateCount]
  refine ⟨fun g hg => ?_, ?_⟩
  · obtain ⟨hout, hreads⟩ := hwo.out_lt_and_reads_lt g hg
    exact (Gate.arity_code_le g hreads).trans (by omega)
  · have hp := compilePoly_pos_lt p p.arity le_rfl
    have hn := compilePoly_neg_lt p p.arity le_rfl
    exact (arity_eqGate_le _ _).trans (by omega)

/-! ### Regression examples -/

/-- The empty exponent vector: one wire, holding `1`. -/
example : compileMonomial [] 3 = ⟨[Gate.const 3 1], 3, 4⟩ := by decide

/-- Zero exponents allocate nothing: `x₂³` costs one constant and three multiplications. -/
example : (compileMonomial [0, 0, 3] 5).gates.length = 4 := by decide
example : (compileMonomial [0, 0, 3] 5).next = 9 := by decide

/-- `x₀² x₁` from wire `2`: the gates, in allocation order. -/
example : compileMonomial [2, 1] 2 =
    ⟨[Gate.const 2 1, Gate.mul 3 2 0, Gate.mul 4 3 0, Gate.mul 5 4 1], 5, 6⟩ := by
  decide

/-- Soundness, instantiated: at `x₀ = 3, x₁ = 4` the wires read `1, 3, 9, 36`, and the output
wire is the last. -/
example : ∀ g ∈ (compileMonomial [2, 1] 2).gates, g.Holds ([3, 4, 1, 3, 9, 36] : List ℕ) := by
  decide
example : ([3, 4, 1, 3, 9, 36] : List ℕ).getD (compileMonomial [2, 1] 2).out 0 = 36 := by
  decide

/-- The direction well-ordering exists for: a wrong value on the output wire cannot satisfy the
gates. -/
example : ¬ ∀ g ∈ (compileMonomial [2, 1] 2).gates, g.Holds ([3, 4, 1, 3, 9, 35] : List ℕ) := by
  decide

/-- The constant `1`: a zero wire, a `1` wire, `|1|`, their product, and the positive
accumulator. Five gates, `pos` last, `neg` still the zero wire. -/
example : compilePoly ⟨[(1, [])]⟩ 0 =
    ⟨[Gate.const 0 0, Gate.const 1 1, Gate.const 2 1, Gate.mul 3 1 2, Gate.add 4 0 3],
      4, 0, 5⟩ := by
  decide

/-- The constant `−1` takes the other branch: `neg` last, `pos` the zero wire. -/
example : (compilePoly ⟨[(-1, [])]⟩ 0).pos = 0 := by decide
example : (compilePoly ⟨[(-1, [])]⟩ 0).neg = 4 := by decide

/-- Soundness, instantiated on `−1`: the satisfying assignment reads `pos − neg = 0 − 1`. -/
example : ∀ g ∈ (compilePoly ⟨[(-1, [])]⟩ 0).gates, g.Holds ([0, 1, 1, 1, 1] : List ℤ) := by
  decide
example : ([0, 1, 1, 1, 1] : List ℤ).getD (compilePoly ⟨[(-1, [])]⟩ 0).pos 0 -
    ([0, 1, 1, 1, 1] : List ℤ).getD (compilePoly ⟨[(-1, [])]⟩ 0).neg 0 = -1 := by
  decide

/-- The count formula on `x₀ − 1` from wire `1`: `1 + (1 + 4) + (0 + 4)`. -/
example : (compilePoly ⟨[(1, [1]), (-1, [])]⟩ 1).gates.length = 10 := by decide

/-- **The first end-to-end rejections**: the constants `1` and `−1`, one per accumulator branch.
Without the terminal constraint both systems would be satisfiable. -/
example : ¬ SystemNatSolvable (quadraticSystem ⟨[(1, [])]⟩) := by
  rw [← natSolvable_iff_systemNatSolvable_quadraticSystem]
  rintro ⟨x, hx⟩
  simp [eval, evalMonomial] at hx

example : ¬ SystemIntSolvable (quadraticSystem ⟨[(-1, [])]⟩) := by
  rw [← intSolvable_iff_systemIntSolvable_quadraticSystem]
  rintro ⟨x, hx⟩
  simp [evalInt, evalMonomialInt] at hx

/-- The empty polynomial is satisfiable, and its system is one zero wire and the terminal equality
of that wire with itself. -/
example : SystemNatSolvable (quadraticSystem ⟨[]⟩) :=
  (natSolvable_iff_systemNatSolvable_quadraticSystem _).mp ⟨[], rfl⟩
example : quadraticSystem ⟨[]⟩ = [constGate 0 0, eqGate 0 0] := rfl

/-- **Cancellation**: `x₀ − x₀`. Both accumulators are nonzero at `x₀ = 3`, yet the terminal
equality holds; the system is satisfied at the extension `[3, 0, 1, 3, 1, 3, 3, 1, 3, 1, 3, 3]`,
where the positive accumulator (wire `6`) and the negative one (wire `11`) both read `3`. -/
example : ∀ q ∈ quadraticSystem ⟨[(1, [1]), (-1, [1])]⟩,
    evalInt q ([3, 0, 1, 3, 1, 3, 3, 1, 3, 1, 3, 3] : List ℤ) = 0 := by
  decide
example : SystemIntSolvable (quadraticSystem ⟨[(1, [1]), (-1, [1])]⟩) :=
  ⟨[3, 0, 1, 3, 1, 3, 3, 1, 3, 1, 3, 3], by decide⟩

/-- The bounds, instantiated on `x₀² + x₁ − 5`: `gateCount = 1 + 6 + 5 + 4 = 16`, so seventeen
equations of degree at most two, in at most `2 + 16` variables. -/
example : gateCount ⟨[(1, [2]), (1, [0, 1]), (-5, [])]⟩ = 16 := by decide
example : (quadraticSystem ⟨[(1, [2]), (1, [0, 1]), (-5, [])]⟩).length = 17 := by decide
example : systemDegreeBound (quadraticSystem ⟨[(1, [2]), (1, [0, 1]), (-5, [])]⟩) = 2 := by
  decide

end Hilbert10


/- Source: Hilbert10.Internal.QuadraticLoweringComp, Hilbert10 v2.3.0, Apache-2.0. -/
/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/

/-!
# The quadratic lowering is primitive recursive

Issue #57, third checkpoint. `quadraticSystem` is proved computable for the raw transformation:
none of the correctness certificates (`WellOrdered`, the invariants) become encoded data.

## Presentations

The structural definitions of `QuadraticLowering.lean` are kept. Where mathlib's computability
API wants a fold or a closed form, an equivalent presentation is introduced *here* and proved
equal to the structural one, so the public module never changes shape for the sake of a
`Primrec` proof:

* `mulPow` has a closed form over `List.range`;
* `compileMonomialFrom` is a `foldl` over the exponent vector carrying `(gates, acc, next, j)`;
* `compileTerms` is literally `foldl compileTerm`.

`Gate`, `Compiled` and `CompiledPoly` get `Primcodable` instances through explicit equivalences
with sums and products of naturals, following `PolynomialCodePrimcodable.lean`.

## Main results

* `Hilbert10.primrec_quadraticSystem`, `computable_quadraticSystem`
* `Hilbert10.PolynomialCode.primrec_degreeBound`, `primrecPred_degreeBound_le`
-/

namespace Hilbert10

open PolynomialCode Primrec

/-! ### Encodings -/

/-- `Gate` as a sum of tuples: the tag is the summand. -/
def Gate.equivSum : Gate ≃ (ℕ × ℕ) ⊕ ((ℕ × ℕ) ⊕ ((ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ))) where
  toFun
    | .const o c => .inl (o, c)
    | .copy o i => .inr (.inl (o, i))
    | .add o i j => .inr (.inr (.inl (o, i, j)))
    | .mul o i j => .inr (.inr (.inr (o, i, j)))
  invFun
    | .inl (o, c) => .const o c
    | .inr (.inl (o, i)) => .copy o i
    | .inr (.inr (.inl (o, i, j))) => .add o i j
    | .inr (.inr (.inr (o, i, j))) => .mul o i j
  left_inv g := by cases g <;> rfl
  right_inv s := by rcases s with _ | _ | _ | _ <;> rfl

instance : Primcodable Gate := Primcodable.ofEquiv _ Gate.equivSum

/-- `Compiled` as a triple. -/
def Compiled.equivProd : Compiled ≃ List Gate × ℕ × ℕ where
  toFun c := (c.gates, c.out, c.next)
  invFun q := ⟨q.1, q.2.1, q.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable Compiled := Primcodable.ofEquiv _ Compiled.equivProd

/-- `CompiledPoly` as a quadruple. -/
def CompiledPoly.equivProd : CompiledPoly ≃ List Gate × ℕ × ℕ × ℕ where
  toFun s := (s.gates, s.pos, s.neg, s.next)
  invFun q := ⟨q.1, q.2.1, q.2.2.1, q.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable CompiledPoly := Primcodable.ofEquiv _ CompiledPoly.equivProd

/-! ### Gates -/

theorem primrec_gate_const : Primrec fun q : ℕ × ℕ => Gate.const q.1 q.2 :=
  (Primrec.of_equiv_symm (e := Gate.equivSum)).comp Primrec.sumInl

theorem primrec_gate_mul : Primrec fun q : ℕ × ℕ × ℕ => Gate.mul q.1 q.2.1 q.2.2 :=
  (Primrec.of_equiv_symm (e := Gate.equivSum)).comp
    (Primrec.sumInr.comp (Primrec.sumInr.comp Primrec.sumInr))

theorem primrec_gate_add : Primrec fun q : ℕ × ℕ × ℕ => Gate.add q.1 q.2.1 q.2.2 :=
  (Primrec.of_equiv_symm (e := Gate.equivSum)).comp
    (Primrec.sumInr.comp (Primrec.sumInr.comp Primrec.sumInl))

/-- `Sum.elim` of primitive recursive functions is primitive recursive. -/
theorem primrec_sumElim {α β σ : Type} [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → σ} {g : β → σ} (hf : Primrec f) (hg : Primrec g) : Primrec (Sum.elim f g) :=
  (Primrec.sumCasesOn Primrec.id (hf.comp Primrec.snd).to₂ (hg.comp Primrec.snd).to₂).of_eq
    fun s => by cases s <;> rfl

/-- The gate codes, on the sum presentation. -/
def codeOfSum : (ℕ × ℕ) ⊕ ((ℕ × ℕ) ⊕ ((ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ))) → PolynomialCode :=
  Sum.elim (fun q => constGate q.1 q.2) (Sum.elim (fun q => eqGate q.1 q.2)
    (Sum.elim (fun q => addGate q.1 q.2.1 q.2.2) (fun q => mulGate q.1 q.2.1 q.2.2)))

theorem gate_code_eq (g : Gate) : g.code = codeOfSum (Gate.equivSum g) := by
  cases g <;> rfl

theorem primrec_constGate : Primrec fun q : ℕ × ℕ => constGate q.1 (q.2 : ℤ) :=
  (Primrec₂.comp primrec₂_add (primrec_X.comp Primrec.fst)
    (primrec_const.comp (Primrec.int_neg.comp (Primrec.int_natCast.comp Primrec.snd)))).of_eq
    fun _ => rfl

theorem primrec_eqGate : Primrec fun q : ℕ × ℕ => eqGate q.1 q.2 :=
  (Primrec₂.comp primrec₂_add (primrec_X.comp Primrec.fst)
    (primrec_neg.comp (primrec_X.comp Primrec.snd))).of_eq fun _ => rfl

theorem primrec_addGate : Primrec fun q : ℕ × ℕ × ℕ => addGate q.1 q.2.1 q.2.2 :=
  (Primrec₂.comp primrec₂_add (primrec_X.comp Primrec.fst)
    (primrec_neg.comp (Primrec₂.comp primrec₂_add (primrec_X.comp (Primrec.fst.comp Primrec.snd))
      (primrec_X.comp (Primrec.snd.comp Primrec.snd))))).of_eq fun _ => rfl

theorem primrec_mulGate : Primrec fun q : ℕ × ℕ × ℕ => mulGate q.1 q.2.1 q.2.2 :=
  (Primrec₂.comp primrec₂_add (primrec_X.comp Primrec.fst)
    (primrec_neg.comp (Primrec₂.comp primrec₂_mul (primrec_X.comp (Primrec.fst.comp Primrec.snd))
      (primrec_X.comp (Primrec.snd.comp Primrec.snd))))).of_eq fun _ => rfl

theorem primrec_codeOfSum : Primrec codeOfSum :=
  primrec_sumElim primrec_constGate (primrec_sumElim primrec_eqGate
    (primrec_sumElim primrec_addGate primrec_mulGate))

theorem primrec_gate_code : Primrec Gate.code :=
  (primrec_codeOfSum.comp (Primrec.of_equiv (e := Gate.equivSum))).of_eq fun g =>
    (gate_code_eq g).symm

/-! ### `mulPow`, in closed form -/

/-- The closed form: gate `k` writes `next + k` and reads the previous wire (or `acc` first). -/
def mulPowC (j acc next a : ℕ) : Compiled :=
  ⟨(List.range a).map fun k => Gate.mul (next + k) (if k = 0 then acc else next + k - 1) j,
    if a = 0 then acc else next + (a - 1), next + a⟩

theorem mulPow_out_eq (j acc next : ℕ) :
    ∀ a : ℕ, (mulPow j acc next a).out = if a = 0 then acc else next + (a - 1)
  | 0 => rfl
  | a + 1 => by
    rw [mulPow]
    dsimp only
    rw [mulPow_out_eq j next (next + 1) a]
    by_cases ha : a = 0
    · subst ha
      simp
    · simp only [ha, if_false, Nat.add_one_ne_zero]
      omega

theorem mulPow_gates_eq (j acc next : ℕ) :
    ∀ a : ℕ, (mulPow j acc next a).gates =
      (List.range a).map fun k => Gate.mul (next + k) (if k = 0 then acc else next + k - 1) j
  | 0 => rfl
  | a + 1 => by
    rw [mulPow]
    dsimp only
    rw [mulPow_gates_eq j next (next + 1) a, List.range_succ_eq_map, List.map_cons, List.map_map,
      List.cons.injEq]
    refine ⟨by simp, List.map_congr_left fun k _ => ?_⟩
    simp only [Function.comp_def, Nat.succ_ne_zero, if_false]
    congr 1
    · omega
    · split_ifs <;> omega

theorem mulPow_eq_mulPowC (j a acc next : ℕ) : mulPow j acc next a = mulPowC j acc next a := by
  unfold mulPowC
  rw [← mulPow_gates_eq, ← mulPow_out_eq, ← mulPow_next]

theorem primrec_mulPowC : Primrec fun q : ℕ × ℕ × ℕ × ℕ => mulPowC q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  -- projections
  have hj : Primrec fun q : ℕ × ℕ × ℕ × ℕ => q.1 := Primrec.fst
  have hacc : Primrec fun q : ℕ × ℕ × ℕ × ℕ => q.2.1 := Primrec.fst.comp Primrec.snd
  have hnext : Primrec fun q : ℕ × ℕ × ℕ × ℕ => q.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have ha : Primrec fun q : ℕ × ℕ × ℕ × ℕ => q.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hgates : Primrec fun q : ℕ × ℕ × ℕ × ℕ => (List.range q.2.2.2).map fun k =>
      Gate.mul (q.2.2.1 + k) (if k = 0 then q.2.1 else q.2.2.1 + k - 1) q.1 := by
    have harg : Primrec fun r : (ℕ × ℕ × ℕ × ℕ) × ℕ =>
        (r.1.2.2.1 + r.2, (if r.2 = 0 then r.1.2.1 else r.1.2.2.1 + r.2 - 1), r.1.1) := by
      refine (Primrec₂.comp Primrec.nat_add (hnext.comp Primrec.fst) Primrec.snd).pair ?_
      refine (Primrec.ite (PrimrecRel.comp (Primrec.eq (α := ℕ)) Primrec.snd
        (Primrec.const (0 : ℕ))) (hacc.comp Primrec.fst) ?_).pair (hj.comp Primrec.fst)
      exact Primrec₂.comp Primrec.nat_sub
        (Primrec₂.comp Primrec.nat_add (hnext.comp Primrec.fst) Primrec.snd)
        (Primrec.const (1 : ℕ))
    exact Primrec.list_map (Primrec.list_range.comp ha) (primrec_gate_mul.comp harg).to₂
  have hout : Primrec fun q : ℕ × ℕ × ℕ × ℕ =>
      if q.2.2.2 = 0 then q.2.1 else q.2.2.1 + (q.2.2.2 - 1) :=
    Primrec.ite (PrimrecRel.comp (Primrec.eq (α := ℕ)) ha (Primrec.const (0 : ℕ))) hacc
      (Primrec₂.comp Primrec.nat_add hnext
        (Primrec₂.comp Primrec.nat_sub ha (Primrec.const (1 : ℕ))))
  exact (Primrec.of_equiv_symm (e := Compiled.equivProd)).comp
    (hgates.pair (hout.pair (Primrec₂.comp Primrec.nat_add hnext ha)))

theorem primrec_mulPow : Primrec fun q : ℕ × ℕ × ℕ × ℕ => mulPow q.1 q.2.1 q.2.2.1 q.2.2.2 :=
  primrec_mulPowC.of_eq fun _ => (mulPow_eq_mulPowC _ _ _ _).symm

/-! ### `compileMonomialFrom`, as a fold -/

/-- The fold state: gates so far, accumulator wire, next wire, current variable. -/
def monoStep (s : List Gate × ℕ × ℕ × ℕ) (a : ℕ) : List Gate × ℕ × ℕ × ℕ :=
  let c := mulPow s.2.2.2 s.2.1 s.2.2.1 a
  (s.1 ++ c.gates, c.out, c.next, s.2.2.2 + 1)

theorem foldl_monoStep :
    ∀ (es : MonomialCode) (gates : List Gate) (acc next j : ℕ),
      es.foldl monoStep (gates, acc, next, j) =
        (gates ++ (compileMonomialFrom acc next j es).gates,
          (compileMonomialFrom acc next j es).out, (compileMonomialFrom acc next j es).next,
          j + es.length)
  | [], gates, acc, next, j => by simp [compileMonomialFrom]
  | a :: es, gates, acc, next, j => by
    rw [List.foldl_cons, monoStep, foldl_monoStep es]
    simp only [compileMonomialFrom, List.append_assoc, List.length_cons, Prod.mk.injEq, true_and]
    omega

theorem primrec_monoStep : Primrec₂ monoStep := by
  have hc : Primrec fun q : (List Gate × ℕ × ℕ × ℕ) × ℕ =>
      mulPow q.1.2.2.2 q.1.2.1 q.1.2.2.1 q.2 :=
    primrec_mulPow.comp
      ((Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).pair
        ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair
          ((Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).pair
            Primrec.snd)))
  have hgates : Primrec fun c : Compiled => c.gates :=
    Primrec.fst.comp (Primrec.of_equiv (e := Compiled.equivProd))
  have hout : Primrec fun c : Compiled => c.out :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv (e := Compiled.equivProd)))
  have hnext : Primrec fun c : Compiled => c.next :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (e := Compiled.equivProd)))
  have h : Primrec fun q : (List Gate × ℕ × ℕ × ℕ) × ℕ => monoStep q.1 q.2 :=
    (Primrec₂.comp Primrec.list_append (Primrec.fst.comp Primrec.fst) (hgates.comp hc)).pair
      ((hout.comp hc).pair ((hnext.comp hc).pair (Primrec₂.comp Primrec.nat_add
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
        (Primrec.const (1 : ℕ)))))
  exact h.to₂

theorem primrec_compileMonomialFrom :
    Primrec fun q : ℕ × ℕ × ℕ × MonomialCode => compileMonomialFrom q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  have hfold : Primrec fun q : ℕ × ℕ × ℕ × MonomialCode =>
      q.2.2.2.foldl (fun s b => monoStep s b) (([] : List Gate), q.1, q.2.1, q.2.2.1) :=
    Primrec.list_foldl (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
      ((Primrec.const ([] : List Gate)).pair (Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))))
      (primrec_monoStep.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  refine ((Primrec.of_equiv_symm (e := Compiled.equivProd)).comp
    ((Primrec.fst.comp hfold).pair ((Primrec.fst.comp (Primrec.snd.comp hfold)).pair
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hfold)))))).of_eq fun q => ?_
  rw [foldl_monoStep]
  rfl

theorem primrec_compileMonomial : Primrec₂ compileMonomial := by
  have hc : Primrec fun q : MonomialCode × ℕ => compileMonomialFrom q.2 (q.2 + 1) 0 q.1 :=
    primrec_compileMonomialFrom.comp (Primrec.snd.pair
      ((Primrec₂.comp Primrec.nat_add Primrec.snd (Primrec.const (1 : ℕ))).pair
        ((Primrec.const (0 : ℕ)).pair Primrec.fst)))
  have hgates : Primrec fun c : Compiled => c.gates :=
    Primrec.fst.comp (Primrec.of_equiv (e := Compiled.equivProd))
  have hout : Primrec fun c : Compiled => c.out :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv (e := Compiled.equivProd)))
  have hnext : Primrec fun c : Compiled => c.next :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (e := Compiled.equivProd)))
  have h : Primrec fun q : MonomialCode × ℕ => compileMonomial q.1 q.2 :=
    ((Primrec.of_equiv_symm (e := Compiled.equivProd)).comp
      ((Primrec₂.comp Primrec.list_cons
          (primrec_gate_const.comp (Primrec.snd.pair (Primrec.const (1 : ℕ))))
          (hgates.comp hc)).pair
        ((hout.comp hc).pair (hnext.comp hc)))).of_eq fun _ => rfl
  exact h.to₂

/-! ### Terms and the polynomial -/

theorem primrec_compileTerm : Primrec₂ compileTerm := by
  have hsg : Primrec fun s : CompiledPoly => s.gates :=
    Primrec.fst.comp (Primrec.of_equiv (e := CompiledPoly.equivProd))
  have hsp : Primrec fun s : CompiledPoly => s.pos :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv (e := CompiledPoly.equivProd)))
  have hsn : Primrec fun s : CompiledPoly => s.neg :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.of_equiv (e := CompiledPoly.equivProd))))
  have hsx : Primrec fun s : CompiledPoly => s.next :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.of_equiv (e := CompiledPoly.equivProd))))
  have hcg : Primrec fun c : Compiled => c.gates :=
    Primrec.fst.comp (Primrec.of_equiv (e := Compiled.equivProd))
  have hco : Primrec fun c : Compiled => c.out :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv (e := Compiled.equivProd)))
  have hcx : Primrec fun c : Compiled => c.next :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (e := Compiled.equivProd)))
  -- the compiled monomial of the term, from the state's next wire
  have hcm : Primrec fun q : CompiledPoly × (ℤ × MonomialCode) => compileMonomial q.2.2 q.1.next :=
    primrec_compileMonomial.comp (Primrec.snd.comp Primrec.snd) (hsx.comp Primrec.fst)
  have hnonneg : PrimrecPred fun q : CompiledPoly × (ℤ × MonomialCode) => 0 ≤ q.2.1 :=
    Primrec.int_nonneg.comp (Primrec.fst.comp Primrec.snd)
  have hnx := hcx.comp hcm
  have hplus : ∀ k : ℕ, Primrec fun q : CompiledPoly × (ℤ × MonomialCode) =>
      (compileMonomial q.2.2 q.1.next).next + k := fun k =>
    Primrec₂.comp Primrec.nat_add hnx (Primrec.const (k : ℕ))
  have hsel : Primrec fun q : CompiledPoly × (ℤ × MonomialCode) =>
      if 0 ≤ q.2.1 then q.1.pos else q.1.neg :=
    Primrec.ite hnonneg (hsp.comp Primrec.fst) (hsn.comp Primrec.fst)
  have htg : Primrec fun q : CompiledPoly × (ℤ × MonomialCode) => termGates q.1 q.2 := by
    refine (Primrec₂.comp Primrec.list_append (hcg.comp hcm) ?_).of_eq fun q => rfl
    refine Primrec₂.comp Primrec.list_cons
      (primrec_gate_const.comp (hnx.pair (Primrec.int_natAbs.comp (Primrec.fst.comp Primrec.snd))))
      ?_
    refine Primrec₂.comp Primrec.list_cons
      (primrec_gate_mul.comp ((hplus 1).pair ((hco.comp hcm).pair hnx))) ?_
    exact Primrec₂.comp Primrec.list_cons
      (primrec_gate_add.comp ((hplus 2).pair (hsel.pair (hplus 1))))
      (Primrec.const ([] : List Gate))
  have h : Primrec fun q : CompiledPoly × (ℤ × MonomialCode) => compileTerm q.1 q.2 :=
    ((Primrec.of_equiv_symm (e := CompiledPoly.equivProd)).comp
      ((Primrec₂.comp Primrec.list_append (hsg.comp Primrec.fst) htg).pair
        ((Primrec.ite hnonneg (hplus 2) (hsp.comp Primrec.fst)).pair
          ((Primrec.ite hnonneg (hsn.comp Primrec.fst) (hplus 2)).pair (hplus 3))))).of_eq
      fun _ => rfl
  exact h.to₂

theorem compileTerms_eq_foldl (s : CompiledPoly) :
    ∀ ts : List (ℤ × MonomialCode), compileTerms s ts = ts.foldl compileTerm s
  | [] => rfl
  | t :: ts => compileTerms_eq_foldl (compileTerm s t) ts

theorem primrec_compileTerms : Primrec₂ compileTerms := by
  have h : Primrec fun q : CompiledPoly × List (ℤ × MonomialCode) => compileTerms q.1 q.2 :=
    (Primrec.list_foldl (f := fun q : CompiledPoly × List (ℤ × MonomialCode) => q.2)
      (g := fun q => q.1) (h := fun _ r => compileTerm r.1 r.2) Primrec.snd Primrec.fst
      (primrec_compileTerm.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun q => (compileTerms_eq_foldl q.1 q.2).symm
  exact h.to₂

theorem primrec_compilePoly : Primrec₂ compilePoly := by
  have hinit : Primrec fun q : PolynomialCode × ℕ =>
      (⟨[Gate.const q.2 0], q.2, q.2, q.2 + 1⟩ : CompiledPoly) :=
    (Primrec.of_equiv_symm (e := CompiledPoly.equivProd)).comp
      ((Primrec₂.comp Primrec.list_cons
        (primrec_gate_const.comp (Primrec.snd.pair (Primrec.const (0 : ℕ))))
        (Primrec.const ([] : List Gate))).pair
        (Primrec.snd.pair (Primrec.snd.pair (Primrec₂.comp Primrec.nat_add Primrec.snd
          (Primrec.const (1 : ℕ))))))
  have h : Primrec fun q : PolynomialCode × ℕ => compilePoly q.1 q.2 :=
    (primrec_compileTerms.comp hinit (primrec_terms.comp Primrec.fst)).of_eq fun _ => rfl
  exact h.to₂

theorem primrec_quadraticSystem : Primrec quadraticSystem := by
  have hcp : Primrec fun p : PolynomialCode => compilePoly p p.arity :=
    primrec_compilePoly.comp Primrec.id primrec_arity
  have hsg : Primrec fun s : CompiledPoly => s.gates :=
    Primrec.fst.comp (Primrec.of_equiv (e := CompiledPoly.equivProd))
  have hsp : Primrec fun s : CompiledPoly => s.pos :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv (e := CompiledPoly.equivProd)))
  have hsn : Primrec fun s : CompiledPoly => s.neg :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.of_equiv (e := CompiledPoly.equivProd))))
  refine (Primrec₂.comp Primrec.list_append
    (Primrec.list_map (hsg.comp hcp) (primrec_gate_code.comp Primrec.snd).to₂)
    (Primrec₂.comp Primrec.list_cons
      (primrec_eqGate.comp ((hsp.comp hcp).pair (hsn.comp hcp)))
      (Primrec.const ([] : List PolynomialCode)))).of_eq
    fun p => rfl

theorem computable_quadraticSystem : Computable quadraticSystem :=
  primrec_quadraticSystem.to_comp

/-! ### The degree test -/

namespace PolynomialCode

theorem primrec_list_sum : Primrec fun l : List ℕ => l.sum := by
  refine (Primrec.list_foldr (f := fun l : List ℕ => l) (g := fun _ => 0)
    (h := fun _ q => q.1 + q.2) Primrec.id (Primrec.const (0 : ℕ))
    (Primrec₂.comp Primrec.nat_add (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun l => ?_
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem primrec_degreeBound : Primrec degreeBound := by
  refine (Primrec.list_foldr (f := fun p : PolynomialCode => p.terms) (g := fun _ => 0)
    (h := fun _ q => max q.1.2.sum q.2) primrec_terms (Primrec.const (0 : ℕ))
    (Primrec₂.comp Primrec.nat_max
      (primrec_list_sum.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun p => ?_
  simp only [degreeBound, monomialDegree]
  induction p.terms with
  | nil => rfl
  | cons t ts ih => simp [ih]

/-- **The degree test is primitive recursive**, which is what recursive enumerability of the
restricted problems needs — decidability alone would not do. -/
theorem primrecPred_degreeBound_le (d : ℕ) :
    PrimrecPred fun p : PolynomialCode => p.degreeBound ≤ d :=
  PrimrecRel.comp Primrec.nat_le primrec_degreeBound (Primrec.const d)

end PolynomialCode

end Hilbert10

