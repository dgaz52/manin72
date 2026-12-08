module

public import Mathproof.Manin72Full.DischargePrimeAP3Assembly
public import Mathproof.Manin72Full.DischargePrimeAP3Units
public import Mathproof.Manin72Full.DischargePrimeAP3Sieve2
public import Mathlib.RingTheory.DedekindDomain.Factorization

@[expose] public section

/-! # Lane P6: the arithmetic inputs of the sieve

Dedekind-domain facts (for any Dedekind domain `R`):
* `good_of_forall_not_mem`: `(x) + J I = I` as soon as `x ∉ 𝔭 I` for every maximal `𝔭 ⊇ J`;
* `not_mem_of_good`, `not_mem_of_inClass`: the converse direction, and the `𝔪`-part from
  `IsGenerator`;
* `mem_mul_of_mem_mul_of_le` (transfer between ideals that agree away from `𝔪`);
* `exists_base_point`: **local solvability**: there are `x, y` in the classes with `x`, `y`,
  `x + 2y` all prime to `M` relative to `I 0, I 1, I 2`.
Coordinates (`𝓞 K`, basis `b`): `el_sub_mem` (periodicity), `card_nonunit_resBox_le`, and the
local density `card_pattern_resBox_le` (`≤ 3 n p^{2n-1}` bad pairs mod `p`).
No sorry, no new axioms.
-/

namespace ManinKP.PrimeAP3

open NumberField Module Finset

section Dedekind

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

lemma ne_zero_of_ne_bot' {I : Ideal R} (h : I ≠ ⊥) : I ≠ 0 := by
  rwa [Ne, Ideal.zero_eq_bot]

theorem good_of_forall_not_mem {I J : Ideal R} (hI : I ≠ ⊥) {x : R} (hx : x ∈ I)
    (h : ∀ 𝔭 : Ideal R, 𝔭.IsMaximal → J ≤ 𝔭 → x ∉ 𝔭 * I) :
    Ideal.span {x} ⊔ J * I = I := by
  by_contra hne
  have hle : Ideal.span {x} ⊔ J * I ≤ I :=
    sup_le ((Ideal.span_singleton_le_iff_mem _).2 hx) Ideal.mul_le_right
  obtain ⟨A, hA⟩ := Ideal.dvd_iff_le.2 hle
  have hAtop : A ≠ ⊤ := by
    rintro rfl
    rw [Ideal.mul_top] at hA
    exact hne hA
  obtain ⟨𝔭, h𝔭, hA𝔭⟩ := Ideal.exists_le_maximal A hAtop
  have hJ : J ≤ 𝔭 := by
    have h1 : I * A ∣ I * J := by
      rw [Ideal.dvd_iff_le, ← hA, mul_comm I J]
      exact le_sup_right
    have h2 : A ∣ J := (mul_dvd_mul_iff_left (ne_zero_of_ne_bot' hI)).1 h1
    exact (Ideal.dvd_iff_le.1 h2).trans hA𝔭
  apply h 𝔭 h𝔭 hJ
  have hxA : x ∈ I * A := by
    rw [← hA]
    exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self x)
  have h3 : I * A ≤ 𝔭 * I := by
    rw [mul_comm 𝔭 I]
    exact Ideal.mul_mono_right hA𝔭
  exact h3 hxA

theorem not_mem_of_good {I J 𝔭 : Ideal R} (hI : I ≠ ⊥) (h𝔭 : 𝔭 ≠ ⊤) (hJ : J ≤ 𝔭) {x : R}
    (hg : Ideal.span {x} ⊔ J * I = I) : x ∉ 𝔭 * I := by
  intro hx
  have h1 : I ≤ 𝔭 * I := by
    calc I = Ideal.span {x} ⊔ J * I := hg.symm
      _ ≤ 𝔭 * I := sup_le ((Ideal.span_singleton_le_iff_mem _).2 hx) (Ideal.mul_mono_left hJ)
  have h2 : 𝔭 * I = ⊤ * I := by
    rw [Ideal.top_mul]
    exact le_antisymm Ideal.mul_le_right h1
  exact h𝔭 (mul_right_cancel₀ (ne_zero_of_ne_bot' hI) h2)

theorem good_of_class {I 𝔮 : Ideal R} {c x : R} (hgen : Ideal.span {c} ⊔ I * 𝔮 = I)
    (hx : x ∈ I) (hxc : x - c ∈ I * 𝔮) : Ideal.span {x} ⊔ 𝔮 * I = I := by
  apply le_antisymm (sup_le ((Ideal.span_singleton_le_iff_mem _).2 hx) Ideal.mul_le_right)
  calc I = Ideal.span {c} ⊔ I * 𝔮 := hgen.symm
    _ ≤ Ideal.span {x} ⊔ 𝔮 * I := by
      refine sup_le ?_ ?_
      · rw [Ideal.span_singleton_le_iff_mem]
        have hc : c = x - (x - c) := by ring
        rw [hc]
        refine Ideal.sub_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self x))
          (Ideal.mem_sup_right ?_)
        rw [mul_comm]
        exact hxc
      · rw [mul_comm]
        exact le_sup_right

theorem not_mem_of_inClass {I 𝔮 𝔭 : Ideal R} {c x : R} (hI : I ≠ ⊥) (h𝔭 : 𝔭 ≠ ⊤)
    (h𝔮 : 𝔮 ≤ 𝔭) (hgen : Ideal.span {c} ⊔ I * 𝔮 = I) (hx : x ∈ I) (hxc : x - c ∈ I * 𝔮) :
    x ∉ 𝔭 * I :=
  not_mem_of_good hI h𝔭 h𝔮 (good_of_class hgen hx hxc)

/-- Transfer: if `J 𝔐 ≤ W` with `𝔐 ⊄ 𝔭`, then `ρ ∈ W ∩ 𝔭 J` implies `ρ ∈ 𝔭 W`. -/
theorem mem_mul_of_mem_mul_of_le {𝔭 𝔐 W J : Ideal R} (h𝔭 : 𝔭.IsPrime) (hW : W ≠ ⊥)
    (h𝔐 : ¬ 𝔐 ≤ 𝔭) (hJ : J * 𝔐 ≤ W) {ρ : R} (hρW : ρ ∈ W) (hρ : ρ ∈ 𝔭 * J) :
    ρ ∈ 𝔭 * W := by
  obtain ⟨A, hA⟩ := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem W).2 hρW)
  have h1 : Ideal.span {ρ} * 𝔐 ≤ 𝔭 * W := by
    calc Ideal.span {ρ} * 𝔐 ≤ 𝔭 * J * 𝔐 :=
          Ideal.mul_mono_left ((Ideal.span_singleton_le_iff_mem _).2 hρ)
      _ = 𝔭 * (J * 𝔐) := mul_assoc _ _ _
      _ ≤ 𝔭 * W := Ideal.mul_mono_right hJ
  rw [hA] at h1
  have h2 : W * 𝔭 ∣ W * (A * 𝔐) := by
    rw [Ideal.dvd_iff_le, ← mul_assoc, mul_comm W 𝔭]
    exact h1
  have h3 : A * 𝔐 ≤ 𝔭 := Ideal.dvd_iff_le.1 ((mul_dvd_mul_iff_left (ne_zero_of_ne_bot' hW)).1 h2)
  have h4 : A ≤ 𝔭 := ((Ideal.IsPrime.mul_le h𝔭).1 h3).resolve_right h𝔐
  have hρA : ρ ∈ W * A := by
    rw [← hA]
    exact Ideal.mem_span_singleton_self ρ
  rw [mul_comm 𝔭 W]
  exact Ideal.mul_mono_right h4 hρA

/-- **Local solvability.** Under the CircleMethodCore hypotheses, for any `M ≠ 0` there are `x`,
`y` in the classes `(I 0, 𝔪c 0, c 0)`, `(I 1, 𝔪c 1, c 1)` with `x`, `y`, `x + 2y` prime to `M`
relative to `I 0, I 1, I 2`. -/
theorem exists_base_point {D 𝔪 : Ideal R} {k : ℕ} {I 𝔪c : Fin 3 → Ideal R} {c : Fin 3 → R}
    {M : R} (hM : M ≠ 0) (hD : D ≠ ⊥) (h𝔪 : 𝔪 ≠ ⊥)
    (hI : ∀ j, I j ≠ ⊥ ∧ D * 𝔪 ^ k ≤ I j ∧ 𝔪 ^ k * I j ≤ D)
    (h𝔪c : ∀ j, 𝔪c j ≤ 𝔪 ∧ 𝔪 ^ k ≤ 𝔪c j)
    (hc : ∀ j, c j ∈ I j ∧ Ideal.span {c j} ⊔ I j * 𝔪c j = I j)
    (hcls : ∀ x y : R, (x ∈ I 0 ∧ x - c 0 ∈ I 0 * 𝔪c 0) → (y ∈ I 1 ∧ y - c 1 ∈ I 1 * 𝔪c 1) →
      (x + 2 * y ∈ I 2 ∧ x + 2 * y - c 2 ∈ I 2 * 𝔪c 2)) :
    ∃ x y : R, (x ∈ I 0 ∧ x - c 0 ∈ I 0 * 𝔪c 0) ∧ (y ∈ I 1 ∧ y - c 1 ∈ I 1 * 𝔪c 1) ∧
      Ideal.span {x} ⊔ Ideal.span {M} * I 0 = I 0 ∧
      Ideal.span {y} ⊔ Ideal.span {M} * I 1 = I 1 ∧
      Ideal.span {x + 2 * y} ⊔ Ideal.span {M} * I 2 = I 2 := by
  classical
  have hspan : Ideal.span {M} ≠ ⊥ := by
    rwa [Ne, Ideal.span_singleton_eq_bot]
  set T := (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {M})).toFinset.filter
    (fun 𝔭 => ¬ 𝔪 ≤ 𝔭) with hTdef
  set 𝔟 : Ideal R := ∏ 𝔭 ∈ T, 𝔭 with h𝔟def
  have hTmem : ∀ 𝔭 ∈ T, 𝔭.IsPrime ∧ 𝔭 ≠ ⊥ ∧ ¬ 𝔪 ≤ 𝔭 := by
    intro 𝔭 h𝔭
    rw [hTdef, mem_filter, Multiset.mem_toFinset] at h𝔭
    obtain ⟨h1, h2⟩ := (Ideal.mem_normalizedFactors_iff hspan).1 h𝔭.1
    refine ⟨h1, ?_, h𝔭.2⟩
    rintro rfl
    exact hspan (le_bot_iff.1 h2)
  have hTmax : ∀ 𝔭 ∈ T, 𝔭.IsMaximal := fun 𝔭 h =>
    Ideal.IsPrime.isMaximal (hTmem 𝔭 h).1 (hTmem 𝔭 h).2.1
  have hT : ∀ 𝔭 : Ideal R, 𝔭.IsMaximal → Ideal.span {M} ≤ 𝔭 → ¬ 𝔪 ≤ 𝔭 → 𝔭 ∈ T := by
    intro 𝔭 hmax hle hm
    rw [hTdef, mem_filter, Multiset.mem_toFinset]
    exact ⟨(Ideal.mem_normalizedFactors_iff hspan).2 ⟨hmax.isPrime, hle⟩, hm⟩
  have h𝔟le : ∀ 𝔭 ∈ T, 𝔟 ≤ 𝔭 := fun 𝔭 h => Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ h)
  have h𝔟ne : 𝔟 ≠ ⊥ := by
    rw [h𝔟def, ← Ideal.zero_eq_bot, Ne, Finset.prod_eq_zero_iff]
    push_neg
    intro 𝔭 h
    rw [Ideal.zero_eq_bot]
    exact (hTmem 𝔭 h).2.1
  have h𝔪k : ∀ j, 𝔪c j ≠ ⊥ := by
    intro j h0
    have : 𝔪 ^ k ≤ ⊥ := h0 ▸ (h𝔪c j).2
    rw [le_bot_iff, ← Ideal.zero_eq_bot] at this
    exact h𝔪 (by rw [← Ideal.zero_eq_bot]; exact pow_eq_zero_iff'.1 this |>.1)
  have hcop : ∀ j, 𝔪c j ⊔ 𝔟 = ⊤ := by
    intro j
    rw [h𝔟def]
    refine Ideal.sup_prod_eq_top fun 𝔭 h𝔭 => ?_
    by_contra hne
    have hmx := hTmax 𝔭 h𝔭
    have e : 𝔭 = 𝔪c j ⊔ 𝔭 := hmx.eq_of_le hne le_sup_right
    have hle : 𝔪c j ≤ 𝔭 := le_sup_left.trans (le_of_eq e.symm)
    apply (hTmem 𝔭 h𝔭).2.2
    haveI := hmx.isPrime
    exact Ideal.IsPrime.le_of_pow_le ((h𝔪c j).2.trans hle)
  set W : Ideal R := D * 𝔪 ^ k with hWdef
  have hW : W ≠ ⊥ := by
    rw [hWdef, ← Ideal.zero_eq_bot]
    refine mul_ne_zero (ne_zero_of_ne_bot' hD) (pow_ne_zero _ (ne_zero_of_ne_bot' h𝔪))
  obtain ⟨ρ, hρ⟩ := IsDedekindDomain.exists_sup_span_eq (I := 𝔟 * W) (J := W)
    Ideal.mul_le_right (mul_ne_zero (ne_zero_of_ne_bot' h𝔟ne) (ne_zero_of_ne_bot' hW))
  have hρW : ρ ∈ W := by
    rw [← hρ]
    exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self ρ)
  have hρnot : ∀ 𝔭 ∈ T, ρ ∉ 𝔭 * W := by
    intro 𝔭 h𝔭 hmem
    have h1 : W ≤ 𝔭 * W := by
      calc W = 𝔟 * W ⊔ Ideal.span {ρ} := hρ.symm
        _ ≤ 𝔭 * W := sup_le (Ideal.mul_mono_left (h𝔟le 𝔭 h𝔭))
            ((Ideal.span_singleton_le_iff_mem _).2 hmem)
    have h2 : 𝔭 * W = ⊤ * W := by
      rw [Ideal.top_mul]
      exact le_antisymm Ideal.mul_le_right h1
    exact (hTmax 𝔭 h𝔭).ne_top (mul_right_cancel₀ (ne_zero_of_ne_bot' hW) h2)
  have hWle : ∀ j, W ≤ I j := fun j => (hI j).2.1
  have hIW : ∀ j, I j * 𝔪 ^ (2 * k) ≤ W := by
    intro j
    calc I j * 𝔪 ^ (2 * k) = (𝔪 ^ k * I j) * 𝔪 ^ k := by rw [two_mul, pow_add]; ring
      _ ≤ D * 𝔪 ^ k := Ideal.mul_mono_left (hI j).2.2
  have hnot𝔐 : ∀ 𝔭 ∈ T, ¬ 𝔪 ^ (2 * k) ≤ 𝔭 := by
    intro 𝔭 h hle
    haveI := (hTmem 𝔭 h).1
    exact (hTmem 𝔭 h).2.2 (Ideal.IsPrime.le_of_pow_le hle)
  -- the `x` coordinate
  have hx0 : c 0 - ρ ∈ I 0 * 𝔪c 0 ⊔ I 0 * 𝔟 := by
    rw [← Ideal.mul_sup, hcop 0, Ideal.mul_top]
    exact Ideal.sub_mem _ (hc 0).1 (hWle 0 hρW)
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hx0
  have hy0 : c 1 + ρ ∈ I 1 * 𝔪c 1 ⊔ I 1 * 𝔟 := by
    rw [← Ideal.mul_sup, hcop 1, Ideal.mul_top]
    exact Ideal.add_mem _ (hc 1).1 (hWle 1 hρW)
  obtain ⟨a', ha', b', hb', hab'⟩ := Submodule.mem_sup.1 hy0
  set x := c 0 - a with hxdef
  set y := c 1 - a' with hydef
  have hxρ : x - ρ = b := by rw [hxdef]; linear_combination (-1 : R) * hab
  have hyρ : y + ρ = b' := by rw [hydef]; linear_combination (-1 : R) * hab'
  have hx : x ∈ I 0 ∧ x - c 0 ∈ I 0 * 𝔪c 0 := by
    refine ⟨Ideal.sub_mem _ (hc 0).1 (Ideal.mul_le_left ha), ?_⟩
    rw [hxdef, show c 0 - a - c 0 = -a by ring]
    exact (Ideal.neg_mem_iff _).2 ha
  have hy : y ∈ I 1 ∧ y - c 1 ∈ I 1 * 𝔪c 1 := by
    refine ⟨Ideal.sub_mem _ (hc 1).1 (Ideal.mul_le_left ha'), ?_⟩
    rw [hydef, show c 1 - a' - c 1 = -a' by ring]
    exact (Ideal.neg_mem_iff _).2 ha'
  have hz := hcls x y hx hy
  have hbI : ∀ 𝔭 ∈ T, ∀ j, ∀ e ∈ I j * 𝔟, e ∈ 𝔭 * I j := by
    intro 𝔭 h𝔭 j e he
    have : I j * 𝔟 ≤ 𝔭 * I j := by
      rw [mul_comm 𝔭]; exact Ideal.mul_mono_right (h𝔟le 𝔭 h𝔭)
    exact this he
  refine ⟨x, y, hx, hy, ?_, ?_, ?_⟩
  · refine good_of_forall_not_mem (hI 0).1 hx.1 fun 𝔭 hmax hle => ?_
    by_cases hm : 𝔪 ≤ 𝔭
    · exact not_mem_of_inClass (hI 0).1 hmax.ne_top ((h𝔪c 0).1.trans hm) (hc 0).2 hx.1 hx.2
    · have h𝔭T := hT 𝔭 hmax hle hm
      intro hxm
      have hρ𝔭 : ρ ∈ 𝔭 * I 0 := by
        have : ρ = x - b := by rw [← hxρ]; ring
        rw [this]
        exact Ideal.sub_mem _ hxm (hbI 𝔭 h𝔭T 0 b hb)
      exact hρnot 𝔭 h𝔭T (mem_mul_of_mem_mul_of_le hmax.isPrime hW (hnot𝔐 𝔭 h𝔭T) (hIW 0)
        hρW hρ𝔭)
  · refine good_of_forall_not_mem (hI 1).1 hy.1 fun 𝔭 hmax hle => ?_
    by_cases hm : 𝔪 ≤ 𝔭
    · exact not_mem_of_inClass (hI 1).1 hmax.ne_top ((h𝔪c 1).1.trans hm) (hc 1).2 hy.1 hy.2
    · have h𝔭T := hT 𝔭 hmax hle hm
      intro hym
      have hρ𝔭 : ρ ∈ 𝔭 * I 1 := by
        have : ρ = b' - y := by rw [← hyρ]; ring
        rw [this]
        exact Ideal.sub_mem _ (hbI 𝔭 h𝔭T 1 b' hb') hym
      exact hρnot 𝔭 h𝔭T (mem_mul_of_mem_mul_of_le hmax.isPrime hW (hnot𝔐 𝔭 h𝔭T) (hIW 1)
        hρW hρ𝔭)
  · refine good_of_forall_not_mem (hI 2).1 hz.1 fun 𝔭 hmax hle => ?_
    by_cases hm : 𝔪 ≤ 𝔭
    · exact not_mem_of_inClass (hI 2).1 hmax.ne_top ((h𝔪c 2).1.trans hm) (hc 2).2 hz.1 hz.2
    · have h𝔭T := hT 𝔭 hmax hle hm
      intro hzm
      set J : Ideal R := I 0 ⊔ I 1 ⊔ I 2 with hJdef
      have hJW : J * 𝔪 ^ (2 * k) ≤ W := by
        rw [hJdef, Ideal.sup_mul, Ideal.sup_mul]
        exact sup_le (sup_le (hIW 0) (hIW 1)) (hIW 2)
      have hρ𝔭 : ρ ∈ 𝔭 * J := by
        have : ρ = b + 2 * b' - (x + 2 * y) := by
          linear_combination hxρ + 2 * hyρ
        rw [this]
        have hJ0 : 𝔭 * I 0 ≤ 𝔭 * J := Ideal.mul_mono_right (le_sup_left.trans le_sup_left)
        have hJ1 : 𝔭 * I 1 ≤ 𝔭 * J := Ideal.mul_mono_right (le_sup_right.trans le_sup_left)
        have hJ2 : 𝔭 * I 2 ≤ 𝔭 * J := Ideal.mul_mono_right le_sup_right
        refine Ideal.sub_mem _ (Ideal.add_mem _ (hJ0 (hbI 𝔭 h𝔭T 0 b hb))
          (Ideal.mul_mem_left _ _ (hJ1 (hbI 𝔭 h𝔭T 1 b' hb')))) (hJ2 hzm)
      exact hρnot 𝔭 h𝔭T (mem_mul_of_mem_mul_of_le hmax.isPrime hW (hnot𝔐 𝔭 h𝔭T) hJW
        hρW hρ𝔭)

/-- A unit modulo `(q)` lies outside every proper ideal containing `q`. -/
theorem not_mem_of_isUnit_mk {q x : R} (h : IsUnit (Ideal.Quotient.mk (Ideal.span {q}) x))
    {𝔭 : Ideal R} (h𝔭 : 𝔭 ≠ ⊤) (hq : q ∈ 𝔭) : x ∉ 𝔭 := by
  intro hx
  obtain ⟨u, hu⟩ := h
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : R ⧸ Ideal.span {q})
  have h1 : Ideal.Quotient.mk (Ideal.span {q}) (x * y) = Ideal.Quotient.mk (Ideal.span {q}) 1 := by
    rw [map_mul, hy, ← hu, Units.mul_inv, map_one]
  rw [Ideal.Quotient.eq] at h1
  have h2 : x * y - 1 ∈ 𝔭 := (Ideal.span_singleton_le_iff_mem _).2 hq h1
  have h3 : (1 : R) ∈ 𝔭 := by
    have := Ideal.sub_mem 𝔭 (Ideal.mul_mem_right y 𝔭 hx) h2
    simpa using this
  exact h𝔭 ((Ideal.eq_top_iff_one _).2 h3)

lemma span_sup_congr {x x' : R} {J : Ideal R} (h : x - x' ∈ J) :
    Ideal.span {x} ⊔ J = Ideal.span {x'} ⊔ J := by
  have key : ∀ a a' : R, a - a' ∈ J → Ideal.span {a} ⊔ J ≤ Ideal.span {a'} ⊔ J := by
    intro a a' haa
    refine sup_le ?_ le_sup_right
    rw [Ideal.span_singleton_le_iff_mem]
    have : a = a' + (a - a') := by ring
    rw [this]
    exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self a'))
      (Ideal.mem_sup_right haa)
  refine le_antisymm (key x x' h) (key x' x ?_)
  have : x' - x = -(x - x') := by ring
  rw [this]
  exact J.neg_mem h

end Dedekind

section Coords

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma el_apply (b : Basis ι ℤ (𝓞 K)) (w : ι → ℤ) : el b w = ∑ i, w i • b i := by
  rw [el, Basis.equivFun_symm_apply]

lemma el_add (b : Basis ι ℤ (𝓞 K)) (w w' : ι → ℤ) : el b (w + w') = el b w + el b w' := by
  rw [el, map_add]; rfl

lemma el_smul (b : Basis ι ℤ (𝓞 K)) (a : ℤ) (w : ι → ℤ) : el b (a • w) = (a : 𝓞 K) * el b w := by
  rw [el, map_zsmul, zsmul_eq_mul]; rfl

/-- Coordinates congruent modulo `m` give elements congruent modulo any ideal containing `m`. -/
theorem el_sub_mem (b : Basis ι ℤ (𝓞 K)) {m : ℕ} {𝔞 : Ideal (𝓞 K)} (hm : (m : 𝓞 K) ∈ 𝔞)
    {w w' : ι → ℤ} (h : ∀ i, w i ≡ w' i [ZMOD m]) : el b w - el b w' ∈ 𝔞 := by
  rw [el_apply, el_apply, ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun i _ => ?_
  obtain ⟨t, ht⟩ := (h i).symm.dvd
  rw [← sub_smul, ht, mul_smul, zsmul_eq_mul, Int.cast_natCast]
  exact Ideal.mul_mem_right _ _ hm

open Classical in
/-- Non-units modulo `p` among the residue vectors `[0, p)^ι`. -/
theorem card_nonunit_resBox_le (b : Basis ι ℤ (𝓞 K)) (p : ℕ) (hp : p.Prime) :
    ((resBox (κ := ι) p).filter fun v => ¬ IsUnit
        (Ideal.Quotient.mk (Ideal.span {((p : ℤ) : 𝓞 K)}) (el b v))).card ≤
      Fintype.card ι * p ^ (Fintype.card ι - 1) := by
  refine le_trans ?_ (card_nonunit_grid_le b p hp)
  refine card_le_card_of_injOn (fun v i => (v i).toNat) ?_ ?_
  · intro v hv
    rw [mem_coe, mem_filter] at hv ⊢
    have hv' : ∀ i, 0 ≤ v i ∧ v i < p := fun i => mem_Ico.1 (Fintype.mem_piFinset.1 hv.1 i)
    refine ⟨Fintype.mem_piFinset.2 fun i => mem_range.2 ?_, ?_⟩
    · have := hv' i; show (v i).toNat < p; omega
    · have he : gridElt b (fun i => (v i).toNat) = el b v := by
        rw [gridElt, el_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Int.toNat_of_nonneg (hv' i).1]
      rw [he]
      exact hv.2
  · intro v hv v' hv' h
    have h1 : ∀ i, 0 ≤ v i := fun i =>
      (mem_Ico.1 (Fintype.mem_piFinset.1 (mem_filter.1 (mem_coe.1 hv)).1 i)).1
    have h2 : ∀ i, 0 ≤ v' i := fun i =>
      (mem_Ico.1 (Fintype.mem_piFinset.1 (mem_filter.1 (mem_coe.1 hv')).1 i)).1
    funext i
    have := congr_fun h i
    simp only at this
    have a1 := h1 i
    have a2 := h2 i
    omega

/-- The non-unit predicate modulo `p` is periodic modulo `p`. -/
lemma isUnit_mk_congr (p : ℕ) {z z' : 𝓞 K} (h : z - z' ∈ Ideal.span {((p : ℤ) : 𝓞 K)}) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {((p : ℤ) : 𝓞 K)}) z) ↔
      IsUnit (Ideal.Quotient.mk (Ideal.span {((p : ℤ) : 𝓞 K)}) z') := by
  rw [Ideal.Quotient.eq.2 h]

lemma natCast_mem_span_p (p : ℕ) : ((p : ℕ) : 𝓞 K) ∈ Ideal.span {((p : ℤ) : 𝓞 K)} := by
  rw [Int.cast_natCast]; exact Ideal.mem_span_singleton_self _

/-- Left and right halves of a vector on `ι ⊕ ι`. -/
def lft (w : ι ⊕ ι → ℤ) : ι → ℤ := fun i => w (Sum.inl i)
def rgt (w : ι ⊕ ι → ℤ) : ι → ℤ := fun i => w (Sum.inr i)

open Classical in
/-- Counting `w ∈ [0, p)^{ι ⊕ ι}` with `el (lft w) + a · el (rgt w)` a non-unit mod `p`. -/
theorem card_pair_nonunit_left_le (b : Basis ι ℤ (𝓞 K)) (p : ℕ) (hp : p.Prime) (a : ℤ) :
    ((resBox (κ := ι ⊕ ι) p).filter fun w => ¬ IsUnit
        (Ideal.Quotient.mk (Ideal.span {((p : ℤ) : 𝓞 K)})
          (el b (lft w) + (a : 𝓞 K) * el b (rgt w)))).card ≤
      ((resBox (κ := ι) p).filter fun v => ¬ IsUnit
        (Ideal.Quotient.mk (Ideal.span {((p : ℤ) : 𝓞 K)}) (el b v))).card * p ^ Fintype.card ι := by
  have hpz : (0 : ℤ) < p := by exact_mod_cast hp.pos
  rw [← card_resBox (κ := ι) p, ← card_product]
  refine card_le_card_of_injOn
    (fun w => ((fun i => (lft w i + a * rgt w i) % (p : ℤ)), rgt w)) ?_ ?_
  · intro w hw
    rw [mem_coe, mem_filter] at hw
    rw [mem_coe, mem_product, mem_filter]
    have hw' : ∀ j, 0 ≤ w j ∧ w j < p := fun j => mem_Ico.1 (Fintype.mem_piFinset.1 hw.1 j)
    refine ⟨⟨emod_mem_resBox p hp.pos _, ?_⟩, ?_⟩
    · have hcong : el b (fun i => (lft w i + a * rgt w i) % (p : ℤ)) -
          (el b (lft w) + (a : 𝓞 K) * el b (rgt w)) ∈ Ideal.span {((p : ℤ) : 𝓞 K)} := by
        have e : el b (lft w) + (a : 𝓞 K) * el b (rgt w) =
            el b (fun i => lft w i + a * rgt w i) := by
          rw [← el_smul, ← el_add]; rfl
        rw [e]
        exact el_sub_mem b (natCast_mem_span_p p) fun i => Int.mod_modEq _ _
      rw [isUnit_mk_congr p hcong]
      exact hw.2
    · rw [resBox, Fintype.mem_piFinset]
      intro i
      exact mem_Ico.2 (hw' (Sum.inr i))
  · intro w hw w' hw' h
    simp only [Prod.mk.injEq, funext_iff] at h
    obtain ⟨h1, h2⟩ := h
    have hw1 : ∀ j, 0 ≤ w j ∧ w j < p := fun j =>
      mem_Ico.1 (Fintype.mem_piFinset.1 (mem_filter.1 (mem_coe.1 hw)).1 j)
    have hw2 : ∀ j, 0 ≤ w' j ∧ w' j < p := fun j =>
      mem_Ico.1 (Fintype.mem_piFinset.1 (mem_filter.1 (mem_coe.1 hw')).1 j)
    funext j
    cases j with
    | inr i => exact h2 i
    | inl i =>
      have e1 := h1 i
      have e2 := h2 i
      simp only [lft, rgt] at e1 e2
      rw [e2] at e1
      have : w (Sum.inl i) ≡ w' (Sum.inl i) [ZMOD p] := Int.ModEq.add_right_cancel' _ e1
      unfold Int.ModEq at this
      rwa [Int.emod_eq_of_lt (hw1 _).1 (hw1 _).2, Int.emod_eq_of_lt (hw2 _).1 (hw2 _).2] at this

open Classical in
theorem card_pair_nonunit_right_le (b : Basis ι ℤ (𝓞 K)) (p : ℕ) (hp : p.Prime) :
    ((resBox (κ := ι ⊕ ι) p).filter fun w => ¬ IsUnit
        (Ideal.Quotient.mk (Ideal.span {((p : ℤ) : 𝓞 K)}) (el b (rgt w)))).card ≤
      ((resBox (κ := ι) p).filter fun v => ¬ IsUnit
        (Ideal.Quotient.mk (Ideal.span {((p : ℤ) : 𝓞 K)}) (el b v))).card * p ^ Fintype.card ι := by
  rw [← card_resBox (κ := ι) p, ← card_product]
  refine card_le_card_of_injOn (fun w => (rgt w, lft w)) ?_ ?_
  · intro w hw
    rw [mem_coe, mem_filter] at hw
    rw [mem_coe, mem_product, mem_filter]
    have hw' : ∀ j, w j ∈ Finset.Ico (0 : ℤ) p := fun j => Fintype.mem_piFinset.1 hw.1 j
    refine ⟨⟨Fintype.mem_piFinset.2 fun i => hw' (Sum.inr i), hw.2⟩,
      Fintype.mem_piFinset.2 fun i => hw' (Sum.inl i)⟩
  · intro w _ w' _ h
    simp only [Prod.mk.injEq, funext_iff] at h
    funext j
    cases j with
    | inl i => exact h.2 i
    | inr i => exact h.1 i

open Classical in
/-- **Local density**: at most `3 n p^{2n−1}` residue pairs mod `p` make one of `x, y, x + 2y`
a non-unit. -/
theorem card_pattern_resBox_le (b : Basis ι ℤ (𝓞 K)) (p : ℕ) (hp : p.Prime) :
    ((resBox (κ := ι ⊕ ι) p).filter fun w =>
        ¬ IsUnit (Ideal.Quotient.mk (Ideal.span {((p : ℤ) : 𝓞 K)}) (el b (lft w))) ∨
        ¬ IsUnit (Ideal.Quotient.mk (Ideal.span {((p : ℤ) : 𝓞 K)}) (el b (rgt w))) ∨
        ¬ IsUnit (Ideal.Quotient.mk (Ideal.span {((p : ℤ) : 𝓞 K)})
          (el b (lft w) + 2 * el b (rgt w)))).card ≤
      3 * (Fintype.card ι * p ^ (Fintype.card ι - 1)) * p ^ Fintype.card ι := by
  set B := Fintype.card ι * p ^ (Fintype.card ι - 1)
  have hu := card_nonunit_resBox_le b p hp
  have h0 := card_pair_nonunit_left_le b p hp 0
  have h2 := card_pair_nonunit_left_le b p hp 2
  have hr := card_pair_nonunit_right_le b p hp
  simp only [Int.cast_zero, zero_mul, add_zero, Int.cast_ofNat] at h0 h2
  rw [filter_or, filter_or]
  calc _ ≤ _ := card_union_le _ _
    _ ≤ _ + (_ + _) := Nat.add_le_add_left (card_union_le _ _) _
    _ ≤ B * p ^ Fintype.card ι + (B * p ^ Fintype.card ι + B * p ^ Fintype.card ι) := by
        gcongr
        · exact h0.trans (Nat.mul_le_mul_right _ hu)
        · exact hr.trans (Nat.mul_le_mul_right _ hu)
        · exact h2.trans (Nat.mul_le_mul_right _ hu)
    _ = 3 * B * p ^ Fintype.card ι := by ring

end Coords

end ManinKP.PrimeAP3
