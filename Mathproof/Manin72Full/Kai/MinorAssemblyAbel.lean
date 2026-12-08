module

public import Mathproof.Manin72Full.Kai.MinorTypeI

@[expose] public section

/-! # F11 (KaiCor92U2 campaign): exact finite Abel summation

* `norm_sum_mul_monotone_le`: let `s` be finite, `c : α → ℂ`, `y : α → ℝ` with `a ≤ y ≤ b` on `s`,
  and `f` monotone. If every tail `Σ_{v ∈ s, t ≤ y v} c v` and `Σ_{v ∈ s, t < y v} c v` has norm
  `≤ Bd`, then `‖Σ_{v ∈ s} c v f(y v)‖ ≤ Bd (|f a| + f b − f a)`.
* `sum_eq_of_support`: two finite sums of `H` agree when `H` vanishes off the intersection.
-/

namespace ManinKP.Kai

open Finset

theorem sum_eq_of_support {α M : Type*} [AddCommMonoid M] [DecidableEq α] {A B : Finset α}
    (H : α → M) (hA : ∀ x ∈ A, x ∉ B → H x = 0) (hB : ∀ x ∈ B, x ∉ A → H x = 0) :
    ∑ x ∈ A, H x = ∑ x ∈ B, H x := by
  have h1 : ∑ x ∈ A.filter (fun x => x ∈ B), H x = ∑ x ∈ A, H x :=
    sum_filter_of_ne fun x hx hne => by
      by_contra h; exact hne (hA x hx h)
  have h2 : ∑ x ∈ B.filter (fun x => x ∈ A), H x = ∑ x ∈ B, H x :=
    sum_filter_of_ne fun x hx hne => by
      by_contra h; exact hne (hB x hx h)
  rw [← h1, ← h2]
  congr 1
  ext x
  simp only [mem_filter]
  tauto

theorem norm_sum_mul_monotone_le {α : Type*} (s : Finset α) (c : α → ℂ) (y : α → ℝ)
    (f : ℝ → ℝ) (hf : Monotone f) (Bd a b : ℝ) (hab : a ≤ b)
    (hya : ∀ v ∈ s, a ≤ y v) (hyb : ∀ v ∈ s, y v ≤ b)
    (hge : ∀ t : ℝ, ‖∑ v ∈ s.filter (fun v => t ≤ y v), c v‖ ≤ Bd)
    (hgt : ∀ t : ℝ, ‖∑ v ∈ s.filter (fun v => t < y v), c v‖ ≤ Bd) :
    ‖∑ v ∈ s, c v * ((f (y v) : ℝ) : ℂ)‖ ≤ Bd * (|f a| + (f b - f a)) := by
  classical
  have hBd : 0 ≤ Bd := (norm_nonneg _).trans (hge 0)
  suffices H : ∀ n : ℕ, ∀ s : Finset α, s.card = n → ∀ f : ℝ → ℝ, Monotone f → ∀ a : ℝ, a ≤ b →
      (∀ v ∈ s, a ≤ y v) → (∀ v ∈ s, y v ≤ b) →
      (∀ t : ℝ, ‖∑ v ∈ s.filter (fun v => t ≤ y v), c v‖ ≤ Bd) →
      (∀ t : ℝ, ‖∑ v ∈ s.filter (fun v => t < y v), c v‖ ≤ Bd) →
      ‖∑ v ∈ s, c v * ((f (y v) : ℝ) : ℂ)‖ ≤ Bd * (|f a| + (f b - f a)) from
    H s.card s rfl f hf a hab hya hyb hge hgt
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hn f hf a hab hya hyb hge hgt
    have hfab : f a ≤ f b := hf hab
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp only [sum_empty, norm_zero]
      exact mul_nonneg hBd (by have := abs_nonneg (f a); linarith)
    obtain ⟨v0, hv0, hmin⟩ := exists_min_image s y hne
    obtain ⟨m, hm⟩ : ∃ m, m = y v0 := ⟨_, rfl⟩
    have hmin' : ∀ v ∈ s, m ≤ y v := fun v hv => hm ▸ hmin v hv
    obtain ⟨s', hs'⟩ : ∃ s', s' = s.filter (fun v => m < y v) := ⟨_, rfl⟩
    have hcard : s'.card < n := by
      rw [← hn, hs']
      exact card_lt_card (filter_ssubset.mpr ⟨v0, hv0, by rw [hm]; exact lt_irrefl _⟩)
    have hma : a ≤ m := hm ▸ hya v0 hv0
    have hmb : m ≤ b := hm ▸ hyb v0 hv0
    have hg : Monotone (fun t => f t - f m) := fun x z hxz => sub_le_sub_right (hf hxz) _
    have hge' : ∀ t : ℝ, ‖∑ v ∈ s'.filter (fun v => t ≤ y v), c v‖ ≤ Bd := by
      intro t
      rw [hs', filter_filter]
      by_cases ht : t ≤ m
      · have : s.filter (fun v => m < y v ∧ t ≤ y v) = s.filter (fun v => m < y v) :=
          filter_congr fun v _ => ⟨fun h => h.1, fun h => ⟨h, ht.trans h.le⟩⟩
        rw [this]; exact hgt m
      · have : s.filter (fun v => m < y v ∧ t ≤ y v) = s.filter (fun v => t ≤ y v) :=
          filter_congr fun v _ => ⟨fun h => h.2, fun h => ⟨(not_le.mp ht).trans_le h, h⟩⟩
        rw [this]; exact hge t
    have hgt' : ∀ t : ℝ, ‖∑ v ∈ s'.filter (fun v => t < y v), c v‖ ≤ Bd := by
      intro t
      rw [hs', filter_filter]
      by_cases ht : t ≤ m
      · have : s.filter (fun v => m < y v ∧ t < y v) = s.filter (fun v => m < y v) :=
          filter_congr fun v _ => ⟨fun h => h.1, fun h => ⟨h, lt_of_le_of_lt ht h⟩⟩
        rw [this]; exact hgt m
      · have : s.filter (fun v => m < y v ∧ t < y v) = s.filter (fun v => t < y v) :=
          filter_congr fun v _ => ⟨fun h => h.2, fun h => ⟨(not_le.mp ht).trans h, h⟩⟩
        rw [this]; exact hgt t
    have hIH := ih s'.card hcard s' rfl (fun t => f t - f m) hg m hmb
      (fun v hv => by rw [hs'] at hv; exact (mem_filter.mp hv).2.le)
      (fun v hv => by rw [hs'] at hv; exact hyb v (mem_filter.mp hv).1) hge' hgt'
    have hIH' : ‖∑ v ∈ s', c v * ((f (y v) - f m : ℝ) : ℂ)‖ ≤
        Bd * (|f m - f m| + ((f b - f m) - (f m - f m))) := hIH
    rw [sub_self, abs_zero, zero_add, sub_zero] at hIH'
    have h1 : s.filter (fun v => m ≤ y v) = s := filter_true_of_mem hmin'
    have h2 : ∑ v ∈ s', c v * ((f (y v) - f m : ℝ) : ℂ) =
        ∑ v ∈ s, c v * ((f (y v) - f m : ℝ) : ℂ) := by
      rw [hs']
      refine sum_filter_of_ne fun v hv hne => ?_
      by_contra hlt
      apply hne
      have : y v = m := le_antisymm (not_lt.mp hlt) (hmin' v hv)
      rw [this, sub_self]; simp
    have hsplit : ∑ v ∈ s, c v * ((f (y v) : ℝ) : ℂ) =
        ((f m : ℝ) : ℂ) * ∑ v ∈ s.filter (fun v => m ≤ y v), c v +
          ∑ v ∈ s', c v * ((f (y v) - f m : ℝ) : ℂ) := by
      rw [h1, h2, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun v _ => ?_
      push_cast; ring
    have h3 : ‖((f m : ℝ) : ℂ) * ∑ v ∈ s.filter (fun v => m ≤ y v), c v‖ ≤ |f m| * Bd := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hge m) (abs_nonneg _)
    have key : |f m| - f m ≤ |f a| - f a := by
      have hfm := hf hma
      rcases abs_cases (f m) with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
        rcases abs_cases (f a) with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;> linarith
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left key hBd]

end ManinKP.Kai
