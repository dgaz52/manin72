module

public import Mathproof.Manin72Full.TotallyRealDioph
public import Mathproof.ManinKPDenef

@[expose] public section

/-!
# Positivity at the real places away from one place, as a finite polynomial system

Under Siegel's four-square theorem (every totally positive element of a number field is a sum of
four squares in the field), positivity at every infinite place `w ≠ w₀` (all assumed real) of an
algebraic integer `x` is the polynomial condition

  `x ≠ 0 ∧ ∃ t y₁ y₂ y₃ y₄ y₅, t ≠ 0 ∧ x * t² = y₁² + y₂² + y₃² + y₄² + h * y₅²`

for a fixed integer `h` positive at every `w ≠ w₀` and negative at `w₀` when `w₀` is real.
Nonvanishing is the tree's guard `(2a - 1)(3a - 1) = b x`.
-/

open scoped NumberField
open NumberField InfinitePlace

namespace Manin72Full

/-- CLASSICAL (Siegel 1921, "Darstellung total positiver Zahlen durch Quadrate", Math. Z. 11):
every totally positive element of a number field is a sum of four squares in the field. -/
def SiegelFourSquares : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (x : K),
    (∀ (w : InfinitePlace K) (hw : w.IsReal), 0 < embedding_of_isReal hw x) →
      ∃ a b c d : K, x = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2

section Positivity

variable {K : Type} [Field K] [NumberField K]

/-- A sign-prescribed integer: positive at every place other than `w₀`, negative at `w₀`
when `w₀` is real. -/
theorem exists_sign_element (w₀ : InfinitePlace K) :
    ∃ h : 𝓞 K, (∀ w : InfinitePlace K, w ≠ w₀ → ∀ hw : w.IsReal,
        0 < embedding_of_isReal hw (h : K)) ∧
      ∀ hw₀ : w₀.IsReal, embedding_of_isReal hw₀ (h : K) ≤ -1 := by
  by_cases hr : w₀.IsReal
  · obtain ⟨δ, hlarge, hsmall⟩ :=
      ManinKP.Denef.exists_ringOfIntegers_large_at_real_embedding w₀ hr 2 1 one_pos
    refine ⟨1 - δ, fun w hw hwr => ?_, fun hw₀ => ?_⟩
    · have hb := hsmall w hw
      have habs : |embedding_of_isReal hwr (δ : K)| < 1 := by
        rw [← Real.norm_eq_abs, norm_embedding_of_isReal]
        exact hb
      have : embedding_of_isReal hwr ((1 - δ : 𝓞 K) : K) =
          1 - embedding_of_isReal hwr (δ : K) := by
        push_cast
        simp
      rw [this]
      linarith [le_abs_self (embedding_of_isReal hwr (δ : K))]
    · have : embedding_of_isReal hw₀ ((1 - δ : 𝓞 K) : K) =
          1 - embedding_of_isReal hw₀ (δ : K) := by
        push_cast
        simp
      rw [this]
      linarith
  · obtain ⟨δ, -, hsmall⟩ := ManinKP.Denef.exists_ringOfIntegers_large_at_place w₀ 2 1 one_pos
    refine ⟨1 - δ, fun w hw hwr => ?_, fun hw₀ => absurd hw₀ hr⟩
    have hb := hsmall w hw
    have habs : |embedding_of_isReal hwr (δ : K)| < 1 := by
      rw [← Real.norm_eq_abs, norm_embedding_of_isReal]
      exact hb
    have : embedding_of_isReal hwr ((1 - δ : 𝓞 K) : K) =
        1 - embedding_of_isReal hwr (δ : K) := by
      push_cast
      simp
    rw [this]
    linarith [le_abs_self (embedding_of_isReal hwr (δ : K))]

/-- Clearing denominators of four elements of the field. -/
theorem exists_common_denominator (a b c d : K) :
    ∃ t : 𝓞 K, t ≠ 0 ∧ ∃ a' b' c' d' : 𝓞 K,
      (a' : K) = t * a ∧ (b' : K) = t * b ∧ (c' : K) = t * c ∧ (d' : K) = t * d := by
  obtain ⟨ra, sa, hsa, ea⟩ := IsFractionRing.div_surjective (A := 𝓞 K) a
  obtain ⟨rb, sb, hsb, eb⟩ := IsFractionRing.div_surjective (A := 𝓞 K) b
  obtain ⟨rc, sc, hsc, ec⟩ := IsFractionRing.div_surjective (A := 𝓞 K) c
  obtain ⟨rd, sd, hsd, ed⟩ := IsFractionRing.div_surjective (A := 𝓞 K) d
  have ne (s : 𝓞 K) (hs : s ∈ nonZeroDivisors (𝓞 K)) : algebraMap (𝓞 K) K s ≠ 0 :=
    (map_ne_zero_iff (algebraMap (𝓞 K) K) (IsFractionRing.injective (𝓞 K) K)).mpr
      (nonZeroDivisors.ne_zero hs)
  have ha := ne sa hsa
  have hb := ne sb hsb
  have hc := ne sc hsc
  have hd := ne sd hsd
  subst ea eb ec ed
  refine ⟨sa * sb * sc * sd, ?_, ra * sb * sc * sd, sa * rb * sc * sd, sa * sb * rc * sd,
    sa * sb * sc * rd, ?_, ?_, ?_, ?_⟩
  · intro h0
    have : algebraMap (𝓞 K) K (sa * sb * sc * sd) = 0 := by rw [h0]; simp
    simp only [map_mul] at this
    simp [ha, hb, hc, hd] at this
  all_goals
    change algebraMap (𝓞 K) K _ = algebraMap (𝓞 K) K _ * _
    simp only [map_mul]
    field_simp

variable (SiegelK : ∀ x : K, (∀ (w : InfinitePlace K) (hw : w.IsReal),
    0 < embedding_of_isReal hw x) → ∃ a b c d : K, x = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)

include SiegelK in
/-- Positivity at all places `w ≠ w₀` as a polynomial condition. -/
theorem pos_away_iff {w₀ : InfinitePlace K}
    (hreal : ∀ w : InfinitePlace K, w ≠ w₀ → w.IsReal) (hne : ∃ w : InfinitePlace K, w ≠ w₀)
    {h : 𝓞 K} (hpos : ∀ w : InfinitePlace K, w ≠ w₀ → ∀ hw : w.IsReal,
        0 < embedding_of_isReal hw (h : K))
    (hneg : ∀ hw₀ : w₀.IsReal, embedding_of_isReal hw₀ (h : K) ≤ -1) (x : 𝓞 K) :
    (∀ (w : InfinitePlace K) (hw : w ≠ w₀), 0 < embedding_of_isReal (hreal w hw) (x : K)) ↔
      x ≠ 0 ∧ ∃ t y₁ y₂ y₃ y₄ y₅ : 𝓞 K, t ≠ 0 ∧
        x * t ^ 2 = y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2 + y₄ ^ 2 + h * y₅ ^ 2 := by
  classical
  constructor
  · intro hx
    obtain ⟨w₁, hw₁⟩ := hne
    have hx0 : x ≠ 0 := by
      rintro rfl
      have := hx w₁ hw₁
      simp at this
    refine ⟨hx0, ?_⟩
    -- the admissible smallness away from `w₀`
    let r : InfinitePlace K → ℝ := fun w =>
      if hw : w ≠ w₀ then embedding_of_isReal (hreal w hw) (x : K) /
        embedding_of_isReal (hreal w hw) (h : K) else 1
    have hr : ∀ w, 0 < r w := by
      intro w
      by_cases hw : w ≠ w₀
      · simp only [r, dif_pos hw]
        exact div_pos (hx w hw) (hpos w hw (hreal w hw))
      · simp only [r, dif_neg hw]
        exact one_pos
    let δ : ℝ := Finset.univ.inf' ⟨w₀, Finset.mem_univ _⟩ r
    have hδ : 0 < δ := (Finset.lt_inf'_iff _).mpr fun w _ => hr w
    have hδr : ∀ w, δ ≤ r w := fun w => Finset.inf'_le _ (Finset.mem_univ w)
    let ε : ℝ := Real.sqrt (δ / 2)
    have hε : 0 < ε := Real.sqrt_pos.mpr (by positivity)
    have hε2 : ε ^ 2 = δ / 2 := Real.sq_sqrt (by positivity)
    let B : ℝ := (if hw₀ : w₀.IsReal then |embedding_of_isReal hw₀ (x : K)| else 0) + 1
    obtain ⟨y, hyB, hysmall⟩ := ManinKP.Denef.exists_ringOfIntegers_large_at_place w₀ B ε hε
    let z : K := (x : K) - (h : K) * (y : K) ^ 2
    have hz : ∀ (w : InfinitePlace K) (hw : w.IsReal), 0 < embedding_of_isReal hw z := by
      intro w hwr
      have hez : embedding_of_isReal hwr z = embedding_of_isReal hwr (x : K) -
          embedding_of_isReal hwr (h : K) * embedding_of_isReal hwr (y : K) ^ 2 := by
        simp [z]
      rw [hez]
      have hnorm : |embedding_of_isReal hwr (y : K)| = w (y : K) := by
        rw [← Real.norm_eq_abs, norm_embedding_of_isReal]
      by_cases hw : w = w₀
      · subst hw
        have hhneg := hneg hwr
        have hB : B = |embedding_of_isReal hwr (x : K)| + 1 := by
          simp only [B, dif_pos hwr]
        have hy1 : B < |embedding_of_isReal hwr (y : K)| := by rw [hnorm]; exact hyB
        have hB1 : 1 ≤ B := by rw [hB]; linarith [abs_nonneg (embedding_of_isReal hwr (x : K))]
        have hysq : B < embedding_of_isReal hwr (y : K) ^ 2 := by
          rw [← sq_abs]
          nlinarith
        have hx' := neg_abs_le (embedding_of_isReal hwr (x : K))
        nlinarith [sq_nonneg (embedding_of_isReal hwr (y : K))]
      · have hxw := hx w hw
        have hhw := hpos w hw hwr
        have hysm : |embedding_of_isReal hwr (y : K)| < ε := by rw [hnorm]; exact hysmall w hw
        have hysq : embedding_of_isReal hwr (y : K) ^ 2 < δ / 2 := by
          rw [← hε2, ← sq_abs]
          exact pow_lt_pow_left₀ hysm (abs_nonneg _) (by norm_num)
        have hrw : r w = embedding_of_isReal (hreal w hw) (x : K) /
            embedding_of_isReal (hreal w hw) (h : K) := by
          simp only [r, dif_pos hw]
        have hle := hδr w
        rw [hrw, le_div_iff₀ hhw] at hle
        have hhy : embedding_of_isReal hwr (h : K) * embedding_of_isReal hwr (y : K) ^ 2 ≤
            embedding_of_isReal hwr (h : K) * (δ / 2) :=
          mul_le_mul_of_nonneg_left hysq.le hhw.le
        have : δ * embedding_of_isReal hwr (h : K) ≤ embedding_of_isReal hwr (x : K) := hle
        nlinarith
    obtain ⟨a, b, c, d, habcd⟩ := SiegelK z hz
    obtain ⟨t, ht, a', b', c', d', ea, eb, ec, ed⟩ := exists_common_denominator a b c d
    refine ⟨t, a', b', c', d', t * y, ht, ?_⟩
    have hK : (x : K) * (t : K) ^ 2 = (a' : K) ^ 2 + (b' : K) ^ 2 + (c' : K) ^ 2 +
        (d' : K) ^ 2 + (h : K) * ((t : K) * (y : K)) ^ 2 := by
      rw [ea, eb, ec, ed]
      have : (x : K) = z + (h : K) * (y : K) ^ 2 := by simp [z]
      rw [this, habcd]
      ring
    apply RingOfIntegers.coe_injective
    exact_mod_cast hK
  · rintro ⟨hx0, t, y₁, y₂, y₃, y₄, y₅, ht, heq⟩ w hw
    let f := embedding_of_isReal (hreal w hw)
    have hK : (x : K) * (t : K) ^ 2 = (y₁ : K) ^ 2 + (y₂ : K) ^ 2 + (y₃ : K) ^ 2 +
        (y₄ : K) ^ 2 + (h : K) * (y₅ : K) ^ 2 := by
      exact_mod_cast congrArg (fun q : 𝓞 K => (q : K)) heq
    have hm := congrArg f hK
    simp only [map_add, map_mul, map_pow] at hm
    have hft : f (t : K) ≠ 0 := by
      intro h0
      apply ht
      apply RingOfIntegers.coe_injective
      simpa using f.injective (h0.trans (map_zero f).symm)
    have hfx : f (x : K) ≠ 0 := by
      intro h0
      apply hx0
      apply RingOfIntegers.coe_injective
      simpa using f.injective (h0.trans (map_zero f).symm)
    have hh := hpos w hw (hreal w hw)
    have ht2 : 0 < f (t : K) ^ 2 := by positivity
    have hnn : 0 ≤ f (x : K) * f (t : K) ^ 2 := by
      rw [hm]
      have : 0 ≤ f (h : K) * f (y₅ : K) ^ 2 := mul_nonneg hh.le (sq_nonneg _)
      positivity
    have h0 : 0 ≤ f (x : K) := nonneg_of_mul_nonneg_left hnn ht2
    exact lt_of_le_of_ne h0 (Ne.symm hfx)

end Positivity

namespace Dioph.DiophPred

open Dioph

variable {K : Type} [Field K] [NumberField K] {α : Type}

theorem ne_zero {f : (α → 𝓞 K) → 𝓞 K} (hf : IsPolyFun f) : DiophPred (fun v => f v ≠ 0) := by
  have h : DiophPred (fun v : (α ⊕ Fin 2) → 𝓞 K =>
      (2 * v (Sum.inr 0) - 1) * (3 * v (Sum.inr 0) - 1) = v (Sum.inr 1) * f (v ∘ Sum.inl)) := by
    apply eq
    · exact ((IsPolyFun.const 2).mul (IsPolyFun.var _) |>.sub (IsPolyFun.const 1)).mul
        ((IsPolyFun.const 3).mul (IsPolyFun.var _) |>.sub (IsPolyFun.const 1))
    · exact (IsPolyFun.var _).mul hf.comp_inl
  refine congr (fun v => ?_) (exists_ h)
  rw [ManinKP.numberRing_ne_zero_iff_guard K (f v)]
  simp only [Sum.elim_inr, Sum.elim_comp_inl]
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨u 0, u 1, hu⟩
  · rintro ⟨a, b, hab⟩
    exact ⟨![a, b], by simpa using hab⟩

theorem pos_away (SiegelK : ∀ x : K, (∀ (w : InfinitePlace K) (hw : w.IsReal),
      0 < embedding_of_isReal hw x) → ∃ a b c d : K, x = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)
    {w₀ : InfinitePlace K}
    (hreal : ∀ w : InfinitePlace K, w ≠ w₀ → w.IsReal) (hne : ∃ w : InfinitePlace K, w ≠ w₀)
    {f : (α → 𝓞 K) → 𝓞 K} (hf : IsPolyFun f) :
    DiophPred (fun v => ∀ (w : InfinitePlace K) (hw : w ≠ w₀),
      0 < embedding_of_isReal (hreal w hw) ((f v : 𝓞 K) : K)) := by
  obtain ⟨h, hpos, hneg⟩ := exists_sign_element w₀
  have hsys : DiophPred (fun v : (α ⊕ Fin 6) → 𝓞 K =>
      v (Sum.inr 0) ≠ 0 ∧
      f (v ∘ Sum.inl) * v (Sum.inr 0) ^ 2 = v (Sum.inr 1) ^ 2 + v (Sum.inr 2) ^ 2 +
        v (Sum.inr 3) ^ 2 + v (Sum.inr 4) ^ 2 + h * v (Sum.inr 5) ^ 2) := by
    refine and (ne_zero (IsPolyFun.var _)) (eq ?_ ?_)
    · exact hf.comp_inl.mul ((IsPolyFun.var _).pow 2)
    · exact (((((IsPolyFun.var _).pow 2).add ((IsPolyFun.var _).pow 2)).add
        ((IsPolyFun.var _).pow 2)).add ((IsPolyFun.var _).pow 2)).add
        ((IsPolyFun.const h).mul ((IsPolyFun.var _).pow 2))
  refine congr (fun v => ?_) (and (ne_zero hf) (exists_ hsys))
  rw [pos_away_iff SiegelK hreal hne hpos hneg (f v)]
  simp only [Sum.elim_inr, Sum.elim_comp_inl]
  constructor
  · rintro ⟨h0, u, hu0, hu⟩
    exact ⟨h0, u 0, u 1, u 2, u 3, u 4, u 5, hu0, hu⟩
  · rintro ⟨h0, t, y₁, y₂, y₃, y₄, y₅, ht, he⟩
    exact ⟨h0, ![t, y₁, y₂, y₃, y₄, y₅], by simpa using ht, by simpa using he⟩

end Dioph.DiophPred

end Manin72Full

