module

public import Mathproof.Manin72Full.Kai.BoxMainDensity
public import Mathproof.Manin72Full.Kai.BoxDetectInterface

@[expose] public section

/-! # KaiCor92U2 campaign, lane F6 (box PNT step 5): `#genGrid = φ_K(q)`

The Hecke main term (`heckeMain`) is normalised by `genAvg`, the mean over `genGrid β q`, the
generators of `a/qa` in `β`-coordinates. The box main term is normalised by `φ_K((q))`
(`classDensity_eq_residue`). They agree:

* `card_grid_class_eq_one`, `sum_class_ite`: each `u ∈ ℤ^ι` lies in exactly one class of
  `{0,…,q−1}^ι`.
* `sum_grid_mul_periodic`: for `P`-periodic `f`, `Σ_{grid(qP)} f = q^n Σ_{grid(P)} f`.
* `phiK_span_one`': `φ_K((1)) = 1`.
* `card_genGrid`: **`#genGrid β q = φ_K((q))`** for every nonzero ideal `a` and `q ≥ 1`.
  Proof by double counting the Cramér mass: the class densities
  `classDensity Q β q c = [c generates a/qa] · res⁻¹/φ_K(q)` (with `Q = q + 1`) sum over the
  `q^n` classes to the total density `classDensity Q β 1 0 = res⁻¹`.
* `classDensity_eq_genGrid`, `mainTerm_eq_genGrid`: the main term of `BoxPNTError` is
  `vol(S) · res⁻¹ / #genGrid β q` on generator classes and `0` on the others, which is the
  normalisation of `genAvg`.
-/

namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField Module Finset

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Each `u ∈ ℤ^ι` is congruent mod `q` to exactly one point of `{0,…,q−1}^ι`. -/
lemma card_grid_class_eq_one (q : ℕ) (hq : 0 < q) (u : ι → ℤ) :
    ((grid ι q).filter fun c : ι → ℕ => ∀ i, (q : ℤ) ∣ u i - (c i : ℤ)).card = 1 := by
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  rw [Finset.card_eq_one]
  refine ⟨fun i => (u i % q).toNat, ?_⟩
  ext c
  simp only [Finset.mem_filter, Finset.mem_singleton, grid, Fintype.mem_piFinset,
    Finset.mem_range]
  constructor
  · rintro ⟨hb, hd⟩
    funext i
    have h1 : u i % q = (c i : ℤ) % q :=
      Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd (hd i))
    have h2 : (c i : ℤ) % q = c i :=
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hb i)
    rw [h1, h2]
    exact (Int.toNat_natCast _).symm
  · intro hc
    subst hc
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have h0 := Int.emod_nonneg (u i) hq'.ne'
      have h1 := Int.emod_lt_of_pos (u i) hq'
      rw [← Nat.cast_lt (α := ℤ), Int.toNat_of_nonneg h0]
      exact h1
    · rw [Int.toNat_of_nonneg (Int.emod_nonneg (u i) hq'.ne')]
      exact (Int.mod_modEq (u i) q).dvd

/-- Summing a constant over the unique class of `u`. -/
lemma sum_class_ite (q : ℕ) (hq : 0 < q) (u : ι → ℤ) (x : ℝ) :
    ∑ c ∈ grid ι q, (if ∀ i, (q : ℤ) ∣ u i - (c i : ℤ) then x else 0) = x := by
  rw [← Finset.sum_filter, Finset.sum_const, card_grid_class_eq_one q hq u, one_smul]

lemma card_grid (q : ℕ) : ((grid ι q).card : ℝ) = (q : ℝ) ^ Fintype.card ι := by
  simp [grid, Fintype.card_piFinset]

/-- For `P`-periodic `f`, the sum over the period `qP` is `q^n` times the sum over `P`. -/
theorem sum_grid_mul_periodic (q P : ℕ) (hP : 0 < P) (f : (ι → ℤ) → ℝ)
    (hf : ∀ v w : ι → ℤ, f (v + (P : ℤ) • w) = f v) :
    ∑ u ∈ grid ι (q * P), f (fun i => (u i : ℤ)) =
      (q : ℝ) ^ Fintype.card ι * ∑ u ∈ grid ι P, f (fun i => (u i : ℤ)) := by
  have h1 : ∑ u ∈ grid ι (q * P), f (fun i => (u i : ℤ)) =
      ∑ x ∈ grid ι P ×ˢ grid ι q, f (fun i => (x.1 i : ℤ)) := by
    refine Finset.sum_bij' (fun u _ => ((fun i => u i % P), (fun i => u i / P)))
      (fun x _ => fun i => x.1 i + P * x.2 i) ?_ ?_ ?_ ?_ ?_
    · intro u hu
      simp only [grid, Fintype.mem_piFinset, Finset.mem_range, Finset.mem_product] at hu ⊢
      refine ⟨fun i => Nat.mod_lt _ hP, fun i => Nat.div_lt_of_lt_mul ?_⟩
      have h := hu i
      rwa [mul_comm] at h
    · intro x hx
      simp only [grid, Fintype.mem_piFinset, Finset.mem_range, Finset.mem_product] at hx ⊢
      intro i
      have ha := hx.1 i
      have hb := hx.2 i
      calc x.1 i + P * x.2 i < P + P * x.2 i := by omega
        _ = P * (x.2 i + 1) := by ring
        _ ≤ P * q := Nat.mul_le_mul_left _ hb
        _ = q * P := mul_comm _ _
    · intro u _
      funext i
      exact Nat.mod_add_div (u i) P
    · intro x hx
      simp only [grid, Fintype.mem_piFinset, Finset.mem_range, Finset.mem_product] at hx
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · show (x.1 i + P * x.2 i) % P = x.1 i
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hx.1 i)]
      · show (x.1 i + P * x.2 i) / P = x.2 i
        rw [Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt (hx.1 i), zero_add]
    · intro u _
      have h := hf (fun i => ((u i % P : ℕ) : ℤ)) (fun i => ((u i / P : ℕ) : ℤ))
      rw [← h]
      congr 1
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h2 := Nat.mod_add_div (u i) P
      exact_mod_cast h2.symm
  rw [h1, Finset.sum_product]
  simp only [Finset.sum_const, nsmul_eq_mul]
  rw [← Finset.mul_sum, card_grid]

/-- `φ_K((1)) = 1`. -/
lemma phiK_span_one' : (phiK (Ideal.span {((1 : ℕ) : 𝓞 K)}) : ℝ) = 1 := by
  have h := phiK_span_natCast_eq (K := K) 1 Nat.one_pos ∅ (fun 𝔭 =>
    ⟨fun h => absurd h (Finset.notMem_empty _), fun ⟨hm, h1⟩ =>
      absurd ((Ideal.eq_top_iff_one _).2 (by simpa using h1)) hm.ne_top⟩)
  rw [h]
  simp

/-- **`#genGrid β q = φ_K((q))`**: the generators of `a/qa` are a torsor under `(𝓞_K/q)^×`. -/
theorem card_genGrid {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) {q : ℕ} (hq : 1 ≤ q) :
    (genGrid β q).card = phiK (Ideal.span {(q : 𝓞 K)}) := by
  classical
  have hsmall : ∀ p : ℕ, p.Prime → p ∣ q → (p : ℝ) < (q : ℝ) + 1 := fun p _ hpq => by
    have h : (p : ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd hq hpq
    linarith
  have hρ : (dedekindZeta_residue K)⁻¹ ≠ 0 := inv_ne_zero (dedekindZeta_residue_pos K).ne'
  have hφ : (phiK (Ideal.span {(q : 𝓞 K)}) : ℝ) ≠ 0 := by
    exact_mod_cast (phiK_span_natCast_pos (K := K) q hq).ne'
  have hPn : ((primorialLt ((q : ℝ) + 1) : ℕ) : ℝ) ^ Fintype.card ι ≠ 0 := by
    have h : (0 : ℝ) < ((primorialLt ((q : ℝ) + 1) : ℕ) : ℝ) := by
      exact_mod_cast primorial_pos ((q : ℝ) + 1)
    positivity
  have hqn : (q : ℝ) ^ Fintype.card ι ≠ 0 := by
    have h : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    positivity
  -- the definition of `classDensity`, with instances elaborated here
  have hcd : ∀ (q' : ℕ) (c : ι → ℤ), classDensity ((q : ℝ) + 1) β q' c =
      (((q' * primorialLt ((q : ℝ) + 1) : ℕ) : ℝ) ^ Fintype.card ι)⁻¹ *
        ∑ u ∈ grid ι (q' * primorialLt ((q : ℝ) + 1)),
          if ∀ i, (q' : ℤ) ∣ (u i : ℤ) - c i then cram ((q : ℝ) + 1) β (fun i => (u i : ℤ))
          else 0 := by
    intro q' c
    unfold classDensity
    congr!
  -- total mass over one period `P`
  have h1 : classDensity ((q : ℝ) + 1) β 1 0 = (dedekindZeta_residue K)⁻¹ := by
    rw [classDensity_eq_residue ((q : ℝ) + 1) ha β le_rfl
      (fun p hp h1 => absurd (Nat.dvd_one.1 h1) hp.ne_one) 0, if_pos, phiK_span_one', div_one]
    rw [Nat.cast_one, Ideal.span_singleton_one, Ideal.top_mul]
    exact sup_eq_right.2 ((Ideal.span_singleton_le_iff_mem _).2 (pt_mem β 0))
  have hT : ∑ u ∈ grid ι (primorialLt ((q : ℝ) + 1)), cram ((q : ℝ) + 1) β (fun i => (u i : ℤ)) =
      (dedekindZeta_residue K)⁻¹ * ((primorialLt ((q : ℝ) + 1) : ℕ) : ℝ) ^ Fintype.card ι := by
    have h0 := hcd 1 0
    rw [h1] at h0
    simp only [one_mul, Nat.cast_one, one_dvd, implies_true, ↓reduceIte] at h0
    rw [h0]
    field_simp
  -- sum over the classes, two ways
  have h2 : ∑ c ∈ grid ι q, classDensity ((q : ℝ) + 1) β q (fun i => (c i : ℤ)) =
      ((genGrid β q).card : ℝ) *
        ((dedekindZeta_residue K)⁻¹ / (phiK (Ideal.span {(q : 𝓞 K)}) : ℝ)) := by
    rw [Finset.sum_congr rfl
      (fun c _ => classDensity_eq_residue ((q : ℝ) + 1) ha β hq hsmall (fun i => (c i : ℤ)))]
    unfold genGrid
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have h3 : ∑ c ∈ grid ι q, classDensity ((q : ℝ) + 1) β q (fun i => (c i : ℤ)) =
      (((q * primorialLt ((q : ℝ) + 1) : ℕ) : ℝ) ^ Fintype.card ι)⁻¹ *
        ((q : ℝ) ^ Fintype.card ι *
          ∑ u ∈ grid ι (primorialLt ((q : ℝ) + 1)),
            cram ((q : ℝ) + 1) β (fun i => (u i : ℤ))) := by
    simp only [hcd q]
    rw [← Finset.mul_sum, Finset.sum_comm,
      ← sum_grid_mul_periodic q (primorialLt ((q : ℝ) + 1)) (primorial_pos _)
        (cram ((q : ℝ) + 1) β) (cram_periodic ((q : ℝ) + 1) β)]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    exact sum_class_ite q hq (fun i => (u i : ℤ)) _
  have h4 : ((genGrid β q).card : ℝ) *
      ((dedekindZeta_residue K)⁻¹ / (phiK (Ideal.span {(q : 𝓞 K)}) : ℝ)) =
      (dedekindZeta_residue K)⁻¹ := by
    have hres : dedekindZeta_residue K ≠ 0 := (dedekindZeta_residue_pos K).ne'
    rw [← h2, h3, hT]
    push_cast
    rw [mul_pow]
    field_simp
  have h5 : ((genGrid β q).card : ℝ) = (phiK (Ideal.span {(q : 𝓞 K)}) : ℝ) := by
    have h6 : ((genGrid β q).card : ℝ) * (dedekindZeta_residue K)⁻¹ =
        (phiK (Ideal.span {(q : 𝓞 K)}) : ℝ) * (dedekindZeta_residue K)⁻¹ := by
      have h7 := h4
      rw [← mul_div_assoc, div_eq_iff hφ] at h7
      rw [h7, mul_comm]
    exact mul_right_cancel₀ hρ h6
  exact_mod_cast h5

open Classical in
/-- **The class density, normalised as in `genAvg`**: `res⁻¹ / #genGrid β q` on generator
classes, `0` on the others (every prime factor of `q` being `< Q`). -/
theorem classDensity_eq_genGrid (Q : ℝ) {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a)
    {q : ℕ} (hq : 1 ≤ q) (hsmall : ∀ p : ℕ, p.Prime → p ∣ q → (p : ℝ) < Q) (c : ι → ℤ) :
    classDensity Q β q c =
      if Ideal.span {pt β c} ⊔ Ideal.span {(q : 𝓞 K)} * a = a then
        (dedekindZeta_residue K)⁻¹ / ((genGrid β q).card : ℝ)
      else 0 := by
  rw [classDensity_eq_residue Q ha β hq hsmall c, card_genGrid ha β hq]

open Classical in
/-- **The main term of `BoxPNTError`, normalised as in `genAvg`.** -/
theorem mainTerm_eq_genGrid (Q : ℝ) {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a)
    {q : ℕ} (hq : 1 ≤ q) (hsmall : ∀ p : ℕ, p.Prime → p ∣ q → (p : ℝ) < Q)
    (S : Set (ι → ℝ)) (c : ι → ℤ) :
    mainTerm Q β S q c =
      (MeasureTheory.volume S).toReal *
        (if Ideal.span {pt β c} ⊔ Ideal.span {(q : 𝓞 K)} * a = a then
          (dedekindZeta_residue K)⁻¹ / ((genGrid β q).card : ℝ)
        else 0) := by
  unfold mainTerm
  rw [classDensity_eq_genGrid Q ha β hq hsmall c]

end ManinKP.Kai
