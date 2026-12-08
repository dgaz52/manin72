module

public import Mathproof.Manin72Full.Kai.MinorDualApprox
public import Mathproof.Manin72Full.Kai.MinorTvec
public import Mathproof.Manin72Full.Kai.MinorIdealCount

@[expose] public section

/-! # K3: good and bad ideals in the Type I count

Unconditional. Fix `b = 𝔡a` with bases `β` (of `a`) and `γ` (of `𝔡a`), and a coordinate radius `R`.

* `sublattice_le_trivial`: `|S_𝔡| ≤ (2R+1)^n`.
* `sublattice_le_good`: if some dual phase has `‖θ'_j‖·(2R+1) > L`, then `|S_𝔡| ≤ (2R+1)^n / L`.
* `bad_approx`: if every `‖θ'_j‖ ≤ ε`, there is `x ∈ ℚ^ι` pairing integrally with `𝔡a` and with
  `|θ_i − x_i| ≤ n' · CK CK' N𝔡 (Na)^{1/n}/(N(𝔡a))^{1/n} · ε / N𝔡`.
-/

namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField Module Finset

variable {K : Type*} [Field K] [NumberField K] {ι ι' : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype ι'] [DecidableEq ι']

lemma pt_single {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (i : ι) (c : ℤ) :
    pt β (Pi.single i c) = c • ((β i : a) : 𝓞 K) := by
  unfold pt
  rw [Basis.equivFun_symm_apply, Finset.sum_eq_single i
    (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)]
  simp

lemma pt_single_mem {d a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (i : ι) :
    pt β (Pi.single i ((Ideal.absNorm d : ℕ) : ℤ)) ∈ d * a := by
  rw [pt_single]
  have : (((Ideal.absNorm d : ℕ) : ℤ) • ((β i : a) : 𝓞 K)) =
      ((Ideal.absNorm d : ℕ) : 𝓞 K) * ((β i : a) : 𝓞 K) := by
    rw [zsmul_eq_mul]; push_cast; ring
  rw [this]
  exact Ideal.mul_mem_mul (Ideal.absNorm_mem d) (β i).2

section Bounds

variable {a b : Ideal (𝓞 K)} (hba : b ≤ a) (β : Basis ι ℤ a) (γ : Basis ι' ℤ b)

include hba in
open Classical in
theorem sublattice_le_trivial [Nonempty ι'] {S : Set (ι → ℝ)} (hS : Convex ℝ S) (N : ℝ) (R : ℤ)
    (hR : 0 ≤ R)
    (hRbound : ∀ v ∈ boxPts N S 1 0, ∀ h : pt β v ∈ b, ∀ j, |γ.equivFun ⟨pt β v, h⟩ j| ≤ R)
    (θ : ι → ℝ) :
    ‖∑ v ∈ (boxPts N S 1 0).filter (fun v => pt β v ∈ b), eC (dot θ v)‖ ≤
      (2 * (R : ℝ) + 1) ^ Fintype.card ι' := by
  have hR' : (0 : ℝ) ≤ R := by exact_mod_cast hR
  refine (norm_sum_sublattice_le hba β γ hS N R hR hRbound θ (Classical.arbitrary ι')).trans ?_
  have hc : 1 ≤ Fintype.card ι' := Fintype.card_pos
  calc (2 * (R : ℝ) + 1) ^ (Fintype.card ι' - 1) * cap (2 * R + 1) _
      ≤ (2 * (R : ℝ) + 1) ^ (Fintype.card ι' - 1) * (2 * R + 1) := by
        gcongr; exact cap_le _ _
    _ = (2 * (R : ℝ) + 1) ^ Fintype.card ι' := by
        rw [← pow_succ, Nat.sub_add_cancel hc]

open Classical in
theorem sublattice_le_good [Nonempty ι'] {S : Set (ι → ℝ)} (hS : Convex ℝ S) (N : ℝ) (R : ℤ)
    (hR : 0 ≤ R)
    (hRbound : ∀ v ∈ boxPts N S 1 0, ∀ h : pt β v ∈ b, ∀ j, |γ.equivFun ⟨pt β v, h⟩ j| ≤ R)
    (θ : ι → ℝ) (L : ℝ) (hL : 0 < L) (j : ι')
    (hj : L < distZ (dualPhase hba β γ θ j) * (2 * R + 1)) :
    ‖∑ v ∈ (boxPts N S 1 0).filter (fun v => pt β v ∈ b), eC (dot θ v)‖ ≤
      (2 * (R : ℝ) + 1) ^ Fintype.card ι' / L := by
  have hR' : (0 : ℝ) ≤ R := by exact_mod_cast hR
  have hT : (0 : ℝ) < 2 * R + 1 := by linarith
  have hd : 0 < distZ (dualPhase hba β γ θ j) := by
    by_contra h; push_neg at h
    have := mul_le_mul_of_nonneg_right h hT.le
    linarith [distZ_nonneg (dualPhase hba β γ θ j)]
  refine (norm_sum_sublattice_le hba β γ hS N R hR hRbound θ j).trans ?_
  have hc : 1 ≤ Fintype.card ι' := Fintype.card_pos
  have hcap := cap_le_inv (2 * R + 1) _ hd
  have h2 : 1 / (2 * distZ (dualPhase hba β γ θ j)) ≤ (2 * (R : ℝ) + 1) / L := by
    rw [div_le_div_iff₀ (by positivity) hL]
    nlinarith
  calc (2 * (R : ℝ) + 1) ^ (Fintype.card ι' - 1) * cap (2 * R + 1) _
      ≤ (2 * (R : ℝ) + 1) ^ (Fintype.card ι' - 1) * ((2 * R + 1) / L) := by
        gcongr; exact hcap.trans h2
    _ = (2 * (R : ℝ) + 1) ^ Fintype.card ι' / L := by
        rw [mul_div_assoc', ← pow_succ, Nat.sub_add_cancel hc]

end Bounds

/-- **The approximant of a bad ideal.** -/
theorem bad_approx {a d : Ideal (𝓞 K)} (ha : a ≠ ⊥) (hd : d ≠ ⊥) (β : Basis ι ℤ a)
    (γ : Basis ι' ℤ (d * a : Ideal (𝓞 K))) {CK CK' : ℝ} (hCK : 0 ≤ CK) (hCK' : 0 < CK')
    (hβ : NormLengthCompatible CK β) (hγ : NormLengthCompatible CK' γ) (θ : ι → ℝ) (ε : ℝ)
    (hbad : ∀ j, distZ (dualPhase (Ideal.mul_le_right (I := d) (J := a)) β γ θ j) ≤ ε) :
    ∃ x : ι → ℚ, (∀ v : ι → ℤ, pt β v ∈ d * a → ∃ z : ℤ, ∑ i, x i * (v i : ℚ) = z) ∧
      ∀ i, |θ i - (x i : ℝ)| ≤ Fintype.card ι' * (CK * CK' * (Ideal.absNorm d : ℝ) *
        ((Ideal.absNorm a : ℝ) ^ ((1 : ℝ) / finrank ℚ K) /
          (Ideal.absNorm (d * a) : ℝ) ^ ((1 : ℝ) / finrank ℚ K))) * ε / Ideal.absNorm d := by
  set hba : d * a ≤ a := Ideal.mul_le_right (I := d) (J := a)
  set D : ℕ := Ideal.absNorm d
  have hD : ∀ i, pt β (Pi.single i (D : ℤ)) ∈ d * a := fun i => pt_single_mem β i
  have hD0 : D ≠ 0 := by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact hd
  have hDpos : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero hD0
  set k : ι' → ℤ := fun j => round (dualPhase hba β γ θ j)
  refine ⟨approx β γ D hD k, fun v hv => ⟨_, approx_dot_int hba β γ D hD hD0 k v hv⟩,
    fun i => ?_⟩
  rw [theta_sub_approx hba β γ D hD hD0 θ k i, abs_div, abs_of_pos hDpos]
  gcongr
  set M := CK * CK' * (D : ℝ) * ((Ideal.absNorm a : ℝ) ^ ((1 : ℝ) / finrank ℚ K) /
    (Ideal.absNorm (d * a) : ℝ) ^ ((1 : ℝ) / finrank ℚ K))
  have hU : ∀ j, |(Ucoord β γ D hD i j : ℝ)| ≤ M := by
    intro j
    have hv : ∀ i', |(Pi.single i (D : ℤ) : ι → ℤ) i'| ≤ ⌊(D : ℝ)⌋ := by
      intro i'
      rw [Int.floor_natCast]
      by_cases h : i' = i
      · subst h; simp
      · simp [Pi.single_apply, h]
    have h := abs_coord_le_of_nlc β γ hCK hCK' hβ hγ (mul_ne_zero hd ha) (D : ℝ)
      (Nat.cast_nonneg _) (Pi.single i (D : ℤ)) hv (hD i) j
    rw [Int.floor_natCast] at h
    exact h
  calc |∑ j, (Ucoord β γ D hD i j : ℝ) * (dualPhase hba β γ θ j - k j)|
      ≤ ∑ j, |(Ucoord β γ D hD i j : ℝ) * (dualPhase hba β γ θ j - k j)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : ι', M * ε := by
        refine sum_le_sum fun j _ => ?_
        rw [abs_mul]
        have h2 : |dualPhase hba β γ θ j - (k j : ℝ)| ≤ ε := hbad j
        have hM : 0 ≤ M := (abs_nonneg _).trans (hU j)
        exact mul_le_mul (hU j) h2 (abs_nonneg _) hM
    _ = Fintype.card ι' * M * ε := by
        rw [sum_const, card_univ, nsmul_eq_mul]; ring

end ManinKP.Kai
