module

public import Mathproof.Manin72Full.Kai.MinorTypeIPerIdeal

@[expose] public section

/-! # K3: the rational approximant attached to a "bad" sub-ideal

Unconditional. Setting of `MinorTypeIPerIdeal`: `b ≤ a`, bases `β` of `a`, `γ` of `b`, and a positive
integer `D` with `D·a ⊆ b` (for `b = 𝔡a` take `D = N𝔡`).

Given integers `k_j` (the nearest integers to the dual phases `θ'_j`), put
`U i = γ`-coordinates of `D·β_i` and `ξ_i = (Σ_j U_{ij} k_j)/D ∈ ℚ`. Then

* `approx_dot_int`: `⟨ξ, v⟩ ∈ ℤ` for every `v` with `pt β v ∈ b` (so `ξ` is in the dual of `b`);
* `theta_sub_approx`: `θ_i − ξ_i = (Σ_j U_{ij} (θ'_j − k_j))/D`.

With `abs_coord_le_of_nlc` (`|U_{ij}| ≤ CK CK' D^{1−1/n}`) this gives
`|θ_i − ξ_i| ≤ n CK CK' D^{−1/n} max_j |θ'_j − k_j|`.
-/

namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField Module Finset

variable {K : Type*} [Field K] [NumberField K] {ι ι' : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype ι'] [DecidableEq ι']

section Approx

variable {a b : Ideal (𝓞 K)} (hba : b ≤ a) (β : Basis ι ℤ a) (γ : Basis ι' ℤ b)

/-- `toBeta` as a `ℤ`-linear map. -/
noncomputable def toBetaL : (ι' → ℤ) →ₗ[ℤ] (ι → ℤ) :=
  β.equivFun.toLinearMap ∘ₗ inclZ hba ∘ₗ γ.equivFun.symm.toLinearMap

lemma toBetaL_apply (u : ι' → ℤ) : toBetaL hba β γ u = toBeta hba β γ u := rfl

lemma toBeta_injective : Function.Injective (toBeta hba β γ) := by
  intro u w h
  unfold toBeta at h
  have h1 := β.equivFun.injective h
  have h2 : (γ.equivFun.symm u : b) = γ.equivFun.symm w := by
    apply Subtype.ext
    have := congrArg (fun z : a => (z : 𝓞 K)) h1
    simpa [coe_inclZ] using this
  exact γ.equivFun.symm.injective h2

lemma toBeta_gcoord (v : ι → ℤ) (h : pt β v ∈ b) :
    toBeta hba β γ (γ.equivFun ⟨pt β v, h⟩) = v := by
  unfold toBeta
  rw [LinearEquiv.symm_apply_apply]
  have : inclZ hba ⟨pt β v, h⟩ = β.equivFun.symm v := Subtype.ext rfl
  rw [this, LinearEquiv.apply_symm_apply]

variable (D : ℕ) (hD : ∀ i, pt β (Pi.single i (D : ℤ)) ∈ b)

/-- `γ`-coordinates of `D · β_i`. -/
noncomputable def Ucoord (i : ι) : ι' → ℤ := γ.equivFun ⟨pt β (Pi.single i (D : ℤ)), hD i⟩

/-- The rational approximant. -/
noncomputable def approx (k : ι' → ℤ) (i : ι) : ℚ :=
  (∑ j, (Ucoord β γ D hD i j : ℚ) * k j) / D

include hba in
lemma sum_smul_Ucoord (v : ι → ℤ) (h : pt β v ∈ b) :
    ∑ i, v i • Ucoord β γ D hD i = (D : ℤ) • γ.equivFun ⟨pt β v, h⟩ := by
  apply toBeta_injective hba β γ
  rw [← toBetaL_apply, ← toBetaL_apply, map_sum, map_zsmul, toBetaL_apply, toBeta_gcoord]
  simp_rw [map_zsmul, toBetaL_apply, Ucoord, toBeta_gcoord]
  funext i
  simp [Finset.sum_apply, Pi.single_apply, mul_comm]

include hba in
theorem approx_dot_int (hD0 : D ≠ 0) (k : ι' → ℤ) (v : ι → ℤ) (h : pt β v ∈ b) :
    ∑ i, approx β γ D hD k i * (v i : ℚ) = ((∑ j, k j * γ.equivFun ⟨pt β v, h⟩ j : ℤ) : ℚ) := by
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD0
  have key := congrArg (fun w : ι' → ℤ => ∑ j, k j * w j) (sum_smul_Ucoord hba β γ D hD v h)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at key
  have key' : ((∑ j, k j * ∑ i, v i * Ucoord β γ D hD i j : ℤ) : ℚ) =
      ((∑ j, k j * ((D : ℤ) * γ.equivFun ⟨pt β v, h⟩ j) : ℤ) : ℚ) := by
    exact_mod_cast key
  push_cast at key' ⊢
  unfold approx
  rw [eq_comm, ← mul_right_inj' hD']
  calc (D : ℚ) * ∑ j, (k j : ℚ) * (γ.equivFun ⟨pt β v, h⟩ j : ℚ)
      = ∑ j, (k j : ℚ) * ((D : ℚ) * (γ.equivFun ⟨pt β v, h⟩ j : ℚ)) := by
        rw [Finset.mul_sum]; refine sum_congr rfl fun j _ => by ring
    _ = ∑ j, (k j : ℚ) * ∑ i, (v i : ℚ) * (Ucoord β γ D hD i j : ℚ) := key'.symm
    _ = (D : ℚ) * ∑ i, (∑ j, (Ucoord β γ D hD i j : ℚ) * (k j : ℚ)) / D * (v i : ℚ) := by
        simp_rw [Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        field_simp

theorem theta_sub_approx (hD0 : D ≠ 0) (θ : ι → ℝ) (k : ι' → ℤ) (i : ι) :
    θ i - (approx β γ D hD k i : ℝ) =
      (∑ j, (Ucoord β γ D hD i j : ℝ) * (dualPhase hba β γ θ j - k j)) / D := by
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD0
  have hdot := dot_toBeta hba β γ θ (Ucoord β γ D hD i)
  rw [Ucoord, toBeta_gcoord] at hdot
  have hlhs : dot θ (Pi.single i (D : ℤ)) = θ i * D := by
    unfold dot
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)]
    simp
  rw [hlhs] at hdot
  unfold ph at hdot
  unfold approx
  push_cast
  rw [eq_div_iff hD', sub_mul, div_mul_cancel₀ _ hD', hdot]
  simp only [Ucoord]
  rw [← Finset.sum_sub_distrib]
  refine sum_congr rfl fun j _ => by ring

end Approx

end ManinKP.Kai
