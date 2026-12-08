module

public import Mathproof.Manin72Full.Kai.BoxFourierAvg

@[expose] public section

/-! # KaiCor92U2 campaign, lane F6 (box PNT step 5): the residue factor of F5's main term

F5's detector main term is `Σ_T c_T · heckeMain β q (unitAvg β R Φ T) T X` with
`Φ = 1_{c mod q}` (`classInd q c`). Its residue factor is `genAvg β q (unitAvg β R Φ T)`.
This file evaluates it exactly:

* `dvd_coords_iff`: `q ∣ v` coordinatewise iff `pt β v ∈ (q) a`.
* `classInd_resPart`: `resPart β (classInd q c) x = [x − pt β c ∈ (q) a]` for `x ∈ a`.
* `sum_genGrid_classInd`: for every unit `η`,
  `Σ_{u ∈ genGrid} 1[η · pt u ≡ c mod (q) a] = [c generates a/qa]`
  (multiplication by `η` permutes `a/qa` and preserves generators).
* `genAvg_unitAvg_classInd`:
  `genAvg β q (unitAvg β R (classInd q c) T) = (Σ_{η ∈ R} λ_T(η)) · [c gen] / #genGrid β q`.

With `card_genGrid` (`#genGrid = φ_K(q)`) and `mainTerm_eq_genGrid` (module `BoxMainGen`), the
`T = 0` term of F5's main term carries exactly the residue factor `#R · [c gen] / φ_K(q)` of
K4's `mainTerm`.

IMPORT NOTE. This module is on the K4/F5 chain (`U2Fourier → BoxDetectChar → BoxFourierAvg`) and
cannot import `BoxMainGen`, which is on the Cramér chain (`CramerBasic → CramerDensityLattice`):
both chains declare `ManinKP.Kai.ptHom`, `ptHom_apply` and `pt_mem`. The few coordinate lemmas
needed are therefore restated here under `ManinKP.Kai.BoxMain`.
-/

namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField Module Finset

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma BoxMain.pt_zero {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) : pt β 0 = 0 := by
  unfold pt; rw [map_zero]; rfl

lemma BoxMain.pt_sub {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (v w : ι → ℤ) :
    pt β (v - w) = pt β v - pt β w := by
  unfold pt; rw [map_sub]; rfl

lemma BoxMain.pt_zsmul {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (m : ℤ) (w : ι → ℤ) :
    pt β (m • w) = (m : 𝓞 K) * pt β w := by
  have h := BoxFourier.pt_add_zsmul β 0 w m
  rw [zero_add] at h
  rw [h, BoxMain.pt_zero, zero_add, zsmul_eq_mul]

lemma BoxMain.pt_injective {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) : Function.Injective (pt β) :=
  fun _ _ h => β.equivFun.symm.injective (Subtype.ext h)

lemma BoxMain.exists_pt_eq {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) {z : 𝓞 K} (hz : z ∈ a) :
    ∃ w : ι → ℤ, pt β w = z :=
  ⟨fun i => β.repr ⟨z, hz⟩ i, BoxFourier.pt_repr β hz⟩

lemma BoxMain.exists_smul_of_mem_span_mul {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) {x : 𝓞 K}
    (hx : x ∈ Ideal.span {(q : 𝓞 K)} * a) : ∃ w : ι → ℤ, x = pt β ((q : ℤ) • w) := by
  obtain ⟨z, hz, rfl⟩ := Ideal.mem_span_singleton_mul.1 hx
  obtain ⟨w, rfl⟩ := BoxMain.exists_pt_eq β hz
  exact ⟨w, by rw [BoxMain.pt_zsmul, Int.cast_natCast]⟩

lemma BoxMain.pt_smul_mem_span_mul {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) (w : ι → ℤ) :
    pt β ((q : ℤ) • w) ∈ Ideal.span {(q : 𝓞 K)} * a := by
  rw [BoxMain.pt_zsmul, Int.cast_natCast]
  exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (pt_mem β w)

lemma BoxMain.span_add_sup {J : Ideal (𝓞 K)} (x z : 𝓞 K) (hz : z ∈ J) :
    Ideal.span {x + z} ⊔ J = Ideal.span {x} ⊔ J := by
  apply le_antisymm
  · refine sup_le ?_ le_sup_right
    rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self x))
      (Ideal.mem_sup_right hz)
  · refine sup_le ?_ le_sup_right
    rw [Ideal.span_singleton_le_iff_mem]
    have h := Ideal.sub_mem (Ideal.span {x + z} ⊔ J)
      (Ideal.mem_sup_left (Ideal.mem_span_singleton_self (x + z)))
      (Ideal.mem_sup_right hz : z ∈ Ideal.span {x + z} ⊔ J)
    simpa using h

/-- Indicator of the coordinate class `c mod q`. -/
noncomputable def classInd (q : ℕ) (c : ι → ℤ) : (ι → ℤ) → ℂ :=
  fun v => if ∀ i, (q : ℤ) ∣ v i - c i then 1 else 0

/-- `q ∣ v` coordinatewise iff `pt β v ∈ (q) a`. -/
lemma dvd_coords_iff {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) (v : ι → ℤ) :
    (∀ i, (q : ℤ) ∣ v i) ↔ pt β v ∈ Ideal.span {(q : 𝓞 K)} * a := by
  constructor
  · intro h
    choose w hw using h
    have e : v = (q : ℤ) • w := by
      funext i
      rw [Pi.smul_apply, smul_eq_mul]
      exact hw i
    rw [e]
    exact BoxMain.pt_smul_mem_span_mul β q w
  · intro h i
    obtain ⟨w, hw⟩ := BoxMain.exists_smul_of_mem_span_mul β q h
    have e : v = (q : ℤ) • w := BoxMain.pt_injective β hw
    rw [e, Pi.smul_apply, smul_eq_mul]
    exact dvd_mul_right _ _

open Classical in
/-- `resPart` of a class indicator: `[x ≡ pt β c mod (q) a]`. -/
lemma classInd_resPart {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) (c : ι → ℤ) {x : 𝓞 K}
    (hx : x ∈ a) :
    resPart β (classInd q c) x =
      if x - pt β c ∈ Ideal.span {(q : 𝓞 K)} * a then 1 else 0 := by
  rw [BoxFourier.resPart_of_mem β _ hx]
  have h := dvd_coords_iff β q ((fun i => β.repr ⟨x, hx⟩ i) - c)
  rw [BoxMain.pt_sub, BoxFourier.pt_repr β hx] at h
  unfold classInd
  exact if_congr h rfl rfl

open Classical in
lemma mem_genGrid {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) (u : ι → ℕ) :
    u ∈ genGrid β q ↔ u ∈ grid ι q ∧
      Ideal.span {pt β (fun i => (u i : ℤ))} ⊔ Ideal.span {(q : 𝓞 K)} * a = a := by
  unfold genGrid
  rw [Finset.mem_filter]

open Classical in
/-- **Unit multiples of generators hit each generator class exactly once.** For a unit `η`,
`Σ_{u ∈ genGrid} 1[η · pt u ≡ pt c mod (q) a] = [c generates a/qa]`. -/
theorem sum_genGrid_classInd {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) {q : ℕ} (hq : 1 ≤ q)
    (c : ι → ℤ) (η : (𝓞 K)ˣ) :
    ∑ u ∈ genGrid β q, resPart β (classInd q c) ((η : 𝓞 K) * pt β (fun i => (u i : ℤ))) =
      if Ideal.span {pt β c} ⊔ Ideal.span {(q : 𝓞 K)} * a = a then 1 else 0 := by
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  have hmem : ∀ v : ι → ℤ, (η : 𝓞 K) * pt β v ∈ a := fun v => a.mul_mem_left _ (pt_mem β v)
  rw [Finset.sum_congr rfl
    (fun u _ => classInd_resPart β q c (hmem (fun i => (u i : ℤ))))]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  -- the unique point of the grid in the class of `η⁻¹ · pt c`
  obtain ⟨w, hw⟩ := BoxMain.exists_pt_eq β (a.mul_mem_left (((η⁻¹ : (𝓞 K)ˣ)) : 𝓞 K) (pt_mem β c))
  have hr : ∀ i, (((w i % q).toNat : ℕ) : ℤ) = w i % q := fun i =>
    Int.toNat_of_nonneg (Int.emod_nonneg _ hq'.ne')
  have hu0g : (fun i => (w i % q).toNat) ∈ grid ι q := by
    rw [grid, Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range, ← Nat.cast_lt (α := ℤ), hr i]
    exact Int.emod_lt_of_pos _ hq'
  have hu0 : (η : 𝓞 K) * pt β (fun i => (((w i % q).toNat : ℕ) : ℤ)) - pt β c ∈
      Ideal.span {(q : 𝓞 K)} * a := by
    have h1 : pt β ((fun i => (((w i % q).toNat : ℕ) : ℤ)) - w) ∈
        Ideal.span {(q : 𝓞 K)} * a := by
      refine (dvd_coords_iff β q _).1 fun i => ?_
      show (q : ℤ) ∣ (((w i % q).toNat : ℕ) : ℤ) - w i
      rw [hr i]
      exact (Int.mod_modEq (w i) q).symm.dvd
    have h2 : (η : 𝓞 K) * pt β (fun i => (((w i % q).toNat : ℕ) : ℤ)) - pt β c =
        (η : 𝓞 K) * pt β ((fun i => (((w i % q).toNat : ℕ) : ℤ)) - w) := by
      rw [BoxMain.pt_sub, hw, mul_sub, Units.mul_inv_cancel_left]
    rw [h2]
    exact Ideal.mul_mem_left _ _ h1
  have huniq : ∀ u ∈ grid ι q, (η : 𝓞 K) * pt β (fun i => (u i : ℤ)) - pt β c ∈
      Ideal.span {(q : 𝓞 K)} * a → u = fun i => (w i % q).toNat := by
    intro u hu hcond
    have h3 : (η : 𝓞 K) * pt β ((fun i => (u i : ℤ)) -
        (fun i => (((w i % q).toNat : ℕ) : ℤ))) ∈ Ideal.span {(q : 𝓞 K)} * a := by
      have h := Ideal.sub_mem _ hcond hu0
      have e : (η : 𝓞 K) * pt β (fun i => (u i : ℤ)) - pt β c -
          ((η : 𝓞 K) * pt β (fun i => (((w i % q).toNat : ℕ) : ℤ)) - pt β c) =
          (η : 𝓞 K) * pt β ((fun i => (u i : ℤ)) -
            (fun i => (((w i % q).toNat : ℕ) : ℤ))) := by
        rw [BoxMain.pt_sub]; ring
      rwa [e] at h
    have h4 : pt β ((fun i => (u i : ℤ)) - (fun i => (((w i % q).toNat : ℕ) : ℤ))) ∈
        Ideal.span {(q : 𝓞 K)} * a := by
      have h := Ideal.mul_mem_left _ (((η⁻¹ : (𝓞 K)ˣ)) : 𝓞 K) h3
      rwa [Units.inv_mul_cancel_left] at h
    have h5 := (dvd_coords_iff β q _).2 h4
    funext i
    have h6 : (q : ℤ) ∣ (u i : ℤ) - (((w i % q).toNat : ℕ) : ℤ) := h5 i
    have hui : u i < q := by
      rw [grid, Fintype.mem_piFinset] at hu
      exact Finset.mem_range.1 (hu i)
    have hu0i : (w i % q).toNat < q := by
      rw [grid, Fintype.mem_piFinset] at hu0g
      exact Finset.mem_range.1 (hu0g i)
    have h7 : (u i : ℤ) - (((w i % q).toNat : ℕ) : ℤ) = 0 :=
      Int.eq_zero_of_abs_lt_dvd h6 (by rw [abs_lt]; constructor <;> omega)
    omega
  have hgen : ∀ u : ι → ℕ, (η : 𝓞 K) * pt β (fun i => (u i : ℤ)) - pt β c ∈
      Ideal.span {(q : 𝓞 K)} * a →
      (Ideal.span {pt β (fun i => (u i : ℤ))} ⊔ Ideal.span {(q : 𝓞 K)} * a = a ↔
        Ideal.span {pt β c} ⊔ Ideal.span {(q : 𝓞 K)} * a = a) := by
    intro u hcond
    have e1 : Ideal.span {pt β c} ⊔ Ideal.span {(q : 𝓞 K)} * a =
        Ideal.span {(η : 𝓞 K) * pt β (fun i => (u i : ℤ))} ⊔ Ideal.span {(q : 𝓞 K)} * a := by
      have h := BoxMain.span_add_sup (pt β c) ((η : 𝓞 K) * pt β (fun i => (u i : ℤ)) - pt β c) hcond
      rw [add_sub_cancel] at h
      exact h.symm
    rw [e1, Ideal.span_singleton_mul_left_unit η.isUnit]
  split_ifs with hc
  · have hF : (genGrid β q).filter (fun u => (η : 𝓞 K) * pt β (fun i => (u i : ℤ)) - pt β c ∈
        Ideal.span {(q : 𝓞 K)} * a) = {fun i => (w i % q).toNat} := by
      ext u
      rw [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hg, hcond⟩
        exact huniq u ((mem_genGrid β q u).1 hg).1 hcond
      · intro hu
        subst hu
        exact ⟨(mem_genGrid β q _).2 ⟨hu0g, (hgen _ hu0).2 hc⟩, hu0⟩
    rw [hF, Finset.card_singleton, Nat.cast_one]
  · have hF : (genGrid β q).filter (fun u => (η : 𝓞 K) * pt β (fun i => (u i : ℤ)) - pt β c ∈
        Ideal.span {(q : 𝓞 K)} * a) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro u hu hcond
      exact hc ((hgen u hcond).1 ((mem_genGrid β q u).1 hu).2)
    rw [hF, Finset.card_empty, Nat.cast_zero]

open Classical in
/-- **The residue factor of F5's main term.** For `Φ = 1_{c mod q}` and any finite set of units
`R`, `genAvg β q (unitAvg β R Φ T) = (Σ_{η ∈ R} λ_T(η)) · [c generates a/qa] / #genGrid β q`. -/
theorem genAvg_unitAvg_classInd {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) {q : ℕ} (hq : 1 ≤ q)
    (c : ι → ℤ) (R : Finset (𝓞 K)ˣ) (T : InfType K) :
    genAvg β q (unitAvg β R (classInd q c) T) =
      (∑ η ∈ R, T.eval ((η : 𝓞 K) : K)) *
        (if Ideal.span {pt β c} ⊔ Ideal.span {(q : 𝓞 K)} * a = a then 1 else 0) /
        ((genGrid β q).card : ℂ) := by
  show (∑ u ∈ genGrid β q, ∑ η ∈ R, T.eval ((η : 𝓞 K) : K) *
      resPart β (classInd q c) ((η : 𝓞 K) * pt β (fun i => (u i : ℤ)))) /
      ((genGrid β q).card : ℂ) = _
  rw [Finset.sum_comm]
  congr 1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [← Finset.mul_sum, sum_genGrid_classInd β hq c η]

end ManinKP.Kai
