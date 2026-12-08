module

public import Mathproof.Manin72Full.Kai.GrossenLGauss
public import Mathproof.Manin72Full.Kai.GrossenLGaussApprox

import all PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.HeckeLatticeWeight
public import Mathlib.NumberTheory.MulChar.Lemmas
@[expose] public section

/-!
# Grössencharacter functional equation, step 5: primitivity and `|g|² = N𝔣`  (lane F15)

The finite part `heckeFiniteMulChar χ` of a Hecke character is primitive modulo its finite
conductor `𝔣`: for every proper divisor `𝔣'` of `𝔣` there is `s ≡ 1 mod 𝔣'`, prime to `𝔣`, with
`χ_f(s) ≠ 1` (`exists_finiteCondWeightRing_ne_one`).  Hence

* `gaussSum_heckeFiniteMulChar_eq_zero_of_not_isPrimitive`: the Gauss sum vanishes against
  imprimitive additive characters;
* `norm_gaussSum_heckeFiniteMulChar_sq`: `‖g‖² = N𝔣` against primitive ones.

No unitarity of `χ` is used.  The three Gauss-sum proofs are PaperLib's
(google-deepmind/formal-papers @73c76b4, `HeckeAnalytic/GaussSum.lean`,
`gaussSum_finiteMulChar_eq_zero_of_not_isPrimitive`, `gaussSum_finiteMulChar_mulShift`,
`gaussSum_finiteMulChar_mul_inv`, `norm_gaussSum_finiteMulChar_sq`, stated there for primitive ray
class characters) with the finite part of a ray class character replaced by `heckeFiniteMulChar χ`.
The local-to-global step of `exists_finiteCondWeightRing_ne_one` follows PaperLib's
`sum_finiteCondLatticeWeight_eq_zero_of_finiteConductor_ne_top`.
-/

open Complex IsDedekindDomain NumberField NumberField.InfinitePlace
  NumberField.InfinitePlace.Completion NumberField.mixedEmbedding
  NumberField.Units Set Submodule
  TauCeti TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
  TauCeti.NumberField.mixedEmbedding TauCeti.LFunctions Topology
open scoped BigOperators ComplexConjugate NumberField nonZeroDivisors

namespace ManinKP.Kai

noncomputable section

attribute [local instance] Classical.propDecidable

variable {K : Type*} [Field K] [NumberField K]

/-- Ideal-theoretic set-up for `exists_finiteCondWeightRing_ne_one`: a prime `v₀` of the conductor
`𝔣 = v₀ ^ e * 𝔤` at which the proper divisor `𝔣'` loses at least one power. -/
theorem exists_conductor_split (χ : HeckeCharacter K) {𝔣' : Ideal (𝓞 K)}
    (hdvd : 𝔣' ∣ χ.finiteConductor) (hne : 𝔣' ≠ χ.finiteConductor) :
    ∃ (v₀ : HeightOneSpectrum (𝓞 K)) (𝔤 𝔠' : Ideal (𝓞 K)),
      v₀ ∈ (finiteConductorModulus χ).support ∧ 0 < χ.conductorExponent v₀ ∧
      v₀.asIdeal ^ χ.conductorExponent v₀ ⊔ 𝔤 = ⊤ ∧
      v₀.asIdeal ^ (χ.conductorExponent v₀ - 1) * 𝔤 = 𝔣' * 𝔠' ∧
      ∀ v ∈ (finiteConductorModulus χ).support, v ≠ v₀ →
        v.asIdeal ^ χ.conductorExponent v ∣ 𝔤 := by
  obtain ⟨𝔠, h𝔠⟩ := hdvd
  have h𝔠_top : 𝔠 ≠ ⊤ := fun h ↦ hne (by rw [h𝔠, h, Ideal.mul_top])
  obtain ⟨𝔪, h𝔪_max, h𝔠le⟩ := Ideal.exists_le_maximal 𝔠 h𝔠_top
  have h𝔠_bot : 𝔠 ≠ ⊥ := fun h ↦ χ.finiteConductor_ne_bot (by rw [h𝔠, h, Ideal.mul_bot])
  have h𝔪_bot : 𝔪 ≠ ⊥ := fun hb ↦ h𝔠_bot (le_bot_iff.mp (hb ▸ h𝔠le))
  let v₀ : HeightOneSpectrum (𝓞 K) := ⟨𝔪, h𝔪_max.isPrime, h𝔪_bot⟩
  obtain ⟨𝔠', h𝔠'⟩ : v₀.asIdeal ∣ 𝔠 := Ideal.dvd_iff_le.mpr h𝔠le
  have hv₀_dvd : v₀.asIdeal ∣ χ.finiteConductor :=
    ⟨𝔣' * 𝔠', by rw [h𝔠, h𝔠']; ring⟩
  have hv₀_sup : v₀ ∈ (finiteConductorModulus χ).support :=
    (mem_support_finiteConductorModulus_iff χ v₀).mpr hv₀_dvd
  have he_pos : 0 < χ.conductorExponent v₀ :=
    Nat.pos_of_ne_zero ((HeckeCharacter.dvd_finiteConductor_iff χ v₀).mp hv₀_dvd)
  -- `𝔣 = v₀ ^ e * 𝔤` with `𝔤` prime to `v₀`
  obtain ⟨𝔤, h𝔤⟩ : v₀.asIdeal ^ χ.conductorExponent v₀ ∣ χ.finiteConductor :=
    (HeckeCharacter.pow_dvd_finiteConductor_iff χ v₀ _).mpr le_rfl
  have hnd : ¬ v₀.asIdeal ∣ 𝔤 := by
    rintro ⟨𝔥, h𝔥⟩
    have hpow : v₀.asIdeal ^ (χ.conductorExponent v₀ + 1) ∣ χ.finiteConductor :=
      ⟨𝔥, by rw [h𝔤, h𝔥, pow_succ]; ring⟩
    have := (HeckeCharacter.pow_dvd_finiteConductor_iff χ v₀ _).mp hpow
    omega
  have hsup : v₀.asIdeal ⊔ 𝔤 = ⊤ := by
    by_contra hne'
    have heq : v₀.asIdeal ⊔ 𝔤 = v₀.asIdeal := (v₀.isMaximal.eq_of_le hne' le_sup_left).symm
    exact hnd (Ideal.dvd_iff_le.mpr (le_sup_right.trans heq.le))
  have hcop_v₀ : v₀.asIdeal ^ χ.conductorExponent v₀ ⊔ 𝔤 = ⊤ :=
    Ideal.isCoprime_iff_sup_eq.mp (IsCoprime.pow_left (Ideal.isCoprime_iff_sup_eq.mpr hsup))
  -- `v₀ ^ (e - 1) * 𝔤 = 𝔣' * 𝔠'`
  have hv₀_ne : v₀.asIdeal ≠ 0 := v₀.ne_bot
  have hcancel : v₀.asIdeal ^ (χ.conductorExponent v₀ - 1) * 𝔤 = 𝔣' * 𝔠' := by
    refine mul_left_cancel₀ hv₀_ne ?_
    calc v₀.asIdeal * (v₀.asIdeal ^ (χ.conductorExponent v₀ - 1) * 𝔤)
        = v₀.asIdeal ^ (χ.conductorExponent v₀ - 1 + 1) * 𝔤 := by rw [pow_succ]; ring
      _ = χ.finiteConductor := by rw [Nat.sub_add_cancel he_pos, h𝔤]
      _ = v₀.asIdeal * (𝔣' * 𝔠') := by rw [h𝔠, h𝔠']; ring
  have hpow_dvd : ∀ v ∈ (finiteConductorModulus χ).support, v ≠ v₀ →
      v.asIdeal ^ χ.conductorExponent v ∣ 𝔤 := by
    intro v _ hvne
    have h1 : v.asIdeal ^ χ.conductorExponent v ∣ 𝔤 * v₀.asIdeal ^ χ.conductorExponent v₀ := by
      rw [mul_comm, ← h𝔤]
      exact (HeckeCharacter.pow_dvd_finiteConductor_iff χ v _).mpr le_rfl
    refine IsCoprime.dvd_of_dvd_mul_right ?_ h1
    refine IsCoprime.pow_left (IsCoprime.pow_right (Ideal.isCoprime_iff_sup_eq.mpr ?_))
    by_contra hlt
    have h2 : v.asIdeal ⊔ v₀.asIdeal = v₀.asIdeal :=
      (v₀.isMaximal.eq_of_le hlt le_sup_right).symm
    have h3 : v.asIdeal = v₀.asIdeal :=
      v.isMaximal.eq_of_le v₀.isPrime.ne_top (le_sup_left.trans h2.le)
    exact hvne (HeightOneSpectrum.ext h3)
  exact ⟨v₀, 𝔤, 𝔠', hv₀_sup, he_pos, hcop_v₀, hcancel, hpow_dvd⟩

/-- **Primitivity of the finite part.**  For every proper divisor `𝔣'` of the finite conductor
there is an integer `s ≡ 1 mod 𝔣'`, prime to the conductor, on which the finite part of `χ` is
not `1`. -/
theorem exists_finiteCondWeightRing_ne_one (χ : HeckeCharacter K) {𝔣' : Ideal (𝓞 K)}
    (hdvd : 𝔣' ∣ χ.finiteConductor) (hne : 𝔣' ≠ χ.finiteConductor) :
    ∃ s : 𝓞 K, s - 1 ∈ 𝔣' ∧ (∀ v ∈ (finiteConductorModulus χ).support, s ∉ v.asIdeal) ∧
      finiteCondWeightRing χ s ≠ 1 := by
  obtain ⟨v₀, 𝔤, 𝔠', hv₀_sup, he_pos, hcop_v₀, hcancel, hpow_dvd⟩ :=
    exists_conductor_split χ hdvd hne
  -- the local unit on which `χ_{v₀}` is nontrivial
  have hnot_triv : ¬ ∀ u ∈ TauCeti.unitFiltration (v₀.adicCompletion K)
      (χ.conductorExponent v₀ - 1), χ.finiteComponent v₀ u = 1 := by
    intro hall
    have h0 := (HeckeCharacter.conductorExponent_le_iff χ v₀ _).mpr hall
    omega
  push Not at hnot_triv
  obtain ⟨u₀, hu₀_mem, hu₀_ne⟩ := hnot_triv
  have hu₀_mem0 : u₀ ∈ TauCeti.unitFiltration (v₀.adicCompletion K) 0 :=
    TauCeti.unitFiltration_antitone (Nat.zero_le _) hu₀_mem
  obtain ⟨a₀, ha₀_not, ha₀_approx⟩ :=
    exists_ringOfIntegers_sub_le_of_mem_unitFiltration_zero v₀ hu₀_mem0 he_pos
  have ha₀_one : a₀ - 1 ∈ v₀.asIdeal ^ (χ.conductorExponent v₀ - 1) := by
    rw [← v₀.intValuation_le_pow_iff_mem, ← valued_algebraMap_ringOfIntegers]
    have hsplit : algebraMap (𝓞 K) (v₀.adicCompletion K) (a₀ - 1) =
        (algebraMap (𝓞 K) (v₀.adicCompletion K) a₀ - (u₀ : v₀.adicCompletion K)) +
          ((u₀ : v₀.adicCompletion K) - 1) := by
      rw [map_sub, map_one]; ring
    rw [hsplit]
    refine (Valuation.map_add Valued.v _ _).trans (max_le (ha₀_approx.trans ?_) ?_)
    · exact WithZero.exp_le_exp.mpr (by omega)
    · exact ((HeightOneSpectrum.mem_unitFiltration_adicCompletion_iff v₀).mp hu₀_mem).2
  obtain ⟨c₁, hc₁, c₂, hc₂, hc₁₂⟩ :=
    Submodule.mem_sup.mp (hcop_v₀ ▸ Submodule.mem_top : (1 : 𝓞 K) ∈ _)
  have hx_v₀ : a₀ * c₂ + c₁ - a₀ ∈ v₀.asIdeal ^ χ.conductorExponent v₀ := by
    have heq : a₀ * c₂ + c₁ - a₀ = (1 - a₀) * c₁ := by linear_combination a₀ * hc₁₂
    rw [heq]; exact (v₀.asIdeal ^ χ.conductorExponent v₀).mul_mem_left _ hc₁
  have hx_eq : a₀ * c₂ + c₁ - 1 = (a₀ - 1) * c₂ := by linear_combination hc₁₂
  have hx_other : a₀ * c₂ + c₁ - 1 ∈ 𝔤 := by
    rw [hx_eq]; exact 𝔤.mul_mem_left _ hc₂
  have hx_sub : a₀ * c₂ + c₁ - 1 ∈ 𝔣' := by
    rw [hx_eq]
    have hmem : (a₀ - 1) * c₂ ∈ 𝔣' * 𝔠' := by
      rw [← hcancel]; exact Ideal.mul_mem_mul ha₀_one hc₂
    exact Ideal.mul_le_left hmem
  have hx_cop : ∀ v ∈ (finiteConductorModulus χ).support, a₀ * c₂ + c₁ ∉ v.asIdeal := by
    intro v hv
    rcases eq_or_ne v v₀ with hv0 | hvne
    · rw [hv0]
      intro hxv
      have hpow_le : v₀.asIdeal ^ χ.conductorExponent v₀ ≤ v₀.asIdeal :=
        Ideal.pow_le_self (by omega)
      have ha₀v : a₀ ∈ v₀.asIdeal := by
        have : a₀ = (a₀ * c₂ + c₁) - (a₀ * c₂ + c₁ - a₀) := by ring
        rw [this]; exact v₀.asIdeal.sub_mem hxv (hpow_le hx_v₀)
      exact ha₀_not ha₀v
    · intro hxv
      have hev_pos : 0 < χ.conductorExponent v :=
        Nat.pos_of_ne_zero ((HeckeCharacter.dvd_finiteConductor_iff χ v).mp
          ((mem_support_finiteConductorModulus_iff χ v).mp hv))
      have hx1v : a₀ * c₂ + c₁ - 1 ∈ v.asIdeal :=
        (Ideal.pow_le_self (by omega)) (Ideal.le_of_dvd (hpow_dvd v hv hvne) hx_other)
      have h1v : (1 : 𝓞 K) ∈ v.asIdeal := by
        have : (1 : 𝓞 K) = (a₀ * c₂ + c₁) - (a₀ * c₂ + c₁ - 1) := by ring
        rw [this]; exact v.asIdeal.sub_mem hxv hx1v
      exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1v isUnit_one)
  refine ⟨a₀ * c₂ + c₁, hx_sub, hx_cop, ?_⟩
  have hprod_eq : (∏ v ∈ (finiteConductorModulus χ).support.attach,
      χ.finiteComponent v.1 (Units.mk0 (algebraMap (𝓞 K) (v.1.adicCompletion K) (a₀ * c₂ + c₁))
        (algebraMap_adicCompletion_ne_zero_of_notMem (hx_cop v.1 v.2)))) =
      χ.finiteComponent v₀ u₀ := by
    rw [Finset.prod_eq_single ⟨v₀, hv₀_sup⟩]
    · set ux0 := Units.mk0 (algebraMap (𝓞 K) (v₀.adicCompletion K) (a₀ * c₂ + c₁))
        (algebraMap_adicCompletion_ne_zero_of_notMem (hx_cop v₀ hv₀_sup))
      have hquot : ux0 * u₀⁻¹ ∈
          TauCeti.unitFiltration (v₀.adicCompletion K) (χ.conductorExponent v₀) := by
        rw [HeightOneSpectrum.mem_unitFiltration_adicCompletion_iff]
        have hu1 : Valued.v (u₀ : v₀.adicCompletion K) = 1 :=
          ((HeightOneSpectrum.mem_unitFiltration_adicCompletion_iff v₀).mp hu₀_mem0).1
        have hxv1 : Valued.v (ux0 : v₀.adicCompletion K) = 1 := by
          change Valued.v (algebraMap (𝓞 K) (v₀.adicCompletion K) (a₀ * c₂ + c₁)) = 1
          rw [valued_algebraMap_ringOfIntegers]
          exact le_antisymm (v₀.intValuation_le_one _)
            (not_lt.mp ((v₀.intValuation_lt_one_iff_mem _).not.mpr (hx_cop v₀ hv₀_sup)))
        refine ⟨by simp [hxv1, hu1], ?_⟩
        have hsub : ((ux0 * u₀⁻¹ : (v₀.adicCompletion K)ˣ) : v₀.adicCompletion K) - 1 =
            ((algebraMap (𝓞 K) (v₀.adicCompletion K) (a₀ * c₂ + c₁ - a₀)) +
              (algebraMap (𝓞 K) (v₀.adicCompletion K) a₀ - (u₀ : v₀.adicCompletion K))) /
              (u₀ : v₀.adicCompletion K) := by
          simp only [Units.val_mul, Units.val_inv_eq_inv_val, ux0, Units.val_mk0, map_sub]
          field_simp [u₀.ne_zero]
          ring
        rw [hsub, map_div₀, hu1, div_one]
        have hvxa : Valued.v (algebraMap (𝓞 K) (v₀.adicCompletion K) (a₀ * c₂ + c₁ - a₀)) ≤
            WithZero.exp (-(χ.conductorExponent v₀ : ℤ)) := by
          rw [valued_algebraMap_ringOfIntegers]
          exact (v₀.intValuation_le_pow_iff_mem _ _).mpr hx_v₀
        exact (Valuation.map_add Valued.v _ _).trans (max_le hvxa ha₀_approx)
      have h1 := χ.finiteComponent_eq_one_of_mem_unitFiltration hquot
      rw [map_mul, map_inv] at h1
      exact eq_of_mul_inv_eq_one h1
    · intro ⟨v, hv⟩ _ hne'
      have hvne : v ≠ v₀ := fun h ↦ hne' (Subtype.ext h)
      refine χ.finiteComponent_eq_one_of_mem_unitFiltration ?_
      rw [HeightOneSpectrum.mem_unitFiltration_adicCompletion_iff]
      refine ⟨?_, ?_⟩
      · change Valued.v (algebraMap (𝓞 K) (v.adicCompletion K) (a₀ * c₂ + c₁)) = 1
        rw [valued_algebraMap_ringOfIntegers]
        exact le_antisymm (v.intValuation_le_one _)
          (not_lt.mp ((v.intValuation_lt_one_iff_mem _).not.mpr (hx_cop v hv)))
      · change Valued.v (algebraMap (𝓞 K) (v.adicCompletion K) (a₀ * c₂ + c₁) - 1) ≤ _
        rw [← map_one (algebraMap (𝓞 K) (v.adicCompletion K)), ← map_sub,
          valued_algebraMap_ringOfIntegers]
        exact (v.intValuation_le_pow_iff_mem _ _).mpr
          (Ideal.le_of_dvd (hpow_dvd v hv hvne) hx_other)
    · intro h; exact absurd (Finset.mem_attach _ _) h
  intro hFx
  unfold finiteCondWeightRing at hFx
  rw [dite_eq_left hx_cop, hprod_eq] at hFx
  exact hu₀_ne (inv_eq_one.mp (Units.ext hFx))

/-- **Primitivity vanishing**: the Gauss sum of the finite part of `χ` against an imprimitive
additive character of `𝓞 K ⧸ 𝔣` is zero. -/
theorem gaussSum_heckeFiniteMulChar_eq_zero_of_not_isPrimitive (χ : HeckeCharacter K)
    [Fintype (𝓞 K ⧸ χ.finiteConductor)]
    {ψ : AddChar (𝓞 K ⧸ χ.finiteConductor) ℂ} (hψ : ¬ ψ.IsPrimitive) :
    gaussSum (heckeFiniteMulChar χ) ψ = 0 := by
  simp only [AddChar.IsPrimitive, not_forall, not_ne_iff] at hψ
  obtain ⟨a, ha_ne, hshift⟩ := hψ
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
  have hr_not : r ∉ χ.finiteConductor := fun hr ↦ ha_ne (Ideal.Quotient.eq_zero_iff_mem.mpr hr)
  obtain ⟨𝔣', h𝔣'⟩ : ∃ I : Ideal (𝓞 K), I = χ.finiteConductor ⊔ Ideal.span {r} := ⟨_, rfl⟩
  have hr𝔣' : r ∈ 𝔣' := by
    rw [h𝔣']; exact Submodule.mem_sup_right (Ideal.mem_span_singleton_self r)
  have hdvd : 𝔣' ∣ χ.finiteConductor := Ideal.dvd_iff_le.mpr (by rw [h𝔣']; exact le_sup_left)
  have hne : 𝔣' ≠ χ.finiteConductor := fun heq ↦ hr_not (heq ▸ hr𝔣')
  have hψ_triv : ∀ z ∈ 𝔣', ψ (Ideal.Quotient.mk χ.finiteConductor z) = 1 := by
    intro z hz
    rw [h𝔣'] at hz
    obtain ⟨f, hf, c, hc, rfl⟩ := Submodule.mem_sup.mp hz
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp hc
    rw [map_add, AddChar.map_add_eq_mul, Ideal.Quotient.eq_zero_iff_mem.mpr hf,
      AddChar.map_zero_eq_one, one_mul, map_mul]
    exact DFunLike.congr_fun hshift (Ideal.Quotient.mk χ.finiteConductor s)
  obtain ⟨s, hs_sub, hs_cop, hs_ne⟩ := exists_finiteCondWeightRing_ne_one χ hdvd hne
  obtain ⟨u, hu⟩ := (isUnit_mk_finiteConductor_iff χ s).mpr hs_cop
  have hψ_fix : ψ.mulShift (u : 𝓞 K ⧸ χ.finiteConductor) = ψ := by
    ext x
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [AddChar.mulShift_apply, hu, ← map_mul, show s * t = (s - 1) * t + t by ring,
      map_add, AddChar.map_add_eq_mul, hψ_triv _ (𝔣'.mul_mem_right t hs_sub), one_mul]
  have hmul : heckeFiniteMulChar χ (u : 𝓞 K ⧸ χ.finiteConductor) *
      gaussSum (heckeFiniteMulChar χ) ψ = gaussSum (heckeFiniteMulChar χ) ψ := by
    conv_lhs => rw [← hψ_fix]
    exact gaussSum_mulShift (heckeFiniteMulChar χ) ψ u
  have hne1 : heckeFiniteMulChar χ (u : 𝓞 K ⧸ χ.finiteConductor) ≠ 1 := by
    rw [hu, heckeFiniteMulChar_mk]; exact hs_ne
  exact eq_zero_of_mul_eq_self_left hne1 hmul

/-- **Separability for arbitrary shifts**:
`gaussSum χ_f (ψ.mulShift a) = χ_f⁻¹ a * gaussSum χ_f ψ` for every `a : 𝓞 K ⧸ 𝔣`. -/
theorem gaussSum_heckeFiniteMulChar_mulShift (χ : HeckeCharacter K)
    [Fintype (𝓞 K ⧸ χ.finiteConductor)]
    (ψ : AddChar (𝓞 K ⧸ χ.finiteConductor) ℂ) (a : 𝓞 K ⧸ χ.finiteConductor) :
    gaussSum (heckeFiniteMulChar χ) (ψ.mulShift a) =
      (heckeFiniteMulChar χ)⁻¹ a * gaussSum (heckeFiniteMulChar χ) ψ := by
  by_cases ha : IsUnit a
  · rw [← ha.unit_spec]
    exact gaussSum_mulShift_eq (heckeFiniteMulChar χ) ψ ha.unit
  · rw [MulChar.map_nonunit _ ha, zero_mul]
    exact gaussSum_heckeFiniteMulChar_eq_zero_of_not_isPrimitive χ
      (AddChar.not_isPrimitive_mulShift ψ ha)

/-- **Parseval product identity**: `g(χ_f, ψ) · g(χ_f⁻¹, ψ⁻¹) = N𝔣` for primitive `ψ`. -/
theorem gaussSum_heckeFiniteMulChar_mul_inv (χ : HeckeCharacter K)
    [Fintype (𝓞 K ⧸ χ.finiteConductor)]
    {ψ : AddChar (𝓞 K ⧸ χ.finiteConductor) ℂ} (hψ : ψ.IsPrimitive) :
    gaussSum (heckeFiniteMulChar χ) ψ * gaussSum (heckeFiniteMulChar χ)⁻¹ ψ⁻¹ =
      (Ideal.absNorm χ.finiteConductor : ℂ) := by
  let R := 𝓞 K ⧸ χ.finiteConductor
  let χf := heckeFiniteMulChar χ
  have hstar (a : R) : star (gaussSum χf (ψ.mulShift a)) = gaussSum χf⁻¹ (ψ⁻¹.mulShift a) := by
    rw [star_gaussSum_eq]; congr 1; ext x; simp [AddChar.inv_apply, AddChar.mulShift_apply]
  have hLHS : ∑ a : R, gaussSum χf (ψ.mulShift a) * star (gaussSum χf (ψ.mulShift a)) =
      (Fintype.card Rˣ : ℂ) * (gaussSum χf ψ * gaussSum χf⁻¹ ψ⁻¹) := by
    calc _ = (∑ a : R, χf⁻¹ a * star (χf⁻¹ a)) * (gaussSum χf ψ * star (gaussSum χf ψ)) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [gaussSum_heckeFiniteMulChar_mulShift χ ψ a, star_mul]; ring
      _ = (∑ a : R, (1 : MulChar R ℂ) a) * (gaussSum χf ψ * gaussSum χf⁻¹ ψ⁻¹) := by
            rw [star_gaussSum_eq]; congr 1
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [MulChar.star_apply', inv_inv, ← MulChar.mul_apply, inv_mul_cancel]
      _ = (Fintype.card Rˣ : ℂ) * (gaussSum χf ψ * gaussSum χf⁻¹ ψ⁻¹) := by
            rw [MulChar.sum_one_eq_card_units]
  have hRHS : ∑ a : R, gaussSum χf (ψ.mulShift a) * star (gaussSum χf (ψ.mulShift a)) =
      (Fintype.card Rˣ : ℂ) * (Fintype.card R : ℂ) := by
    calc _ = ∑ a : R, (∑ x : R, χf x * ψ (a * x)) * (∑ y : R, χf⁻¹ y * ψ⁻¹ (a * y)) :=
            Finset.sum_congr rfl fun a _ ↦ by
              rw [hstar a, gaussSum, gaussSum]; simp only [AddChar.mulShift_apply]; rfl
      _ = ∑ x : R, ∑ y : R, χf x * χf⁻¹ y * ∑ a : R, ψ (a * (x - y)) := by
            simp_rw [Finset.sum_mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ ↦ ?_; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [AddChar.inv_apply, mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]; ring
      _ = ∑ x : R, χf x * χf⁻¹ x * (Fintype.card R : ℂ) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            have hinner (y : R) : χf x * χf⁻¹ y * ∑ a : R, ψ (a * (x - y)) =
                if x = y then χf x * χf⁻¹ x * (Fintype.card R : ℂ) else 0 := by
              rw [AddChar.sum_mulShift (x - y) hψ, sub_eq_zero]
              by_cases hxy : x = y
              · subst hxy; simp
              · simp [hxy]
            simp_rw [hinner]; rw [Finset.sum_ite_eq Finset.univ x]; simp
      _ = (∑ x : R, (1 : MulChar R ℂ) x) * (Fintype.card R : ℂ) := by
            rw [← Finset.sum_mul]; congr 1
            refine Finset.sum_congr rfl fun x _ ↦ by rw [← MulChar.mul_apply, mul_inv_cancel]
      _ = (Fintype.card Rˣ : ℂ) * (Fintype.card R : ℂ) := by rw [MulChar.sum_one_eq_card_units]
  have heq : gaussSum χf ψ * gaussSum χf⁻¹ ψ⁻¹ = (Fintype.card R : ℂ) :=
    mul_left_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne') (hLHS.symm.trans hRHS)
  rw [heq, Fintype.card_eq_nat_card, Ideal.absNorm_eq_natCard]

/-- **Exact squared norm**: `‖g(χ_f, ψ)‖² = N𝔣` for every primitive additive character `ψ` of
`𝓞 K ⧸ 𝔣`. -/
theorem norm_gaussSum_heckeFiniteMulChar_sq (χ : HeckeCharacter K)
    [Fintype (𝓞 K ⧸ χ.finiteConductor)]
    {ψ : AddChar (𝓞 K ⧸ χ.finiteConductor) ℂ} (hψ : ψ.IsPrimitive) :
    ‖gaussSum (heckeFiniteMulChar χ) ψ‖ ^ 2 = (Ideal.absNorm χ.finiteConductor : ℝ) := by
  have hprod := gaussSum_heckeFiniteMulChar_mul_inv χ hψ
  rw [← star_gaussSum_eq, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq] at hprod
  exact_mod_cast hprod

/-- `‖g(y)‖² = N𝔣` when `(y)𝔣𝔡` is an integral ideal prime to `𝔣`. -/
theorem norm_gaussSum_traceAddChar_sq (χ : HeckeCharacter K)
    [Fintype (𝓞 K ⧸ χ.finiteConductor)] {y : K}
    (hy : y ∈ FractionalIdeal.dual ℤ ℚ (χ.finiteConductor : FractionalIdeal (𝓞 K)⁰ K))
    {𝔟 : Ideal (𝓞 K)} (hcop : 𝔟 ⊔ χ.finiteConductor = ⊤)
    (heq : FractionalIdeal.spanSingleton (𝓞 K)⁰ y *
        (χ.finiteConductor : FractionalIdeal (𝓞 K)⁰ K) *
        (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) = (𝔟 : FractionalIdeal (𝓞 K)⁰ K)) :
    ‖gaussSum (heckeFiniteMulChar χ) (traceAddChar χ.finiteConductor y hy)‖ ^ 2 =
      (Ideal.absNorm χ.finiteConductor : ℝ) :=
  norm_gaussSum_heckeFiniteMulChar_sq χ (isPrimitive_traceAddChar_of_coprime hy hcop heq)

/-- `g(y) = 0` unless `(y)𝔣𝔡` is an integral ideal prime to `𝔣`. -/
theorem gaussSum_traceAddChar_eq_zero (χ : HeckeCharacter K)
    [Fintype (𝓞 K ⧸ χ.finiteConductor)] {y : K}
    (hy : y ∈ FractionalIdeal.dual ℤ ℚ (χ.finiteConductor : FractionalIdeal (𝓞 K)⁰ K))
    (hnot : ¬ ∃ 𝔟 : Ideal (𝓞 K), 𝔟 ⊔ χ.finiteConductor = ⊤ ∧
      FractionalIdeal.spanSingleton (𝓞 K)⁰ y *
          (χ.finiteConductor : FractionalIdeal (𝓞 K)⁰ K) *
          (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) =
        (𝔟 : FractionalIdeal (𝓞 K)⁰ K)) :
    gaussSum (heckeFiniteMulChar χ) (traceAddChar χ.finiteConductor y hy) = 0 :=
  gaussSum_heckeFiniteMulChar_eq_zero_of_not_isPrimitive χ
    (fun h ↦ hnot ((isPrimitive_traceAddChar_iff_coprime χ.finiteConductor_ne_bot hy).mp h))

end

end ManinKP.Kai
