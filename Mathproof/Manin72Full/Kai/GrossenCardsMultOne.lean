module

public import Mathproof.Manin72Full.Kai.GrossenCardsHeight
public import Mathproof.Manin72Full.Kai.GrossenCardsEuler
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Trivial
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.Trivial
public import Mathlib.NumberTheory.NumberField.DedekindZeta

@[expose] public section

/-!
# Lane F20, part 4: a unitary Hecke character trivial at almost all primes is a norm power

`exists_eq_normPow_of_weight_eq_one`: if `χ.shift = 0` and the ideal weight of `χ` is `1` at all
primes outside a finite set `S`, then `χ = ‖·‖^{Iu}` for some real `u`.

Proof: otherwise PaperLib continues `L(χ, s)` analytically to `Re s > 0`; but
`L(χ, s) · E_χ(s) = ζ_K(s) · E_1(s)` for `Re s > 1` (Euler factors at `S`), and `ζ_K` has a pole
at `1` (Mathlib `tendsto_sub_one_mul_dedekindZeta_nhdsGT`).
-/

open Complex NumberField NumberField.InfinitePlace IsDedekindDomain Topology Filter
  TauCeti TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter TauCeti.LFunctions
open scoped BigOperators NumberField

namespace ManinKP.Kai

open GC

noncomputable section

attribute [local instance] Classical.propDecidable

variable {K : Type*} [Field K] [NumberField K]

theorem exists_eq_normPow_of_weight_eq_one {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (h1 : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S → (unitaryHeckeWeight χ hχ).1 v.asIdeal = 1) :
    ∃ u : ℝ, χ = HeckeCharacter.normPow K (Complex.I * u) := by
  by_contra hcon
  have hnt : ∀ t : ℝ, χ ≠ HeckeCharacter.normPow K (Complex.I * t) := fun t h ↦ hcon ⟨t, h⟩
  obtain ⟨F, hFan, hFeq⟩ := exists_analyticOnNhd_eqOn_LSeries_unitaryHeckeCharacter hχ hnt
  have hres : (unitaryHeckeWeight χ hχ).restrictAway (S : Set (HeightOneSpectrum (𝓞 K)))
        S.finite_toSet =
      (1 : UnitaryIdealWeight K).restrictAway (S : Set (HeightOneSpectrum (𝓞 K)))
        S.finite_toSet := by
    refine Subtype.ext (MultiplicativeIdealWeight.ext_heightOneSpectrum fun v ↦ ?_)
    rw [UnitaryIdealWeight.val_restrictAway, UnitaryIdealWeight.val_restrictAway,
      MultiplicativeIdealWeight.restrictAway_apply, MultiplicativeIdealWeight.restrictAway_apply]
    by_cases hv : v ∈ S
    · have hnp : ¬ Ideal.IsPrimeTo v.asIdeal (S : Set (HeightOneSpectrum (𝓞 K))) := fun hp ↦
        (Ideal.isPrimeTo_asIdeal_iff.mp hp) (Finset.mem_coe.mpr hv)
      rw [if_neg hnp, if_neg hnp]
    · have hp : Ideal.IsPrimeTo v.asIdeal (S : Set (HeightOneSpectrum (𝓞 K))) :=
        Ideal.isPrimeTo_asIdeal_iff.mpr fun h ↦ hv (Finset.mem_coe.mp h)
      rw [if_pos hp, if_pos hp, h1 v hv, UnitaryIdealWeight.val_one,
        MultiplicativeIdealWeight.one_apply, if_neg v.ne_bot]
  have hkey : ∀ σ : ℝ, 1 < σ →
      F (σ : ℂ) * eulerCorrection (unitaryHeckeWeight χ hχ) S (σ : ℂ) =
        NumberField.dedekindZeta K (σ : ℂ) *
          eulerCorrection (1 : UnitaryIdealWeight K) S (σ : ℂ) := by
    intro σ hσ
    have hs : 1 < ((σ : ℂ)).re := by rw [Complex.ofReal_re]; exact hσ
    rw [hFeq (show (σ : ℂ) ∈ {s : ℂ | 1 < s.re} from hs),
      ← LSeries_restrictAway_eq_mul_eulerCorrection (unitaryHeckeWeight χ hχ) S hs, hres,
      LSeries_restrictAway_eq_mul_eulerCorrection (1 : UnitaryIdealWeight K) S hs,
      UnitaryIdealWeight.toIdealArithmeticFunction_one, ← dedekindZeta_eq_LSeries_normCoeff_one]
  have hFc : ContinuousAt F 1 := (hFan 1 (by simp)).continuousAt
  have hto : Tendsto (fun σ : ℝ ↦ (σ : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℂ)) := by
    have h := (Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
    simpa using h
  have hFb : ∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ), ‖F (σ : ℂ)‖ ≤ ‖F 1‖ + 1 :=
    (hFc.norm.tendsto.comp hto).eventually (eventually_le_nhds (lt_add_one _))
  have hmem : ∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ), σ ∈ Set.Ioi (1 : ℝ) := self_mem_nhdsWithin
  set C : ℝ := (‖F 1‖ + 1) * 2 ^ S.card / (1 / 2 : ℝ) ^ S.card with hC
  have hbound : ∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ),
      ‖((σ : ℂ) - 1) * NumberField.dedekindZeta K (σ : ℂ)‖ ≤ (σ - 1) * C := by
    filter_upwards [hFb, hmem] with σ hF hσ
    have hσ' : (1 : ℝ) < σ := hσ
    have hre : ((σ : ℂ)).re = σ := Complex.ofReal_re σ
    have hs0 : (0 : ℝ) ≤ ((σ : ℂ)).re := by rw [hre]; linarith
    have hk := hkey σ hσ'
    have hE1 := norm_eulerCorrection_le (unitaryHeckeWeight χ hχ) S hs0
    have hE0 := le_norm_eulerCorrection (1 : UnitaryIdealWeight K) S hs0
    have hhalf : (1 / 2 : ℝ) ^ S.card ≤ ‖eulerCorrection (1 : UnitaryIdealWeight K) S (σ : ℂ)‖ := by
      refine le_trans (pow_le_pow_left₀ (by norm_num) ?_ _) hE0
      have h2 : (2 : ℝ) ^ (-((σ : ℂ)).re) ≤ (2 : ℝ) ^ (-(1 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [hre]; linarith)
      rw [Real.rpow_neg_one] at h2
      linarith
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ S.card := by positivity
    have hn : ‖NumberField.dedekindZeta K (σ : ℂ)‖ *
        ‖eulerCorrection (1 : UnitaryIdealWeight K) S (σ : ℂ)‖ =
        ‖F (σ : ℂ)‖ * ‖eulerCorrection (unitaryHeckeWeight χ hχ) S (σ : ℂ)‖ := by
      rw [← norm_mul, ← norm_mul, hk]
    have hζ : ‖NumberField.dedekindZeta K (σ : ℂ)‖ ≤ C := by
      rw [hC, le_div_iff₀ hpos]
      calc ‖NumberField.dedekindZeta K (σ : ℂ)‖ * (1 / 2 : ℝ) ^ S.card
          ≤ ‖NumberField.dedekindZeta K (σ : ℂ)‖ *
              ‖eulerCorrection (1 : UnitaryIdealWeight K) S (σ : ℂ)‖ :=
            mul_le_mul_of_nonneg_left hhalf (norm_nonneg _)
        _ = ‖F (σ : ℂ)‖ * ‖eulerCorrection (unitaryHeckeWeight χ hχ) S (σ : ℂ)‖ := hn
        _ ≤ (‖F 1‖ + 1) * 2 ^ S.card :=
            mul_le_mul hF hE1 (norm_nonneg _) (by positivity)
    have hnorm : ‖(σ : ℂ) - 1‖ = σ - 1 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
    rw [norm_mul, hnorm]
    exact mul_le_mul_of_nonneg_left hζ (by linarith)
  have hlim0 : Tendsto (fun σ : ℝ ↦ (σ - 1) * C) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    have h : Tendsto (fun σ : ℝ ↦ (σ - 1) * C) (𝓝 (1 : ℝ)) (𝓝 (((1 : ℝ) - 1) * C)) :=
      ((continuous_id.sub continuous_const).mul continuous_const).tendsto 1
    rw [sub_self, zero_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  have h0 : Tendsto (fun σ : ℝ ↦ ((σ : ℂ) - 1) * NumberField.dedekindZeta K (σ : ℂ))
      (𝓝[>] (1 : ℝ)) (𝓝 0) := squeeze_zero_norm' hbound hlim0
  have hT := NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K
  have hres0 := tendsto_nhds_unique hT h0
  exact NumberField.dedekindZeta_residue_ne_zero K (by exact_mod_cast hres0)

end

end ManinKP.Kai
