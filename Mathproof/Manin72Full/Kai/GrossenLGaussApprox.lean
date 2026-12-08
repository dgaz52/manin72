module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.HeckeLatticeWeight
import all PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.HeckeLatticeWeight
public import TauCeti.NumberTheory.LocalField.Uniformizer
import all TauCeti.NumberTheory.LocalField.Uniformizer

@[expose] public section

/-!
# Local-to-global approximation of local units by algebraic integers  (lane F15)

The three lemmas below are PaperLib's (google-deepmind/formal-papers @73c76b4,
`HeckeAnalytic/HeckeLatticeWeight.lean`, §1, lines 66–241), where they are `private`.  They are
reproduced here verbatim, statements and proofs, with `private` removed, because the primitivity
of the finite part of a Hecke character (`GrossenLGaussNorm.lean`) needs them.  Credit: the
PaperLib contributors (Apache 2.0).
-/

open Complex IsDedekindDomain NumberField NumberField.InfinitePlace
  NumberField.InfinitePlace.Completion NumberField.mixedEmbedding
  NumberField.Units Set Submodule
  TauCeti TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
  TauCeti.LFunctions Topology
open scoped BigOperators NumberField nonZeroDivisors

namespace ManinKP.Kai

noncomputable section

attribute [local instance] Classical.propDecidable

variable {K : Type*} [Field K] [NumberField K]

theorem valued_algebraMap_ringOfIntegers (v : HeightOneSpectrum (𝓞 K)) (a : 𝓞 K) :
    Valued.v (algebraMap (𝓞 K) (v.adicCompletion K) a) = v.intValuation a := by
  rw [IsScalarTower.algebraMap_apply (𝓞 K) K (v.adicCompletion K) a,
    HeightOneSpectrum.algebraMap_adicCompletion]
  simp only [Function.comp_apply, Algebra.algebraMap_self, RingHom.id_apply]
  rw [v.valuedAdicCompletion_eq_valuation', HeightOneSpectrum.valuation_of_algebraMap]

theorem algebraMap_adicCompletion_ne_zero_of_notMem {v : HeightOneSpectrum (𝓞 K)}
    {a : 𝓞 K} (ha : a ∉ v.asIdeal) :
    algebraMap (𝓞 K) (v.adicCompletion K) a ≠ 0 := by
  intro h0
  have hv0 : v.intValuation a = 0 := by
    rw [← valued_algebraMap_ringOfIntegers v a, h0, map_zero]
  exact ha ((v.intValuation_lt_one_iff_mem a).mp (by rw [hv0]; exact zero_lt_one))

theorem exists_ringOfIntegers_sub_le_of_mem_unitFiltration_zero
    (v : HeightOneSpectrum (𝓞 K)) {u : (v.adicCompletion K)ˣ}
    (hu : u ∈ TauCeti.unitFiltration (v.adicCompletion K) 0) {e : ℕ} (he : 0 < e) :
    ∃ a : 𝓞 K, a ∉ v.asIdeal ∧
      Valued.v (algebraMap (𝓞 K) (v.adicCompletion K) a - (u : v.adicCompletion K)) ≤
        WithZero.exp (-(e : ℤ)) := by
  have hu1 : Valued.v (u : v.adicCompletion K) = 1 :=
    ((HeightOneSpectrum.mem_unitFiltration_adicCompletion_iff v).mp hu).1
  obtain ⟨π, hπ⟩ := TauCeti.exists_isUniformizer (v.adicCompletion K)
  have hπ_val : Valued.v (π : v.adicCompletion K) = WithZero.exp (-1) :=
    v.isUniformizer_iff_valued_eq_exp_neg_one.mp hπ
  have hπe_val : Valued.v ((π : v.adicCompletion K) ^ e) = WithZero.exp (-(e : ℤ)) := by
    rw [map_pow, hπ_val, ← WithZero.exp_nsmul, nsmul_eq_mul]
    congr 1; ring
  have hπe0 : Valued.v.restrict ((π : v.adicCompletion K) ^ e) ≠ 0 := by
    intro h0
    have h1 : Valued.v ((π : v.adicCompletion K) ^ e) = 0 := by
      rw [← Valuation.embedding_restrict (Valued.v (R := v.adicCompletion K)), h0, map_zero]
    rw [hπe_val] at h1
    exact WithZero.exp_ne_zero h1
  have hopen : {y : v.adicCompletion K |
      Valued.v (y - (u : v.adicCompletion K)) < WithZero.exp (-(e : ℤ))} ∈
      𝓝 (u : v.adicCompletion K) := by
    rw [Valued.mem_nhds]
    refine ⟨Units.mk0 (Valued.v.restrict ((π : v.adicCompletion K) ^ e)) hπe0, fun y hy ↦ ?_⟩
    change Valued.v (y - (u : v.adicCompletion K)) < WithZero.exp (-(e : ℤ))
    rw [← hπe_val]
    exact (Valued.v (R := v.adicCompletion K)).restrict_lt_iff.mp hy
  obtain ⟨b, hb⟩ := (v.denseRange_algebraMap (K := K)).exists_mem_open
    isOpen_interior ⟨(u : v.adicCompletion K), mem_interior_iff_mem_nhds.mpr hopen⟩
  have hb_lt : Valued.v (algebraMap K (v.adicCompletion K) b - (u : v.adicCompletion K)) <
      WithZero.exp (-(e : ℤ)) := interior_subset hb
  have hexp_lt : WithZero.exp (-(e : ℤ)) < (1 : WithZero (Multiplicative ℤ)) := by
    rw [← WithZero.exp_zero]
    exact WithZero.exp_lt_exp.mpr (by omega)
  have hb_val : Valued.v (algebraMap K (v.adicCompletion K) b) = 1 := by
    have hsub : algebraMap K (v.adicCompletion K) b =
        (algebraMap K (v.adicCompletion K) b - (u : v.adicCompletion K)) +
          (u : v.adicCompletion K) := by ring
    rw [hsub]
    have hlt : Valued.v (algebraMap K (v.adicCompletion K) b - (u : v.adicCompletion K)) <
        Valued.v (u : v.adicCompletion K) := by
      rw [hu1]; exact hb_lt.trans hexp_lt
    rw [Valuation.map_add_of_distinct_val Valued.v hlt.ne, max_eq_right hlt.le, hu1]
  have hbv : v.valuation K b = 1 := by
    rw [← v.valuedAdicCompletion_eq_valuation' b]; exact hb_val
  obtain ⟨r, s, hs0, hbs⟩ := IsFractionRing.div_surjective (A := 𝓞 K) b
  have hs_ne : s ≠ 0 := nonZeroDivisors.ne_zero hs0
  set k : ℕ :=
    (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span ({s} : Set (𝓞 K)))).factors
  have hvs : v.intValuation s = WithZero.exp (-(k : ℤ)) :=
    HeightOneSpectrum.intValuation_if_neg v hs_ne
  have hvk_dvd : v.asIdeal ^ k ∣ Ideal.span ({s} : Set (𝓞 K)) := by
    rw [← v.intValuation_le_pow_iff_dvd s k, hvs]
  obtain ⟨I, hI_eq⟩ := hvk_dvd
  have hnot_dvd : ¬ v.asIdeal ∣ I := by
    intro hdv
    have hpow : v.asIdeal ^ (k + 1) ∣ Ideal.span ({s} : Set (𝓞 K)) := by
      rw [pow_succ, hI_eq]; exact mul_dvd_mul_left (v.asIdeal ^ k) hdv
    have hle : v.intValuation s ≤ WithZero.exp (-((k + 1 : ℕ) : ℤ)) :=
      (v.intValuation_le_pow_iff_dvd s (k + 1)).mpr hpow
    rw [hvs] at hle
    have := WithZero.exp_le_exp.mp hle
    omega
  have hsup : I ⊔ v.asIdeal = ⊤ := by
    by_contra hne
    have heq : I ⊔ v.asIdeal = v.asIdeal := (v.isMaximal.eq_of_le hne le_sup_right).symm
    exact hnot_dvd (Ideal.dvd_iff_le.mpr (le_sup_left.trans heq.le))
  obtain ⟨α, hαI, β, hβv, hαβ⟩ :=
    Submodule.mem_sup.mp (hsup ▸ Submodule.mem_top : (1 : 𝓞 K) ∈ _)
  have hα_not : α ∉ v.asIdeal := by
    intro hαv
    have h1v : (1 : 𝓞 K) ∈ v.asIdeal := hαβ ▸ v.asIdeal.add_mem hαv hβv
    exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1v isUnit_one)
  have hvr_le : v.intValuation r ≤ WithZero.exp (-(k : ℤ)) := by
    have hval_eq : v.valuation K b = v.intValuation r / v.intValuation s := by
      rw [← hbs, map_div₀, HeightOneSpectrum.valuation_of_algebraMap,
        HeightOneSpectrum.valuation_of_algebraMap]
    rw [hbv] at hval_eq
    have hvs0 : v.intValuation s ≠ 0 := by rw [hvs]; exact WithZero.exp_ne_zero
    have hreq : v.intValuation r = v.intValuation s := by
      have h := congrArg (· * v.intValuation s) hval_eq.symm
      simpa [div_mul_cancel₀ _ hvs0] using h
    rw [hreq, hvs]
  have hr_mem : r ∈ v.asIdeal ^ k := (v.intValuation_le_pow_iff_mem r k).mp hvr_le
  have hαr_mem : α * r ∈ Ideal.span ({s} : Set (𝓞 K)) := by
    rw [hI_eq, mul_comm]
    exact Ideal.mul_mem_mul hαI hr_mem
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hαr_mem
  have hα0 : algebraMap (𝓞 K) K α ≠ 0 := by
    intro h0
    have hαz : α = 0 := FaithfulSMul.algebraMap_injective (𝓞 K) K (by simpa using h0)
    exact hα_not (hαz ▸ v.asIdeal.zero_mem)
  have hs0' : algebraMap (𝓞 K) K s ≠ 0 := by
    intro h0
    exact hs_ne (FaithfulSMul.algebraMap_injective (𝓞 K) K (by simpa using h0))
  have hb_eq : b = algebraMap (𝓞 K) K y / algebraMap (𝓞 K) K α := by
    rw [← hbs, div_eq_div_iff hs0' hα0]
    have hmap := congrArg (algebraMap (𝓞 K) K) hy
    simp only [map_mul] at hmap
    linear_combination hmap
  have hcop : Ideal.span ({α} : Set (𝓞 K)) ⊔ v.asIdeal ^ e = ⊤ := by
    refine Ideal.isCoprime_iff_sup_eq.mp (IsCoprime.pow_right (Ideal.isCoprime_iff_sup_eq.mpr ?_))
    by_contra hne
    have hle : Ideal.span ({α} : Set (𝓞 K)) ⊔ v.asIdeal = v.asIdeal :=
      (v.isMaximal.eq_of_le hne le_sup_right).symm
    exact hα_not (hle ▸ Ideal.mem_sup_left (Ideal.subset_span rfl))
  obtain ⟨c, hc, d, hd, hcd⟩ :=
    Submodule.mem_sup.mp (hcop ▸ Submodule.mem_top : (1 : 𝓞 K) ∈ _)
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.mp hc
  have hty : Valued.v (algebraMap (𝓞 K) (v.adicCompletion K) (t * y) -
      (u : v.adicCompletion K)) ≤ WithZero.exp (-(e : ℤ)) := by
    have hdiff : algebraMap (𝓞 K) (v.adicCompletion K) (t * y) -
        algebraMap K (v.adicCompletion K) b =
        algebraMap (𝓞 K) (v.adicCompletion K) y *
          algebraMap (𝓞 K) (v.adicCompletion K) (α * t - 1) /
          algebraMap (𝓞 K) (v.adicCompletion K) α := by
      rw [hb_eq, map_div₀]
      have hcomp (z : 𝓞 K) : algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K z) =
          algebraMap (𝓞 K) (v.adicCompletion K) z :=
        (IsScalarTower.algebraMap_apply (𝓞 K) K (v.adicCompletion K) z).symm
      rw [hcomp, hcomp]
      have hαc0 : algebraMap (𝓞 K) (v.adicCompletion K) α ≠ 0 :=
        algebraMap_adicCompletion_ne_zero_of_notMem hα_not
      rw [map_mul, map_sub, map_mul, map_one]
      field_simp [hαc0]
    have hv_ab : Valued.v (algebraMap (𝓞 K) (v.adicCompletion K) (t * y) -
        algebraMap K (v.adicCompletion K) b) ≤ WithZero.exp (-(e : ℤ)) := by
      rw [hdiff, map_div₀, map_mul, valued_algebraMap_ringOfIntegers,
        valued_algebraMap_ringOfIntegers, valued_algebraMap_ringOfIntegers]
      have hα1 : v.intValuation α = 1 :=
        le_antisymm (v.intValuation_le_one α) (not_lt.mp ((v.intValuation_lt_one_iff_mem α).not.mpr
          hα_not))
      have hαt_mem : α * t - 1 ∈ v.asIdeal ^ e := by
        have heq : α * t - 1 = -d := by linear_combination hcd
        rw [heq]; exact (v.asIdeal ^ e).neg_mem hd
      have hαt_le : v.intValuation (α * t - 1) ≤ WithZero.exp (-(e : ℤ)) :=
        (v.intValuation_le_pow_iff_mem _ e).mpr hαt_mem
      rw [hα1, div_one]
      calc v.intValuation y * v.intValuation (α * t - 1)
          ≤ 1 * WithZero.exp (-(e : ℤ)) := mul_le_mul' (v.intValuation_le_one y) hαt_le
        _ = WithZero.exp (-(e : ℤ)) := one_mul _
    have htri : algebraMap (𝓞 K) (v.adicCompletion K) (t * y) - (u : v.adicCompletion K) =
        (algebraMap (𝓞 K) (v.adicCompletion K) (t * y) -
          algebraMap K (v.adicCompletion K) b) +
        (algebraMap K (v.adicCompletion K) b - (u : v.adicCompletion K)) := by ring
    rw [htri]
    exact (Valuation.map_add Valued.v _ _).trans (max_le hv_ab hb_lt.le)
  refine ⟨t * y, ?_, hty⟩
  intro hmem
  have hlt1 : Valued.v (algebraMap (𝓞 K) (v.adicCompletion K) (t * y)) < 1 := by
    rw [valued_algebraMap_ringOfIntegers]
    exact (v.intValuation_lt_one_iff_mem _).mpr hmem
  have hlt_u : Valued.v (algebraMap (𝓞 K) (v.adicCompletion K) (t * y)) <
      Valued.v (u : v.adicCompletion K) := hu1.symm ▸ hlt1
  have hval_eq : Valued.v (algebraMap (𝓞 K) (v.adicCompletion K) (t * y) -
      (u : v.adicCompletion K)) = 1 := by
    rw [sub_eq_add_neg, Valuation.map_add_of_distinct_val Valued.v
      (by rw [Valuation.map_neg]; exact hlt_u.ne), Valuation.map_neg, max_eq_right hlt_u.le, hu1]
  rw [hval_eq] at hty
  exact not_lt_of_ge hty hexp_lt

end

end ManinKP.Kai
