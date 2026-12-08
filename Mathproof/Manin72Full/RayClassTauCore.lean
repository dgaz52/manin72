module

public import PaperLib.NumberTheory.ClassFieldHecke.RayClassDensity
import all PaperLib.NumberTheory.ClassFieldHecke.RayClassDensity
public import TauCeti.NumberTheory.NumberField.Global.Approximation.SquareClass
import all TauCeti.NumberTheory.NumberField.Global.Approximation.SquareClass
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Basic
import all TauCeti.NumberTheory.NumberField.Global.RayClass.Basic
public import TauCeti.NumberTheory.LocalField.PowerSubgroup.Open
import all TauCeti.NumberTheory.LocalField.PowerSubgroup.Open
public import TauCeti.NumberTheory.LocalField.UnitFiltration.Pow.Basic
import all TauCeti.NumberTheory.LocalField.UnitFiltration.Pow.Basic
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import all TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
public import TauCeti.Topology.Algebra.GroupWithZero.Squares
import all TauCeti.Topology.Algebra.GroupWithZero.Squares
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import all TauCeti.NumberTheory.NumberField.Global.RayClass.Modulus
@[expose] public section

/-! # Lane P5: `RayClassPrimes` from PaperLib's ray-class prime density (standalone core, v4.36)

`ManinKP.RayClassTauCore.RayClassPrimesStmt` is verbatim the body of `ManinKP.ZywinaCount.RayClassPrimes`
(`Mathproof/Manin72Full/ZywinaCountRay.lean`). Proof (Zywina §3.2 / Hecke 1917):
* `exists_N_isSquare`: `1 + q^N O_q ⊆ K_q^{×2}` for some `N` (squares are open, TauCeti);
* `β₀` with prescribed square classes at `A` and at the real places
  (`TauCeti.GlobalNumberFields.exists_fieldUnit_isSquare_div_at_places`), corrected by a square
  `y²` to be a unit on `A` (`exists_fieldUnit_valuation_eq_and_signHom_eq`);
* `𝔪 = ∏_{q∈A} q^{N_q+1} · ∞_ℝ`; a prime `p ∉ F` in the ray class of `(β)`
  (`TauCeti.ClassFieldTheory.infinite_rayClassPrimeSet`, PaperLib) is `(βx)` with `x ≡ 1 mod^× 𝔪`;
  `π := βx`.
-/

namespace ManinKP.RayClassTauCore

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField NumberField.InfinitePlace
open TauCeti TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
open scoped Topology WithZero nonZeroDivisors

/-- Verbatim body of `ManinKP.ZywinaCount.RayClassPrimes`. -/
def RayClassPrimesStmt : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (A : Finset (HeightOneSpectrum (𝓞 K)))
    (t : ∀ q : HeightOneSpectrum (𝓞 K), (q.adicCompletion K)ˣ)
    (s : ∀ w : InfinitePlace K, (w.Completion)ˣ),
    (∀ q ∈ A, Valued.v (t q : q.adicCompletion K) = 1) →
    ∀ F : Finset (HeightOneSpectrum (𝓞 K)),
      ∃ (π : 𝓞 K) (p : HeightOneSpectrum (𝓞 K)), p ∉ F ∧ p.asIdeal = Ideal.span {π} ∧
        (∀ q ∈ A, IsSquare (algebraMap K (q.adicCompletion K) (π : K) *
          ((t q : q.adicCompletion K))⁻¹)) ∧
        ∀ w : InfinitePlace K, IsSquare (algebraMap K w.Completion (π : K) * ((s w : w.Completion))⁻¹)

variable {K : Type} [Field K] [NumberField K]

theorem valued_algebraMap' (q : HeightOneSpectrum (𝓞 K)) (k : K) :
    Valued.v (algebraMap K (q.adicCompletion K) k) = q.valuation K k := by
  first
  | exact adicCompletion.valued_coe (K := K) (v := q) k
  | (rw [← adicCompletion.valued_coe]; rfl)
  | (rw [algebraMap_adicCompletion, Function.comp_apply, Algebra.algebraMap_self,
      RingHom.id_apply]; exact adicCompletion.valued_coe (K := K) (v := q) k)
  | (rw [← adicCompletion.valued_coe]; congr 1; simp [algebraMap_adicCompletion])

/-- `1 + q^N O_q ⊆ K_q^{×2}` for some `N`. -/
theorem exists_N_isSquare (q : HeightOneSpectrum (𝓞 K)) :
    ∃ N : ℕ, ∀ x : K, q.valuation K (x - 1) ≤ WithZero.exp (-(N : ℤ)) →
      IsSquare (algebraMap K (q.adicCompletion K) x) := by
  let _ : Finite (𝓞 K ⧸ q.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient q.ne_bot
  have : CharZero (q.adicCompletion K) :=
    charZero_of_injective_algebraMap (algebraMap K (q.adicCompletion K)).injective
  have hn : ((2 : ℕ) : q.adicCompletion K) ≠ 0 := Nat.cast_ne_zero.mpr two_ne_zero
  have hle := unitFiltration_le_range_powMonoidHom hn
    (i := natCastValuation (q.adicCompletion K) 2 hn + 1) fun p hp hpK hpn =>
      natCastValuation_lt_sub_one_mul_of_lt_of_dvd hn (Nat.lt_succ_self _) hp hpK hpn
  refine ⟨natCastValuation (q.adicCompletion K) 2 hn + 1 +
    natCastValuation (q.adicCompletion K) 2 hn, fun x hx => ?_⟩
  have hx' : Valued.v (algebraMap K (q.adicCompletion K) x - 1) ≤
      WithZero.exp (-((natCastValuation (q.adicCompletion K) 2 hn + 1 +
        natCastValuation (q.adicCompletion K) 2 hn : ℕ) : ℤ)) := by
    rw [← map_one (algebraMap K (q.adicCompletion K)), ← map_sub, valued_algebraMap']
    exact hx
  have hlt1 : Valued.v (algebraMap K (q.adicCompletion K) x - 1) <
      Valued.v (1 : q.adicCompletion K) := by
    rw [map_one]
    refine lt_of_le_of_lt hx' ?_
    rw [← WithZero.exp_zero]
    exact WithZero.exp_lt_exp.mpr (by omega)
  have hv1 : Valued.v (algebraMap K (q.adicCompletion K) x) = 1 := by
    rw [Valuation.map_eq_of_sub_lt Valued.v hlt1, map_one]
  have hx0 : algebraMap K (q.adicCompletion K) x ≠ 0 := fun h => by
    rw [h, map_zero] at hv1
    exact zero_ne_one hv1
  have hu : Units.mk0 _ hx0 ∈ unitFiltration (q.adicCompletion K)
      (natCastValuation (q.adicCompletion K) 2 hn + 1 +
        natCastValuation (q.adicCompletion K) 2 hn) :=
    (mem_unitFiltration_adicCompletion_iff (v := q)).mpr ⟨hv1, hx'⟩
  obtain ⟨r, hr⟩ := hle hu
  have h := congrArg Units.val hr
  refine ⟨(r : q.adicCompletion K), ?_⟩
  simpa [pow_two] using h.symm

theorem extEmb_algebraMap (w : InfinitePlace K) (hw : w.IsReal) (k : K) :
    NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal hw
      (algebraMap K w.Completion k) = embedding_of_isReal hw k := by
  first
  | simp
  | (rw [NumberField.InfinitePlace.Completion.algebraMap_apply_eq_coe]
     exact (NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal_coe hw
       (WithAbs.toAbs _ k)).trans (by simp))
  | (rw [NumberField.InfinitePlace.Completion.algebraMap_apply_eq_coe]; simp)

theorem isSquare_of_ringHom_bijective {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    (hφ : Function.Bijective φ) {y : R} (h : IsSquare (φ y)) : IsSquare y := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨z, rfl⟩ := hφ.2 r
  exact ⟨z, hφ.1 (by rw [hr, map_mul])⟩

theorem isSquare_complexPlace (w : InfinitePlace K) (hw : w.IsComplex) (y : w.Completion) :
    IsSquare y := by
  let φ := NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex hw
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_eq_mul_self (φ y)
  exact ⟨φ.symm c, φ.injective (by rw [hc, map_mul, RingEquiv.apply_symm_apply])⟩

theorem rayClassPrimes_core : RayClassPrimesStmt := by
  intro K _ _ A t s ht F
  classical
  -- real targets read in `ℝ`
  let T : Finset {w : InfinitePlace K // w.IsReal} := Finset.univ
  have hb0 : ∀ w : {w : InfinitePlace K // w.IsReal},
      NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal w.2
        (s w.1 : w.1.Completion) ≠ 0 := fun w =>
    (map_ne_zero _).mpr (s w.1).ne_zero
  let b : T → ℝˣ := fun w => Units.mk0 _ (hb0 w.1)
  obtain ⟨β0, hβ0f, hβ0r⟩ := exists_fieldUnit_isSquare_div_at_places A T (fun v => t v.1) b
  -- `β₀` has even valuation on `A`
  have hm : ∀ q : HeightOneSpectrum (𝓞 K), ∃ m : ℤ,
      q ∈ A → q.valuation K (β0 : K) = WithZero.exp (2 * m) := by
    intro q
    by_cases hq : q ∈ A
    · obtain ⟨r, hr⟩ := hβ0f ⟨q, hq⟩
      have h1 : Valued.v (algebraMap K (q.adicCompletion K) (β0 : K)) =
          Valued.v r * Valued.v r := by
        have := congrArg Valued.v hr
        rwa [map_div₀, ht q hq, div_one, map_mul] at this
      have hne : Valued.v (algebraMap K (q.adicCompletion K) (β0 : K)) ≠ 0 := by
        rw [Valuation.ne_zero_iff, map_ne_zero_iff _ (algebraMap K _).injective]
        exact β0.ne_zero
      have hr0 : Valued.v r ≠ 0 := fun h => hne (by rw [h1, h, zero_mul])
      refine ⟨WithZero.log (Valued.v r), fun _ => ?_⟩
      rw [← valued_algebraMap', h1, two_mul, WithZero.exp_add, WithZero.exp_log hr0]
    · exact ⟨0, fun h => absurd h hq⟩
  choose m hm using hm
  obtain ⟨y, hy, -⟩ := exists_fieldUnit_valuation_eq_and_signHom_eq A (fun q => -m q) (fun _ => 1)
  let β : Kˣ := β0 * y * y
  have hβval : ∀ q ∈ A, q.valuation K (β : K) = 1 := by
    intro q hq
    simp only [β, Units.val_mul, map_mul, hm q hq, hy q hq]
    rw [← WithZero.exp_add, ← WithZero.exp_add, show 2 * m q + -m q + -m q = 0 by ring,
      WithZero.exp_zero]
  -- the local exponents
  choose N hN using fun q : HeightOneSpectrum (𝓞 K) => exists_N_isSquare q
  let fp : Ideal (𝓞 K) := ∏ q ∈ A, q.asIdeal ^ (N q + 1)
  have hfp : fp ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot]
    exact Finset.prod_ne_zero_iff.mpr fun q _ =>
      pow_ne_zero _ (by rw [Ideal.zero_eq_bot]; exact q.ne_bot)
  let 𝔪 : Modulus K := ⟨fp, hfp, Finset.univ⟩
  have hsupp : ∀ v : HeightOneSpectrum (𝓞 K), v.asIdeal ∣ 𝔪.finitePart → v ∈ A := by
    intro v hv
    have hpr : Prime v.asIdeal := Ideal.prime_of_isPrime v.ne_bot v.isPrime
    obtain ⟨q, hq, hdq⟩ := hpr.exists_mem_finset_dvd hv
    have hle : q.asIdeal ≤ v.asIdeal := Ideal.le_of_dvd (hpr.dvd_of_dvd_pow hdq)
    have hqv : q = v := HeightOneSpectrum.ext (q.isMaximal.eq_of_le v.isPrime.ne_top hle)
    exact hqv ▸ hq
  have hqdvd : ∀ q ∈ A, q.asIdeal ∣ 𝔪.finitePart := fun q hq =>
    (dvd_pow_self _ (Nat.succ_ne_zero _)).trans (Finset.dvd_prod_of_mem _ hq)
  have hexp : ∀ q ∈ A, N q ≤ 𝔪.exponent q := fun q hq =>
    (Modulus.pow_dvd_finitePart_iff_le_exponent 𝔪 q (n := N q)).mp
      ((pow_dvd_pow _ (Nat.le_succ _)).trans (Finset.dvd_prod_of_mem _ hq))
  -- the ray class of `(β)`
  have hmem : toPrincipalIdeal (𝓞 K) K β ∈ idealsPrimeTo 𝔪 :=
    NumberFieldArithmetic.toPrincipalIdeal_mem_idealsAway_iff.mpr
      (mem_primeToSubgroup.mpr fun v hv => hβval v (hsupp v hv))
  let c : RayClassGroup 𝔪 := rayClassMk 𝔪 ⟨_, hmem⟩
  obtain ⟨p, hp, hpF⟩ := (infinite_rayClassPrimeSet 𝔪 c).exists_notMem_finset F
  obtain ⟨hcop, hcls⟩ := mem_rayClassPrimeSet_iff.mp hp
  rw [idealClass_apply] at hcls
  obtain ⟨z, hz, hbz⟩ := (QuotientGroup.mk'_eq_mk' (ray 𝔪)).mp hcls.symm
  obtain ⟨x, hx, hxz⟩ := mem_ray_iff.mp hz
  have hfrac : ((p.asIdeal : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ ((β : K) * (x : K)) := by
    have h := congrArg
      (fun u : idealsPrimeTo 𝔪 => ((u : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K))
      hbz
    simp only [Subgroup.coe_mul, Units.val_mul] at h
    rw [← hxz, NumberFieldArithmetic.coe_integralIdealsAwayHom] at h
    simp only [coe_toPrincipalIdeal, FractionalIdeal.spanSingleton_mul_spanSingleton] at h
    exact h.symm
  have hmemπ : (β : K) * (x : K) ∈ ((p.asIdeal : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [hfrac]
    exact FractionalIdeal.mem_spanSingleton_self _ _
  obtain ⟨π, -, hπ⟩ := (FractionalIdeal.mem_coeIdeal _).mp hmemπ
  have hpπ : p.asIdeal = Ideal.span {π} := by
    apply FractionalIdeal.coeIdeal_injective (K := K)
    show ((p.asIdeal : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) =
      ((Ideal.span {π} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)
    rw [FractionalIdeal.coeIdeal_span_singleton, hπ, hfrac]
  have hπK : (π : K) = (β : K) * (x : K) := hπ
  refine ⟨π, p, hpF, hpπ, ?_, ?_⟩
  · intro q hq
    have hxsq : IsSquare (algebraMap K (q.adicCompletion K) (x : K)) :=
      hN q (x : K) (le_trans (hx.1 q (hqdvd q hq))
        (WithZero.exp_le_exp.mpr (by have := hexp q hq; omega)))
    have e : algebraMap K (q.adicCompletion K) (π : K) * ((t q : q.adicCompletion K))⁻¹ =
        (algebraMap K (q.adicCompletion K) (β0 : K) / (t q : q.adicCompletion K)) *
          (algebraMap K (q.adicCompletion K) (y : K) * algebraMap K (q.adicCompletion K) (y : K)) *
          algebraMap K (q.adicCompletion K) (x : K) := by
      rw [hπK]
      simp only [β, Units.val_mul, map_mul]
      ring
    rw [e]
    exact ((hβ0f ⟨q, hq⟩).mul ⟨_, rfl⟩).mul hxsq
  · intro w
    by_cases hw : w.IsReal
    · refine isSquare_of_ringHom_bijective
        (NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal hw)
        (NumberField.InfinitePlace.Completion.bijective_extensionEmbeddingOfIsReal hw) ?_
      have hxpos : 0 < embedding_of_isReal hw (x : K) := hx.2 ⟨w, hw⟩ (Finset.mem_univ _)
      have hβ0w := hβ0r ⟨⟨w, hw⟩, Finset.mem_univ _⟩
      have e : NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal hw
          (algebraMap K w.Completion (π : K) * ((s w : w.Completion))⁻¹) =
          (embedding_of_isReal hw (β0 : K) / (b ⟨⟨w, hw⟩, Finset.mem_univ _⟩ : ℝ)) *
            (embedding_of_isReal hw (y : K) * embedding_of_isReal hw (y : K)) *
            embedding_of_isReal hw (x : K) := by
        rw [map_mul, map_inv₀, extEmb_algebraMap, hπK]
        simp only [β, b, Units.val_mul, map_mul, Units.val_mk0]
        ring
      rw [e]
      exact (hβ0w.mul ⟨_, rfl⟩).mul ⟨Real.sqrt _, (Real.mul_self_sqrt hxpos.le).symm⟩
    · exact isSquare_complexPlace w (not_isReal_iff_isComplex.mp hw) _

end ManinKP.RayClassTauCore

