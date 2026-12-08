module

public import Mathproof.Manin72Full.GlueStollWeakMordellWeil
import all Mathproof.Manin72Full.GlueStollWeakMordellWeil
public import Mathproof.Manin72Full.GlueMordellWeil
public import Mathproof.ManinKPTwistRank

@[expose] public section

/-! # Lane 7: E(K)/2E(K) ↪ Sel₂(E/K) (Stoll's descent map) and rank 0 from minimal 2-Selmer -/

namespace ManinKP.KPSelmer

open WeierstrassCurve WeierstrassCurve.Affine Polynomial IsDedekindDomain NumberField
open scoped WeierstrassCurve.Affine

section Descent

variable {K : Type*} [Field K] [DecidableEq K] (W : Affine K) [W.IsElliptic] [W.IsCharNeTwoNF]

/-- `E(K)/2E(K) ≃ im μ` (first isomorphism theorem with Stoll's `ker_μ_eq`). -/
noncomputable def quotientTwoEquivRange :
    Multiplicative W.Point ⧸ (nsmulAddMonoidHom (α := W.Point) 2).range.toSubgroup ≃*
      (μ (W := W)).range :=
  (QuotientGroup.quotientMulEquivOfEq (ker_μ_eq (W := W)).symm).trans
    (QuotientGroup.quotientKerEquivRange _)

/-- The descent map `E(K)/2E(K) → H` into any subgroup `H` of `W.M` containing `im μ`. -/
noncomputable def descentInto (H : Subgroup W.M) (hH : (μ (W := W)).range ≤ H) :
    Multiplicative W.Point ⧸ (nsmulAddMonoidHom (α := W.Point) 2).range.toSubgroup →* H :=
  (Subgroup.inclusion hH).comp (quotientTwoEquivRange W).toMonoidHom

theorem descentInto_injective (H : Subgroup W.M) (hH : (μ (W := W)).range ≤ H) :
    Function.Injective (descentInto W H hH) :=
  (Subgroup.inclusion_injective hH).comp (quotientTwoEquivRange W).injective

theorem index_two_le_card (H : Subgroup W.M) (hH : (μ (W := W)).range ≤ H) [Finite H] :
    (nsmulAddMonoidHom (α := W.Point) 2).range.index ≤ Nat.card H := by
  rw [← AddSubgroup.index_toSubgroup, Subgroup.index]
  exact Nat.card_le_card_of_injective _ (descentInto_injective W H hH)

theorem two_pow_finrank_mul_card_le [AddGroup.FG W.Point] (H : Subgroup W.M)
    (hH : (μ (W := W)).range ≤ H) [Finite H] :
    2 ^ Module.finrank ℤ W.Point * Nat.card (nsmulAddMonoidHom (α := W.Point) 2).ker ≤
      Nat.card H := by
  rw [← AddSubgroup.index_range_nsmul_of_fg_stoll W.Point two_ne_zero]
  exact index_two_le_card W H hH

theorem card_ker_two_pos : 0 < Nat.card (nsmulAddMonoidHom (α := W.Point) 2).ker := by
  rw [card_ker_nsmul_two]; omega

theorem finrank_eq_zero_of_card_le [AddGroup.FG W.Point] (H : Subgroup W.M)
    (hH : (μ (W := W)).range ≤ H) [Finite H]
    (hmin : Nat.card H ≤ Nat.card (nsmulAddMonoidHom (α := W.Point) 2).ker) :
    Module.finrank ℤ W.Point = 0 := by
  have h := (two_pow_finrank_mul_card_le W H hH).trans hmin
  have hc := card_ker_two_pos W
  have h1 : 2 ^ Module.finrank ℤ W.Point ≤ 1 := by
    by_contra hlt
    push Not at hlt
    have := Nat.mul_lt_mul_of_pos_right hlt hc
    omega
  by_contra hne
  have : 2 ≤ 2 ^ Module.finrank ℤ W.Point :=
    Nat.le_self_pow hne 2
  omega

end Descent

end ManinKP.KPSelmer

namespace ManinKP.KPSelmer

open WeierstrassCurve WeierstrassCurve.Affine Polynomial IsDedekindDomain NumberField
open scoped WeierstrassCurve.Affine

section Local

variable {K : Type*} [Field K] (W : Affine K) (F : Type*) [Field F] [Algebra K F]

theorem f_baseChange : (W⁄F).f = W.f.map (algebraMap K F) := by
  simp [f, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]

/-- The ring map `K[X]/(f) → F[X]/(f)` induced by `K → F`. -/
noncomputable def baseA : W.A →+* (W⁄F).A :=
  AdjoinRoot.lift ((AdjoinRoot.of (W⁄F).f).comp (algebraMap K F)) (AdjoinRoot.root (W⁄F).f) (by
    rw [← eval₂_map, ← f_baseChange]; exact AdjoinRoot.eval₂_root _)

theorem baseA_mk (p : K[X]) :
    baseA W F (AdjoinRoot.mk W.f p) = AdjoinRoot.mk (W⁄F).f (p.map (algebraMap K F)) := by
  rw [baseA, AdjoinRoot.lift_mk, ← eval₂_map, ← AdjoinRoot.aeval_eq]
  rfl

/-- Localisation of square classes: `W.M → (W⁄F).M`. -/
noncomputable def locMap : W.M →* (W⁄F).M :=
  Units.modPow.map (baseA W F).toMonoidHom 2

theorem eval_f_baseChange (x : K) :
    (W⁄F).f.eval (algebraMap K F x) = algebraMap K F (W.f.eval x) := by
  rw [f_baseChange, eval_map, eval₂_at_apply]

instance isElliptic_baseChange [W.IsElliptic] : (W⁄F).IsElliptic :=
  inferInstanceAs (WeierstrassCurve.map W (algebraMap K F)).IsElliptic

instance isCharNeTwoNF_baseChange [W.IsCharNeTwoNF] : (W⁄F).IsCharNeTwoNF :=
  ⟨by simp [IsCharNeTwoNF.a₁ (W := W)], by simp [IsCharNeTwoNF.a₃ (W := W)]⟩

variable [DecidableEq K] [DecidableEq F] [W.IsElliptic] [W.IsCharNeTwoNF]

theorem locMap_μX (x : K) : locMap W F (W.μX x) = (W⁄F).μX (algebraMap K F x) := by
  by_cases hx : W.f.eval x = 0
  · have hx' : (W⁄F).f.eval (algebraMap K F x) = 0 := by
      rw [eval_f_baseChange, hx, map_zero]
    rw [μX_of_eval_f_eq_zero hx, μX_of_eval_f_eq_zero hx', locMap, Units.modPow.map_unit]
    congr 1
    ext
    simp only [IsUnit.unit_spec, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
    rw [baseA_mk]
    congr 1
    simp [fCofactor, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]
  · have hx' : (W⁄F).f.eval (algebraMap K F x) ≠ 0 := by
      rw [eval_f_baseChange]; exact (_root_.map_ne_zero _).mpr hx
    rw [μX_of_eval_f_ne_zero hx, μX_of_eval_f_ne_zero hx', locMap, Units.modPow.map_unit]
    congr 1
    ext
    simp only [IsUnit.unit_spec, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
    rw [baseA_mk]
    congr 1
    simp

theorem locMap_μ_mem_range (P : W.Point) :
    locMap W F (μ (W := W) (.ofAdd P)) ∈ (μ (W := W⁄F)).range := by
  rw [μ_apply]
  match P with
  | 0 => exact ⟨1, by simp⟩
  | .some x y h =>
    refine ⟨.ofAdd (Point.some (algebraMap K F x) (algebraMap K F y)
      ((W.map_nonsingular (algebraMap K F).injective x y).mpr h)), ?_⟩
    rw [μ_apply, μ₀_some, locMap_μX]
    exact μ₀_some (W := W⁄F) _

end Local

end ManinKP.KPSelmer

namespace ManinKP.KPSelmer

open WeierstrassCurve WeierstrassCurve.Affine Polynomial IsDedekindDomain NumberField
open scoped WeierstrassCurve.Affine

section SelmerOf

variable {K : Type*} [Field K] [DecidableEq K] (W : Affine K) [W.IsElliptic] [W.IsCharNeTwoNF]

open Classical in
/-- The subgroup of `W.M = (K[X]/f)ˣ/squares` cut out by the local conditions at a family of
field extensions `K → F i`: the image of the class in `(W⁄F i).M` lies in the image of the local
descent map `μ` of `W⁄F i`. -/
noncomputable def selmerOf {ι : Type*} (F : ι → Type*) [∀ i, Field (F i)]
    [∀ i, Algebra K (F i)] : Subgroup W.M :=
  ⨅ i, (μ (W := W⁄(F i))).range.comap (locMap W (F i))

theorem range_μ_le_selmerOf {ι : Type*} (F : ι → Type*) [∀ i, Field (F i)]
    [∀ i, Algebra K (F i)] : (μ (W := W)).range ≤ selmerOf W F := by
  classical
  rintro _ ⟨P, rfl⟩
  obtain ⟨P, rfl⟩ := Multiplicative.ofAdd.surjective P
  simp only [selmerOf, Subgroup.mem_iInf]
  intro i
  rw [Subgroup.mem_comap]
  convert locMap_μ_mem_range W (F i) P

end SelmerOf

section NumberField

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K] (W : Affine K) [W.IsElliptic]
  [W.IsCharNeTwoNF]

/-- **The `2`-Selmer group** `Sel₂(E/K) ⊆ (K[X]/f)ˣ/squares` of `E : y² = f(x)` over a number
field, in Stoll's terms: Stoll's `A(S,2)` for `S` = his `badPrimes`, intersected with the local
conditions at every finite place (completions `v.adicCompletion K`) and every infinite place
(completions `v.Completion`). -/
noncomputable def twoSelmer : Subgroup W.M :=
  W.selmerGroupA (𝓞 K) (W.badPrimes (𝓞 K)) ⊓
    selmerOf W (fun v : HeightOneSpectrum (𝓞 K) => v.adicCompletion K) ⊓
    selmerOf W (fun v : InfinitePlace K => v.Completion)

/-- (a) The image of the descent map lies in the `2`-Selmer group. -/
theorem range_μ_le_twoSelmer : (μ (W := W)).range ≤ twoSelmer W :=
  le_inf (le_inf (W.range_μ_le_selmerGroupA (𝓞 K) (W.badPrimes (𝓞 K))
      (fun _ hv ↦ W.valuation_a₂_le_one_of_notMem_badPrimes (𝓞 K) hv)
      (fun _ hv ↦ W.valuation_a₄_le_one_of_notMem_badPrimes (𝓞 K) hv)
      (fun _ hv ↦ W.valuation_a₆_le_one_of_notMem_badPrimes (𝓞 K) hv)
      (fun _ hv ↦ W.valuation_discr_eq_one_of_notMem_badPrimes (𝓞 K) hv))
    (range_μ_le_selmerOf W _)) (range_μ_le_selmerOf W _)

instance finite_twoSelmer : Finite (twoSelmer W) := by
  have (p : W.f.Factors_stoll) : Finite (ClassGroup (W.ringOfIntegersFactor (𝓞 K) p)) :=
    NumberField.finite_classGroup_integralClosure K (AdjoinRoot (p : Polynomial K))
  have (p : W.f.Factors_stoll) : Group.FG (W.ringOfIntegersFactor (𝓞 K) p)ˣ :=
    NumberField.fg_units_integralClosure K (AdjoinRoot (p : Polynomial K))
  have := W.finite_selmerGroupA (𝓞 K) (W.badPrimes (𝓞 K)) (W.finite_badPrimes _)
  exact Finite.of_injective _ (Subgroup.inclusion_injective
    (inf_le_left.trans inf_le_left : twoSelmer W ≤ W.selmerGroupA (𝓞 K) (W.badPrimes (𝓞 K))))

instance fg_point_nf : AddGroup.FG W.Point := fg_point_of_numberField (W := W)

/-- (a) `E(K)/2E(K)` injects into `Sel₂(E/K)`. -/
noncomputable def descentTwoSelmer :
    Multiplicative W.Point ⧸ (nsmulAddMonoidHom (α := W.Point) 2).range.toSubgroup →*
      twoSelmer W :=
  descentInto W (twoSelmer W) (range_μ_le_twoSelmer W)

theorem descentTwoSelmer_injective : Function.Injective (descentTwoSelmer W) :=
  descentInto_injective W _ _

/-- (b) `2 ^ rank E(K) · #E(K)[2] ≤ #Sel₂(E/K)`. -/
theorem two_pow_finrank_mul_card_le_twoSelmer :
    2 ^ Module.finrank ℤ W.Point * Nat.card (nsmulAddMonoidHom (α := W.Point) 2).ker ≤
      Nat.card (twoSelmer W) :=
  two_pow_finrank_mul_card_le W _ (range_μ_le_twoSelmer W)

/-- (b), `F₂`-dimension form: `rank E(K) + dim E(K)[2] ≤ dim Sel₂(E/K)`, with `dim = log₂ #`. -/
theorem finrank_add_log_le_twoSelmer :
    Module.finrank ℤ W.Point + Nat.log 2 (Nat.card (nsmulAddMonoidHom (α := W.Point) 2).ker) ≤
      Nat.log 2 (Nat.card (twoSelmer W)) := by
  have hc := card_ker_two_pos W
  have key : ∀ r c : ℕ, c ≠ 0 → Nat.log 2 (2 ^ r * c) = r + Nat.log 2 c := by
    intro r c hc0
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ, mul_assoc, mul_comm 2 c, ← mul_assoc,
        Nat.log_mul_base one_lt_two (by positivity), ih]
      ring
  rw [← key _ _ hc.ne']
  exact Nat.log_mono_right (two_pow_finrank_mul_card_le_twoSelmer W)

/-- **Selmer minimality** (the hypothesis lane 8 targets): `#Sel₂(E/K) ≤ #E(K)[2]`
(equivalently `=`, by (b)); for full rational `2`-torsion this says `#Sel₂(E/K) = 4`. -/
def TwoSelmerMinimal : Prop :=
  Nat.card (twoSelmer W) ≤ Nat.card (nsmulAddMonoidHom (α := W.Point) 2).ker

/-- (b) Minimal `2`-Selmer group forces rank `0`. -/
theorem finrank_eq_zero_of_twoSelmerMinimal (h : TwoSelmerMinimal W) :
    Module.finrank ℤ W.Point = 0 :=
  finrank_eq_zero_of_card_le W _ (range_μ_le_twoSelmer W) h

omit [NumberField K] in
/-- With full rational `2`-torsion (three roots of `f` in `K`), `#E(K)[2] = 4`. -/
theorem card_ker_two_of_three_roots (h : Nat.card {x : K // W.f.eval x = 0} = 3) :
    Nat.card (nsmulAddMonoidHom (α := W.Point) 2).ker = 4 := by
  rw [card_ker_nsmul_two, h]

theorem twoSelmerMinimal_iff_of_three_roots (h : Nat.card {x : K // W.f.eval x = 0} = 3) :
    TwoSelmerMinimal W ↔ Nat.card (twoSelmer W) ≤ 4 := by
  rw [TwoSelmerMinimal, card_ker_two_of_three_roots W h]

end NumberField

end ManinKP.KPSelmer

