module

public import Mathproof.Manin72Full.DischargeKummerOrth
public import Mathproof.Manin72Full.ZywinaIsogenyDescent

@[expose] public section

/-! # Lane P3c: the local size bound `|K_v^×/□| ≤ |Im δ̂|·|Im δ|` from `|E/2E| = |E[2]|·|O/2O|`

With lane 7's explicit 2-isogeny `φ : E → E'`, its dual `φ̂` (`φ̂ ∘ φ = 2`) and the descent
`ker δ = φ(E(F))` (`ker_isoKummer`, Silverman X.4.9):

* `|Im δ| = [E'(F) : φE(F)]` (`index_range_phi`) and `|Im δ̂| = [E(F) : φ̂E'(F)]`
  (`index_range_phiHat`, via the twist invariance `kummerImage (4α) (16β) = kummerImage α β`);
* `[E' : φE]·[E : φ̂E'] = r·[E : 2E]` with `r = [φE + ker φ̂ : φE] ∈ {1, 2}`, and `r·|E[2]| ≥ 4`
  (if `T' ∉ φE` then `r = 2`; if `T' = φP` then `0, T, P, P + T` are four points of `E[2]`).

So `KummerSizeLower F` follows from `TwoDivisionCount F W`:
`4·[W(F) : 2W(F)] = |W(F)[2]|·|F^×/F^×²|` (with `W(F)[2]` finite). At a finite place, where
`|K_v^×/K_v^×²| = 4·|O_v/2O_v|` (P3 `card_sqCl_local`), that is
`[E(K_v) : 2E(K_v)] = |E(K_v)[2]|·|O_v/2O_v|`, i.e. TauCeti's
`WeierstrassCurve.index_range_nsmul_eq_natCard_torsionBy_mul` (Silverman VII.6.3; Schaefer–Stoll
§5, `#E(K_v)/pE(K_v) = p^{[K_v:ℚ_p]}·#E(K_v)[p]`, citing Schaefer 2001 Prop. 2.4).
-/

namespace ManinKP.DischargeCassels

open IsDedekindDomain NumberField ManinKP.ZywinaPhiHat ManinKP.ZywinaSelmer
open ManinKP.ZywinaRegions ManinKP.ZywinaKill
open WeierstrassCurve WeierstrassCurve.Affine

section KummerRange

variable {F : Type*} [Field F] [CharZero F] [DecidableEq F] {A B : F} [(isoCurve A B).IsElliptic]

theorem mem_range_kummer_iff (hB : B ≠ 0) (z : Additive (SqCl F)) :
    z ∈ Set.range (kummer A B) ↔ Additive.toMul z ∈ kummerImage A B := by
  constructor
  · rintro ⟨P, rfl⟩
    show Additive.toMul (kummer A B P) ∈ Subgroup.closure (kummerSet A B)
    rcases P with _ | ⟨x, y, hxy⟩
    · have h0 : kummer A B Point.zero = 0 := map_zero (kummer A B)
      rw [h0]
      exact Subgroup.one_mem _
    · by_cases hx : x = 0
      · subst hx
        rw [kummer_some_zero hxy hB]
        exact Subgroup.subset_closure (Or.inl (sqClass_of_ne hB).symm)
      · rw [kummer_some hxy hx]
        exact Subgroup.subset_closure
          (Or.inr ⟨x, y, hx, iso_equation_iff.mp hxy.1, (sqClass_of_ne hx).symm⟩)
  · intro hz
    suffices H : ∀ c ∈ Subgroup.closure (kummerSet A B),
        Additive.ofMul c ∈ Set.range (kummer A B) from H (Additive.toMul z) hz
    intro c hc
    induction hc using Subgroup.closure_induction with
    | mem c hc =>
      rcases hc with rfl | ⟨x, y, hx, hxy, rfl⟩
      · refine ⟨isoT A B, ?_⟩
        rw [isoT, kummer_some_zero _ hB, sqClass_of_ne hB]
      · refine ⟨.some x y (equation_iff_nonsingular.mp (iso_equation_iff.mpr hxy)), ?_⟩
        rw [kummer_some _ hx, sqClass_of_ne hx]
    | one => exact ⟨0, by rw [map_zero]; rfl⟩
    | mul a b _ _ ha hb =>
      obtain ⟨P, hP⟩ := ha
      obtain ⟨Q, hQ⟩ := hb
      exact ⟨P + Q, by rw [map_add, hP, hQ]; rfl⟩
    | inv a _ ha =>
      obtain ⟨P, hP⟩ := ha
      exact ⟨-P, by rw [map_neg, hP]; rfl⟩

theorem card_range_kummer (hB : B ≠ 0) :
    Nat.card (Set.range (kummer A B)) = Nat.card (kummerImage A B) :=
  Nat.card_congr (Equiv.subtypeEquiv Additive.toMul (fun z => mem_range_kummer_iff hB z))

set_option maxHeartbeats 4000000 in
theorem index_ker_kummer (hB : B ≠ 0) :
    (kummer A B).ker.index = Nat.card (kummerImage A B) := by
  -- re-bundle `kummer` with the `AddGroup`-derived codomain structure that `index_ker` expects
  let f := AddMonoidHom.mk' (fun P : (isoCurve A B).toAffine.Point =>
    (kummer A B P : Additive (SqCl F))) (fun P Q => map_add (kummer A B) P Q)
  have hker : (kummer A B).ker = f.ker := by
    ext P
    exact Iff.rfl
  have hrange : (f.range : Set (Additive (SqCl F))) = Set.range (kummer A B) := by
    rw [AddMonoidHom.coe_range]
    rfl
  rw [hker, AddSubgroup.index_ker f]
  -- v4.36 port: `Equiv.setCongr` changed signature; transport the cardinality along `hrange` directly
  exact (congrArg (fun s : Set (Additive (SqCl F)) => Nat.card s) hrange).trans (card_range_kummer hB)

end KummerRange

section Index

theorem index_map_of_bijective {G G' : Type*} [AddGroup G] [AddGroup G'] (f : G →+ G')
    (hf : Function.Bijective f) (H : AddSubgroup G) : (H.map f).index = H.index := by
  rw [AddSubgroup.index_map, (AddMonoidHom.ker_eq_bot_iff f).2 hf.1, sup_bot_eq,
    AddMonoidHom.range_eq_top.2 hf.2, AddSubgroup.index_top, mul_one]

variable {F : Type*} [Field F] [CharZero F] [DecidableEq F] {α β : F}

/-- `|Im δ| = [E'(F) : φE(F)]`. -/
theorem index_range_phi (h : β * (α ^ 2 - 4 * β) ≠ 0) :
    (phi α β h).range.index = Nat.card (kummerImage (-2 * α) (α ^ 2 - 4 * β)) := by
  haveI : (isoCurve (-2 * α) (α ^ 2 - 4 * β)).IsElliptic := isoCurve_isElliptic (iso_disc' h)
  rw [← ker_isoKummer h]
  exact index_ker_kummer (A := -2 * α) (B := α ^ 2 - 4 * β) (right_ne_zero_of_mul h)

/-- `|Im δ̂| = [E(F) : φ̂E'(F)]`. -/
theorem index_range_phiHat (h : β * (α ^ 2 - 4 * β) ≠ 0) :
    (phiHat α β h).range.index = Nat.card (kummerImage α β) := by
  haveI := isoCurve_isElliptic h
  have h1 := iso_disc' h
  haveI : (isoCurve (-2 * α) (α ^ 2 - 4 * β)).IsElliptic := isoCurve_isElliptic h1
  have hr : (phiHat α β h).range = ((phi (-2 * α) (α ^ 2 - 4 * β) h1).range.map
      (Point.equivOfEq (isoScale_smul α β).symm).toAddMonoidHom).map
        (Point.mapVariableChange (isoCurve α β) isoScale) := by
    change ((Point.mapVariableChange (isoCurve α β) isoScale).comp
      ((Point.equivOfEq (isoScale_smul α β).symm).toAddMonoidHom.comp
        (phi (-2 * α) (α ^ 2 - 4 * β) h1))).range = _
    rw [AddMonoidHom.range_comp, AddMonoidHom.range_comp]
  rw [hr, index_map_of_bijective (Point.mapVariableChange (isoCurve α β) isoScale)
      ⟨Point.mapVariableChangeFun_injective _ _,
        (Point.equivVariableChange_stoll (isoCurve α β) isoScale).surjective⟩,
    index_map_of_bijective (Point.equivOfEq (isoScale_smul α β).symm).toAddMonoidHom
      (Point.equivOfEq (isoScale_smul α β).symm).bijective,
    index_range_phi h1]
  have e1 : -2 * (-2 * α) = (2 : F) ^ 2 * α := by ring
  have e2 : (-2 * α) ^ 2 - 4 * (α ^ 2 - 4 * β) = (2 : F) ^ 4 * β := by ring
  rw [e1, e2, ZywinaDyadic.kummerImage_twist_sq two_ne_zero]

end Index

section Size

variable {F : Type*} [Field F] [CharZero F] [DecidableEq F]

/-- `4·[W(F) : 2W(F)] = |W(F)[2]|·|F^×/F^×²|`, with `W(F)[2]` finite. At a finite place `v` this
is `[E(K_v) : 2E(K_v)] = |E(K_v)[2]|·|O_v/2O_v|` (Silverman VII.6.3; TauCeti
`WeierstrassCurve.index_range_nsmul_eq_natCard_torsionBy_mul`). -/
def TwoDivisionCount (F : Type*) [Field F] [DecidableEq F] (W : WeierstrassCurve F)
    [W.IsElliptic] : Prop :=
  Finite (nsmulAddMonoidHom (α := W.toAffine.Point) 2).ker ∧
    4 * (nsmulAddMonoidHom (α := W.toAffine.Point) 2).range.index =
      Nat.card (nsmulAddMonoidHom (α := W.toAffine.Point) 2).ker * Nat.card (SqCl F)

theorem sizeLower_of_twoDivision {α β : F} (h : β * (α ^ 2 - 4 * β) ≠ 0)
    (hT : haveI := isoCurve_isElliptic h; TwoDivisionCount F (isoCurve α β)) :
    Nat.card (SqCl F) ≤
      Nat.card (kummerImage α β) * Nat.card (kummerImage (-2 * α) (α ^ 2 - 4 * β)) := by
  haveI := isoCurve_isElliptic h
  haveI : (isoCurve (-2 * α) (α ^ 2 - 4 * β)).IsElliptic := isoCurve_isElliptic (iso_disc' h)
  obtain ⟨hfin, hcount⟩ := hT
  rw [← index_range_phiHat h, ← index_range_phi h]
  set H := (phi α β h).range with hH_def
  set Kψ := (phiHat α β h).ker with hK_def
  set two := nsmulAddMonoidHom (α := (isoCurve α β).toAffine.Point) 2 with htwo
  have hmap : two.range = H.map (phiHat α β h) := by
    rw [AddMonoidHom.map_range, phiHat_comp_phi]
    congr 1
  have hidx : (H.map (phiHat α β h)).index = (H ⊔ Kψ).index * (phiHat α β h).range.index :=
    AddSubgroup.index_map _ _
  have hHi : H.index = H.relIndex (Kψ ⊔ H) * (H ⊔ Kψ).index := by
    rw [← AddSubgroup.relIndex_mul_index (le_sup_right : H ≤ Kψ ⊔ H), sup_comm]
  have hprod : H.index * (phiHat α β h).range.index = H.relIndex (Kψ ⊔ H) * two.range.index := by
    rw [hHi, hmap, hidx]; ring
  have e1 : Nat.card (Kψ ⧸ H.addSubgroupOf Kψ) = H.relIndex (Kψ ⊔ H) :=
    Nat.card_congr (QuotientAddGroup.quotientInfEquivSumNormalQuotient Kψ H).toEquiv
  haveI : Finite Kψ := Nat.finite_of_card_ne_zero (by rw [card_ker_phiHat h]; norm_num)
  -- the 2-torsion point `T = (0,0)` of `E`
  have hT0 : isoT α β ≠ 0 := Point.some_ne_zero _
  have hTk : isoT α β ∈ two.ker := by
    rw [AddMonoidHom.mem_ker, htwo, nsmulAddMonoidHom_apply, two_nsmul, isoT_add_isoT]
  have key : 4 ≤ H.relIndex (Kψ ⊔ H) * Nat.card two.ker := by
    by_cases hT' : (isoT (-2 * α) (α ^ 2 - 4 * β) : (isoCurve' α β).toAffine.Point) ∈ H
    · obtain ⟨P, hP⟩ := hT'
      have hrel : 1 ≤ H.relIndex (Kψ ⊔ H) := by rw [← e1]; exact Nat.card_pos
      have hT'0 : (isoT (-2 * α) (α ^ 2 - 4 * β) : (isoCurve' α β).toAffine.Point) ≠ 0 :=
        Point.some_ne_zero _
      have hPk : P ∈ two.ker := by
        rw [AddMonoidHom.mem_ker, htwo, nsmulAddMonoidHom_apply]
        have := congrArg (fun f => f P) (phiHat_comp_phi h)
        simp only [AddMonoidHom.comp_apply, AddMonoidHom.smul_apply, AddMonoidHom.id_apply]
          at this
        rw [← this, hP]
        exact (phiHat_eq_zero_iff h _).2 (Or.inr rfl)
      have hP0 : P ≠ 0 := by
        rintro rfl
        rw [map_zero] at hP
        exact hT'0 hP.symm
      have hPT : P ≠ isoT α β := by
        rintro rfl
        rw [(phi_eq_zero_iff h _).2 (Or.inr rfl)] at hP
        exact hT'0 hP.symm
      have hnegT : -isoT α β = isoT α β := neg_eq_of_add_eq_zero_left isoT_add_isoT
      have hPT0 : P + isoT α β ≠ 0 := by
        intro e
        apply hPT
        rw [← hnegT]
        exact eq_neg_of_add_eq_zero_left e
      have hPTT : P + isoT α β ≠ isoT α β := fun e => hP0 (by simpa using e)
      have hPTP : P + isoT α β ≠ P := fun e => hT0 (by simpa using e)
      let g : Fin 4 → two.ker := fun i =>
        ⟨![0, isoT α β, P, P + isoT α β] i, by
          fin_cases i
          · exact zero_mem _
          · exact hTk
          · exact hPk
          · exact add_mem hPk hTk⟩
      have hg : Function.Injective g := by
        intro i j hij
        have hv := congrArg Subtype.val hij
        fin_cases i <;> fin_cases j <;>
          simp [g, hT0, hT0.symm, hP0, hP0.symm, hPT, hPT.symm, hPT0, hPT0.symm, hPTT,
            hPTT.symm, hPTP, hPTP.symm] at hv ⊢
      have h4 : 4 ≤ Nat.card two.ker := by
        simpa using Nat.card_le_card_of_injective g hg
      calc 4 = 1 * 4 := by ring
        _ ≤ _ := Nat.mul_le_mul hrel h4
    · have hinf : H.addSubgroupOf Kψ = ⊥ := by
        rw [eq_bot_iff]
        rintro ⟨q, hq⟩ hqH
        rw [AddSubgroup.mem_addSubgroupOf] at hqH
        rw [AddSubgroup.mem_bot]
        rcases (phiHat_eq_zero_iff h q).mp hq with h0 | h0
        · exact Subtype.ext h0
        · exact absurd (h0 ▸ hqH) hT'
      have hrel : H.relIndex (Kψ ⊔ H) = 2 := by
        rw [← e1, hinf, Nat.card_congr (QuotientAddGroup.quotientBot).toEquiv]
        exact card_ker_phiHat h
      have h2 : 1 < Nat.card two.ker := by
        rw [AddSubgroup.one_lt_card_iff_ne_bot]
        intro hb
        have := hTk
        rw [hb, AddSubgroup.mem_bot] at this
        exact hT0 this
      rw [hrel]
      omega
  have hc0 : 0 < Nat.card two.ker := Nat.card_pos
  have h1 : Nat.card two.ker * Nat.card (SqCl F) ≤
      Nat.card two.ker * (H.index * (phiHat α β h).range.index) := by
    rw [← hcount, hprod]
    calc 4 * two.range.index ≤ (H.relIndex (Kψ ⊔ H) * Nat.card two.ker) * two.range.index :=
          Nat.mul_le_mul_right _ key
      _ = Nat.card two.ker * (H.relIndex (Kψ ⊔ H) * two.range.index) := by ring
  have := Nat.le_of_mul_le_mul_left h1 hc0
  rwa [mul_comm] at this

theorem kummerSizeLower_of_twoDivision
    (hT : ∀ (W : WeierstrassCurve F) [W.IsElliptic], TwoDivisionCount F W) :
    KummerSizeLower F := fun α β h => by
  haveI := isoCurve_isElliptic h
  exact sizeLower_of_twoDivision h (hT _)

end Size

section Global

/-- **Remaining (iii), sharpened**: `4·[E(K_v) : 2E(K_v)] = |E(K_v)[2]|·|K_v^×/K_v^×²|` (and
`E(K_v)[2]` finite) for every elliptic curve over every finite completion of a number field.
Since `|K_v^×/K_v^×²| = 4·|O_v/2O_v|` (P3 `DischargeDyadic.card_sqCl_local`), this is
`[E(K_v) : 2E(K_v)] = |E(K_v)[2]|·|O_v/2O_v|`: Silverman AEC VII.6.3 / Schaefer 1996 Lemma 3.8;
TauCeti `WeierstrassCurve.index_range_nsmul_eq_natCard_torsionBy_mul`
(`TauCeti/AlgebraicGeometry/EllipticCurve/Affine/Point/Index/NSmul.lean`). -/
def TwoDivisionIndexFinite : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    [DecidableEq (v.adicCompletion K)] (W : WeierstrassCurve (v.adicCompletion K)) [W.IsElliptic],
    TwoDivisionCount (v.adicCompletion K) W

theorem kummerSizeFinite_of_twoDivision (hT : TwoDivisionIndexFinite) : KummerSizeFinite := by
  intro K _ _ v
  classical
  haveI : CharZero (v.adicCompletion K) :=
    (RingHom.charZero_iff (algebraMap K (v.adicCompletion K)).injective).1 inferInstance
  exact kummerSizeLower_of_twoDivision (hT K v)

/-- **Cassels' Selmer-ratio formula** from QR, MF, the dyadic norm index and
`TwoDivisionIndexFinite`. -/
theorem casselsSelmerRatio_of_twoDivision (hQR : QuadraticReciprocityK)
    (hMF : MultiquadraticFrobenius) (hDy : DyadicQuadraticNormIndex)
    (hT : TwoDivisionIndexFinite) : CasselsSelmerRatio :=
  casselsSelmerRatio_of_size hQR hMF hDy (kummerSizeFinite_of_twoDivision hT)

end Global

end ManinKP.DischargeCassels

