module

public import Mathproof.Manin72Full.DischargeKummerSize
public import Mathproof.Manin72Full.DischargeCasselsDyadicTau
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.NSmul
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.NSmul
public import TauCeti.NumberTheory.LocalField.SquareClass
import all TauCeti.NumberTheory.LocalField.SquareClass
public import TauCeti.NumberTheory.LocalField.NatCastValuation
import all TauCeti.NumberTheory.LocalField.NatCastValuation
public import TauCeti.RingTheory.DiscreteValuationRing.Basic
import all TauCeti.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.Algebra.Group.PowMonoidHom
import all TauCeti.Algebra.Group.PowMonoidHom
public import TauCeti.Algebra.Module.Torsion.Int
import all TauCeti.Algebra.Module.Torsion.Int

@[expose] public section

/-! # Lane P3c (v4.36 only): `TwoDivisionIndexFinite` from native TauCeti

`[E(K_v) : 2E(K_v)] = |E(K_v)[2]|·|O_v/2O_v|` is TauCeti's
`WeierstrassCurve.index_range_nsmul_eq_natCard_torsionBy_mul` (formal groups + Tate's algorithm),
and `|K_v^×/K_v^×²| = 4·|𝓀|^{v(2)}` is `TauCeti.card_squareClass`. The two exponents are matched by
`TauCeti.span_natCast_eq_maximalIdeal_pow` and
`TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow`, transported along
`integerEquivAdicCompletionIntegers : 𝒪[K_v] ≃+* O_v`.
Finiteness of `E(K_v)[2]` is `WeierstrassCurve.finite_primaryComponent`.
-/

namespace ManinKP.DischargeCasselsTau

open IsDedekindDomain NumberField ManinKP.ZywinaPhiHat ManinKP.ZywinaSelmer
open ManinKP.DischargeCassels ValuativeRel

variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

/-- `|O_v/2O_v| = |𝓀_v|^{v(2)}`. -/
theorem natCard_adicCompletionIntegers_quot_two [Finite (𝓞 K ⧸ v.asIdeal)]
    (hn : ((2 : ℕ) : v.adicCompletion K) ≠ 0) :
    Nat.card (v.adicCompletionIntegers K ⧸
        Ideal.span {((2 : ℕ) : v.adicCompletionIntegers K)}) =
      Nat.card 𝓀[v.adicCompletion K] ^ TauCeti.natCastValuation (v.adicCompletion K) 2 hn := by
  let e : 𝒪[v.adicCompletion K] ≃+* v.adicCompletionIntegers K :=
    v.integerEquivAdicCompletionIntegers
  have hmap : Ideal.span {((2 : ℕ) : v.adicCompletionIntegers K)} =
      (Ideal.span {((2 : ℕ) : 𝒪[v.adicCompletion K])}).map (e : _ →+* _) := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  rw [Nat.card_congr (Ideal.quotientEquiv _ _ e hmap).toEquiv.symm,
    TauCeti.span_natCast_eq_maximalIdeal_pow (v.adicCompletion K) 2 hn,
    TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow]

/-- `|K_v^×/K_v^×²| = 4·|O_v/2O_v|`. -/
theorem natCard_sqCl_eq_four_mul [Finite (𝓞 K ⧸ v.asIdeal)] :
    Nat.card (SqCl (v.adicCompletion K)) =
      4 * Nat.card (v.adicCompletionIntegers K ⧸
        Ideal.span {((2 : ℕ) : v.adicCompletionIntegers K)}) := by
  have h2 : (2 : v.adicCompletion K) ≠ 0 := DischargeReciprocity.two_ne_zero_of_algebra (K := K)
  have hn : ((2 : ℕ) : v.adicCompletion K) ≠ 0 := by exact_mod_cast h2
  rw [natCard_adicCompletionIntegers_quot_two v hn]
  rw [show Nat.card (SqCl (v.adicCompletion K)) =
      Nat.card (TauCeti.MultiplicativeSquareClassGroup (v.adicCompletion K)) from
    Nat.card_congr (QuotientGroup.quotientMulEquivOfEq
      (TauCeti.square_eq_range_powMonoidHom (G := (v.adicCompletion K)ˣ)).symm).toEquiv]
  exact TauCeti.card_squareClass h2

/-- **`TwoDivisionCount` at every finite place, PROVED from TauCeti.** -/
theorem twoDivisionCount_adic [DecidableEq (v.adicCompletion K)]
    (W : WeierstrassCurve (v.adicCompletion K)) [W.IsElliptic] :
    TwoDivisionCount (v.adicCompletion K) W := by
  haveI : Finite (𝓞 K ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  have hn : ((2 : ℕ) : 𝓞 K) ≠ 0 := by norm_num
  refine ⟨?_, ?_⟩
  · haveI := W.finite_primaryComponent v hn
    refine Finite.of_injective
      (fun x : (nsmulAddMonoidHom (α := W.toAffine.Point) 2).ker =>
        (⟨x.1, AddCommGroup.mem_primaryComponent.2 ⟨1, by
          have h : (2 : ℕ) • (x.1 : W.toAffine.Point) = 0 := AddMonoidHom.mem_ker.1 x.2
          simpa using h⟩⟩ :
          AddCommGroup.primaryComponent W.toAffine.Point 2)) ?_
    intro x y hxy
    exact Subtype.ext (Subtype.mk.inj hxy)
  · rw [W.index_range_nsmul_eq_natCard_torsionBy_mul v hn,
      ← TauCeti.natCard_ker_nsmulAddMonoidHom_eq_natCard_torsionBy, natCard_sqCl_eq_four_mul v]
    ring

/-- **`TwoDivisionIndexFinite` PROVED** (v4.36, native TauCeti). -/
theorem twoDivisionIndexFinite_proved : TwoDivisionIndexFinite :=
  fun _ _ _ v _ W _ => twoDivisionCount_adic v W

/-- **Cassels' Selmer-ratio formula** from QR and MF alone (the local package is discharged). -/
theorem casselsSelmerRatio_of_QR_MF (hQR : QuadraticReciprocityK)
    (hMF : MultiquadraticFrobenius) : CasselsSelmerRatio :=
  casselsSelmerRatio_of_twoDivision hQR hMF dyadicQuadraticNormIndex_proved
    twoDivisionIndexFinite_proved

end ManinKP.DischargeCasselsTau

