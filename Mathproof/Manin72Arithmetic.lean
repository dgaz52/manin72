module

public import Mathproof.ManinKPRelative
public import Mathproof.ManinKPSpan
public import Mathproof.ManinKPAssemble

@[expose] public section

namespace ManinKP

open NumberField MvPolynomial
open scoped NumberField

section

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

/-- Two identities of the relative fractions give a fixed forcing modulus
for all the conjugate differences, without choosing generators for ideals. -/
theorem ringOfIntegers_mem_range_of_fraction_identities (a x y z w : 𝓞 L) (s r : K)
    (hs : algebraMap K L s = (relativeForcingValue a : L) *
      (algebraMap K L s * x + y))
    (hr : (a : L) - algebraMap K L r =
      algebraMap K L s * (((a : L) - algebraMap K L r) * z + w)) :
    a ∈ Set.range (RingOfIntegers.mapRingHom (algebraMap K L)) := by
  refine ringOfIntegers_mem_range_of_forcing_dvd a fun σ => ?_
  let S := RingOfIntegers.mapRingHom σ.toRingEquiv.toRingHom
  let f := relativeForcingValue a
  let p := x + y * z
  let q := x + y * S z
  let c := 1 - f * p
  let e := 1 - f * q
  let δ := S a - a
  have hS (a : 𝓞 L) : (S a : L) = σ (a : L) := rfl
  have hs' : (1 - (f : L) * x) * algebraMap K L s = f * y := by
    dsimp only [f]
    linear_combination hs
  have hmake (t u v : L) (h : t = algebraMap K L s * (t * u + v)) :
      (1 - (f : L) * ((x : L) + y * u)) * t = f * y * v := by
    linear_combination (1 - (f : L) * x) * h + (t * u + v) * hs'
  have hc : (c : L) * ((a : L) - algebraMap K L r) = f * y * w :=
    hmake _ _ _ hr
  have hσ := congrArg σ hr
  simp only [map_sub, map_mul, map_add, AlgEquiv.commutes] at hσ
  have he : (e : L) * ((S a : L) - algebraMap K L r) = f * y * S w := by
    dsimp only [e, q]
    push_cast
    simpa only [hS] using hmake _ _ _ hσ
  have hce : c * e * δ = f * (y * (c * S w - e * w)) := by
    apply RingOfIntegers.ext
    push_cast
    change (c : L) * (e : L) * ((S a : L) - a) =
      (f : L) * ((y : L) * ((c : L) * S w - (e : L) * w))
    linear_combination (c : L) * he - (e : L) * hc
  refine ⟨y * (c * S w - e * w) + (p + q - f * p * q) * δ, ?_⟩
  change δ = f * (y * (c * S w - e * w) + (p + q - f * p * q) * δ)
  linear_combination (norm := (dsimp only [c, e]; ring)) hce

end

section

variable {L : Type*} [Field L] [NumberField L]

/-- A field subset defined by a finite polynomial system on all integral
numerator-denominator representatives; zero denominators are excluded. -/
def FractionSystem (S : Set L) : Prop :=
  ∃ (m n : Type) (_ : Finite m) (_ : Finite n)
    (p : m → MvPolynomial (Fin 2 ⊕ n) (𝓞 L)),
    ∀ b d : 𝓞 L, (d ≠ 0 ∧ (b : L) / (d : L) ∈ S) ↔
      ∃ w : n → 𝓞 L, ∀ j, eval (Sum.elim ![b,d] w) (p j) = 0

end

section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

noncomputable def fractionEquations (a : 𝓞 L) (b d c e x y z w : 𝓞 L) : Prop :=
  b = relativeForcingValue a * (b*x + d*y) ∧
    (a*e-c)*d = b*((a*e-c)*z + e*w)

/-- Weak approximation in a form involving only two elementary congruence
certificates. In a Dedekind ring the equations are equivalent to
divisibilities between numerator ideals. -/
def FractionApproximation (S : Set L) : Prop :=
  ∀ j : ℤ, relativeForcingValue (j : 𝓞 L) ≠ 0 →
    ∃ b d c e x y z w : 𝓞 L,
      (d ≠ 0 ∧ (b : L) / (d : L) ∈ S) ∧
      (e ≠ 0 ∧ (c : L) / (e : L) ∈ S) ∧
      fractionEquations (j : 𝓞 L) b d c e x y z w

/-- The two equations yield a Diophantine sandwich, and hence define the
smaller ring of integers after taking finite integral-basis combinations. -/
theorem systemDiophantine_ringOfIntegers_of_fractionApproximation
    (S : Set L) (hS : FractionSystem S)
    (hsub : S ⊆ Set.range (algebraMap K L)) (happrox : FractionApproximation S) :
    SystemDiophantine.{0,0} (Set.range (RingOfIntegers.mapRingHom (algebraMap K L))) := by
  classical
  obtain ⟨m, n, hm, hn, P, hP⟩ := hS
  let : Finite m := hm
  let : Finite n := hn
  let W := Fin 8 ⊕ (Bool × n)
  let U := Unit ⊕ W
  let A : MvPolynomial U (𝓞 L) := X (.inl ())
  let V (i : Fin 8) : MvPolynomial U (𝓞 L) := X (.inr (.inl i))
  let F : MvPolynomial U (𝓞 L) := rename (fun _ : Unit => Sum.inl ()) (relativeForcingPolynomial (L := L))
  let f (i : Bool) : Fin 2 ⊕ n → U :=
    Sum.elim
      (fun j => Sum.inr (Sum.inl (if i then ![2,3] j else ![0,1] j)))
      (fun k => Sum.inr (Sum.inr (i,k)))
  let Q : Fin 2 ⊕ (Bool × m) → MvPolynomial U (𝓞 L) :=
    Sum.elim
      ![V 0 - F * (V 0 * V 4 + V 1 * V 5),
        (A * V 3 - V 2) * V 1 - V 0 * ((A * V 3 - V 2) * V 6 + V 3 * V 7)]
      (fun j => rename (f j.1) (P j.2))
  let T : Set (𝓞 L) := {a | ∃ h : W → 𝓞 L,
    ∀ i, eval (Sum.elim (fun _ => a) h) (F * Q i) = 0}
  have hT : SystemDiophantine.{0,0} T :=
    ⟨_, W, inferInstance, inferInstance, fun i => F * Q i, fun _ => Iff.rfl⟩
  have hF (a : 𝓞 L) (h : W → 𝓞 L) :
      eval (Sum.elim (fun _ => a) h) F = relativeForcingValue a := by
    rw [show F = rename (fun _ : Unit => Sum.inl ()) relativeForcingPolynomial by rfl]
    rw [eval_rename]
    exact eval_relativeForcingPolynomial a
  have hbridge (a : 𝓞 L) (ha : relativeForcingValue a ≠ 0) :
      a ∈ T ↔ ∃ b d c e x y z w : 𝓞 L, (d ≠ 0 ∧ (b : L)/(d : L) ∈ S) ∧
        (e ≠ 0 ∧ (c : L)/(e : L) ∈ S) ∧ fractionEquations a b d c e x y z w := by
    let v (h : W → 𝓞 L) (i : Fin 8) := h (.inl i)
    have heval (h : W → 𝓞 L) (i : Bool) (j : m) :
        eval (Sum.elim (fun _ => a) h) (Q (.inr (i,j))) =
          eval (Sum.elim (if i then ![v h 2, v h 3] else ![v h 0, v h 1])
            (fun k => h (.inr (i,k)))) (P j) := by
      change eval (Sum.elim (fun _ => a) h) (rename (f i) (P j)) = _
      rw [eval_rename]
      apply congrArg (fun g => eval g (P j))
      funext t
      rcases t with t | k
      · cases i <;> refine Fin.cases ?_ (fun j => ?_) t
        all_goals first | rfl | exact Fin.cases rfl (fun j => Fin.elim0 j) j
      · rfl
    have hc0 (h : W → 𝓞 L) :
        eval (Sum.elim (fun _ => a) h) (Q (.inl 0)) = 0 ↔
          v h 0 = relativeForcingValue a * (v h 0 * v h 4 + v h 1 * v h 5) := by
      change eval (Sum.elim (fun _ => a) h) (V 0 - F * (V 0 * V 4 + V 1 * V 5)) = 0 ↔ _
      simp [V, v, hF, sub_eq_zero]
    have hc1 (h : W → 𝓞 L) :
        eval (Sum.elim (fun _ => a) h) (Q (.inl 1)) = 0 ↔
          (a * v h 3 - v h 2) * v h 1 = v h 0 * ((a * v h 3 - v h 2) * v h 6 +
            v h 3 * v h 7) := by
      change eval (Sum.elim (fun _ => a) h)
        ((A * V 3 - V 2) * V 1 - V 0 * ((A * V 3 - V 2) * V 6 + V 3 * V 7)) = 0 ↔ _
      simp [A, V, v, sub_eq_zero]
    have hT' : a ∈ T ↔ ∃ h : W → 𝓞 L, ∀ i, eval (Sum.elim (fun _ => a) h) (Q i) = 0 := by
      change (∃ h : W → 𝓞 L, ∀ i, eval (Sum.elim (fun _ => a) h) (F * Q i) = 0) ↔ _
      simp [hF, ha]
    rw [hT']
    constructor
    · rintro ⟨h, hh⟩
      refine ⟨v h 0, v h 1, v h 2, v h 3, v h 4, v h 5, v h 6, v h 7, ?_, ?_,
        (hc0 h).mp (hh (.inl 0)), (hc1 h).mp (hh (.inl 1))⟩
      · exact (hP _ _).mpr ⟨fun k => h (.inr (false,k)), fun j => by
          simpa only [heval, Bool.false_eq_true, if_false] using hh (.inr (false,j))⟩
      · exact (hP _ _).mpr ⟨fun k => h (.inr (true,k)), fun j => by
          simpa only [heval, if_true] using hh (.inr (true,j))⟩
    · rintro ⟨b,d,c,e,x,y,z,w,hbd,hce,hx,hy⟩
      obtain ⟨u,hu⟩ := (hP b d).mp hbd
      obtain ⟨t,ht⟩ := (hP c e).mp hce
      let h : W → 𝓞 L := Sum.elim ![b,d,c,e,x,y,z,w] (fun p => if p.1 then t p.2 else u p.2)
      refine ⟨h, ?_⟩
      rintro (i | ⟨i,j⟩)
      · refine Fin.cases ((hc0 h).mpr hx) (fun i => ?_) i
        exact Fin.cases ((hc1 h).mpr hy) (fun k => Fin.elim0 k) i
      · cases i
        · simpa [heval, h, v] using hu j
        · simpa [heval, h, v] using ht j
  apply systemDiophantine_ringOfIntegers_of_integer_subset (algebraMap K L) hT
  · rintro a ⟨j,rfl⟩
    by_cases h : relativeForcingValue (j : 𝓞 L) = 0
    · exact ⟨0, fun i => by simp only [map_mul, hF, h, zero_mul]⟩
    · exact (hbridge _ h).mpr (happrox j h)
  · intro a ha
    by_cases h : relativeForcingValue a = 0
    · have hh := mt (relativeForcingValue_ne_zero_iff a).mpr (not_not_intro h)
      push Not at hh
      obtain ⟨j, rfl⟩ := hh
      exact ⟨(2 * j.val : ℕ), map_natCast _ _⟩
    · obtain ⟨b,d,c,e,x,y,z,w,⟨hd,hs⟩,⟨he,hr⟩,hx,hy⟩ := (hbridge a h).mp ha
      obtain ⟨s,hs⟩ := hsub hs
      obtain ⟨r,hr⟩ := hsub hr
      have hdL : (d : L) ≠ 0 := by exact_mod_cast hd
      have heL : (e : L) ≠ 0 := by exact_mod_cast he
      have hxL := congrArg (fun t : 𝓞 L => (t : L)) hx
      have hyL := congrArg (fun t : 𝓞 L => (t : L)) hy
      push_cast at hxL hyL
      refine ringOfIntegers_mem_range_of_fraction_identities a x y z w s r ?_ ?_
      · rw [hs]
        field_simp
        linear_combination hxL
      · rw [hs, hr]
        field_simp
        linear_combination hyL

end


section

variable {L : Type} [Field L] [NumberField L]

/-- Approximate each integer modulo a nonzero rational integer with a
nonzero fraction whose denominator is a unit modulo the modulus. -/
def CoprimeFractionApproximation (S : Set L) : Prop :=
  ∀ j m : ℤ, m ≠ 0 →
    ∃ b d : 𝓞 L, b ≠ 0 ∧ d ≠ 0 ∧ (b : L) / (d : L) ∈ S ∧
      IsCoprime (m : 𝓞 L) d ∧ (m : 𝓞 L) ∣ b - (j : 𝓞 L) * d

/-- A coprime-denominator approximation modulo rational integers gives
both relative equations by two applications of Bézout's identity. -/
theorem fractionApproximation_of_coprimeFractionApproximation
    {S : Set L} (hS : CoprimeFractionApproximation S) :
    FractionApproximation S := by
  intro j hf
  let f := relativeForcingValue (j : 𝓞 L)
  obtain ⟨m, hm, hfm⟩ := exists_ne_zero_int_dvd_of_isIntegral
    (Algebra.IsIntegral.isIntegral f) hf
  obtain ⟨b,d,hb,hd,hs,hmd,hmb⟩ := hS 0 m hm
  have hfb : f ∣ b := hfm.trans (by simpa using hmb)
  obtain ⟨t, ht⟩ := hfb
  obtain ⟨x,y,hxy⟩ := hmd.of_isCoprime_of_dvd_left hfm
  obtain ⟨n,hn,hbn⟩ := exists_ne_zero_int_dvd_of_isIntegral
    (Algebra.IsIntegral.isIntegral b) hb
  obtain ⟨c,e,_,he,hr,hne,hnc⟩ := hS j n hn
  obtain ⟨u,v,huv⟩ := hne.of_isCoprime_of_dvd_left hbn
  have hbc : b ∣ (j : 𝓞 L) * e - c := hbn.trans (by
    simpa only [neg_sub] using dvd_neg.mpr hnc)
  obtain ⟨r, hr'⟩ := hbc
  refine ⟨b,d,c,e,x,y*t,u*d,v*r*d,⟨hd,hs⟩,⟨he,hr⟩,?_,?_⟩
  · change b = f * (b*x+d*(y*t))
    rw [ht]
    linear_combination -(f*t)*hxy
  · rw [hr']
    linear_combination -(b*r*d)*huv

end

/-- Relative sources adequate for the existing Galois descent. -/
def QuadraticCoprimeFractionSystems : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (K : IntermediateField ℚ L), Module.finrank K L = 2 →
    ∃ S : Set L, FractionSystem S ∧
      S ⊆ Set.range (algebraMap K L) ∧ CoprimeFractionApproximation S

theorem quadraticIntegerRingSystems_of_coprimeFractionSystems
    (hq : QuadraticCoprimeFractionSystems) : QuadraticIntegerRingSystems := by
  intro L _ _ _ K hK
  let : IsGalois K L := IsGalois.tower_top_of_isGalois ℚ K L
  obtain ⟨S, hS, hsub, happ⟩ := hq L K hK
  exact systemDiophantine_ringOfIntegers_of_fractionApproximation S hS hsub
    (fractionApproximation_of_coprimeFractionApproximation happ)

theorem manin_bilinear_of_real_and_coprimeFractionSystems {m n p : ℕ}
    (B : (Fin m → ℤ) →ₗ[ℤ] (Fin n → ℤ) →ₗ[ℤ] (Fin p → ℤ)) (hB : B ≠ 0)
    (hreal : TotallyRealIntegerSystems) (hq : QuadraticCoprimeFractionSystems) :
    ¬ ComputablePred (ManinBilinear.rawSat B) :=
  manin_bilinear_of_real_and_quadratic B hB hreal
    (quadraticIntegerRingSystems_of_coprimeFractionSystems hq)

end ManinKP

