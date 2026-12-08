module

public import Mathproof.Manin72Full.Kai.BoxFourierAvg
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

@[expose] public section

/-! # F5-2: concrete unit data, group part

With `ε_1, …, ε_r = Units.fundSystem K`:

* `fundProd K n = ∏ ε_i^{n_i}`;
* `unitPowSubgroup K e = { ∏ ε_i^{e n_i} }` (the subgroup `H`);
* `unitTransversal K e = { ζ ∏ ε_i^{m_i} : ζ ∈ torsion, 0 ≤ m_i < e }` (the transversal `R`);
* `isUnitTransversal_unitPow`: `IsUnitTransversal H R` for `e > 0`;
* `card_unitTransversal`: `#R = w_K · e^r`;
* `unitExp_box K q = 2 · #(𝓞_K/q)^×`, with `0 < unitExp_box K q ≤ 2 q^n` for `q ≥ 1`
  (`unitExp_pos`, `unitExp_le`), and every `h ∈ unitPowSubgroup K (unitExp_box K q)` is
  `≡ 1 (mod q)` (`unitPow_congr`).
-/

namespace ManinKP.Kai

open NumberField NumberField.Units Finset

variable (K : Type*) [Field K] [NumberField K]

/-- `∏_i ε_i^{n_i}` for the fundamental system `ε_i`. -/
noncomputable def fundProd (n : Fin (rank K) → ℤ) : (𝓞 K)ˣ := ∏ i, fundSystem K i ^ n i

lemma fundProd_add (n m : Fin (rank K) → ℤ) :
    fundProd K (n + m) = fundProd K n * fundProd K m := by
  unfold fundProd
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => zpow_add _ _ _

lemma fundProd_zero : fundProd K 0 = 1 := by simp [fundProd]

lemma fundProd_neg (n : Fin (rank K) → ℤ) : fundProd K (-n) = (fundProd K n)⁻¹ := by
  unfold fundProd
  rw [← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun i _ => zpow_neg _ _

/-- Uniqueness in Dirichlet's unit theorem. -/
lemma fundProd_unique {ζ ζ' : (𝓞 K)ˣ} (hζ : ζ ∈ torsion K) (hζ' : ζ' ∈ torsion K)
    {n m : Fin (rank K) → ℤ} (h : ζ * fundProd K n = ζ' * fundProd K m) : ζ = ζ' ∧ n = m := by
  obtain ⟨p, _, hu⟩ := exist_unique_eq_mul_prod K (ζ * fundProd K n)
  have h1 := hu (⟨ζ, hζ⟩, n) rfl
  have h2 := hu (⟨ζ', hζ'⟩, m) h
  have h3 : ((⟨ζ, hζ⟩ : torsion K), n) = ((⟨ζ', hζ'⟩ : torsion K), m) := h1.trans h2.symm
  exact ⟨congrArg (fun p : torsion K × (Fin (rank K) → ℤ) => (p.1 : (𝓞 K)ˣ)) h3,
    congrArg Prod.snd h3⟩

/-- `H_e = { ∏ ε_i^{e n_i} }`. -/
def unitPowSubgroup (e : ℕ) : Subgroup (𝓞 K)ˣ where
  carrier := {u | ∃ n : Fin (rank K) → ℤ, u = fundProd K ((e : ℤ) • n)}
  mul_mem' := by
    rintro _ _ ⟨n, rfl⟩ ⟨m, rfl⟩
    exact ⟨n + m, by rw [smul_add, fundProd_add]⟩
  one_mem' := ⟨0, by rw [smul_zero, fundProd_zero]⟩
  inv_mem' := by
    rintro _ ⟨n, rfl⟩
    exact ⟨-n, by rw [smul_neg, fundProd_neg]⟩

lemma mem_unitPowSubgroup {e : ℕ} {u : (𝓞 K)ˣ} :
    u ∈ unitPowSubgroup K e ↔ ∃ n : Fin (rank K) → ℤ, u = fundProd K ((e : ℤ) • n) := Iff.rfl

lemma torsion_finite : ((torsion K : Subgroup (𝓞 K)ˣ) : Set (𝓞 K)ˣ).Finite :=
  Set.finite_coe_iff.mp (inferInstanceAs (Finite (torsion K)))

open Classical in
/-- `R_e = { ζ ∏ ε_i^{m_i} : ζ ∈ torsion, 0 ≤ m_i < e }`. -/
noncomputable def unitTransversal (e : ℕ) : Finset (𝓞 K)ˣ :=
  ((torsion_finite K).toFinset ×ˢ
      Fintype.piFinset (fun _ : Fin (rank K) => Finset.range e)).image
    (fun p => p.1 * fundProd K (fun i => (p.2 i : ℤ)))

/-- `R_e` is a transversal of `H_e` in `𝓞_K^×`. -/
theorem isUnitTransversal_unitPow {e : ℕ} (he : 0 < e) :
    IsUnitTransversal (unitPowSubgroup K e) (unitTransversal K e) := by
  classical
  have he' : (e : ℤ) ≠ 0 := by exact_mod_cast he.ne'
  have hepos : (0 : ℤ) < e := by exact_mod_cast he
  intro u
  obtain ⟨⟨ζ, n⟩, hu, -⟩ := exist_unique_eq_mul_prod K u
  have hu' : u = (ζ : (𝓞 K)ˣ) * fundProd K n := hu
  have hm0 : ∀ i, 0 ≤ n i % (e : ℤ) := fun i => Int.emod_nonneg _ he'
  have hmlt : ∀ i, n i % (e : ℤ) < e := fun i => Int.emod_lt_of_pos _ hepos
  have hn : n = (fun i => (((n i % (e : ℤ)).toNat : ℕ) : ℤ)) + (e : ℤ) • (fun i => n i / (e : ℤ)) := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Int.toNat_of_nonneg (hm0 i)]
    exact (Int.emod_add_mul_ediv (n i) e).symm
  have hsplit : u = ((ζ : (𝓞 K)ˣ) * fundProd K (fun i => (((n i % (e : ℤ)).toNat : ℕ) : ℤ))) *
      fundProd K ((e : ℤ) • (fun i => n i / (e : ℤ))) := by
    rw [mul_assoc, ← fundProd_add, ← hn]; exact hu'
  refine ⟨(ζ : (𝓞 K)ˣ) * fundProd K (fun i => (((n i % (e : ℤ)).toNat : ℕ) : ℤ)), ⟨?_, ?_⟩, ?_⟩
  · refine Finset.mem_image.2 ⟨((ζ : (𝓞 K)ˣ), fun i => (n i % (e : ℤ)).toNat), ?_, rfl⟩
    refine Finset.mem_product.2 ⟨(Set.Finite.mem_toFinset _).2 ζ.2, ?_⟩
    refine Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 ?_
    show (n i % (e : ℤ)).toNat < e
    have := hmlt i
    have h0 := hm0 i
    omega
  · refine ⟨fun i => n i / (e : ℤ), ?_⟩
    rw [inv_mul_eq_iff_eq_mul]; exact hsplit
  · rintro η' ⟨hη'R, k', hk'⟩
    obtain ⟨⟨ζ', m'⟩, hp, rfl⟩ := Finset.mem_image.1 hη'R
    obtain ⟨hζ', hm'⟩ := Finset.mem_product.1 hp
    have hζ'' : ζ' ∈ torsion K := (Set.Finite.mem_toFinset _).1 hζ'
    have hm'lt : ∀ i, m' i < e := fun i => Finset.mem_range.1 (Fintype.mem_piFinset.1 hm' i)
    have hu2 : u = ζ' * fundProd K ((fun i => (m' i : ℤ)) + (e : ℤ) • k') := by
      rw [fundProd_add, ← mul_assoc, ← hk', mul_inv_cancel_left]
    obtain ⟨hζeq, hneq⟩ := fundProd_unique K ζ.2 hζ'' (hu'.symm.trans hu2)
    have hmi : ∀ i, (m' i : ℤ) = n i % (e : ℤ) := by
      intro i
      have h1 : n i = (m' i : ℤ) + (e : ℤ) * k' i := by
        rw [hneq]; simp
      rw [h1, Int.add_mul_emod_self_left]
      exact (Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hm'lt i)).symm
    show ζ' * fundProd K (fun i => (m' i : ℤ)) = _
    rw [← hζeq]
    congr 2
    funext i
    rw [Int.toNat_of_nonneg (hm0 i)]
    exact hmi i

/-- `#R_e = w_K · e^r`. -/
theorem card_unitTransversal (e : ℕ) :
    (unitTransversal K e).card = torsionOrder K * e ^ rank K := by
  classical
  unfold unitTransversal
  rw [Finset.card_image_of_injOn, Finset.card_product, Fintype.card_piFinset]
  · have h1 : (torsion_finite K).toFinset.card = torsionOrder K :=
      (Nat.card_eq_card_finite_toFinset (torsion_finite K)).symm
    rw [h1]
    simp
  · rintro ⟨ζ, m⟩ hp ⟨ζ', m'⟩ hp' h
    have hζ : ζ ∈ torsion K :=
      (Set.Finite.mem_toFinset _).1 (Finset.mem_product.1 (Finset.mem_coe.1 hp)).1
    have hζ' : ζ' ∈ torsion K :=
      (Set.Finite.mem_toFinset _).1 (Finset.mem_product.1 (Finset.mem_coe.1 hp')).1
    obtain ⟨h1, h2⟩ := fundProd_unique K hζ hζ' h
    refine Prod.ext h1 (funext fun i => ?_)
    have := congrFun h2 i
    exact_mod_cast this

/-- The exponent `e(q) = 2 · #(𝓞_K/q)^×`: even, and `u^e ≡ 1 (mod q)` for every unit `u`. -/
noncomputable def unitExp_box (q : ℕ) : ℕ :=
  2 * Nat.card (𝓞 K ⧸ Ideal.span {(q : 𝓞 K)})ˣ

lemma finite_quot_natCast {q : ℕ} (hq : 1 ≤ q) : Finite (𝓞 K ⧸ Ideal.span {(q : 𝓞 K)}) :=
  (Ideal.absNorm_ne_zero_iff _).1 (by
    rw [Ideal.absNorm_span_natCast]
    exact pow_ne_zero _ (by omega))

theorem unitExp_pos {q : ℕ} (hq : 1 ≤ q) : 0 < unitExp_box K q := by
  have := finite_quot_natCast K hq
  unfold unitExp_box
  have : 0 < Nat.card (𝓞 K ⧸ Ideal.span {(q : 𝓞 K)})ˣ := Nat.card_pos
  omega

theorem unitExp_le {q : ℕ} (hq : 1 ≤ q) :
    unitExp_box K q ≤ 2 * q ^ Module.finrank ℤ (𝓞 K) := by
  have := finite_quot_natCast K hq
  unfold unitExp_box
  have h1 : Nat.card (𝓞 K ⧸ Ideal.span {(q : 𝓞 K)})ˣ ≤
      Nat.card (𝓞 K ⧸ Ideal.span {(q : 𝓞 K)}) :=
    Nat.card_le_card_of_injective Units.val Units.val_injective
  have h2 : Nat.card (𝓞 K ⧸ Ideal.span {(q : 𝓞 K)}) = q ^ Module.finrank ℤ (𝓞 K) := by
    rw [← Ideal.absNorm_span_natCast (S := 𝓞 K) q, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  omega

theorem even_unitExp (q : ℕ) : Even (unitExp_box K q) := ⟨_, two_mul _⟩

/-- Every element of `H_{e(q)}` is `≡ 1 (mod q)`. -/
theorem unitPow_congr (q : ℕ) (h : (𝓞 K)ˣ) (hh : h ∈ unitPowSubgroup K (unitExp_box K q)) :
    ∃ y : 𝓞 K, (h : 𝓞 K) = 1 + (q : ℤ) • y := by
  obtain ⟨n, rfl⟩ := hh
  set π : (𝓞 K)ˣ →* (𝓞 K ⧸ Ideal.span {(q : 𝓞 K)})ˣ :=
    Units.map (Ideal.Quotient.mk (Ideal.span {(q : 𝓞 K)}) : 𝓞 K →* _) with hπ
  have h1 : π (fundProd K ((unitExp_box K q : ℤ) • n)) = 1 := by
    unfold fundProd
    rw [map_prod]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [map_zpow]
    show π (fundSystem K i) ^ ((unitExp_box K q : ℤ) * n i) = 1
    rw [zpow_mul, zpow_natCast]
    unfold unitExp_box
    rw [mul_comm 2, pow_mul, pow_card_eq_one', one_pow, one_zpow]
  have h2 : (Ideal.Quotient.mk (Ideal.span {(q : 𝓞 K)}))
      ((fundProd K ((unitExp_box K q : ℤ) • n) : (𝓞 K)ˣ) : 𝓞 K) = 1 := by
    have := congrArg Units.val h1
    simpa [hπ] using this
  have h3 : ((fundProd K ((unitExp_box K q : ℤ) • n) : (𝓞 K)ˣ) : 𝓞 K) - 1 ∈
      Ideal.span {(q : 𝓞 K)} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, h2, map_one, sub_self]
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 h3
  refine ⟨y, ?_⟩
  have hy' : ((fundProd K ((unitExp_box K q : ℤ) • n) : (𝓞 K)ˣ) : 𝓞 K) = 1 + (q : 𝓞 K) * y := by
    rw [mul_comm, hy]; ring
  rw [hy', zsmul_eq_mul, Int.cast_natCast]

end ManinKP.Kai
