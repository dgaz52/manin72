module

public import Mathproof.Manin72Full.Kai.CramerBasic

@[expose] public section

/-! # KaiCor92U2 campaign, lane F4 (step S3, part 1): sifting conditions as sublattice cosets

For a nonzero integral ideal `a` with `ℤ`-basis `β`, a modulus `q` and an ideal `𝔡` coprime to
`q`, the set of `β`-coordinates `v` with `v ≡ c (mod q)` and `pt β v ∈ 𝔡 a` is a coset of the
sublattice `siftLattice β q 𝔡 = {w : pt β w ∈ (q) 𝔡 a}` (`exists_coset`), which has index
`q^n · N𝔡` in `ℤ^ι` (`siftLattice_index`) and contains `q m ℤ^ι` for every `m ∈ 𝔡`
(`smul_mem_siftLattice`). A coset of a sublattice `Λ ⊇ M ℤ^ι` has exactly `M^n / [ℤ^ι : Λ]` points
in the period grid `{0,…,M−1}^ι` (`card_grid_coset`).
-/

namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField Module Finset

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Ideal arithmetic -/

/-- For coprime `I`, `J`: `I a ∩ J a ⊆ I J a`. -/
lemma mem_mul_mul_of_coprime {I J a : Ideal (𝓞 K)} (h : I ⊔ J = ⊤) {x : 𝓞 K}
    (hI : x ∈ I * a) (hJ : x ∈ J * a) : x ∈ I * J * a := by
  obtain ⟨s, hs, t, ht, hst⟩ := Submodule.mem_sup.1 ((Ideal.eq_top_iff_one _).1 h)
  have hx : x = s * x + t * x := by rw [← add_mul, hst, one_mul]
  rw [hx]
  refine Ideal.add_mem _ ?_ ?_
  · rw [mul_assoc]; exact Ideal.mul_mem_mul hs hJ
  · have h1 : t * x ∈ J * (I * a) := Ideal.mul_mem_mul ht hI
    rwa [← mul_assoc, mul_comm J I] at h1

open Classical in
/-- For distinct maximal ideals: `x ∈ (∏ 𝔭) a` iff `x ∈ 𝔭 a` for each `𝔭` (and `x ∈ a`). -/
lemma mem_prod_mul_iff (U : Finset (Ideal (𝓞 K))) (hU : ∀ 𝔭 ∈ U, 𝔭.IsMaximal)
    (a : Ideal (𝓞 K)) (x : 𝓞 K) :
    x ∈ (∏ 𝔭 ∈ U, 𝔭) * a ↔ x ∈ a ∧ ∀ 𝔭 ∈ U, x ∈ 𝔭 * a := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert 𝔮 U h𝔮 ih =>
    have hU' : ∀ 𝔭 ∈ U, 𝔭.IsMaximal := fun 𝔭 h => hU 𝔭 (mem_insert_of_mem h)
    have h𝔮m : 𝔮.IsMaximal := hU 𝔮 (mem_insert_self _ _)
    rw [prod_insert h𝔮]
    constructor
    · intro hx
      have h1 : x ∈ (∏ 𝔭 ∈ U, 𝔭) * a := Ideal.mul_mono_left Ideal.mul_le_right hx
      have h2 : x ∈ 𝔮 * a := Ideal.mul_mono_left Ideal.mul_le_left hx
      obtain ⟨hxa, hxU⟩ := (ih hU').1 h1
      refine ⟨hxa, fun 𝔭 h𝔭 => ?_⟩
      rcases mem_insert.1 h𝔭 with h | h
      · rw [h]; exact h2
      · exact hxU 𝔭 h
    · rintro ⟨hxa, hx⟩
      have h1 : x ∈ (∏ 𝔭 ∈ U, 𝔭) * a :=
        (ih hU').2 ⟨hxa, fun 𝔭 h => hx 𝔭 (mem_insert_of_mem h)⟩
      have h2 : x ∈ 𝔮 * a := hx 𝔮 (mem_insert_self _ _)
      have hcop : 𝔮 ⊔ ∏ 𝔭 ∈ U, 𝔭 = ⊤ := Ideal.sup_prod_eq_top fun 𝔭 h𝔭 =>
        h𝔮m.coprime_of_ne (hU' 𝔭 h𝔭) (fun h => h𝔮 (h ▸ h𝔭))
      exact mem_mul_mul_of_coprime hcop h2 h1

/-- **Coprimality to `J` relative to `a`, prime by prime**: for `x ∈ a`,
`(x) + J a = a` iff `x ∉ 𝔭 a` for every maximal `𝔭 ⊇ J`. -/
theorem sup_mul_eq_iff {a J : Ideal (𝓞 K)} (ha : a ≠ ⊥) {x : 𝓞 K} (hx : x ∈ a) :
    Ideal.span {x} ⊔ J * a = a ↔
      ∀ 𝔭 : Ideal (𝓞 K), 𝔭.IsMaximal → J ≤ 𝔭 → x ∉ 𝔭 * a := by
  constructor
  · intro h 𝔭 h𝔭 hJ hx𝔭
    have hle : a ≤ 𝔭 * a := by
      refine h.symm.le.trans (sup_le ?_ (Ideal.mul_mono_left hJ))
      rw [Ideal.span_singleton_le_iff_mem]; exact hx𝔭
    have heq : 𝔭 * a = a := le_antisymm Ideal.mul_le_right hle
    have h1 : 𝔭 = 1 := (mul_eq_right₀ ha).1 heq
    exact h𝔭.ne_top (by rw [h1, Ideal.one_eq_top])
  · intro h
    have hle : Ideal.span {x} ⊔ J * a ≤ a := by
      refine sup_le ?_ Ideal.mul_le_right
      rw [Ideal.span_singleton_le_iff_mem]; exact hx
    obtain ⟨J', hJ'⟩ := Ideal.dvd_iff_le.2 hle
    by_cases htop : J' = ⊤
    · rw [hJ', htop, Ideal.mul_top]
    · exfalso
      obtain ⟨𝔭, h𝔭, hle𝔭⟩ := Ideal.exists_le_maximal J' htop
      have hI : Ideal.span {x} ⊔ J * a ≤ 𝔭 * a := by
        rw [hJ', mul_comm 𝔭 a]; exact Ideal.mul_mono_right hle𝔭
      refine h 𝔭 h𝔭 ?_ (hI (Ideal.mem_sup_left (Ideal.mem_span_singleton_self x)))
      have h2 : J * a ≤ 𝔭 * a := le_sup_right.trans hI
      have h3 : 𝔭 * a ∣ J * a := Ideal.dvd_iff_le.2 h2
      exact Ideal.dvd_iff_le.1 ((mul_dvd_mul_iff_right ha).1 h3)

/-! ## The coordinate map -/

/- `ptHom`, `ptHom_apply` and `pt_mem` come from `Kai.U2Fourier` (shared with the K4 chain). -/
attribute [simp] ptHom_apply

lemma pt_sub {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (v w : ι → ℤ) :
    pt β (v - w) = pt β v - pt β w := map_sub (ptHom β) v w

lemma pt_zsmul {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (m : ℤ) (w : ι → ℤ) :
    pt β (m • w) = (m : 𝓞 K) * pt β w := by
  calc pt β (m • w) = m • pt β w := map_zsmul (ptHom β) m w
    _ = (m : 𝓞 K) * pt β w := zsmul_eq_mul _ _

lemma pt_injective {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) : Function.Injective (pt β) :=
  fun _ _ h => β.equivFun.symm.injective (Subtype.ext h)

lemma exists_pt_eq {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) {z : 𝓞 K} (hz : z ∈ a) :
    ∃ w : ι → ℤ, pt β w = z :=
  ⟨β.equivFun ⟨z, hz⟩, by unfold pt; rw [LinearEquiv.symm_apply_apply]⟩

/-- Elements of `(q) a` are exactly the points with all coordinates divisible by `q`. -/
lemma exists_smul_of_mem_span_mul {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) {x : 𝓞 K}
    (hx : x ∈ Ideal.span {(q : 𝓞 K)} * a) : ∃ w : ι → ℤ, x = pt β ((q : ℤ) • w) := by
  obtain ⟨z, hz, rfl⟩ := Ideal.mem_span_singleton_mul.1 hx
  obtain ⟨w, rfl⟩ := exists_pt_eq β hz
  exact ⟨w, by rw [pt_zsmul, Int.cast_natCast]⟩

lemma pt_smul_mem_span_mul {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) (w : ι → ℤ) :
    pt β ((q : ℤ) • w) ∈ Ideal.span {(q : 𝓞 K)} * a := by
  rw [pt_zsmul, Int.cast_natCast]
  exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (pt_mem β w)

/-! ## The sublattice -/

/-- The sublattice `{w ∈ ℤ^ι : pt β w ∈ (q) 𝔡 a}`. For `𝔡` coprime to `q` it is
`{w : q ∣ w ∧ pt β w ∈ 𝔡 a}` (`mem_siftLattice_iff`). -/
noncomputable def siftLattice {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ)
    (𝔡 : Ideal (𝓞 K)) : AddSubgroup (ι → ℤ) :=
  (Ideal.span {(q : 𝓞 K)} * 𝔡 * a).toAddSubgroup.comap (ptHom β)

lemma mem_siftLattice {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) (𝔡 : Ideal (𝓞 K))
    (w : ι → ℤ) : w ∈ siftLattice β q 𝔡 ↔ pt β w ∈ Ideal.span {(q : 𝓞 K)} * 𝔡 * a := Iff.rfl

theorem mem_siftLattice_iff {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) {𝔡 : Ideal (𝓞 K)}
    (hcop : Ideal.span {(q : 𝓞 K)} ⊔ 𝔡 = ⊤) (w : ι → ℤ) :
    w ∈ siftLattice β q 𝔡 ↔ (∀ i, (q : ℤ) ∣ w i) ∧ pt β w ∈ 𝔡 * a := by
  rw [mem_siftLattice]
  constructor
  · intro h
    have h1 : pt β w ∈ Ideal.span {(q : 𝓞 K)} * a := Ideal.mul_mono_left Ideal.mul_le_left h
    have h2 : pt β w ∈ 𝔡 * a := Ideal.mul_mono_left Ideal.mul_le_right h
    obtain ⟨w', hw'⟩ := exists_smul_of_mem_span_mul β q h1
    have hw : w = (q : ℤ) • w' := pt_injective β hw'
    refine ⟨fun i => ⟨w' i, ?_⟩, h2⟩
    rw [hw]; simp
  · rintro ⟨h1, h2⟩
    choose w' hw' using h1
    have hw : w = (q : ℤ) • w' := by
      funext i; rw [hw' i]; simp
    have h3 : pt β w ∈ Ideal.span {(q : 𝓞 K)} * a := by
      rw [hw]; exact pt_smul_mem_span_mul β q w'
    exact mem_mul_mul_of_coprime hcop h3 h2

/-- `q m ℤ^ι ⊆ siftLattice β q 𝔡` for every natural number `m ∈ 𝔡`. -/
theorem smul_mem_siftLattice {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) {𝔡 : Ideal (𝓞 K)}
    {m : ℕ} (hm : (m : 𝓞 K) ∈ 𝔡) (w : ι → ℤ) :
    (((q * m : ℕ) : ℤ)) • w ∈ siftLattice β q 𝔡 := by
  rw [mem_siftLattice, pt_zsmul]
  have : (((q * m : ℕ) : ℤ) : 𝓞 K) = (q : 𝓞 K) * (m : 𝓞 K) := by push_cast; ring
  rw [this]
  exact Ideal.mul_mem_mul (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hm) (pt_mem β w)

/-- In particular `q · N𝔡 · ℤ^ι ⊆ siftLattice β q 𝔡`. -/
theorem absNorm_smul_mem_siftLattice {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ)
    (𝔡 : Ideal (𝓞 K)) (w : ι → ℤ) :
    (((q * Ideal.absNorm 𝔡 : ℕ) : ℤ)) • w ∈ siftLattice β q 𝔡 :=
  smul_mem_siftLattice β q (Ideal.absNorm_mem 𝔡) w

/-- **Coset form**: for `𝔡` coprime to `q`, the conditions `v ≡ c (mod q)` and `pt β v ∈ 𝔡 a`
cut out a coset of `siftLattice β q 𝔡` (CRT: the coset is nonempty). -/
theorem exists_coset {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) {𝔡 : Ideal (𝓞 K)}
    (hcop : Ideal.span {(q : 𝓞 K)} ⊔ 𝔡 = ⊤) (c : ι → ℤ) :
    ∃ v₀ : ι → ℤ, ∀ v : ι → ℤ,
      ((∀ i, (q : ℤ) ∣ v i - c i) ∧ pt β v ∈ 𝔡 * a) ↔ v - v₀ ∈ siftLattice β q 𝔡 := by
  obtain ⟨s, hs, t, ht, hst⟩ := Submodule.mem_sup.1 ((Ideal.eq_top_iff_one _).1 hcop)
  have hsc : s * pt β c ∈ Ideal.span {(q : 𝓞 K)} * a := Ideal.mul_mem_mul hs (pt_mem β c)
  obtain ⟨w, hw⟩ := exists_smul_of_mem_span_mul β q hsc
  have h0 : pt β (c - (q : ℤ) • w) ∈ 𝔡 * a := by
    rw [pt_sub, ← hw]
    have : pt β c - s * pt β c = t * pt β c := by
      have : pt β c = (s + t) * pt β c := by rw [hst, one_mul]
      linear_combination this
    rw [this]
    exact Ideal.mul_mem_mul ht (pt_mem β c)
  refine ⟨c - (q : ℤ) • w, fun v => ?_⟩
  rw [mem_siftLattice_iff β q hcop, pt_sub, Submodule.sub_mem_iff_left _ h0]
  refine and_congr_left fun _ => forall_congr' fun i => ?_
  have e : (v - (c - (q : ℤ) • w)) i = (v i - c i) + (q : ℤ) * w i := by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [e]
  exact (dvd_add_left (dvd_mul_right _ _)).symm

/-- **Index**: `[ℤ^ι : siftLattice β q 𝔡] = q^n · N𝔡`. -/
theorem siftLattice_index {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) (q : ℕ)
    (𝔡 : Ideal (𝓞 K)) :
    (siftLattice β q 𝔡).index = q ^ Fintype.card ι * Ideal.absNorm 𝔡 := by
  have hrange : (ptHom β).range = a.toAddSubgroup := by
    ext x
    constructor
    · rintro ⟨v, rfl⟩; exact pt_mem β v
    · intro hx
      obtain ⟨w, hw⟩ := exists_pt_eq β (show x ∈ a from hx)
      exact ⟨w, hw⟩
  have hle : (Ideal.span {(q : 𝓞 K)} * 𝔡 * a).toAddSubgroup ≤ a.toAddSubgroup :=
    fun x hx => (Ideal.mul_le_right : Ideal.span {(q : 𝓞 K)} * 𝔡 * a ≤ a) hx
  have h1 : (siftLattice β q 𝔡).index * Ideal.absNorm a =
      Ideal.absNorm (Ideal.span {(q : 𝓞 K)} * 𝔡 * a) := by
    unfold siftLattice
    rw [AddSubgroup.index_comap, hrange, Ideal.absNorm_apply, Ideal.absNorm_apply]
    exact AddSubgroup.relIndex_mul_index hle
  have hrank : finrank ℤ (𝓞 K) = Fintype.card ι :=
    (Ideal.finrank_eq_finrank (Module.Free.chooseBasis ℤ (𝓞 K)) a ha).symm.trans
      (Module.finrank_eq_card_basis β)
  rw [map_mul, map_mul, Ideal.absNorm_span_natCast, hrank] at h1
  have hna : Ideal.absNorm a ≠ 0 := fun h => ha (Ideal.absNorm_eq_zero_iff.1 h)
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hna) h1

/-! ## Counting a coset in a period grid -/

open Classical in
/-- A coset of a sublattice `Λ ⊇ M ℤ^ι` has exactly `M^n / [ℤ^ι : Λ]` points in
`{0,…,M−1}^ι`. -/
theorem card_grid_coset (Λ : AddSubgroup (ι → ℤ)) (M : ℕ) (hM : 0 < M)
    (hΛ : ∀ w : ι → ℤ, (M : ℤ) • w ∈ Λ) (v₀ : ι → ℤ) :
    ((grid ι M).filter (fun u => (fun i => (u i : ℤ)) - v₀ ∈ Λ)).card * Λ.index =
      M ^ Fintype.card ι := by
  haveI : NeZero M := ⟨hM.ne'⟩
  let φ : (ι → ℤ) →+ (ι → ZMod M) := (Int.castAddHom (ZMod M)).compLeft ι
  have hφ : ∀ (x : ι → ℤ) (i : ι), φ x i = ((x i : ℤ) : ZMod M) := fun _ _ => rfl
  have hsurj : Function.Surjective φ := fun g =>
    ⟨fun i => (ZMod.intCast_surjective (g i)).choose,
      funext fun i => (ZMod.intCast_surjective (g i)).choose_spec⟩
  have hker : φ.ker ≤ Λ := by
    intro x hx
    have hx0 : φ x = 0 := hx
    have hdvd : ∀ i, (M : ℤ) ∣ x i := fun i => by
      have := congrFun hx0 i
      rw [hφ] at this
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this
    choose w hw using hdvd
    have : x = (M : ℤ) • w := by funext i; rw [hw i]; simp
    rw [this]; exact hΛ w
  have hmem : ∀ x : ι → ℤ, φ x ∈ Λ.map φ ↔ x ∈ Λ := by
    intro x
    constructor
    · rintro ⟨y, hy, hyx⟩
      have hk : x - y ∈ φ.ker := by
        show φ (x - y) = 0
        rw [map_sub, hyx, sub_self]
      have := Λ.add_mem (hker hk) hy
      rwa [sub_add_cancel] at this
    · intro hx; exact ⟨x, hx, rfl⟩
  have hidx : (Λ.map φ).index = Λ.index := AddSubgroup.index_map_eq Λ hsurj hker
  have hcard : Nat.card (Λ.map φ) * (Λ.map φ).index = M ^ Fintype.card ι := by
    rw [AddSubgroup.card_mul_index, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card]
  have hcnt : ((grid ι M).filter (fun u => (fun i => (u i : ℤ)) - v₀ ∈ Λ)).card =
      Nat.card (Λ.map φ) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine Finset.card_bij (fun u _ => φ (fun i => (u i : ℤ)) - φ v₀) ?_ ?_ ?_
    · intro u hu
      rw [mem_filter] at hu
      rw [mem_filter, ← map_sub]
      exact ⟨mem_univ _, (hmem _).2 hu.2⟩
    · intro u hu u' hu' h
      rw [mem_filter] at hu hu'
      have hlt : ∀ i, u i < M := fun i => mem_range.1 (Fintype.mem_piFinset.1 hu.1 i)
      have hlt' : ∀ i, u' i < M := fun i => mem_range.1 (Fintype.mem_piFinset.1 hu'.1 i)
      have h' := sub_left_injective h
      funext i
      have hi := congrFun h' i
      rw [hφ, hφ, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_eq_natCast_iff',
        Nat.mod_eq_of_lt (hlt i), Nat.mod_eq_of_lt (hlt' i)] at hi
      exact hi
    · intro g hg
      rw [mem_filter] at hg
      have hval : φ (fun i => (((g + φ v₀) i).val : ℤ)) = g + φ v₀ := by
        funext i
        rw [hφ, Int.cast_natCast, ZMod.natCast_zmod_val]
      refine ⟨fun i => ((g + φ v₀) i).val, ?_, ?_⟩
      · rw [mem_filter]
        refine ⟨Fintype.mem_piFinset.2 fun i => mem_range.2 (ZMod.val_lt _), ?_⟩
        rw [← hmem, map_sub, hval, add_sub_cancel_right]
        exact hg.2
      · rw [hval, add_sub_cancel_right]
  rw [hcnt, ← hidx]
  exact hcard

end ManinKP.Kai
