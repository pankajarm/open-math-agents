import OMAStatements.S_mo_298846_c2

open OMA.S_mo_298846_c2 Matrix
open scoped MatrixGroups Pointwise

namespace ProjectiveLevel

private lemma freeKernel {G F : Type} [Group G] [TopologicalSpace G] [ContinuousMul G]
    [Group F] [Finite F] {Γ : Subgroup G} (hΓ : UniformFree Γ) (π : Γ →* F) :
    UniformFree (π.ker.map Γ.subtype) := by
  classical
  obtain ⟨hd, ht, K, hK, hKG⟩ := hΓ
  have sub : π.ker.map Γ.subtype ≤ Γ := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  refine ⟨hd.mono sub, fun x hx => ht x (sub hx), ?_⟩
  choose s hs using (show ∀ y : π.range, ∃ x, π x = y.val from fun y => y.property)
  let S := Set.range (fun y => (s y : G))
  refine ⟨K * S, hK.mul (Set.finite_range _).isCompact, ?_⟩
  intro g
  obtain ⟨k, hk, x, hx, rfl⟩ := hKG g
  let a : Γ := ⟨x, hx⟩
  let y := π.rangeRestrict a
  have hs' : π (s y) = π a := hs y
  refine ⟨k * (s y : G), Set.mem_mul.mpr ⟨k, hk, _, ⟨y, rfl⟩, rfl⟩,
    Γ.subtype ((s y)⁻¹ * a), ⟨_, ?_, rfl⟩, ?_⟩
  · change π ((s y)⁻¹ * a) = 1
    rw [map_mul, map_inv, hs', inv_mul_cancel]
  · change k * (s y : G) * ((s y : G)⁻¹ * x) = k * x
    rw [mul_assoc, mul_inv_cancel_left]

variable {n p ℓ d : ℕ} [hp : Fact p.Prime] [hl : Fact ℓ.Prime]

private lemma liftUnit (r : ℕ) (a : (ZMod ℓ)ˣ) (ha : a ^ n = 1) :
    ∃ b : (ZMod (ℓ^(r+1)))ˣ, b ^ n = 1 ∧ down ℓ r b.val = a.val := by
  let f := ZMod.unitsMap (dvd_pow_self ℓ (Nat.succ_ne_zero r))
  have hf : Function.Surjective f := ZMod.unitsMap_surjective _
  have hc : Nat.card f.ker = ℓ ^ r := by
    have eq := f.ker.card_mul_index
    have hi : f.ker.index = Nat.card (ZMod ℓ)ˣ :=
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf).toEquiv
    rw [hi, Nat.card_eq_fintype_card (α := (ZMod ℓ)ˣ), ZMod.card_units,
      Nat.card_eq_fintype_card (α := (ZMod (ℓ^(r+1)))ˣ), ZMod.card_units_eq_totient, Nat.totient_prime_pow_succ hl.out] at eq
    exact Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hl.out.one_lt) eq
  obtain ⟨u, hu⟩ := hf a
  have ker : u ^ n ∈ f.ker := by rw [MonoidHom.mem_ker, map_pow, hu, ha]
  have hpow : (u ^ n) ^ (ℓ ^ r) = 1 := by
    rw [← hc]
    exact congrArg (fun v : f.ker => v.val) (pow_card_eq_one' (x := (⟨u ^ n, ker⟩ : f.ker)))
  refine ⟨u ^ (ℓ ^ r), ?_, ?_⟩
  · rwa [← pow_mul, Nat.mul_comm, pow_mul]
  · change (f (u ^ (ℓ ^ r))).val = a.val
    rw [map_pow, hu, Units.val_pow_eq_pow_val, ZMod.pow_card_pow]

private lemma scalarMap {R T : Type} [CommRing R] [CommRing T] (f : R →+* T)
    (a : R) (A : SL(n, R)) (h : scalar (Fin n) a = A.val) :
    (SpecialLinearGroup.map f A).val = scalar (Fin n) (f a) := by
  rw [SpecialLinearGroup.map_apply_coe, ← h, RingHom.mapMatrix_apply]
  ext i j
  by_cases hij : i = j <;> simp [scalar_apply, hij]

private lemma scalarSL {R : Type} [CommRing R] {a : R} (ha : a ^ n = 1) :
    ∃ A : SL(n, R), A ∈ Subgroup.center SL(n, R) ∧ scalar (Fin n) a = A.val := by
  have hd : (scalar (Fin n) a).det = 1 := by
    simp only [scalar_apply, det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ha]
  exact ⟨⟨_, hd⟩, SpecialLinearGroup.mem_center_iff.mpr ⟨a, by simpa using ha, rfl⟩, rfl⟩

private lemma unitOfScalar (hn : 3 ≤ n) {a : ZMod ℓ} (ha : a ^ n = 1) :
    ∃ u : (ZMod ℓ)ˣ, u ^ n = 1 ∧ u.val = a := by
  have h : a ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega : n ≠ 0)] at ha
    exact zero_ne_one ha
  exact ⟨Units.mk0 a h, Units.ext (by simpa using ha), rfl⟩

private lemma trivialCenter (hn : 3 ≤ n) :
    Subgroup.center SL(n, ZMod ℓ) = ⊥ ↔ n.Coprime (ℓ - 1) := by
  rw [Subgroup.eq_bot_iff_forall]
  constructor
  · intro h
    by_contra hnc
    obtain ⟨q, hq, hqn, hql⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    let : Fact q.Prime := ⟨hq⟩
    obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card (G := (ZMod ℓ)ˣ) q
      (by rwa [ZMod.card_units])
    have hat : a ^ n = 1 := orderOf_dvd_iff_pow_eq_one.mp (ha.symm ▸ hqn)
    have hav : a.val ^ n = 1 := by rw [← Units.val_pow_eq_pow_val, hat]; rfl
    obtain ⟨A, hA, hs⟩ := scalarSL hav
    rw [h A hA] at hs
    let i : Fin n := ⟨0, by omega⟩
    have hdiag := congrArg (fun x : Matrix (Fin n) (Fin n) (ZMod ℓ) => x i i) hs
    have one : a = 1 := Units.ext (by simpa [scalar_apply] using hdiag)
    exact hq.ne_one (ha.symm.trans (orderOf_eq_one_iff.mpr one))
  · intro h A hA
    obtain ⟨a, ha, hs⟩ := SpecialLinearGroup.mem_center_iff.mp hA
    obtain ⟨u, hu, hv⟩ := unitOfScalar hn (by simpa using ha : a ^ n = 1)
    have hu' := ZMod.units_pow_card_sub_one_eq_one ℓ u
    have h1 := pow_gcd_eq_one.mpr ⟨hu, hu'⟩
    rw [h.gcd_eq_one, pow_one] at h1
    apply Subtype.ext
    rw [← hs, ← hv, h1, Units.val_one, map_one]
    rfl


variable {Γ : Subgroup (Ambient n p)} (D : SplitModel Γ d ℓ)

/-- The image at residue level of each joint adjoint level is the whole center. -/
private lemma levelImage (hn : 3 ≤ n) (r m : ℕ) (hm : 0 < m) (hc : m.Coprime (p * ℓ)) :
    (joint D r m).map D.residue = Subgroup.center SL(n, ZMod ℓ) := by
  unfold joint
  rw [D.adjoint]
  apply le_antisymm
  · intro A hA
    obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hA
    have h : D.lift r x ∈ SpecialLinearGroup.toPGL.ker := hx.1
    rw [SpecialLinearGroup.toPGL_ker] at h
    obtain ⟨a, ha, he⟩ := SpecialLinearGroup.mem_center_iff.mp h
    rw [← D.compat r x]
    exact SpecialLinearGroup.mem_center_iff.mpr
      ⟨down ℓ r a, by rw [← map_pow, ha, map_one], (scalarMap (down ℓ r) a _ he).symm⟩
  · intro A hA
    obtain ⟨a, ha, he⟩ := SpecialLinearGroup.mem_center_iff.mp hA
    obtain ⟨u, hu, hv⟩ := unitOfScalar hn (by simpa using ha : a ^ n = 1)
    obtain ⟨b, hb, hba⟩ := liftUnit r u hu
    have hb' : b.val ^ n = 1 := by rw [← Units.val_pow_eq_pow_val, hb]; rfl
    obtain ⟨B, hB, heB⟩ := scalarSL hb'
    obtain ⟨x, hx, hxB⟩ := D.approx r m hm hc B
    refine Subgroup.mem_map.mpr ⟨x, ⟨?_, hx⟩, ?_⟩
    · change D.lift r x ∈ SpecialLinearGroup.toPGL.ker
      rw [SpecialLinearGroup.toPGL_ker, hxB]
      exact hB
    · rw [← D.compat r x, hxB]
      exact Subtype.ext ((scalarMap (down ℓ r) b.val B heB).trans
        ((congrArg (scalar (Fin n)) (hba.trans hv)).trans he))

private lemma closureExact (hn : 3 ≤ n) :
    congrClosure D D.residue.ker =
      ((SpecialLinearGroup.toPGL.comp D.residue).ker : Set Γ) := by
  ext g
  change (∀ r m : ℕ, 0 < m → m.Coprime (p * ℓ) →
    ∃ x ∈ D.residue.ker, g * x⁻¹ ∈ joint D r m) ↔ D.residue g ∈ SpecialLinearGroup.toPGL.ker
  rw [SpecialLinearGroup.toPGL_ker]
  constructor
  · intro h
    obtain ⟨x, hx, hy⟩ := h 0 1 (by simp) (by simp)
    rw [← levelImage D hn 0 1 (by simp) (by simp)]
    refine Subgroup.mem_map.mpr ⟨_, hy, ?_⟩
    rw [map_mul, map_inv, MonoidHom.mem_ker.mp hx, inv_one, mul_one]
  · intro h r m hm hc
    rw [← levelImage D hn r m hm hc] at h
    obtain ⟨y, hy, he⟩ := Subgroup.mem_map.mp h
    refine ⟨y⁻¹ * g, ?_, ?_⟩
    · rw [MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel]
    · rwa [_root_.mul_inv_rev, inv_inv, mul_inv_cancel_left]

end ProjectiveLevel

open ProjectiveLevel

theorem OMA.solution : type_of% @OMA.S_mo_298846_c2.main := by
  intro n p ℓ d hp hl hn _ Γ hΓ D
  refine ⟨inferInstance, inferInstance, freeKernel hΓ D.residue, levelImage D hn,
    closureExact D hn, ?_⟩
  rw [← trivialCenter hn]
  constructor
  · rintro ⟨r, m, hm, hc, h⟩
    rw [← levelImage D hn r m hm hc]
    exact (Subgroup.map_eq_bot_iff _).mpr h
  · intro h
    refine ⟨0, 1, by simp, by simp, ?_⟩
    exact (Subgroup.map_eq_bot_iff _).mp ((levelImage D hn 0 1 (by simp) (by simp)).trans h)
