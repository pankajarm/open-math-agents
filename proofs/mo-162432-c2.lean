import OMAStatements.S_mo_162432_c2

open OMA.S_mo_162432_c2

namespace OMA.S_mo_162432_c2.Proof

/-! ### Part 1: Parent theorem `mo-162432` -/

private theorem part1 :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℤ_[2]) (P : Matrix (Fin 2) (Fin 2) ℚ_[2]),
      A * A = 1 ∧ B * B = 1 ∧ IsUnit P ∧
      P * A.map (fun x : ℤ_[2] => (x : ℚ_[2])) = B.map (fun x : ℤ_[2] => (x : ℚ_[2])) * P ∧
      (∃ e : Matrix (Fin 2) (Fin 2) (ZMod 2), e * e = e ∧ e ≠ 0 ∧ e ≠ 1 ∧
        e * A.map PadicInt.toZMod = A.map PadicInt.toZMod * e) ∧
      (∀ e : Matrix (Fin 2) (Fin 2) (ZMod 2), e * e = e →
        e * B.map PadicInt.toZMod = B.map PadicInt.toZMod * e → e = 0 ∨ e = 1) := by
  have hA : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ_[2]).map PadicInt.toZMod = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hB : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ_[2]).map PadicInt.toZMod
      = !![0, 1; 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  refine ⟨!![1, 0; 0, -1], !![0, 1; 1, 0], !![1, -1; 1, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    first
    | ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    | rw [Matrix.isUnit_iff_isUnit_det]; simp [Matrix.det_fin_two]
    | rw [hA]; exact ⟨!![1, 0; 0, 0], by decide, by decide, by decide, by simp⟩
    | rw [hB]; decide

/-! ### Part 2: General DVR, Lattice, and Representation Helpers -/

section ScaleHelpers

variable {R K G V : Type} [CommRing R] [Field K] [Algebra R K]
  [Group G] [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]

private theorem mem_scaleSubmodule {c : K} {L : Submodule R V} {x : V} :
    x ∈ scaleSubmodule c L ↔ ∃ y ∈ L, c • y = x := by
  simp [scaleSubmodule]

private theorem mem_scaleSubmodule_iff_inv {c : K} (hc : c ≠ 0) {L : Submodule R V} {x : V} :
    x ∈ scaleSubmodule c L ↔ c⁻¹ • x ∈ L := by
  rw [mem_scaleSubmodule]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [inv_smul_smul₀ hc]
  · intro hx
    exact ⟨c⁻¹ • x, hx, smul_inv_smul₀ hc x⟩

private theorem scaleSubmodule_mul (c d : K) (L : Submodule R V) :
    scaleSubmodule c (scaleSubmodule d L) = scaleSubmodule (c * d) L := by
  ext x
  simp only [mem_scaleSubmodule]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, hz, mul_smul c d z⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨d • z, ⟨z, hz, rfl⟩, (mul_smul c d z).symm⟩

private theorem scaleSubmodule_one (L : Submodule R V) :
    scaleSubmodule (1 : K) L = L := by
  ext x
  simp [mem_scaleSubmodule]

private theorem scaleSubmodule_mono {c : K} {L₁ L₂ : Submodule R V} (h : L₁ ≤ L₂) :
    scaleSubmodule c L₁ ≤ scaleSubmodule c L₂ :=
  Submodule.map_mono h

private theorem scaleSubmodule_algebraMap_mem (r : R) (L : Submodule R V) {x : V} :
    x ∈ scaleSubmodule (algebraMap R K r) L ↔ ∃ y ∈ L, r • y = x := by
  simp only [mem_scaleSubmodule, algebraMap_smul]

private theorem scaleSubmodule_algebraMap_le (r : R) (L : Submodule R V) :
    scaleSubmodule (algebraMap R K r) L ≤ L := by
  intro x hx
  rcases (scaleSubmodule_algebraMap_mem r L).1 hx with ⟨y, hy, rfl⟩
  exact L.smul_mem r hy

private theorem isGLattice_scale {ρ : Representation K G V} {L : Submodule R V}
    (hL : IsGLattice ρ L) {c : K} (hc : c ≠ 0) :
    IsGLattice ρ (scaleSubmodule c L) := by
  refine ⟨hL.1.map _, ?_, ?_⟩
  · rw [eq_top_iff, ← hL.2.1, Submodule.span_le]
    intro x hx
    have hcx : c • x ∈ scaleSubmodule c L := mem_scaleSubmodule.2 ⟨x, hx, rfl⟩
    have hmem : c⁻¹ • (c • x) ∈ Submodule.span K (scaleSubmodule c L : Set V) :=
      Submodule.smul_mem _ c⁻¹ (Submodule.subset_span hcx)
    rwa [inv_smul_smul₀ hc] at hmem
  · intro g x hx
    rcases mem_scaleSubmodule.1 hx with ⟨y, hy, rfl⟩
    exact mem_scaleSubmodule.2 ⟨ρ g y, hL.2.2 g y hy, (map_smul (ρ g) c y).symm⟩

private theorem repEquiv_refl {k : Type} [CommRing k] {W : Type} [AddCommGroup W] [Module k W]
    (σ : Representation k G W) : RepEquiv σ σ :=
  ⟨LinearEquiv.refl k W, fun _ _ => rfl⟩

private theorem repEquiv_symm {k : Type} [CommRing k] {W₁ W₂ : Type}
    [AddCommGroup W₁] [Module k W₁] [AddCommGroup W₂] [Module k W₂]
    {σ₁ : Representation k G W₁} {σ₂ : Representation k G W₂}
    (h : RepEquiv σ₁ σ₂) : RepEquiv σ₂ σ₁ := by
  rcases h with ⟨e, he⟩
  refine ⟨e.symm, fun g x => ?_⟩
  apply e.injective
  rw [e.apply_symm_apply, he, e.apply_symm_apply]

private theorem repEquiv_trans {k : Type} [CommRing k] {W₁ W₂ W₃ : Type}
    [AddCommGroup W₁] [Module k W₁] [AddCommGroup W₂] [Module k W₂]
    [AddCommGroup W₃] [Module k W₃]
    {σ₁ : Representation k G W₁} {σ₂ : Representation k G W₂} {σ₃ : Representation k G W₃}
    (h₁ : RepEquiv σ₁ σ₂) (h₂ : RepEquiv σ₂ σ₃) : RepEquiv σ₁ σ₃ := by
  rcases h₁ with ⟨e₁, he₁⟩
  rcases h₂ with ⟨e₂, he₂⟩
  exact ⟨e₁.trans e₂, fun g x => by simp [he₁, he₂]⟩

end ScaleHelpers

section Helpers

variable {R K G V : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  [Group G] [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]

omit [IsDomain R] [IsDiscreteValuationRing R] in
private theorem algebraMap_ne_zero_of_ne_zero {r : R} (hr : r ≠ 0) :
    algebraMap R K r ≠ 0 := by
  intro h
  exact hr (IsFractionRing.injective R K (by rw [h, map_zero]))

omit [IsDomain R] [IsDiscreteValuationRing R] in
private theorem algebraMap_irr_ne_zero {π : R} (hπ : Irreducible π) :
    algebraMap R K π ≠ 0 :=
  algebraMap_ne_zero_of_ne_zero hπ.ne_zero

omit [Field K] [Algebra R K] [IsFractionRing R K] [Module K V] [IsScalarTower R K V] in
private theorem fg_of_le_fg {M L : Submodule R V} (hL : L.FG) (hML : M ≤ L) : M.FG := by
  have : Module.Finite R L := Module.Finite.iff_fg.2 hL
  have : IsNoetherian R L := isNoetherian_of_isNoetherianRing_of_finite R L
  have hsub : (Submodule.comap L.subtype M).FG := IsNoetherian.noetherian _
  have hmap : (Submodule.comap L.subtype M).map L.subtype = M := by
    ext x
    simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx; exact ⟨⟨x, hML hx⟩, hx, rfl⟩
  rw [← hmap]
  exact hsub.map _

omit [IsFractionRing R K] in
private theorem isGLattice_of_between {ρ : Representation K G V} {L M : Submodule R V}
    {c : K} (hc : c ≠ 0) (hL : IsGLattice ρ L)
    (h1 : scaleSubmodule c L ≤ M) (h2 : M ≤ L)
    (hG : ∀ g : G, ∀ x ∈ M, ρ g x ∈ M) :
    IsGLattice ρ M := by
  refine ⟨fg_of_le_fg hL.1 h2, ?_, hG⟩
  rw [eq_top_iff, ← (isGLattice_scale hL hc).2.1]
  exact Submodule.span_mono h1

omit [IsFractionRing R K] in
private theorem mem_maxIdeal_smul_top_iff {π : R} (hπ : Irreducible π)
    (L : Submodule R V) (x : L) :
    x ∈ IsLocalRing.maximalIdeal R • (⊤ : Submodule R L) ↔
      x.1 ∈ scaleSubmodule (algebraMap R K π) L := by
  rw [hπ.maximalIdeal_eq, scaleSubmodule_algebraMap_mem]
  constructor
  · intro hx
    have hle : Ideal.span {π} • (⊤ : Submodule R L) ≤
        LinearMap.range (LinearMap.lsmul R L π) := by
      rw [Submodule.smul_le]
      intro r hr y _
      rw [Ideal.mem_span_singleton] at hr
      rcases hr with ⟨s, rfl⟩
      refine ⟨s • y, ?_⟩
      change π • (s • y) = (π * s) • y
      rw [smul_smul]
    rcases hle hx with ⟨y, hy⟩
    exact ⟨y.1, y.2, congrArg Subtype.val hy⟩
  · rintro ⟨y, hy, hxy⟩
    have hmem : π • (⟨y, hy⟩ : L) ∈ Ideal.span {π} • (⊤ : Submodule R L) :=
      Submodule.smul_mem_smul (Ideal.subset_span rfl) Submodule.mem_top
    have heq : π • (⟨y, hy⟩ : L) = x := Subtype.ext hxy
    rwa [← heq]

omit [IsFractionRing R K] in
private theorem mkQ_eq_zero_iff (K : Type) [Field K] [Algebra R K] [Module K V] [IsScalarTower R K V]
    {π : R} (hπ : Irreducible π) (L : Submodule R V) (x : L) :
    (Submodule.Quotient.mk x : RedSpace R L) = 0 ↔
      x.1 ∈ scaleSubmodule (algebraMap R K π) L := by
  rw [Submodule.Quotient.mk_eq_zero, mem_maxIdeal_smul_top_iff (K := K) hπ L x]

omit [IsFractionRing R K] in
private theorem mkQ_eq_mkQ_iff (K : Type) [Field K] [Algebra R K] [Module K V] [IsScalarTower R K V]
    {π : R} (hπ : Irreducible π) (L : Submodule R V) (x y : L) :
    (Submodule.Quotient.mk x : RedSpace R L) = Submodule.Quotient.mk y ↔
      x.1 - y.1 ∈ scaleSubmodule (algebraMap R K π) L := by
  rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, mkQ_eq_zero_iff K hπ L]
  rfl

omit [IsFractionRing R K] in
private theorem mkL_eq_zero_iff (K : Type) [Field K] [Algebra R K] [Module K V] [IsScalarTower R K V]
    {π : R} (hπ : Irreducible π) (L : Submodule R V) (x : L) :
    Submodule.mkQ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R L)) x = 0 ↔
      x.1 ∈ scaleSubmodule (algebraMap R K π) L :=
  mkQ_eq_zero_iff K hπ L x

omit [IsFractionRing R K] in
private theorem mkL_eq_mkL_iff (K : Type) [Field K] [Algebra R K] [Module K V] [IsScalarTower R K V]
    {π : R} (hπ : Irreducible π) (L : Submodule R V) (x y : L) :
    Submodule.mkQ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R L)) x =
      Submodule.mkQ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R L)) y ↔
      x.1 - y.1 ∈ scaleSubmodule (algebraMap R K π) L :=
  mkQ_eq_mkQ_iff K hπ L x y

omit [IsFractionRing R K] in
private theorem repEquiv_scale {ρ : Representation K G V} {L : Submodule R V}
    (hL : IsGLattice ρ L) {c : K} (hc : c ≠ 0) :
    RepEquiv (redRep ρ (scaleSubmodule c L) (isGLattice_scale hL hc)) (redRep ρ L hL) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  let fR : scaleSubmodule c L →ₗ[R] L :=
    { toFun := fun x => ⟨c⁻¹ • x.1, (mem_scaleSubmodule_iff_inv hc).1 x.2⟩
      map_add' := fun x y => Subtype.ext (smul_add c⁻¹ x.1 y.1)
      map_smul' := fun r x => Subtype.ext (by
        change c⁻¹ • (r • x.1) = r • (c⁻¹ • x.1)
        rw [← algebraMap_smul K r, smul_comm, algebraMap_smul]) }
  let gR : L →ₗ[R] scaleSubmodule c L :=
    { toFun := fun x => ⟨c • x.1, mem_scaleSubmodule.2 ⟨x.1, x.2, rfl⟩⟩
      map_add' := fun x y => Subtype.ext (smul_add c x.1 y.1)
      map_smul' := fun r x => Subtype.ext (by
        change c • (r • x.1) = r • (c • x.1)
        rw [← algebraMap_smul K r, smul_comm, algebraMap_smul]) }
  have hf_le : IsLocalRing.maximalIdeal R • (⊤ : Submodule R (scaleSubmodule c L)) ≤
      Submodule.comap fR (IsLocalRing.maximalIdeal R • (⊤ : Submodule R L)) := by
    intro x hx
    rw [Submodule.mem_comap, mem_maxIdeal_smul_top_iff (K := K) hπ L]
    rw [mem_maxIdeal_smul_top_iff (K := K) hπ (scaleSubmodule c L)] at hx
    rcases (scaleSubmodule_algebraMap_mem π _).1 hx with ⟨y, hy, hxy⟩
    refine (scaleSubmodule_algebraMap_mem π L).2 ⟨c⁻¹ • y, (mem_scaleSubmodule_iff_inv hc).1 hy, ?_⟩
    change π • (c⁻¹ • y) = c⁻¹ • x.1
    rw [← hxy, ← algebraMap_smul K π, ← algebraMap_smul K π, smul_comm]
  have hg_le : IsLocalRing.maximalIdeal R • (⊤ : Submodule R L) ≤
      Submodule.comap gR (IsLocalRing.maximalIdeal R • (⊤ : Submodule R (scaleSubmodule c L))) := by
    intro x hx
    rw [Submodule.mem_comap, mem_maxIdeal_smul_top_iff (K := K) hπ (scaleSubmodule c L)]
    rw [mem_maxIdeal_smul_top_iff (K := K) hπ L] at hx
    rcases (scaleSubmodule_algebraMap_mem π L).1 hx with ⟨y, hy, hxy⟩
    refine (scaleSubmodule_algebraMap_mem π _).2 ⟨c • y, mem_scaleSubmodule.2 ⟨y, hy, rfl⟩, ?_⟩
    change π • (c • y) = c • x.1
    rw [← hxy, ← algebraMap_smul K π, ← algebraMap_smul K π, smul_comm]
  let qfR : RedSpace R (scaleSubmodule c L) →ₗ[R] RedSpace R L := Submodule.mapQ _ _ fR hf_le
  let qgR : RedSpace R L →ₗ[R] RedSpace R (scaleSubmodule c L) := Submodule.mapQ _ _ gR hg_le
  let e : RedSpace R (scaleSubmodule c L) ≃ₗ[R ⧸ IsLocalRing.maximalIdeal R] RedSpace R L :=
    { toFun := qfR
      invFun := qgR
      map_add' := qfR.map_add
      map_smul' := fun s x => by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective s
        exact qfR.map_smul r x
      left_inv := fun x => by
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        change Submodule.Quotient.mk (⟨c • (c⁻¹ • v.1), _⟩ : scaleSubmodule c L) = Submodule.Quotient.mk v
        congr 1
        exact Subtype.ext (smul_inv_smul₀ hc v.1)
      right_inv := fun x => by
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        change Submodule.Quotient.mk (⟨c⁻¹ • (c • v.1), _⟩ : L) = Submodule.Quotient.mk v
        congr 1
        exact Subtype.ext (inv_smul_smul₀ hc v.1) }
  refine ⟨e, fun g x => ?_⟩
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change Submodule.Quotient.mk (⟨c⁻¹ • ρ g v.1, _⟩ : L) =
    Submodule.Quotient.mk (⟨ρ g (c⁻¹ • v.1), _⟩ : L)
  congr 1
  exact Subtype.ext (map_smul (ρ g) c⁻¹ v.1).symm

private theorem exists_pow_smul_mem_of_span_top {π : R} (hπ : Irreducible π)
    {L : Submodule R V} (hspan : Submodule.span K (L : Set V) = ⊤) (v : V) :
    ∃ n : ℕ, (π ^ n : R) • v ∈ L := by
  have hv : v ∈ Submodule.span K (L : Set V) := hspan.symm ▸ Submodule.mem_top
  refine Submodule.span_induction (p := fun w _ => ∃ n : ℕ, (π ^ n : R) • w ∈ L) ?_ ?_ ?_ ?_ hv
  · intro w hw
    exact ⟨0, by simpa using hw⟩
  · exact ⟨0, by simp⟩
  · rintro x y _ _ ⟨n₁, hx⟩ ⟨n₂, hy⟩
    refine ⟨max n₁ n₂, ?_⟩
    rw [smul_add]
    refine add_mem ?_ ?_
    · have h1 : π ^ max n₁ n₂ = π ^ (max n₁ n₂ - n₁) * π ^ n₁ := by
        rw [← pow_add, Nat.sub_add_cancel (le_max_left _ _)]
      rw [h1, mul_smul]
      exact L.smul_mem _ hx
    · have h2 : π ^ max n₁ n₂ = π ^ (max n₁ n₂ - n₂) * π ^ n₂ := by
        rw [← pow_add, Nat.sub_add_cancel (le_max_right _ _)]
      rw [h2, mul_smul]
      exact L.smul_mem _ hy
  · rintro c x _ ⟨n, hx⟩
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) c
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    obtain ⟨m, u, hbu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb0 hπ
    refine ⟨m + n, ?_⟩
    have hu0 : (algebraMap R K (u : R)) ≠ 0 := algebraMap_ne_zero_of_ne_zero u.ne_zero
    have hπ0 : algebraMap R K π ≠ 0 := algebraMap_irr_ne_zero hπ
    have heq : (π ^ (m + n) : R) • ((algebraMap R K a / algebraMap R K b) • x) =
        (((u⁻¹ : Rˣ) : R) * a) • ((π ^ n : R) • x) := by
      rw [← algebraMap_smul K (π ^ (m + n)), ← algebraMap_smul K (((u⁻¹ : Rˣ) : R) * a),
        ← algebraMap_smul K (π ^ n), smul_smul, smul_smul]
      congr 1
      rw [hbu, map_mul, map_pow, map_pow, pow_add, map_mul, map_pow]
      have huinv : algebraMap R K ((u⁻¹ : Rˣ) : R) * algebraMap R K (u : R) = 1 := by
        rw [← map_mul]; simp
      field_simp [hu0, hπ0]
      linear_combination -algebraMap R K a * huinv
    rw [heq]
    exact L.smul_mem _ hx

private theorem exists_pow_scale_le {π : R} (hπ : Irreducible π)
    {L₁ L₂ : Submodule R V} (hfg : L₁.FG) (hspan : Submodule.span K (L₂ : Set V) = ⊤) :
    ∃ n : ℕ, scaleSubmodule ((algebraMap R K π) ^ n) L₁ ≤ L₂ := by
  rcases hfg with ⟨s, hs⟩
  classical
  let f : V → ℕ := fun v => (exists_pow_smul_mem_of_span_top hπ hspan v).choose
  let N : ℕ := s.sup f
  refine ⟨N, ?_⟩
  intro x hx
  rw [← map_pow] at hx
  rcases (scaleSubmodule_algebraMap_mem (π ^ N) L₁).1 hx with ⟨y, hy, rfl⟩
  rw [← hs] at hy
  refine Submodule.span_induction (p := fun w _ => (π ^ N : R) • w ∈ L₂) ?_ ?_ ?_ ?_ hy
  · intro w hw
    have hle : f w ≤ N := Finset.le_sup hw
    have hpow : π ^ N = π ^ (N - f w) * π ^ f w := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [hpow, mul_smul]
    exact L₂.smul_mem _ (exists_pow_smul_mem_of_span_top hπ hspan w).choose_spec
  · simp
  · intro a b _ _ ha hb
    rw [smul_add]
    exact add_mem ha hb
  · intro r a _ ha
    rw [smul_comm]
    exact L₂.smul_mem r ha

private theorem exists_zpow_scale_le_not_le_pi {π : R} (hπ : Irreducible π)
    {L₁ L₂ : Submodule R V} (hfg₁ : L₁.FG) (hfg₂ : L₂.FG)
    (hspan₁ : Submodule.span K (L₁ : Set V) = ⊤)
    (hspan₂ : Submodule.span K (L₂ : Set V) = ⊤)
    (hne₂ : L₂ ≠ ⊥) :
    ∃ k : ℤ, scaleSubmodule ((algebraMap R K π) ^ k) L₁ ≤ L₂ ∧
      ¬ scaleSubmodule ((algebraMap R K π) ^ k) L₁ ≤ scaleSubmodule (algebraMap R K π) L₂ := by
  have hπK : algebraMap R K π ≠ 0 := algebraMap_irr_ne_zero hπ
  obtain ⟨n₁, hn₁⟩ := exists_pow_scale_le hπ hfg₁ hspan₂
  obtain ⟨n₂, hn₂⟩ := exists_pow_scale_le hπ hfg₂ hspan₁
  let M : Submodule R V := scaleSubmodule ((algebraMap R K π) ^ n₁) L₁
  have hMle : M ≤ L₂ := hn₁
  have hMfg : M.FG := hfg₁.map _
  have hMne : M ≠ ⊥ := by
    intro hbot
    have hL₂_le : scaleSubmodule ((algebraMap R K π) ^ (n₁ + n₂)) L₂ ≤ M := by
      rw [pow_add, ← scaleSubmodule_mul]
      exact scaleSubmodule_mono hn₂
    rw [hbot] at hL₂_le
    apply hne₂
    rw [eq_bot_iff]
    intro x hx
    have h0 : ((algebraMap R K π) ^ (n₁ + n₂)) • x = 0 :=
      (Submodule.mem_bot R).1 (hL₂_le (mem_scaleSubmodule.2 ⟨x, hx, rfl⟩))
    exact (smul_eq_zero.1 h0).resolve_left (pow_ne_zero _ hπK)
  have hex : ∃ j : ℕ, ¬ M ≤ scaleSubmodule ((algebraMap R K π) ^ j) L₂ := by
    refine ⟨n₁ + n₂ + 1, fun hle => ?_⟩
    have hM_le_piM : M ≤ IsLocalRing.maximalIdeal R • M := by
      have h1 : scaleSubmodule ((algebraMap R K π) ^ (n₁ + n₂ + 1)) L₂ ≤
          scaleSubmodule (algebraMap R K π) M := by
        rw [pow_succ', ← scaleSubmodule_mul]
        apply scaleSubmodule_mono
        rw [pow_add, ← scaleSubmodule_mul]
        exact scaleSubmodule_mono hn₂
      intro x hx
      have hx' := h1 (hle hx)
      rcases (scaleSubmodule_algebraMap_mem π M).1 hx' with ⟨y, hy, rfl⟩
      rw [hπ.maximalIdeal_eq]
      exact Submodule.smul_mem_smul (Ideal.subset_span rfl) hy
    have hjac : IsLocalRing.maximalIdeal R ≤ Ideal.jacobson ⊥ := by
      rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    have hbot : M ≤ ⊥ :=
      Submodule.le_of_le_smul_of_le_jacobson_bot hMfg hjac (by simpa using hM_le_piM)
    exact hMne (le_antisymm hbot bot_le)
  classical
  let j₀ : ℕ := Nat.find hex
  have hj₀ : ¬ M ≤ scaleSubmodule ((algebraMap R K π) ^ j₀) L₂ := Nat.find_spec hex
  have hj₀_pos : 0 < j₀ := by
    by_contra h0
    have heq : j₀ = 0 := by omega
    rw [heq, pow_zero, scaleSubmodule_one] at hj₀
    exact hj₀ hMle
  have hprev : M ≤ scaleSubmodule ((algebraMap R K π) ^ (j₀ - 1)) L₂ := by
    by_contra hnot
    exact Nat.find_min hex (by omega : j₀ - 1 < j₀) hnot
  let k : ℤ := (n₁ : ℤ) - ((j₀ - 1 : ℕ) : ℤ)
  have hpow_eq : (algebraMap R K π) ^ k =
      ((algebraMap R K π) ^ (j₀ - 1))⁻¹ * (algebraMap R K π) ^ n₁ := by
    rw [show k = (n₁ : ℤ) - ((j₀ - 1 : ℕ) : ℤ) from rfl, zpow_sub₀ hπK, zpow_natCast,
      zpow_natCast, div_eq_inv_mul]
  refine ⟨k, ?_, ?_⟩
  · rw [hpow_eq, ← scaleSubmodule_mul]
    intro x hx
    rcases mem_scaleSubmodule.1 hx with ⟨y, hy, rfl⟩
    exact (mem_scaleSubmodule_iff_inv (pow_ne_zero _ hπK)).1 (hprev hy)
  · intro hle
    apply hj₀
    intro y hy
    have hy' : ((algebraMap R K π) ^ (j₀ - 1))⁻¹ • y ∈ scaleSubmodule ((algebraMap R K π) ^ k) L₁ := by
      rw [hpow_eq, ← scaleSubmodule_mul]
      exact mem_scaleSubmodule.2 ⟨y, hy, rfl⟩
    have hy'' := hle hy'
    rcases mem_scaleSubmodule.1 hy'' with ⟨z, hz, hz_eq⟩
    refine mem_scaleSubmodule.2 ⟨z, hz, ?_⟩
    have hj_eq : j₀ = (j₀ - 1) + 1 := by omega
    rw [hj_eq, pow_succ, mul_smul, hz_eq, smul_inv_smul₀ (pow_ne_zero _ hπK)]

/-! ### Part 3: Lifting Subrepresentations and Lattice Switching (Q2a) -/

private def liftSubrep (L : Submodule R V)
    (U : Submodule (R ⧸ IsLocalRing.maximalIdeal R) (RedSpace R L)) : Submodule R V :=
  (Submodule.comap (Submodule.mkQ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R L)))
    (U.restrictScalars R)).map L.subtype

private theorem mem_liftSubrep (L : Submodule R V)
    (U : Submodule (R ⧸ IsLocalRing.maximalIdeal R) (RedSpace R L)) (x : V) :
    x ∈ liftSubrep L U ↔ ∃ hx : x ∈ L, (Submodule.Quotient.mk ⟨x, hx⟩ : RedSpace R L) ∈ U := by
  simp only [liftSubrep, Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype,
    Submodule.mkQ_apply, Submodule.restrictScalars_mem]
  constructor
  · rintro ⟨⟨y, hy⟩, hyU, rfl⟩
    exact ⟨hy, hyU⟩
  · rintro ⟨hx, hxU⟩
    exact ⟨⟨x, hx⟩, hxU, rfl⟩

private theorem liftSubrep_le (L : Submodule R V)
    (U : Submodule (R ⧸ IsLocalRing.maximalIdeal R) (RedSpace R L)) :
    liftSubrep L U ≤ L := by
  intro x hx
  exact ((mem_liftSubrep L U x).1 hx).1

omit [IsFractionRing R K] in
private theorem pi_scale_le_liftSubrep {π : R} (hπ : Irreducible π) (L : Submodule R V)
    (U : Submodule (R ⧸ IsLocalRing.maximalIdeal R) (RedSpace R L)) :
    scaleSubmodule (algebraMap R K π) L ≤ liftSubrep L U := by
  intro x hx
  have hxL : x ∈ L := scaleSubmodule_algebraMap_le π L hx
  refine (mem_liftSubrep L U x).2 ⟨hxL, ?_⟩
  rw [(mkQ_eq_zero_iff K hπ L ⟨x, hxL⟩).2 hx]
  exact U.zero_mem

private theorem liftSubrep_mono (L : Submodule R V)
    {A B : Submodule (R ⧸ IsLocalRing.maximalIdeal R) (RedSpace R L)} (h : A ≤ B) :
    liftSubrep L A ≤ liftSubrep L B := by
  intro x hx
  rcases (mem_liftSubrep L A x).1 hx with ⟨hxL, hxA⟩
  exact (mem_liftSubrep L B x).2 ⟨hxL, h hxA⟩

omit [IsFractionRing R K] in
private theorem liftSubrep_gStable {ρ : Representation K G V} {L : Submodule R V}
    (hL : IsGLattice ρ L)
    {U : Submodule (R ⧸ IsLocalRing.maximalIdeal R) (RedSpace R L)}
    (hU : IsSubrep (redRep ρ L hL) U) :
    ∀ g : G, ∀ x ∈ liftSubrep L U, ρ g x ∈ liftSubrep L U := by
  intro g x hx
  rcases (mem_liftSubrep L U x).1 hx with ⟨hxL, hxU⟩
  refine (mem_liftSubrep L U (ρ g x)).2 ⟨hL.2.2 g x hxL, ?_⟩
  exact hU g (Submodule.Quotient.mk ⟨x, hxL⟩) hxU

private theorem lattice_switch_embedding {ρ : Representation K G V} {L : Submodule R V}
    (hL : IsGLattice ρ L)
    (A B : Submodule (R ⧸ IsLocalRing.maximalIdeal R) (RedSpace R L))
    (hA : IsSubrep (redRep ρ L hL) A) (hB : IsSubrep (redRep ρ L hL) B)
    (_hAB : A ≤ B) :
    ∃ (L' : Submodule R V) (hL' : IsGLattice ρ L')
      (T : Submodule (R ⧸ IsLocalRing.maximalIdeal R) (RedSpace R L'))
      (hT : IsSubrep (redRep ρ L' hL') T),
      RepEquiv (subrepRep (redRep ρ L' hL') T hT)
        (subquotRep (redRep ρ L hL) A B hA hB) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hπK : algebraMap R K π ≠ 0 := algebraMap_irr_ne_zero hπ
  let LA : Submodule R V := liftSubrep L A
  let LB : Submodule R V := liftSubrep L B
  let L' : Submodule R V := scaleSubmodule (algebraMap R K π)⁻¹ LA
  have hL_le_L' : L ≤ L' := by
    intro x hx
    rw [mem_scaleSubmodule_iff_inv (inv_ne_zero hπK), inv_inv]
    exact pi_scale_le_liftSubrep hπ L A (mem_scaleSubmodule.2 ⟨x, hx, rfl⟩)
  have hL'_le : L' ≤ scaleSubmodule (algebraMap R K π)⁻¹ L :=
    scaleSubmodule_mono (liftSubrep_le L A)
  have hL' : IsGLattice ρ L' :=
    isGLattice_of_between (c := algebraMap R K π) hπK
      (isGLattice_scale hL (inv_ne_zero hπK))
      (by rw [scaleSubmodule_mul, mul_inv_cancel₀ hπK, scaleSubmodule_one]; exact hL_le_L')
      hL'_le
      (fun g x hx => by
        rcases mem_scaleSubmodule.1 hx with ⟨y, hy, rfl⟩
        exact mem_scaleSubmodule.2 ⟨ρ g y, liftSubrep_gStable hL hA g y hy,
          (map_smul (ρ g) _ y).symm⟩)
  have hpiL' : scaleSubmodule (algebraMap R K π) L' = LA := by
    rw [scaleSubmodule_mul, mul_inv_cancel₀ hπK, scaleSubmodule_one]
  let mkL' : L' →ₗ[R] RedSpace R L' :=
    Submodule.mkQ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R L'))
  let T : Submodule (R ⧸ IsLocalRing.maximalIdeal R) (RedSpace R L') :=
    { carrier := mkL' '' (Submodule.comap L'.subtype LB)
      add_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨x + y, add_mem hx hy, map_add mkL' x y⟩
      zero_mem' := ⟨0, zero_mem _, map_zero mkL'⟩
      smul_mem' := by
        rintro c _ ⟨x, hx, rfl⟩
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
        exact ⟨r • x, Submodule.smul_mem _ r hx, map_smul mkL' r x⟩ }
  have hT : IsSubrep (redRep ρ L' hL') T := by
    rintro g _ ⟨x, hx, rfl⟩
    exact ⟨⟨ρ g x.1, hL'.2.2 g x.1 x.2⟩, liftSubrep_gStable hL hB g x.1 hx, rfl⟩
  have hLB_le_L' : LB ≤ L' := (liftSubrep_le L B).trans hL_le_L'
  have hLB_le_L : LB ≤ L := liftSubrep_le L B
  let φR : LB →ₗ[R] T :=
    { toFun := fun x => ⟨mkL' ⟨x.1, hLB_le_L' x.2⟩, ⟨⟨x.1, hLB_le_L' x.2⟩, x.2, rfl⟩⟩
      map_add' := fun x y => Subtype.ext (by
        change mkL' (⟨x.1, hLB_le_L' x.2⟩ + ⟨y.1, hLB_le_L' y.2⟩) =
          mkL' ⟨x.1, hLB_le_L' x.2⟩ + mkL' ⟨y.1, hLB_le_L' y.2⟩
        exact map_add mkL' _ _)
      map_smul' := fun r x => Subtype.ext (by
        change mkL' (r • ⟨x.1, hLB_le_L' x.2⟩) = r • mkL' ⟨x.1, hLB_le_L' x.2⟩
        exact map_smul mkL' r _) }
  let ψR : LB →ₗ[R] (B ⧸ Submodule.comap B.subtype A) :=
    { toFun := fun x =>
        Submodule.Quotient.mk ⟨Submodule.Quotient.mk ⟨x.1, hLB_le_L x.2⟩,
          ((mem_liftSubrep L B x.1).1 x.2).2⟩
      map_add' := fun x y => rfl
      map_smul' := fun r x => rfl }
  have hker_eq : ∀ x : LB, φR x = 0 ↔ ψR x = 0 := by
    intro x
    have h1 : φR x = 0 ↔ x.1 ∈ LA := by
      rw [Subtype.ext_iff]
      change mkL' ⟨x.1, hLB_le_L' x.2⟩ = 0 ↔ x.1 ∈ LA
      rw [← hpiL']
      exact mkL_eq_zero_iff K hπ L' ⟨x.1, hLB_le_L' x.2⟩
    have h2 : ψR x = 0 ↔ x.1 ∈ LA := by
      change (Submodule.Quotient.mk ⟨Submodule.Quotient.mk ⟨x.1, hLB_le_L x.2⟩, _⟩ :
        B ⧸ Submodule.comap B.subtype A) = 0 ↔ x.1 ∈ LA
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype]
      dsimp only
      rw [mem_liftSubrep]
      exact ⟨fun h => ⟨hLB_le_L x.2, h⟩, fun ⟨_, h⟩ => h⟩
    exact h1.trans h2.symm
  have hφ_surj : Function.Surjective φR := by
    rintro ⟨_, ⟨x, hx, rfl⟩⟩
    exact ⟨⟨x.1, hx⟩, Subtype.ext rfl⟩
  have hψ_surj : Function.Surjective ψR := by
    intro q
    obtain ⟨⟨b, hb⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    exact ⟨⟨v.1, (mem_liftSubrep L B v.1).2 ⟨v.2, hb⟩⟩, rfl⟩
  classical
  let fwdFun : T → (B ⧸ Submodule.comap B.subtype A) := fun t => ψR (hφ_surj t).choose
  let bwdFun : (B ⧸ Submodule.comap B.subtype A) → T := fun q => φR (hψ_surj q).choose
  have hfwd_eq : ∀ x : LB, fwdFun (φR x) = ψR x := by
    intro x
    have hdiff : φR ((hφ_surj (φR x)).choose - x) = 0 := by
      rw [map_sub, (hφ_surj (φR x)).choose_spec, sub_self]
    have hdiff' := (hker_eq _).1 hdiff
    rw [map_sub, sub_eq_zero] at hdiff'
    exact hdiff'
  have hbwd_eq : ∀ x : LB, bwdFun (ψR x) = φR x := by
    intro x
    have hdiff : ψR ((hψ_surj (ψR x)).choose - x) = 0 := by
      rw [map_sub, (hψ_surj (ψR x)).choose_spec, sub_self]
    have hdiff' := (hker_eq _).2 hdiff
    rw [map_sub, sub_eq_zero] at hdiff'
    exact hdiff'
  let e : T ≃ₗ[R ⧸ IsLocalRing.maximalIdeal R] (B ⧸ Submodule.comap B.subtype A) :=
    { toFun := fwdFun
      invFun := bwdFun
      map_add' := fun t₁ t₂ => by
        obtain ⟨x₁, rfl⟩ := hφ_surj t₁
        obtain ⟨x₂, rfl⟩ := hφ_surj t₂
        rw [← map_add, hfwd_eq, hfwd_eq, hfwd_eq, map_add]
      map_smul' := fun c t => by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
        obtain ⟨x, rfl⟩ := hφ_surj t
        have hsm : (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) r) • φR x = φR (r • x) := by
          rw [map_smul]; rfl
        rw [hsm, hfwd_eq, hfwd_eq]
        exact map_smul ψR r x
      left_inv := fun t => by
        obtain ⟨x, rfl⟩ := hφ_surj t
        rw [hfwd_eq, hbwd_eq]
      right_inv := fun q => by
        obtain ⟨x, rfl⟩ := hψ_surj q
        rw [hbwd_eq, hfwd_eq] }
  refine ⟨L', hL', T, hT, ⟨e, fun g t => ?_⟩⟩
  obtain ⟨x, rfl⟩ := hφ_surj t
  have h1 : subrepRep (redRep ρ L' hL') T hT g (φR x) =
      φR ⟨ρ g x.1, liftSubrep_gStable hL hB g x.1 x.2⟩ := rfl
  have h2 : subquotRep (redRep ρ L hL) A B hA hB g (ψR x) =
      ψR ⟨ρ g x.1, liftSubrep_gStable hL hB g x.1 x.2⟩ := rfl
  change fwdFun (subrepRep (redRep ρ L' hL') T hT g (φR x)) =
    subquotRep (redRep ρ L hL) A B hA hB g (fwdFun (φR x))
  rw [h1, hfwd_eq, hfwd_eq, h2]

omit [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K]
  [IsFractionRing R K] [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V] in
private theorem simple_of_repEquiv {k : Type} [CommRing k] {W₁ W₂ : Type}
    [AddCommGroup W₁] [Module k W₁] [AddCommGroup W₂] [Module k W₂]
    {σ₁ : Representation k G W₁} {σ₂ : Representation k G W₂}
    (heq : RepEquiv σ₁ σ₂) (h₂ : IsSimpleRep σ₂) : IsSimpleRep σ₁ := by
  rcases heq with ⟨e, he⟩
  have := h₂.1
  refine ⟨e.symm.injective.nontrivial, fun U hU => ?_⟩
  have hU' : IsSubrep σ₂ (U.map e.toLinearMap) := by
    rintro g _ ⟨x, hx, rfl⟩
    exact ⟨σ₁ g x, hU g x hx, he g x⟩
  rcases h₂.2 (U.map e.toLinearMap) hU' with hbot | htop
  · left
    rw [eq_bot_iff]
    intro x hx
    have h0 : e x = 0 := (Submodule.mem_bot k).1 (hbot ▸ Submodule.mem_map_of_mem hx)
    exact (Submodule.mem_bot k).2 (e.map_eq_zero_iff.1 h0)
  · right
    rw [eq_top_iff]
    intro x _
    have hmem : e x ∈ U.map e.toLinearMap := htop.symm ▸ Submodule.mem_top
    rcases Submodule.mem_map.1 hmem with ⟨y, hy, hyx⟩
    rwa [← e.injective hyx]

omit [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K]
  [IsFractionRing R K] [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V] in
private theorem indecomposable_of_repEquiv {k : Type} [CommRing k] {W₁ W₂ : Type}
    [AddCommGroup W₁] [Module k W₁] [AddCommGroup W₂] [Module k W₂]
    {σ₁ : Representation k G W₁} {σ₂ : Representation k G W₂}
    (heq : RepEquiv σ₁ σ₂) (h₂ : IsIndecomposableRep σ₂) : IsIndecomposableRep σ₁ := by
  rcases heq with ⟨e, he⟩
  have := h₂.1
  refine ⟨e.symm.injective.nontrivial, fun U₁ U₂ hU₁ hU₂ hcompl => ?_⟩
  have hm₁ : IsSubrep σ₂ (U₁.map e.toLinearMap) := by
    rintro g _ ⟨x, hx, rfl⟩; exact ⟨σ₁ g x, hU₁ g x hx, he g x⟩
  have hm₂ : IsSubrep σ₂ (U₂.map e.toLinearMap) := by
    rintro g _ ⟨x, hx, rfl⟩; exact ⟨σ₁ g x, hU₂ g x hx, he g x⟩
  have hcompl' : IsCompl (U₁.map e.toLinearMap) (U₂.map e.toLinearMap) := by
    constructor
    · rw [disjoint_iff, eq_bot_iff]
      rintro y ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, h12⟩⟩
      have hxeq : x₂ = x₁ := e.injective h12
      rw [hxeq] at hx₂
      have hx0 : x₁ = 0 := (Submodule.mem_bot k).1 ((disjoint_iff.1 hcompl.disjoint) ▸ ⟨hx₁, hx₂⟩)
      simp [hx0]
    · rw [codisjoint_iff, eq_top_iff]
      intro y _
      have htop : e.symm y ∈ U₁ ⊔ U₂ := hcompl.codisjoint.eq_top.symm ▸ Submodule.mem_top
      rcases Submodule.mem_sup.1 htop with ⟨x₁, hx₁, x₂, hx₂, hsum⟩
      have hy : y = e x₁ + e x₂ := by
        rw [← map_add, hsum, e.apply_symm_apply]
      rw [hy]
      exact Submodule.add_mem_sup (Submodule.mem_map_of_mem hx₁) (Submodule.mem_map_of_mem hx₂)
  rcases h₂.2 _ _ hm₁ hm₂ hcompl' with hbot | hbot
  · left
    rw [eq_bot_iff]
    intro x hx
    exact (Submodule.mem_bot k).2 (e.map_eq_zero_iff.1 ((Submodule.mem_bot k).1 (hbot ▸ Submodule.mem_map_of_mem hx)))
  · right
    rw [eq_bot_iff]
    intro x hx
    exact (Submodule.mem_bot k).2 (e.map_eq_zero_iff.1 ((Submodule.mem_bot k).1 (hbot ▸ Submodule.mem_map_of_mem hx)))

omit [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K]
  [IsFractionRing R K] [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V] in
private theorem indecomposable_of_simpleSocle {k : Type} [CommRing k] {W : Type}
    [AddCommGroup W] [Module k W] {σ : Representation k G W} {T : Submodule k W}
    (hT : IsSimpleSocle σ T) : IsIndecomposableRep σ := by
  have hnt : Nontrivial W := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    apply hT.2.1
    rw [eq_bot_iff]
    intro x _
    exact (Submodule.mem_bot k).2 (Subsingleton.elim x 0)
  refine ⟨hnt, fun U₁ U₂ hU₁ hU₂ hcompl => ?_⟩
  by_contra hboth
  push Not at hboth
  have h1 : T ≤ U₁ := hT.2.2 U₁ hU₁ hboth.1
  have h2 : T ≤ U₂ := hT.2.2 U₂ hU₂ hboth.2
  have hle : T ≤ U₁ ⊓ U₂ := le_inf h1 h2
  rw [disjoint_iff.1 hcompl.disjoint] at hle
  exact hT.2.1 (le_antisymm hle bot_le)

private theorem part2a_aux {ρ : Representation K G V} {L : Submodule R V}
    (hL : IsGLattice ρ L)
    (A B : Submodule (R ⧸ IsLocalRing.maximalIdeal R) (RedSpace R L))
    (hA : IsSubrep (redRep ρ L hL) A) (hB : IsSubrep (redRep ρ L hL) B)
    (hAB : A ≤ B) (hsimp : IsSimpleRep (subquotRep (redRep ρ L hL) A B hA hB)) :
    ∃ (L' : Submodule R V) (hL' : IsGLattice ρ L')
      (T : Submodule (R ⧸ IsLocalRing.maximalIdeal R) (RedSpace R L'))
      (hT : IsSubrep (redRep ρ L' hL') T),
      IsSimpleRep (subrepRep (redRep ρ L' hL') T hT) ∧
      RepEquiv (subrepRep (redRep ρ L' hL') T hT)
        (subquotRep (redRep ρ L hL) A B hA hB) := by
  obtain ⟨L', hL', T, hT, heq⟩ := lattice_switch_embedding hL A B hA hB hAB
  exact ⟨L', hL', T, hT, simple_of_repEquiv heq hsimp, heq⟩

/-! ### Part 4: Thompson's Theorem (Simple Socle, Q2b) -/

private theorem thompson_uniform_bound [Module.Finite K V]
    {π : R} (hπ : Irreducible π)
    {ρ : Representation K G V}
    (habs : Submodule.span K (Set.range (fun g : G => ρ g)) = ⊤)
    {L : Submodule R V} (hL : IsGLattice ρ L) :
    ∃ e : ℕ, ∀ N : Submodule R V, N ≤ L →
      (∀ g : G, ∀ x ∈ N, ρ g x ∈ N) →
      ¬ N ≤ scaleSubmodule (algebraMap R K π) L →
      scaleSubmodule ((algebraMap R K π) ^ e) L ≤ N := by
  have : Module.Finite R L := Module.Finite.iff_fg.2 hL.1
  have : Module.IsTorsionFree R V := by
    refine Module.IsTorsionFree.of_smul_eq_zero fun r x hrx => ?_
    rw [← algebraMap_smul K r x] at hrx
    rcases smul_eq_zero.1 hrx with hr | hx
    · left; exact IsFractionRing.injective R K (by rw [hr, map_zero])
    · right; exact hx
  have : Module.IsTorsionFree R L := Submodule.instIsTorsionFree L
  have : Module.Free R L := Module.free_of_finite_type_torsion_free'
  let b := Module.Free.chooseBasis R L
  let ι := Module.Free.ChooseBasisIndex R L
  let _ : Fintype ι := Module.Free.ChooseBasisIndex.fintype R L
  classical
  have hb_li : LinearIndependent K (fun i : ι => (b i : V)) := by
    rw [linearIndependent_iff']
    intro s c hsum i hi
    have hdenom : ∀ j ∈ s, ∃ a b₀ : R, b₀ ≠ 0 ∧ c j = algebraMap R K a / algebraMap R K b₀ := by
      intro j _
      obtain ⟨a, b₀, hb₀, hcb⟩ := IsFractionRing.div_surjective (A := R) (c j)
      exact ⟨a, b₀, nonZeroDivisors.ne_zero hb₀, hcb.symm⟩
    let den : ι → R := fun j => if hj : j ∈ s then (hdenom j hj).choose_spec.choose else 1
    let D : R := ∏ j ∈ s, den j
    have hD0 : D ≠ 0 := by
      refine Finset.prod_ne_zero_iff.2 fun j hj => ?_
      simp only [den, dif_pos hj]
      exact (hdenom j hj).choose_spec.choose_spec.1
    have hDR : ∀ j ∈ s, ∃ r : R, algebraMap R K D * c j = algebraMap R K r := by
      intro j hj
      let a := (hdenom j hj).choose
      let b₀ := (hdenom j hj).choose_spec.choose
      have hb₀ : b₀ ≠ 0 := (hdenom j hj).choose_spec.choose_spec.1
      have hcb : c j = algebraMap R K a / algebraMap R K b₀ :=
        (hdenom j hj).choose_spec.choose_spec.2
      have hden_eq : den j = b₀ := dif_pos hj
      have hdvd : b₀ ∣ D := by
        rw [← hden_eq]
        exact Finset.dvd_prod_of_mem den hj
      rcases hdvd with ⟨q, hq⟩
      refine ⟨q * a, ?_⟩
      rw [hq, hcb, map_mul, map_mul]
      have hb₀K : algebraMap R K b₀ ≠ 0 := algebraMap_ne_zero_of_ne_zero hb₀
      field_simp [hb₀K]
    let dR : ι → R := fun j => if hj : j ∈ s then (hDR j hj).choose else 0
    have hsumR : ∑ j ∈ s, dR j • b j = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum, Submodule.coe_zero]
      have hDsum : (algebraMap R K D) • (∑ j ∈ s, c j • (b j : V)) = 0 := by
        rw [hsum, smul_zero]
      rw [Finset.smul_sum] at hDsum
      rw [← hDsum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hdj : algebraMap R K D * c j = algebraMap R K (dR j) := by
        simp only [dR, dif_pos hj]
        exact (hDR j hj).choose_spec
      simp only [Submodule.coe_smul]
      rw [smul_smul, hdj, algebraMap_smul]
    have hdi0 : dR i = 0 := (linearIndependent_iff'.1 b.linearIndependent) s dR hsumR i hi
    have hDci : algebraMap R K D * c i = 0 := by
      have := (hDR i hi).choose_spec
      simp only [dR, dif_pos hi] at hdi0
      rw [hdi0, map_zero] at this
      exact this
    exact (mul_eq_zero.1 hDci).resolve_left (algebraMap_ne_zero_of_ne_zero hD0)
  have hb_span : Submodule.span K (Set.range (fun i : ι => (b i : V))) = ⊤ := by
    rw [eq_top_iff, ← hL.2.1, Submodule.span_le]
    intro x hx
    have hxR : (⟨x, hx⟩ : L) ∈ Submodule.span R (Set.range b) := by
      rw [b.span_eq]; exact Submodule.mem_top
    have hmap : x ∈ Submodule.span R (Set.range (fun i : ι => (b i : V))) := by
      have := Submodule.mem_map_of_mem (f := L.subtype) hxR
      rw [Submodule.map_span, ← Set.range_comp] at this
      exact this
    exact Submodule.span_le_restrictScalars R K _ hmap
  let bK : Module.Basis ι K V := Module.Basis.mk hb_li (le_of_eq hb_span.symm)
  have hbK_apply : ∀ i : ι, bK i = (b i : V) := fun i => by simp [bK]
  let Eij : ι → ι → (V →ₗ[K] V) := fun i j =>
    bK.constr K (fun k => if k = j then bK i else 0)
  have hEij_basis : ∀ i j k : ι, Eij i j (b k : V) = if k = j then (b i : V) else 0 := by
    intro i j k
    rw [← hbK_apply k, ← hbK_apply i]
    simp [Eij]
  have hclear : ∀ T : V →ₗ[K] V, ∃ n : ℕ,
      (π ^ n : R) • T ∈ Submodule.span R (Set.range (fun g : G => ρ g)) := by
    intro T
    have hT : T ∈ Submodule.span K (Set.range (fun g : G => ρ g)) := habs.symm ▸ Submodule.mem_top
    refine Submodule.span_induction
      (p := fun S _ => ∃ n : ℕ, (π ^ n : R) • S ∈ Submodule.span R (Set.range (fun g : G => ρ g)))
      ?_ ?_ ?_ ?_ hT
    · intro S hS
      exact ⟨0, by simpa using Submodule.subset_span hS⟩
    · exact ⟨0, by simp⟩
    · rintro S₁ S₂ _ _ ⟨n₁, h₁⟩ ⟨n₂, h₂⟩
      refine ⟨max n₁ n₂, ?_⟩
      rw [smul_add]
      refine add_mem ?_ ?_
      · have hp : π ^ max n₁ n₂ = π ^ (max n₁ n₂ - n₁) * π ^ n₁ := by
          rw [← pow_add, Nat.sub_add_cancel (le_max_left _ _)]
        rw [hp, mul_smul]
        exact Submodule.smul_mem _ _ h₁
      · have hp : π ^ max n₁ n₂ = π ^ (max n₁ n₂ - n₂) * π ^ n₂ := by
          rw [← pow_add, Nat.sub_add_cancel (le_max_right _ _)]
        rw [hp, mul_smul]
        exact Submodule.smul_mem _ _ h₂
    · rintro c S _ ⟨n, hS⟩
      obtain ⟨a, b₀, hb₀, rfl⟩ := IsFractionRing.div_surjective (A := R) c
      have hb0 : b₀ ≠ 0 := nonZeroDivisors.ne_zero hb₀
      obtain ⟨m, u, hbu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb0 hπ
      refine ⟨m + n, ?_⟩
      have hu0 : algebraMap R K (u : R) ≠ 0 := algebraMap_ne_zero_of_ne_zero u.ne_zero
      have hπ0 : algebraMap R K π ≠ 0 := algebraMap_irr_ne_zero hπ
      have heq : (π ^ (m + n) : R) • ((algebraMap R K a / algebraMap R K b₀) • S) =
          (((u⁻¹ : Rˣ) : R) * a) • ((π ^ n : R) • S) := by
        ext v
        simp only [LinearMap.smul_apply]
        rw [← algebraMap_smul K (π ^ (m + n)), ← algebraMap_smul K (((u⁻¹ : Rˣ) : R) * a),
          ← algebraMap_smul K (π ^ n), smul_smul, smul_smul]
        congr 1
        rw [hbu, map_mul, map_pow, map_pow, pow_add, map_mul, map_pow]
        have huinv : algebraMap R K ((u⁻¹ : Rˣ) : R) * algebraMap R K (u : R) = 1 := by
          rw [← map_mul]; simp
        field_simp [hu0, hπ0]
        linear_combination -algebraMap R K a * huinv
      rw [heq]
      exact Submodule.smul_mem _ _ hS
  let gfun : ι × ι → ℕ := fun p => (hclear (Eij p.1 p.2)).choose
  let e : ℕ := Finset.univ.sup gfun
  refine ⟨e, fun N hNL hNG hNpi => ?_⟩
  have hmem_span : ∀ i j : ι,
      (π ^ e : R) • Eij i j ∈ Submodule.span R (Set.range (fun g : G => ρ g)) := by
    intro i j
    have hle : gfun (i, j) ≤ e := Finset.le_sup (f := gfun) (Finset.mem_univ (i, j))
    have hp : π ^ e = π ^ (e - gfun (i, j)) * π ^ gfun (i, j) := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [hp, mul_smul]
    exact Submodule.smul_mem _ _ (hclear (Eij i j)).choose_spec
  have hact : ∀ T : V →ₗ[K] V, T ∈ Submodule.span R (Set.range (fun g : G => ρ g)) →
      ∀ v ∈ N, T v ∈ N := by
    intro T hT
    refine Submodule.span_induction (p := fun S _ => ∀ v ∈ N, S v ∈ N) ?_ ?_ ?_ ?_ hT
    · rintro _ ⟨g, rfl⟩ v hv
      exact hNG g v hv
    · intro v _; simp
    · intro S₁ S₂ _ _ h₁ h₂ v hv
      exact add_mem (h₁ v hv) (h₂ v hv)
    · intro r S _ hS v hv
      exact N.smul_mem r (hS v hv)
  have hex_v : ∃ v ∈ N, v ∉ scaleSubmodule (algebraMap R K π) L := by
    by_contra hall
    push Not at hall
    exact hNpi hall
  rcases hex_v with ⟨v, hvN, hvpi⟩
  have hvL : v ∈ L := hNL hvN
  have hdecomp : (⟨v, hvL⟩ : L) = ∑ k : ι, (b.repr ⟨v, hvL⟩ k) • b k := (b.sum_repr ⟨v, hvL⟩).symm
  have hex_j : ∃ j₀ : ι, ¬ (π ∣ b.repr ⟨v, hvL⟩ j₀) := by
    by_contra hall
    push Not at hall
    apply hvpi
    refine (scaleSubmodule_algebraMap_mem π L).2
      ⟨(∑ k : ι, (hall k).choose • b k : L).1, Submodule.coe_mem _, ?_⟩
    have hv_eq : (⟨v, hvL⟩ : L) = π • (∑ k : ι, (hall k).choose • b k) := by
      conv_lhs => rw [hdecomp]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_smul, ← (hall k).choose_spec]
    exact (congrArg Subtype.val hv_eq).symm
  rcases hex_j with ⟨j₀, hj₀⟩
  have hunit : IsUnit (b.repr ⟨v, hvL⟩ j₀) := by
    rw [← IsLocalRing.notMem_maximalIdeal, hπ.maximalIdeal_eq, Ideal.mem_span_singleton]
    exact hj₀
  rcases hunit with ⟨u, hu⟩
  have hbi : ∀ i : ι, (π ^ e : R) • (b i : V) ∈ N := by
    intro i
    have hmemN : ((π ^ e : R) • Eij i j₀) v ∈ N := hact _ (hmem_span i j₀) v hvN
    have hv_val : v = ∑ k : ι, (b.repr ⟨v, hvL⟩ k) • (b k : V) := by
      have := congrArg Subtype.val hdecomp
      rw [Submodule.coe_sum] at this
      exact this
    have hEij_v : Eij i j₀ v = (b.repr ⟨v, hvL⟩ j₀) • (b i : V) := by
      conv_lhs => rw [hv_val]
      rw [map_sum]
      rw [Finset.sum_eq_single j₀]
      · rw [← algebraMap_smul K, map_smul, hEij_basis, if_pos rfl, algebraMap_smul]
      · intro k _ hkj
        rw [← algebraMap_smul K, map_smul, hEij_basis, if_neg hkj, smul_zero]
      · intro hnot; exact absurd (Finset.mem_univ j₀) hnot
    change (π ^ e : R) • Eij i j₀ v ∈ N at hmemN
    rw [hEij_v, ← hu] at hmemN
    have hmul := N.smul_mem ((u⁻¹ : Rˣ) : R) hmemN
    rw [smul_comm ((u⁻¹ : Rˣ) : R) (π ^ e : R), smul_smul ((u⁻¹ : Rˣ) : R) (u : R),
      Units.inv_mul, one_smul] at hmul
    exact hmul
  intro x hx
  rw [← map_pow] at hx
  rcases (scaleSubmodule_algebraMap_mem (π ^ e) L).1 hx with ⟨y, hy, rfl⟩
  have hy_eq : y = ∑ i : ι, (b.repr ⟨y, hy⟩ i) • (b i : V) := by
    have := congrArg Subtype.val (b.sum_repr ⟨y, hy⟩).symm
    rw [Submodule.coe_sum] at this
    exact this
  rw [hy_eq, Finset.smul_sum]
  refine Submodule.sum_mem N fun i _ => ?_
  rw [smul_comm]
  exact N.smul_mem _ (hbi i)

private theorem part2b_aux [Module.Finite K V]
    {ρ : Representation K G V}
    (habs : Submodule.span K (Set.range (fun g : G => ρ g)) = ⊤)
    {L : Submodule R V} (hL : IsGLattice ρ L)
    (A B : Submodule (R ⧸ IsLocalRing.maximalIdeal R) (RedSpace R L))
    (hA : IsSubrep (redRep ρ L hL) A) (hB : IsSubrep (redRep ρ L hL) B)
    (hAB : A ≤ B) (hsimp : IsSimpleRep (subquotRep (redRep ρ L hL) A B hA hB)) :
    ∃ (L' : Submodule R V) (hL' : IsGLattice ρ L')
      (T : Submodule (R ⧸ IsLocalRing.maximalIdeal R) (RedSpace R L'))
      (hT : IsSubrep (redRep ρ L' hL') T),
      IsSimpleSocle (redRep ρ L' hL') T ∧
      IsIndecomposableRep (redRep ρ L' hL') ∧
      RepEquiv (subrepRep (redRep ρ L' hL') T hT)
        (subquotRep (redRep ρ L hL) A B hA hB) := by
  obtain ⟨L₁, hL₁, T₁, hT₁, hT₁_simp, hT₁_eq⟩ := part2a_aux hL A B hA hB hAB hsimp
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hπK : algebraMap R K π ≠ 0 := algebraMap_irr_ne_zero hπ
  obtain ⟨e, he⟩ := thompson_uniform_bound hπ habs hL₁
  let M₂ : Submodule R V := liftSubrep L₁ T₁
  have hM₂_le : M₂ ≤ L₁ := liftSubrep_le L₁ T₁
  have hpi_le_M₂ : scaleSubmodule (algebraMap R K π) L₁ ≤ M₂ := pi_scale_le_liftSubrep hπ L₁ T₁
  have hM₂_G : ∀ g : G, ∀ x ∈ M₂, ρ g x ∈ M₂ := liftSubrep_gStable hL₁ hT₁
  have hM₂_not_pi : ¬ M₂ ≤ scaleSubmodule (algebraMap R K π) L₁ := by
    intro hle
    rcases hT₁_simp.1 with ⟨⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩, hne⟩
    have hzero : ∀ t ∈ T₁, t = 0 := by
      intro t ht
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ t
      have hvM₂ : v.1 ∈ M₂ := (mem_liftSubrep L₁ T₁ v.1).2 ⟨v.2, ht⟩
      exact (mkQ_eq_zero_iff K hπ L₁ v).2 (hle hvM₂)
    exact hne (Subtype.ext ((hzero t₁ ht₁).trans (hzero t₂ ht₂).symm))
  let Utop : Submodule R V := scaleSubmodule ((algebraMap R K π) ^ (-(e : ℤ))) L₁
  have hUtop_fg : Utop.FG := hL₁.1.map _
  have hL₁_le_Utop : L₁ ≤ Utop := by
    intro x hx
    rw [mem_scaleSubmodule_iff_inv (zpow_ne_zero _ hπK), ← zpow_neg, neg_neg, zpow_natCast,
      ← map_pow, algebraMap_smul]
    exact L₁.smul_mem _ hx
  have : Module.Finite R Utop := Module.Finite.iff_fg.2 hUtop_fg
  have : IsNoetherian R Utop := isNoetherian_of_isNoetherianRing_of_finite R Utop
  let 𝒮 : Set (Submodule R Utop) :=
    { P | L₁ ≤ P.map Utop.subtype ∧
          (∀ g : G, ∀ x ∈ P.map Utop.subtype, ρ g x ∈ P.map Utop.subtype) ∧
          ¬ M₂ ≤ scaleSubmodule (algebraMap R K π) (P.map Utop.subtype) }
  have h𝒮_ne : 𝒮.Nonempty := by
    refine ⟨Submodule.comap Utop.subtype L₁, ?_⟩
    have hmap : (Submodule.comap Utop.subtype L₁).map Utop.subtype = L₁ := by
      ext x
      simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype]
      exact ⟨fun ⟨_, hy, h⟩ => h ▸ hy, fun hx => ⟨⟨x, hL₁_le_Utop hx⟩, hx, rfl⟩⟩
    exact ⟨hmap.symm.le, by rw [hmap]; exact hL₁.2.2, by rw [hmap]; exact hM₂_not_pi⟩
  obtain ⟨Pmax, hPmax_mem, hPmax_max⟩ :=
    (set_has_maximal_iff_noetherian.2 inferInstance) 𝒮 h𝒮_ne
  let L' : Submodule R V := Pmax.map Utop.subtype
  have hL₁_le_L' : L₁ ≤ L' := hPmax_mem.1
  have hL'_G : ∀ g : G, ∀ x ∈ L', ρ g x ∈ L' := hPmax_mem.2.1
  have hM₂_not_piL' : ¬ M₂ ≤ scaleSubmodule (algebraMap R K π) L' := hPmax_mem.2.2
  have hL'_le_Utop : L' ≤ Utop := by
    rintro x ⟨y, _, rfl⟩; exact y.2
  have hL' : IsGLattice ρ L' :=
    isGLattice_of_between (c := (algebraMap R K π) ^ e) (pow_ne_zero _ hπK)
      (isGLattice_scale hL₁ (zpow_ne_zero _ hπK))
      (by
        rw [scaleSubmodule_mul, ← zpow_natCast, ← zpow_add₀ hπK, add_neg_cancel, zpow_zero,
          scaleSubmodule_one]
        exact hL₁_le_L')
      hL'_le_Utop hL'_G
  let mkL' : L' →ₗ[R] RedSpace R L' :=
    Submodule.mkQ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R L'))
  let T : Submodule (R ⧸ IsLocalRing.maximalIdeal R) (RedSpace R L') :=
    { carrier := mkL' '' (Submodule.comap L'.subtype M₂)
      add_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨x + y, add_mem hx hy, map_add mkL' x y⟩
      zero_mem' := ⟨0, zero_mem _, map_zero mkL'⟩
      smul_mem' := by
        rintro c _ ⟨x, hx, rfl⟩
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
        exact ⟨r • x, Submodule.smul_mem _ r hx, map_smul mkL' r x⟩ }
  have hT : IsSubrep (redRep ρ L' hL') T := by
    rintro g _ ⟨x, hx, rfl⟩
    exact ⟨⟨ρ g x.1, hL'.2.2 g x.1 x.2⟩, hM₂_G g x.1 hx, rfl⟩
  have hT_ne_bot : T ≠ ⊥ := by
    intro hbot
    apply hM₂_not_piL'
    intro x hx
    have hxL' : x ∈ L' := hL₁_le_L' (hM₂_le hx)
    have hmemT : mkL' ⟨x, hxL'⟩ ∈ T := ⟨⟨x, hxL'⟩, hx, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmemT
    exact (mkL_eq_zero_iff K hπ L' ⟨x, hxL'⟩).1 hmemT
  have hM₂_inf : M₂ ⊓ scaleSubmodule (algebraMap R K π) L' =
      scaleSubmodule (algebraMap R K π) L₁ := by
    let mkL₁ : L₁ →ₗ[R] RedSpace R L₁ :=
      Submodule.mkQ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R L₁))
    let S : Submodule (R ⧸ IsLocalRing.maximalIdeal R) T₁ :=
      { carrier := { t | ∃ x : L₁, mkL₁ x = t.1 ∧ x.1 ∈ M₂ ⊓ scaleSubmodule (algebraMap R K π) L' }
        add_mem' := by
          rintro t₁ t₂ ⟨x₁, hx₁, hm₁⟩ ⟨x₂, hx₂, hm₂⟩
          exact ⟨x₁ + x₂, by rw [map_add, hx₁, hx₂]; rfl, add_mem hm₁ hm₂⟩
        zero_mem' := ⟨0, by simp, zero_mem _⟩
        smul_mem' := by
          rintro c t ⟨x, hx, hm⟩
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
          exact ⟨r • x, by rw [map_smul, hx]; rfl, Submodule.smul_mem _ r hm⟩ }
    have hS_sub : IsSubrep (subrepRep (redRep ρ L₁ hL₁) T₁ hT₁) S := by
      rintro g t ⟨x, hx, hm₁, hm₂⟩
      refine ⟨⟨ρ g x.1, hL₁.2.2 g x.1 x.2⟩, ?_, hM₂_G g x.1 hm₁, ?_⟩
      · change redRep ρ L₁ hL₁ g (mkL₁ x) = (subrepRep (redRep ρ L₁ hL₁) T₁ hT₁ g t).1
        rw [hx]; rfl
      · rcases mem_scaleSubmodule.1 hm₂ with ⟨y, hy, hyx⟩
        exact mem_scaleSubmodule.2 ⟨ρ g y, hL'_G g y hy, by rw [← map_smul, hyx]⟩
    rcases hT₁_simp.2 S hS_sub with hSbot | hStop
    · apply le_antisymm
      · intro x ⟨hxM₂, hxpiL'⟩
        have hxL₁ : x ∈ L₁ := hM₂_le hxM₂
        have hxT₁ : mkL₁ ⟨x, hxL₁⟩ ∈ T₁ := ((mem_liftSubrep L₁ T₁ x).1 hxM₂).2
        have hmemS : (⟨mkL₁ ⟨x, hxL₁⟩, hxT₁⟩ : T₁) ∈ S := ⟨⟨x, hxL₁⟩, rfl, hxM₂, hxpiL'⟩
        rw [hSbot, Submodule.mem_bot] at hmemS
        exact (mkL_eq_zero_iff K hπ L₁ ⟨x, hxL₁⟩).1 (congrArg Subtype.val hmemS)
      · exact le_inf hpi_le_M₂ (scaleSubmodule_mono hL₁_le_L')
    · exfalso
      apply hM₂_not_piL'
      intro x hxM₂
      have hxL₁ : x ∈ L₁ := hM₂_le hxM₂
      have hxT₁ : mkL₁ ⟨x, hxL₁⟩ ∈ T₁ := ((mem_liftSubrep L₁ T₁ x).1 hxM₂).2
      have hmemS : (⟨mkL₁ ⟨x, hxL₁⟩, hxT₁⟩ : T₁) ∈ S := hStop.symm ▸ Submodule.mem_top
      rcases hmemS with ⟨y, hy_eq, _, hypiL'⟩
      have hdiff : x - y.1 ∈ scaleSubmodule (algebraMap R K π) L₁ :=
        (mkL_eq_mkL_iff K hπ L₁ ⟨x, hxL₁⟩ y).1 hy_eq.symm
      have hdiff' : x - y.1 ∈ scaleSubmodule (algebraMap R K π) L' :=
        scaleSubmodule_mono hL₁_le_L' hdiff
      simpa using add_mem hdiff' hypiL'
  have hT_eq_T₁ : RepEquiv (subrepRep (redRep ρ L' hL') T hT)
      (subrepRep (redRep ρ L₁ hL₁) T₁ hT₁) := by
    let φR : M₂ →ₗ[R] T :=
      { toFun := fun x => ⟨mkL' ⟨x.1, hL₁_le_L' (hM₂_le x.2)⟩,
          ⟨⟨x.1, hL₁_le_L' (hM₂_le x.2)⟩, x.2, rfl⟩⟩
        map_add' := fun x y => Subtype.ext (by
          change mkL' (⟨x.1, hL₁_le_L' (hM₂_le x.2)⟩ + ⟨y.1, hL₁_le_L' (hM₂_le y.2)⟩) =
            mkL' ⟨x.1, hL₁_le_L' (hM₂_le x.2)⟩ + mkL' ⟨y.1, hL₁_le_L' (hM₂_le y.2)⟩
          exact map_add mkL' _ _)
        map_smul' := fun r x => Subtype.ext (by
          change mkL' (r • ⟨x.1, hL₁_le_L' (hM₂_le x.2)⟩) = r • mkL' ⟨x.1, hL₁_le_L' (hM₂_le x.2)⟩
          exact map_smul mkL' r _) }
    let ψR : M₂ →ₗ[R] T₁ :=
      { toFun := fun x => ⟨Submodule.Quotient.mk ⟨x.1, hM₂_le x.2⟩,
          ((mem_liftSubrep L₁ T₁ x.1).1 x.2).2⟩
        map_add' := fun x y => Subtype.ext rfl
        map_smul' := fun r x => Subtype.ext rfl }
    have hker : ∀ x : M₂, φR x = 0 ↔ ψR x = 0 := by
      intro x
      have h1 : φR x = 0 ↔ x.1 ∈ scaleSubmodule (algebraMap R K π) L' := by
        rw [Subtype.ext_iff]
        change mkL' ⟨x.1, hL₁_le_L' (hM₂_le x.2)⟩ = 0 ↔ _
        exact mkL_eq_zero_iff K hπ L' ⟨x.1, hL₁_le_L' (hM₂_le x.2)⟩
      have h2 : ψR x = 0 ↔ x.1 ∈ scaleSubmodule (algebraMap R K π) L₁ := by
        rw [Subtype.ext_iff]
        change (Submodule.Quotient.mk ⟨x.1, hM₂_le x.2⟩ : RedSpace R L₁) = 0 ↔ _
        exact mkQ_eq_zero_iff K hπ L₁ ⟨x.1, hM₂_le x.2⟩
      rw [h1, h2]
      constructor
      · intro hx; exact hM₂_inf ▸ ⟨x.2, hx⟩
      · intro hx; exact scaleSubmodule_mono hL₁_le_L' hx
    have hφ_surj : Function.Surjective φR := by
      rintro ⟨_, ⟨x, hx, rfl⟩⟩
      exact ⟨⟨x.1, hx⟩, Subtype.ext rfl⟩
    have hψ_surj : Function.Surjective ψR := by
      rintro ⟨t, ht⟩
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ t
      exact ⟨⟨v.1, (mem_liftSubrep L₁ T₁ v.1).2 ⟨v.2, ht⟩⟩, Subtype.ext rfl⟩
    classical
    let fwd : T → T₁ := fun t => ψR (hφ_surj t).choose
    let bwd : T₁ → T := fun t => φR (hψ_surj t).choose
    have hfwd : ∀ x : M₂, fwd (φR x) = ψR x := by
      intro x
      have hd : φR ((hφ_surj (φR x)).choose - x) = 0 := by
        rw [map_sub, (hφ_surj (φR x)).choose_spec, sub_self]
      have hd' := (hker _).1 hd
      rw [map_sub, sub_eq_zero] at hd'
      exact hd'
    have hbwd : ∀ x : M₂, bwd (ψR x) = φR x := by
      intro x
      have hd : ψR ((hψ_surj (ψR x)).choose - x) = 0 := by
        rw [map_sub, (hψ_surj (ψR x)).choose_spec, sub_self]
      have hd' := (hker _).2 hd
      rw [map_sub, sub_eq_zero] at hd'
      exact hd'
    let eqv : T ≃ₗ[R ⧸ IsLocalRing.maximalIdeal R] T₁ :=
      { toFun := fwd
        invFun := bwd
        map_add' := fun t₁ t₂ => by
          obtain ⟨x₁, rfl⟩ := hφ_surj t₁
          obtain ⟨x₂, rfl⟩ := hφ_surj t₂
          rw [← map_add, hfwd, hfwd, hfwd, map_add]
        map_smul' := fun c t => by
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
          obtain ⟨x, rfl⟩ := hφ_surj t
          have hsm : (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) r) • φR x = φR (r • x) := by
            rw [map_smul]; rfl
          rw [hsm, hfwd, hfwd]
          exact map_smul ψR r x
        left_inv := fun t => by obtain ⟨x, rfl⟩ := hφ_surj t; rw [hfwd, hbwd]
        right_inv := fun t => by obtain ⟨x, rfl⟩ := hψ_surj t; rw [hbwd, hfwd] }
    refine ⟨eqv, fun g t => ?_⟩
    obtain ⟨x, rfl⟩ := hφ_surj t
    have h1 : subrepRep (redRep ρ L' hL') T hT g (φR x) = φR ⟨ρ g x.1, hM₂_G g x.1 x.2⟩ := rfl
    have h2 : subrepRep (redRep ρ L₁ hL₁) T₁ hT₁ g (ψR x) = ψR ⟨ρ g x.1, hM₂_G g x.1 x.2⟩ := rfl
    change fwd (subrepRep (redRep ρ L' hL') T hT g (φR x)) =
      subrepRep (redRep ρ L₁ hL₁) T₁ hT₁ g (fwd (φR x))
    rw [h1, hfwd, hfwd, h2]
  have hsoc : IsSimpleSocle (redRep ρ L' hL') T := by
    refine ⟨hT, hT_ne_bot, fun U hU hUne => ?_⟩
    let MU : Submodule R V := liftSubrep L' U
    have hMU_le : MU ≤ L' := liftSubrep_le L' U
    have hpiL'_le_MU : scaleSubmodule (algebraMap R K π) L' ≤ MU := pi_scale_le_liftSubrep hπ L' U
    have hMU_G : ∀ g : G, ∀ x ∈ MU, ρ g x ∈ MU := liftSubrep_gStable hL' hU
    have hMU_not_pi : ¬ MU ≤ scaleSubmodule (algebraMap R K π) L' := by
      intro hle
      apply hUne
      rw [eq_bot_iff]
      intro u hu
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ u
      have hvMU : v.1 ∈ MU := (mem_liftSubrep L' U v.1).2 ⟨v.2, hu⟩
      exact (Submodule.mem_bot _).2 ((mkQ_eq_zero_iff K hπ L' v).2 (hle hvMU))
    let L'' : Submodule R V := scaleSubmodule (algebraMap R K π)⁻¹ MU
    have hL'_le_L'' : L' ≤ L'' := by
      intro x hx
      rw [mem_scaleSubmodule_iff_inv (inv_ne_zero hπK), inv_inv]
      exact hpiL'_le_MU (mem_scaleSubmodule.2 ⟨x, hx, rfl⟩)
    have hL'_lt_L'' : L' < L'' := by
      refine lt_of_le_of_ne hL'_le_L'' fun heq => ?_
      apply hMU_not_pi
      intro x hx
      have hx' : (algebraMap R K π)⁻¹ • x ∈ L'' := mem_scaleSubmodule.2 ⟨x, hx, rfl⟩
      rw [← heq] at hx'
      exact mem_scaleSubmodule.2 ⟨_, hx', smul_inv_smul₀ hπK x⟩
    have hpiL'' : scaleSubmodule (algebraMap R K π) L'' = MU := by
      rw [scaleSubmodule_mul, mul_inv_cancel₀ hπK, scaleSubmodule_one]
    have hL''_G : ∀ g : G, ∀ x ∈ L'', ρ g x ∈ L'' := by
      intro g x hx
      rcases mem_scaleSubmodule.1 hx with ⟨y, hy, rfl⟩
      exact mem_scaleSubmodule.2 ⟨ρ g y, hMU_G g y hy, (map_smul (ρ g) _ y).symm⟩
    have hL''_fg : L''.FG := (fg_of_le_fg hL'.1 hMU_le).map _
    by_contra hnotTU
    have hM₂_not_MU : ¬ M₂ ≤ MU := by
      intro hle
      apply hnotTU
      rintro _ ⟨x, hxM₂, rfl⟩
      exact ((mem_liftSubrep L' U x.1).1 (hle hxM₂)).2
    have hex_r : ∃ r : ℕ, scaleSubmodule ((algebraMap R K π) ^ r) L'' ≤ L₁ :=
      exists_pow_scale_le hπ hL''_fg hL₁.2.1
    classical
    let r₀ : ℕ := Nat.find hex_r
    have hr₀ : scaleSubmodule ((algebraMap R K π) ^ r₀) L'' ≤ L₁ := Nat.find_spec hex_r
    have hr₀_pos : 0 < r₀ := by
      by_contra h0
      have heq0 : r₀ = 0 := by omega
      rw [heq0, pow_zero, scaleSubmodule_one] at hr₀
      exact not_lt_of_ge (hr₀.trans hL₁_le_L') hL'_lt_L''
    have hr₀_not_pi : ¬ scaleSubmodule ((algebraMap R K π) ^ r₀) L'' ≤
        scaleSubmodule (algebraMap R K π) L₁ := by
      intro hle
      have hprev : scaleSubmodule ((algebraMap R K π) ^ (r₀ - 1)) L'' ≤ L₁ := by
        intro x hx
        have hx' : (algebraMap R K π) • x ∈ scaleSubmodule ((algebraMap R K π) ^ r₀) L'' := by
          rcases mem_scaleSubmodule.1 hx with ⟨y, hy, rfl⟩
          refine mem_scaleSubmodule.2 ⟨y, hy, ?_⟩
          have hr_eq : r₀ = (r₀ - 1) + 1 := by omega
          conv_lhs => rw [hr_eq]
          rw [pow_succ', mul_smul]
        exact (mem_scaleSubmodule_iff_inv hπK).1 (hle hx') |> fun h => by
          rwa [inv_smul_smul₀ hπK] at h
      exact Nat.find_min hex_r (by omega : r₀ - 1 < r₀) hprev
    have hN_G : ∀ g : G, ∀ x ∈ scaleSubmodule ((algebraMap R K π) ^ r₀) L'',
        ρ g x ∈ scaleSubmodule ((algebraMap R K π) ^ r₀) L'' := by
      intro g x hx
      rcases mem_scaleSubmodule.1 hx with ⟨y, hy, rfl⟩
      exact mem_scaleSubmodule.2 ⟨ρ g y, hL''_G g y hy, (map_smul (ρ g) _ y).symm⟩
    have hbound : scaleSubmodule ((algebraMap R K π) ^ e) L₁ ≤
        scaleSubmodule ((algebraMap R K π) ^ r₀) L'' :=
      he _ hr₀ hN_G hr₀_not_pi
    have hr₀_le_e : r₀ ≤ e := by
      by_contra hgt
      have hge : 1 ≤ r₀ - e := by omega
      have hL₁_le_MU : L₁ ≤ MU := by
        intro x hx
        have hx' : ((algebraMap R K π) ^ e) • x ∈ scaleSubmodule ((algebraMap R K π) ^ r₀) L'' :=
          hbound (mem_scaleSubmodule.2 ⟨x, hx, rfl⟩)
        rcases mem_scaleSubmodule.1 hx' with ⟨y, hy, hyx⟩
        have hsplit : (algebraMap R K π) ^ r₀ =
            (algebraMap R K π) ^ e * (algebraMap R K π) ^ (r₀ - e) := by
          rw [← pow_add, Nat.add_sub_cancel' (by omega : e ≤ r₀)]
        rw [hsplit, mul_smul] at hyx
        have hx_eq : x = ((algebraMap R K π) ^ (r₀ - e)) • y := by
          have := congrArg (fun z => ((algebraMap R K π) ^ e)⁻¹ • z) hyx.symm
          simpa [inv_smul_smul₀ (pow_ne_zero _ hπK)] using this
        rw [← hpiL'', hx_eq]
        have hsplit2 : (algebraMap R K π) ^ (r₀ - e) =
            algebraMap R K π * (algebraMap R K π) ^ (r₀ - e - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hge]
        rw [hsplit2, mul_smul]
        refine mem_scaleSubmodule.2 ⟨((algebraMap R K π) ^ (r₀ - e - 1)) • y, ?_, rfl⟩
        rw [← map_pow, algebraMap_smul]
        exact L''.smul_mem _ hy
      exact hM₂_not_MU (hM₂_le.trans hL₁_le_MU)
    have hL''_le_Utop : L'' ≤ Utop := by
      intro x hx
      rw [mem_scaleSubmodule_iff_inv (zpow_ne_zero _ hπK), ← zpow_neg, neg_neg, zpow_natCast]
      have hsplit : (algebraMap R K π) ^ e =
          (algebraMap R K π) ^ (e - r₀) * (algebraMap R K π) ^ r₀ := by
        rw [← pow_add, Nat.sub_add_cancel hr₀_le_e]
      rw [hsplit, mul_smul, ← map_pow, algebraMap_smul]
      exact L₁.smul_mem _ (hr₀ (mem_scaleSubmodule.2 ⟨x, hx, rfl⟩))
    let P'' : Submodule R Utop := Submodule.comap Utop.subtype L''
    have hP''_map : P''.map Utop.subtype = L'' := by
      ext x
      simp only [P'', Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype]
      exact ⟨fun ⟨_, hy, h⟩ => h ▸ hy, fun hx => ⟨⟨x, hL''_le_Utop hx⟩, hx, rfl⟩⟩
    have hP''_mem : P'' ∈ 𝒮 := by
      refine ⟨?_, ?_, ?_⟩
      · rw [hP''_map]; exact hL₁_le_L'.trans hL'_le_L''
      · rw [hP''_map]; exact hL''_G
      · rw [hP''_map, hpiL'']; exact hM₂_not_MU
    have hPmax_lt : Pmax < P'' := by
      refine lt_of_le_of_ne ?_ ?_
      · intro x hx
        exact hL'_le_L'' ⟨x, hx, rfl⟩
      · intro heq
        have : L' = L'' := by rw [← hP''_map, ← heq]
        exact hL'_lt_L''.ne this
    exact hPmax_max P'' hP''_mem hPmax_lt
  exact ⟨L', hL', T, hT, hsoc, indecomposable_of_simpleSocle hsoc,
    repEquiv_trans hT_eq_T₁ hT₁_eq⟩

/-! ### Part 5: Uniqueness Criteria (Q1: Simple Reduction, Maschke, and Necessary Conditions) -/

private theorem part3a_aux {π : R} (hπ : Irreducible π)
    {ρ : Representation K G V} {L : Submodule R V} (hL : IsGLattice ρ L)
    (hsimp : IsSimpleRep (redRep ρ L hL))
    (L' : Submodule R V) (hL' : IsGLattice ρ L') :
    (∃ m : ℤ, L' = scaleSubmodule ((algebraMap R K π) ^ m) L) ∧
    RepEquiv (redRep ρ L' hL') (redRep ρ L hL) := by
  have hπK : algebraMap R K π ≠ 0 := algebraMap_irr_ne_zero hπ
  have hLne : L ≠ ⊥ := by
    intro hbot
    rcases hsimp.1 with ⟨x, y, hxy⟩
    obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨⟨b, hb⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [hbot, Submodule.mem_bot] at ha hb
    apply hxy
    congr 1
    exact Subtype.ext (ha.trans hb.symm)
  obtain ⟨k, hk_le, hk_not_pi⟩ :=
    exists_zpow_scale_le_not_le_pi hπ hL'.1 hL.1 hL'.2.1 hL.2.1 hLne
  let L'' : Submodule R V := scaleSubmodule ((algebraMap R K π) ^ k) L'
  have hL''_G : ∀ g : G, ∀ x ∈ L'', ρ g x ∈ L'' := (isGLattice_scale hL' (zpow_ne_zero _ hπK)).2.2
  let mkL : L →ₗ[R] RedSpace R L :=
    Submodule.mkQ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R L))
  let U : Submodule (R ⧸ IsLocalRing.maximalIdeal R) (RedSpace R L) :=
    { carrier := mkL '' (Submodule.comap L.subtype L'')
      add_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨x + y, add_mem hx hy, map_add mkL x y⟩
      zero_mem' := ⟨0, zero_mem _, map_zero mkL⟩
      smul_mem' := by
        rintro c _ ⟨x, hx, rfl⟩
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
        exact ⟨r • x, Submodule.smul_mem _ r hx, map_smul mkL r x⟩ }
  have hU_sub : IsSubrep (redRep ρ L hL) U := by
    rintro g _ ⟨x, hx, rfl⟩
    exact ⟨⟨ρ g x.1, hL.2.2 g x.1 x.2⟩, hL''_G g x.1 hx, rfl⟩
  have hU_ne_bot : U ≠ ⊥ := by
    intro hbot
    apply hk_not_pi
    intro x hx
    have hmem : mkL ⟨x, hk_le hx⟩ ∈ U := ⟨⟨x, hk_le hx⟩, hx, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact (mkL_eq_zero_iff K hπ L ⟨x, hk_le hx⟩).1 hmem
  have hU_top : U = ⊤ := (hsimp.2 U hU_sub).resolve_left hU_ne_bot
  have hL_le_sup : L ≤ L'' ⊔ IsLocalRing.maximalIdeal R • L := by
    intro x hx
    have hmem : mkL ⟨x, hx⟩ ∈ U := hU_top.symm ▸ Submodule.mem_top
    rcases hmem with ⟨y, hyL'', hy_eq⟩
    have hdiff : x - y.1 ∈ scaleSubmodule (algebraMap R K π) L :=
      (mkL_eq_mkL_iff K hπ L ⟨x, hx⟩ y).1 hy_eq.symm
    rcases (scaleSubmodule_algebraMap_mem π L).1 hdiff with ⟨z, hz, hzx⟩
    have hmem_pi : x - y.1 ∈ IsLocalRing.maximalIdeal R • L := by
      rw [← hzx, hπ.maximalIdeal_eq]
      exact Submodule.smul_mem_smul (Ideal.subset_span rfl) hz
    have hx_eq : x = y.1 + (x - y.1) := by abel
    rw [hx_eq]
    exact Submodule.add_mem_sup hyL'' hmem_pi
  have hjac : IsLocalRing.maximalIdeal R ≤ Ideal.jacobson ⊥ := by
    rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
  have hL_le_L'' : L ≤ L'' :=
    Submodule.le_of_le_smul_of_le_jacobson_bot hL.1 hjac hL_le_sup
  have hL''_eq : L'' = L := le_antisymm hk_le hL_le_L''
  have hL'_eq : L' = scaleSubmodule ((algebraMap R K π) ^ (-k)) L := by
    rw [← hL''_eq]
    change L' = scaleSubmodule ((algebraMap R K π) ^ (-k))
      (scaleSubmodule ((algebraMap R K π) ^ k) L')
    rw [scaleSubmodule_mul, ← zpow_add₀ hπK, neg_add_cancel, zpow_zero, scaleSubmodule_one]
  refine ⟨⟨-k, hL'_eq⟩, ?_⟩
  have heq1 : RepEquiv (redRep ρ L'' (isGLattice_scale hL' (zpow_ne_zero _ hπK)))
      (redRep ρ L' hL') := repEquiv_scale hL' (zpow_ne_zero _ hπK)
  have heq2 : RepEquiv (redRep ρ L'' (isGLattice_scale hL' (zpow_ne_zero _ hπK)))
      (redRep ρ L hL) := by
    subst hL''_eq
    exact repEquiv_refl _
  exact repEquiv_trans (repEquiv_symm heq1) heq2

omit [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K]
  [IsFractionRing R K] [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V] in
private theorem maschke_complement {k : Type} [Field k] [Fintype G]
    (hcard : (Fintype.card G : k) ≠ 0)
    {W : Type} [AddCommGroup W] [Module k W]
    (σ : Representation k G W) (U : Submodule k W) (hU : IsSubrep σ U) :
    ∃ W' : Submodule k W, IsSubrep σ W' ∧ IsCompl U W' := by
  obtain ⟨W₀, hW₀⟩ := Submodule.exists_isCompl U
  let proj₀ : W →ₗ[k] W := U.subtype.comp (U.projectionOnto W₀ hW₀)
  have hproj₀_mem : ∀ x : W, proj₀ x ∈ U := fun x => (U.projectionOnto W₀ hW₀ x).2
  have hproj₀_id : ∀ x ∈ U, proj₀ x = x := fun x hx =>
    congrArg Subtype.val (Submodule.projectionOnto_apply_left hW₀ ⟨x, hx⟩)
  let avg : W →ₗ[k] W :=
    (Fintype.card G : k)⁻¹ • ∑ g : G, (σ g⁻¹).comp (proj₀.comp (σ g))
  have havg_apply : ∀ x : W, avg x = (Fintype.card G : k)⁻¹ • ∑ g : G, σ g⁻¹ (proj₀ (σ g x)) := by
    intro x
    simp [avg, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply]
  have havg_mem : ∀ x : W, avg x ∈ U := by
    intro x
    rw [havg_apply]
    refine U.smul_mem _ (Submodule.sum_mem U fun g _ => ?_)
    exact hU g⁻¹ _ (hproj₀_mem _)
  have havg_id : ∀ x ∈ U, avg x = x := by
    intro x hx
    rw [havg_apply]
    have hterm : ∀ g : G, σ g⁻¹ (proj₀ (σ g x)) = x := by
      intro g
      rw [hproj₀_id (σ g x) (hU g x hx)]
      have h1 : σ g⁻¹ (σ g x) = (σ (g⁻¹ * g)) x := by rw [map_mul]; rfl
      rw [h1, inv_mul_cancel, map_one]; rfl
    simp only [hterm, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul k, smul_smul, inv_mul_cancel₀ hcard, one_smul]
  have havg_comm : ∀ (h : G) (x : W), avg (σ h x) = σ h (avg x) := by
    intro h x
    rw [havg_apply, havg_apply, map_smul, map_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g => ?_
    change σ g⁻¹ (proj₀ (σ g (σ h x))) = σ h (σ (g * h)⁻¹ (proj₀ (σ (g * h) x)))
    have h1 : σ (g * h) x = σ g (σ h x) := by rw [map_mul]; rfl
    have h2 : σ h (σ (g * h)⁻¹ (proj₀ (σ g (σ h x)))) =
        σ (h * (g * h)⁻¹) (proj₀ (σ g (σ h x))) := by rw [map_mul]; rfl
    rw [h1, h2, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
  refine ⟨LinearMap.ker avg, ?_, ?_⟩
  · intro g x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [havg_comm, hx, map_zero]
  · constructor
    · rw [disjoint_iff, eq_bot_iff]
      intro x ⟨hxU, hxK⟩
      change x ∈ LinearMap.ker avg at hxK
      rw [LinearMap.mem_ker, havg_id x hxU] at hxK
      exact (Submodule.mem_bot k).2 hxK
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      have hdecomp : x = avg x + (x - avg x) := by abel
      rw [hdecomp]
      refine Submodule.add_mem_sup (havg_mem x) ?_
      rw [LinearMap.mem_ker, map_sub, havg_id _ (havg_mem x), sub_self]

omit [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K]
  [IsFractionRing R K] [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V] in
private theorem repEquiv_of_compl {k : Type} [CommRing k]
    {W : Type} [AddCommGroup W] [Module k W] {σ : Representation k G W}
    {U₁ U₂ : Submodule k W} (hU₁ : IsSubrep σ U₁) (hU₂ : IsSubrep σ U₂)
    (hcompl : IsCompl U₁ U₂) :
    RepEquiv (subrepRep σ U₂ hU₂)
      (subquotRep σ U₁ ⊤ hU₁ (fun _ _ _ => Submodule.mem_top)) := by
  let f : U₂ →ₗ[k] ((⊤ : Submodule k W) ⧸ Submodule.comap (⊤ : Submodule k W).subtype U₁) :=
    { toFun := fun x => Submodule.Quotient.mk ⟨x.1, Submodule.mem_top⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hbij : Function.Bijective f := by
    constructor
    · intro x y hxy
      have hsub : f (x - y) = 0 := by rw [map_sub, hxy, sub_self]
      change (Submodule.Quotient.mk ⟨x.1 - y.1, Submodule.mem_top⟩ :
        (⊤ : Submodule k W) ⧸ Submodule.comap (⊤ : Submodule k W).subtype U₁) = 0 at hsub
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype] at hsub
      have h0 : x.1 - y.1 = 0 :=
        (Submodule.mem_bot k).1 ((disjoint_iff.1 hcompl.disjoint) ▸ ⟨hsub, sub_mem x.2 y.2⟩)
      exact Subtype.ext (sub_eq_zero.1 h0)
    · intro q
      obtain ⟨⟨w, _⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      have hw : w ∈ U₁ ⊔ U₂ := hcompl.codisjoint.eq_top.symm ▸ Submodule.mem_top
      rcases Submodule.mem_sup.1 hw with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
      refine ⟨⟨u₂, hu₂⟩, ?_⟩
      change (Submodule.Quotient.mk ⟨u₂, Submodule.mem_top⟩ :
        (⊤ : Submodule k W) ⧸ Submodule.comap (⊤ : Submodule k W).subtype U₁) =
        Submodule.Quotient.mk ⟨u₁ + u₂, Submodule.mem_top⟩
      rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero,
        Submodule.mem_comap, Submodule.coe_subtype]
      change u₂ - (u₁ + u₂) ∈ U₁
      have : u₂ - (u₁ + u₂) = -u₁ := by abel
      rw [this]
      exact U₁.neg_mem hu₁
  refine ⟨LinearEquiv.ofBijective f hbij, fun g x => rfl⟩

omit [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K]
  [IsFractionRing R K] [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V] in
private theorem repEquiv_prod_of_compl {k : Type} [CommRing k]
    {W₁ W₂ : Type} [AddCommGroup W₁] [Module k W₁] [AddCommGroup W₂] [Module k W₂]
    {σ₁ : Representation k G W₁} {σ₂ : Representation k G W₂}
    {A₁ B₁ : Submodule k W₁} (hA₁ : IsSubrep σ₁ A₁) (hB₁ : IsSubrep σ₁ B₁) (hc₁ : IsCompl A₁ B₁)
    {A₂ B₂ : Submodule k W₂} (hA₂ : IsSubrep σ₂ A₂) (hB₂ : IsSubrep σ₂ B₂) (hc₂ : IsCompl A₂ B₂)
    (heA : RepEquiv (subrepRep σ₁ A₁ hA₁) (subrepRep σ₂ A₂ hA₂))
    (heB : RepEquiv (subrepRep σ₁ B₁ hB₁) (subrepRep σ₂ B₂ hB₂)) :
    RepEquiv σ₁ σ₂ := by
  rcases heA with ⟨eA, heA⟩
  rcases heB with ⟨eB, heB⟩
  let d₁ : (A₁ × B₁) ≃ₗ[k] W₁ := Submodule.prodEquivOfIsCompl A₁ B₁ hc₁
  let d₂ : (A₂ × B₂) ≃ₗ[k] W₂ := Submodule.prodEquivOfIsCompl A₂ B₂ hc₂
  let e : W₁ ≃ₗ[k] W₂ := d₁.symm.trans ((eA.prodCongr eB).trans d₂)
  refine ⟨e, fun g x => ?_⟩
  obtain ⟨⟨a, b⟩, rfl⟩ := d₁.surjective x
  have h1 : σ₁ g (d₁ (a, b)) = d₁ (subrepRep σ₁ A₁ hA₁ g a, subrepRep σ₁ B₁ hB₁ g b) := by
    change σ₁ g (a.1 + b.1) = σ₁ g a.1 + σ₁ g b.1
    exact map_add (σ₁ g) a.1 b.1
  have h2 : σ₂ g (d₂ (eA a, eB b)) =
      d₂ (subrepRep σ₂ A₂ hA₂ g (eA a), subrepRep σ₂ B₂ hB₂ g (eB b)) := by
    change σ₂ g ((eA a).1 + (eB b).1) = σ₂ g (eA a).1 + σ₂ g (eB b).1
    exact map_add (σ₂ g) (eA a).1 (eB b).1
  simp only [e, LinearEquiv.trans_apply, h1, LinearEquiv.symm_apply_apply,
    LinearEquiv.prodCongr_apply, heA, heB, ← h2]

private theorem maschke_top_eq_U'
    {π : R} (hπ : Irreducible π)
    {ρ : Representation K G V} {L L₁ : Submodule R V}
    (hL : IsGLattice ρ L) (hL₁ : IsGLattice ρ L₁)
    (h1 : scaleSubmodule (algebraMap R K π) L ≤ L₁)
    (U : Submodule (R ⧸ IsLocalRing.maximalIdeal R) (RedSpace R L))
    (hU : IsSubrep (redRep ρ L hL) U)
    (hU_def : ∀ w : RedSpace R L, w ∈ U ↔ ∃ x : L, x.1 ∈ L₁ ∧
      Submodule.mkQ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R L)) x = w)
    (U' : Submodule (R ⧸ IsLocalRing.maximalIdeal R) (RedSpace R L₁))
    (hU' : IsSubrep (redRep ρ L₁ hL₁) U')
    (hU'_def : ∀ w : RedSpace R L₁, w ∈ U' ↔ ∃ x : L₁, x.1 ∈ scaleSubmodule (algebraMap R K π) L ∧
      Submodule.mkQ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R L₁)) x = w) :
    RepEquiv (subquotRep (redRep ρ L hL) U ⊤ hU (fun _ _ _ => Submodule.mem_top))
      (subrepRep (redRep ρ L₁ hL₁) U' hU') := by
  have hπK : algebraMap R K π ≠ 0 := algebraMap_irr_ne_zero hπ
  let mkL : L →ₗ[R] RedSpace R L :=
    Submodule.mkQ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R L))
  let mkL₁ : L₁ →ₗ[R] RedSpace R L₁ :=
    Submodule.mkQ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R L₁))
  let φ : L →ₗ[R] ((⊤ : Submodule (R ⧸ IsLocalRing.maximalIdeal R) (RedSpace R L)) ⧸
      Submodule.comap (⊤ : Submodule (R ⧸ IsLocalRing.maximalIdeal R) (RedSpace R L)).subtype U) :=
    { toFun := fun x => Submodule.Quotient.mk ⟨mkL x, Submodule.mem_top⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let ψ : L →ₗ[R] U' :=
    { toFun := fun x =>
        let px : L₁ := ⟨π • x.1, h1 ((scaleSubmodule_algebraMap_mem π L).2 ⟨x.1, x.2, rfl⟩)⟩
        ⟨mkL₁ px, (hU'_def _).2 ⟨px, (scaleSubmodule_algebraMap_mem π L).2 ⟨x.1, x.2, rfl⟩, rfl⟩⟩
      map_add' := fun x y => Subtype.ext (by
        change mkL₁ ⟨π • (x.1 + y.1), _⟩ = mkL₁ ⟨π • x.1, _⟩ + mkL₁ ⟨π • y.1, _⟩
        rw [← map_add]; exact congrArg mkL₁ (Subtype.ext (smul_add π x.1 y.1)))
      map_smul' := fun r x => Subtype.ext (by
        change mkL₁ ⟨π • (r • x.1), _⟩ = r • mkL₁ ⟨π • x.1, _⟩
        rw [← map_smul]; exact congrArg mkL₁ (Subtype.ext (smul_comm π r x.1))) }
  have hker : ∀ x : L, φ x = 0 ↔ ψ x = 0 := by
    intro x
    have h_lhs : φ x = 0 ↔ x.1 ∈ L₁ := by
      change (Submodule.Quotient.mk ⟨mkL x, Submodule.mem_top⟩ :
        (⊤ : Submodule (R ⧸ IsLocalRing.maximalIdeal R) (RedSpace R L)) ⧸
          Submodule.comap (⊤ : Submodule (R ⧸ IsLocalRing.maximalIdeal R) (RedSpace R L)).subtype U) = 0 ↔ _
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype]
      change mkL x ∈ U ↔ x.1 ∈ L₁
      rw [hU_def]
      constructor
      · rintro ⟨y, hy, hyx⟩
        have hdiff : x.1 - y.1 ∈ scaleSubmodule (algebraMap R K π) L :=
          (mkL_eq_mkL_iff K hπ L x y).1 hyx.symm
        simpa using add_mem (h1 hdiff) hy
      · intro hx; exact ⟨x, hx, rfl⟩
    have h_rhs : ψ x = 0 ↔ x.1 ∈ L₁ := by
      rw [Subtype.ext_iff]
      change mkL₁ ⟨π • x.1, _⟩ = 0 ↔ x.1 ∈ L₁
      rw [mkL_eq_zero_iff K hπ L₁]
      change π • x.1 ∈ scaleSubmodule (algebraMap R K π) L₁ ↔ x.1 ∈ L₁
      rw [← algebraMap_smul K π, mem_scaleSubmodule_iff_inv hπK, inv_smul_smul₀ hπK]
    exact h_lhs.trans h_rhs.symm
  have hφ_surj : Function.Surjective φ := by
    intro q
    obtain ⟨⟨w, _⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    exact ⟨x, rfl⟩
  have hψ_surj : Function.Surjective ψ := by
    rintro ⟨w, hw⟩
    rcases (hU'_def w).1 hw with ⟨x, hx, rfl⟩
    rcases (scaleSubmodule_algebraMap_mem π L).1 hx with ⟨y, hy, hxy⟩
    refine ⟨⟨y, hy⟩, Subtype.ext ?_⟩
    change mkL₁ ⟨π • y, _⟩ = mkL₁ x
    exact congrArg mkL₁ (Subtype.ext hxy)
  classical
  let fwd := fun q => ψ (hφ_surj q).choose
  let bwd := fun u => φ (hψ_surj u).choose
  have hfwd : ∀ x : L, fwd (φ x) = ψ x := fun x => by
    have hd := (hker ((hφ_surj (φ x)).choose - x)).1 (by rw [map_sub, (hφ_surj (φ x)).choose_spec, sub_self])
    rw [map_sub, sub_eq_zero] at hd; exact hd
  have hbwd : ∀ x : L, bwd (ψ x) = φ x := fun x => by
    have hd := (hker ((hψ_surj (ψ x)).choose - x)).2 (by rw [map_sub, (hψ_surj (ψ x)).choose_spec, sub_self])
    rw [map_sub, sub_eq_zero] at hd; exact hd
  let e : ((⊤ : Submodule (R ⧸ IsLocalRing.maximalIdeal R) (RedSpace R L)) ⧸
      Submodule.comap (⊤ : Submodule (R ⧸ IsLocalRing.maximalIdeal R) (RedSpace R L)).subtype U)
      ≃ₗ[R ⧸ IsLocalRing.maximalIdeal R] U' :=
    { toFun := fwd
      invFun := bwd
      map_add' := fun q₁ q₂ => by
        obtain ⟨x₁, rfl⟩ := hφ_surj q₁; obtain ⟨x₂, rfl⟩ := hφ_surj q₂
        rw [← map_add, hfwd, hfwd, hfwd, map_add]
      map_smul' := fun c q => by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c; obtain ⟨x, rfl⟩ := hφ_surj q
        have hsm : (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) r) • φ x = φ (r • x) := by
          rw [map_smul]; rfl
        rw [hsm, hfwd, hfwd]; exact map_smul ψ r x
      left_inv := fun q => by obtain ⟨x, rfl⟩ := hφ_surj q; rw [hfwd, hbwd]
      right_inv := fun u => by obtain ⟨x, rfl⟩ := hψ_surj u; rw [hbwd, hfwd] }
  refine ⟨e, fun g q => ?_⟩
  obtain ⟨x, rfl⟩ := hφ_surj q
  have h1' : subquotRep (redRep ρ L hL) U ⊤ hU (fun _ _ _ => Submodule.mem_top) g (φ x) =
      φ ⟨ρ g x.1, hL.2.2 g x.1 x.2⟩ := rfl
  have h2' : subrepRep (redRep ρ L₁ hL₁) U' hU' g (ψ x) = ψ ⟨ρ g x.1, hL.2.2 g x.1 x.2⟩ := by
    apply Subtype.ext
    change mkL₁ ⟨ρ g (π • x.1), _⟩ = mkL₁ ⟨π • ρ g x.1, _⟩
    exact congrArg mkL₁ (Subtype.ext (by
      change ρ g (π • x.1) = π • ρ g x.1
      rw [← algebraMap_smul K π, map_smul, algebraMap_smul]))
  change fwd (subquotRep (redRep ρ L hL) U ⊤ hU (fun _ _ _ => Submodule.mem_top) g (φ x)) =
    subrepRep (redRep ρ L₁ hL₁) U' hU' g (fwd (φ x))
  rw [h1', hfwd, hfwd, h2']

private theorem maschke_one_step [Fintype G]
    (hcard : (Fintype.card G : R ⧸ IsLocalRing.maximalIdeal R) ≠ 0)
    {π : R} (hπ : Irreducible π)
    {ρ : Representation K G V} {L L₁ : Submodule R V}
    (hL : IsGLattice ρ L) (hL₁ : IsGLattice ρ L₁)
    (h1 : scaleSubmodule (algebraMap R K π) L ≤ L₁) (h2 : L₁ ≤ L) :
    RepEquiv (redRep ρ L hL) (redRep ρ L₁ hL₁) := by
  let _ : Field (R ⧸ IsLocalRing.maximalIdeal R) :=
    Ideal.Quotient.field (IsLocalRing.maximalIdeal R)
  let mkL : L →ₗ[R] RedSpace R L :=
    Submodule.mkQ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R L))
  let mkL₁ : L₁ →ₗ[R] RedSpace R L₁ :=
    Submodule.mkQ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R L₁))
  let U : Submodule (R ⧸ IsLocalRing.maximalIdeal R) (RedSpace R L) :=
    { carrier := mkL '' (Submodule.comap L.subtype L₁)
      add_mem' := by rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩; exact ⟨x + y, add_mem hx hy, map_add mkL x y⟩
      zero_mem' := ⟨0, zero_mem _, map_zero mkL⟩
      smul_mem' := by
        rintro c _ ⟨x, hx, rfl⟩
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
        exact ⟨r • x, Submodule.smul_mem _ r hx, map_smul mkL r x⟩ }
  have hU : IsSubrep (redRep ρ L hL) U := by
    rintro g _ ⟨x, hx, rfl⟩
    exact ⟨⟨ρ g x.1, hL.2.2 g x.1 x.2⟩, hL₁.2.2 g x.1 hx, rfl⟩
  let U' : Submodule (R ⧸ IsLocalRing.maximalIdeal R) (RedSpace R L₁) :=
    { carrier := mkL₁ '' (Submodule.comap L₁.subtype (scaleSubmodule (algebraMap R K π) L))
      add_mem' := by rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩; exact ⟨x + y, add_mem hx hy, map_add mkL₁ x y⟩
      zero_mem' := ⟨0, zero_mem _, map_zero mkL₁⟩
      smul_mem' := by
        rintro c _ ⟨x, hx, rfl⟩
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
        exact ⟨r • x, Submodule.smul_mem _ r hx, map_smul mkL₁ r x⟩ }
  have hU' : IsSubrep (redRep ρ L₁ hL₁) U' := by
    rintro g _ ⟨x, hx, rfl⟩
    refine ⟨⟨ρ g x.1, hL₁.2.2 g x.1 x.2⟩, ?_, rfl⟩
    rcases mem_scaleSubmodule.1 hx with ⟨y, hy, hyx⟩
    exact mem_scaleSubmodule.2 ⟨ρ g y, hL.2.2 g y hy, by rw [← map_smul, hyx]; rfl⟩
  obtain ⟨W, hW, hcW⟩ := maschke_complement hcard (redRep ρ L hL) U hU
  obtain ⟨W', hW', hcW'⟩ := maschke_complement hcard (redRep ρ L₁ hL₁) U' hU'
  have hW_top : RepEquiv (subrepRep (redRep ρ L hL) W hW)
      (subquotRep (redRep ρ L hL) U ⊤ hU (fun _ _ _ => Submodule.mem_top)) :=
    repEquiv_of_compl hU hW hcW
  have hW'_top : RepEquiv (subrepRep (redRep ρ L₁ hL₁) W' hW')
      (subquotRep (redRep ρ L₁ hL₁) U' ⊤ hU' (fun _ _ _ => Submodule.mem_top)) :=
    repEquiv_of_compl hU' hW' hcW'
  have hU_eq_top' : RepEquiv (subrepRep (redRep ρ L hL) U hU)
      (subquotRep (redRep ρ L₁ hL₁) U' ⊤ hU' (fun _ _ _ => Submodule.mem_top)) := by
    let φ : L₁ →ₗ[R] U :=
      { toFun := fun x => ⟨mkL ⟨x.1, h2 x.2⟩, ⟨⟨x.1, h2 x.2⟩, x.2, rfl⟩⟩
        map_add' := fun x y => Subtype.ext (by
          change mkL (⟨x.1, h2 x.2⟩ + ⟨y.1, h2 y.2⟩) = mkL ⟨x.1, h2 x.2⟩ + mkL ⟨y.1, h2 y.2⟩
          exact map_add mkL _ _)
        map_smul' := fun r x => Subtype.ext (by
          change mkL (r • ⟨x.1, h2 x.2⟩) = r • mkL ⟨x.1, h2 x.2⟩
          exact map_smul mkL r _) }
    let ψ : L₁ →ₗ[R] ((⊤ : Submodule (R ⧸ IsLocalRing.maximalIdeal R) (RedSpace R L₁)) ⧸
        Submodule.comap (⊤ : Submodule (R ⧸ IsLocalRing.maximalIdeal R) (RedSpace R L₁)).subtype U') :=
      { toFun := fun x => Submodule.Quotient.mk ⟨mkL₁ x, Submodule.mem_top⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hker : ∀ x : L₁, φ x = 0 ↔ ψ x = 0 := by
      intro x
      have h_lhs : φ x = 0 ↔ x.1 ∈ scaleSubmodule (algebraMap R K π) L := by
        rw [Subtype.ext_iff]
        change mkL ⟨x.1, h2 x.2⟩ = 0 ↔ _
        exact mkL_eq_zero_iff K hπ L ⟨x.1, h2 x.2⟩
      have h_rhs : ψ x = 0 ↔ x.1 ∈ scaleSubmodule (algebraMap R K π) L := by
        change (Submodule.Quotient.mk ⟨mkL₁ x, Submodule.mem_top⟩ :
          (⊤ : Submodule (R ⧸ IsLocalRing.maximalIdeal R) (RedSpace R L₁)) ⧸
            Submodule.comap (⊤ : Submodule (R ⧸ IsLocalRing.maximalIdeal R) (RedSpace R L₁)).subtype U') = 0 ↔ _
        rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype]
        constructor
        · rintro ⟨y, hy, hyx⟩
          have hdiff : x.1 - y.1 ∈ scaleSubmodule (algebraMap R K π) L₁ :=
            (mkL_eq_mkL_iff K hπ L₁ x y).1 hyx.symm
          have hdiff' : x.1 - y.1 ∈ scaleSubmodule (algebraMap R K π) L :=
            scaleSubmodule_mono h2 hdiff
          simpa using add_mem hdiff' hy
        · intro hx
          exact ⟨x, hx, rfl⟩
      exact h_lhs.trans h_rhs.symm
    have hφ_surj : Function.Surjective φ := by
      rintro ⟨_, ⟨x, hx, rfl⟩⟩; exact ⟨⟨x.1, hx⟩, Subtype.ext rfl⟩
    have hψ_surj : Function.Surjective ψ := by
      intro q
      obtain ⟨⟨w, _⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ w
      exact ⟨x, rfl⟩
    classical
    let fwd := fun u => ψ (hφ_surj u).choose
    let bwd := fun q => φ (hψ_surj q).choose
    have hfwd : ∀ x : L₁, fwd (φ x) = ψ x := fun x => by
      have hd := (hker ((hφ_surj (φ x)).choose - x)).1 (by rw [map_sub, (hφ_surj (φ x)).choose_spec, sub_self])
      rw [map_sub, sub_eq_zero] at hd; exact hd
    have hbwd : ∀ x : L₁, bwd (ψ x) = φ x := fun x => by
      have hd := (hker ((hψ_surj (ψ x)).choose - x)).2 (by rw [map_sub, (hψ_surj (ψ x)).choose_spec, sub_self])
      rw [map_sub, sub_eq_zero] at hd; exact hd
    let e : U ≃ₗ[R ⧸ IsLocalRing.maximalIdeal R]
        ((⊤ : Submodule (R ⧸ IsLocalRing.maximalIdeal R) (RedSpace R L₁)) ⧸
        Submodule.comap (⊤ : Submodule (R ⧸ IsLocalRing.maximalIdeal R) (RedSpace R L₁)).subtype U') :=
      { toFun := fwd
        invFun := bwd
        map_add' := fun u₁ u₂ => by
          obtain ⟨x₁, rfl⟩ := hφ_surj u₁; obtain ⟨x₂, rfl⟩ := hφ_surj u₂
          rw [← map_add, hfwd, hfwd, hfwd, map_add]
        map_smul' := fun c u => by
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c; obtain ⟨x, rfl⟩ := hφ_surj u
          have hsm : (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) r) • φ x = φ (r • x) := by
            rw [map_smul]; rfl
          rw [hsm, hfwd, hfwd]; exact map_smul ψ r x
        left_inv := fun u => by obtain ⟨x, rfl⟩ := hφ_surj u; rw [hfwd, hbwd]
        right_inv := fun q => by obtain ⟨x, rfl⟩ := hψ_surj q; rw [hbwd, hfwd] }
    refine ⟨e, fun g u => ?_⟩
    obtain ⟨x, rfl⟩ := hφ_surj u
    have h1' : subrepRep (redRep ρ L hL) U hU g (φ x) = φ ⟨ρ g x.1, hL₁.2.2 g x.1 x.2⟩ := rfl
    have h2' : subquotRep (redRep ρ L₁ hL₁) U' ⊤ hU' (fun _ _ _ => Submodule.mem_top) g (ψ x) =
        ψ ⟨ρ g x.1, hL₁.2.2 g x.1 x.2⟩ := rfl
    change fwd (subrepRep (redRep ρ L hL) U hU g (φ x)) =
      subquotRep (redRep ρ L₁ hL₁) U' ⊤ hU' (fun _ _ _ => Submodule.mem_top) g (fwd (φ x))
    rw [h1', hfwd, hfwd, h2']
  have htop_eq_U' : RepEquiv (subquotRep (redRep ρ L hL) U ⊤ hU (fun _ _ _ => Submodule.mem_top))
      (subrepRep (redRep ρ L₁ hL₁) U' hU') :=
    maschke_top_eq_U' hπ hL hL₁ h1 U hU (fun _ => Iff.rfl) U' hU' (fun _ => Iff.rfl)
  have hU_eq_W' : RepEquiv (subrepRep (redRep ρ L hL) U hU) (subrepRep (redRep ρ L₁ hL₁) W' hW') :=
    repEquiv_trans hU_eq_top' (repEquiv_symm hW'_top)
  have hW_eq_U' : RepEquiv (subrepRep (redRep ρ L hL) W hW) (subrepRep (redRep ρ L₁ hL₁) U' hU') :=
    repEquiv_trans hW_top htop_eq_U'
  exact repEquiv_prod_of_compl hU hW hcW hW' hU' hcW'.symm hU_eq_W' hW_eq_U'

private theorem part3b_aux [Fintype G]
    (hcard : (Fintype.card G : R ⧸ IsLocalRing.maximalIdeal R) ≠ 0)
    {ρ : Representation K G V}
    (L L' : Submodule R V) (hL : IsGLattice ρ L) (hL' : IsGLattice ρ L') :
    RepEquiv (redRep ρ L hL) (redRep ρ L' hL') := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hπK : algebraMap R K π ≠ 0 := algebraMap_irr_ne_zero hπ
  obtain ⟨n₁, hn₁⟩ := exists_pow_scale_le hπ hL'.1 hL.2.1
  let M : Submodule R V := scaleSubmodule ((algebraMap R K π) ^ n₁) L'
  have hM : IsGLattice ρ M := isGLattice_scale hL' (pow_ne_zero _ hπK)
  obtain ⟨r, hr⟩ := exists_pow_scale_le hπ hL.1 hM.2.1
  have hstep : ∀ (r : ℕ) (A B : Submodule R V) (hA : IsGLattice ρ A) (hB : IsGLattice ρ B),
      scaleSubmodule ((algebraMap R K π) ^ r) A ≤ B → B ≤ A →
      RepEquiv (redRep ρ A hA) (redRep ρ B hB) := by
    intro r
    induction r with
    | zero =>
      intro A B hA hB h1 h2
      rw [pow_zero, scaleSubmodule_one] at h1
      have hAB : A = B := le_antisymm h1 h2
      subst hAB
      exact repEquiv_refl _
    | succ r ih =>
      intro A B hA hB h1 h2
      let C : Submodule R V := B ⊔ scaleSubmodule (algebraMap R K π) A
      have hpiA_le_C : scaleSubmodule (algebraMap R K π) A ≤ C := le_sup_right
      have hC_le_A : C ≤ A := sup_le h2 (scaleSubmodule_algebraMap_le π A)
      have hC_G : ∀ g : G, ∀ x ∈ C, ρ g x ∈ C := by
        intro g x hx
        rcases Submodule.mem_sup.1 hx with ⟨b, hb, y, hy, rfl⟩
        rw [map_add]
        refine Submodule.add_mem_sup (hB.2.2 g b hb) ?_
        rcases mem_scaleSubmodule.1 hy with ⟨a, ha, rfl⟩
        exact mem_scaleSubmodule.2 ⟨ρ g a, hA.2.2 g a ha, (map_smul (ρ g) _ a).symm⟩
      have hC : IsGLattice ρ C := isGLattice_of_between hπK hA hpiA_le_C hC_le_A hC_G
      have hpirC_le_B : scaleSubmodule ((algebraMap R K π) ^ r) C ≤ B := by
        intro x hx
        rcases mem_scaleSubmodule.1 hx with ⟨y, hy, rfl⟩
        rcases Submodule.mem_sup.1 hy with ⟨b, hb, z, hz, rfl⟩
        rw [smul_add]
        refine add_mem ?_ ?_
        · rw [← map_pow, algebraMap_smul]; exact B.smul_mem _ hb
        · rcases mem_scaleSubmodule.1 hz with ⟨a, ha, rfl⟩
          rw [← mul_smul, ← pow_succ]
          exact h1 (mem_scaleSubmodule.2 ⟨a, ha, rfl⟩)
      exact repEquiv_trans (maschke_one_step hcard hπ hA hC hpiA_le_C hC_le_A)
        (ih C B hC hB hpirC_le_B le_sup_left)
  exact repEquiv_trans (hstep r L M hL hM hr hn₁) (repEquiv_scale hL' (pow_ne_zero _ hπK))

private theorem part3c_aux [Module.Finite K V] [Nontrivial V]
    {ρ : Representation K G V}
    (habs : Submodule.span K (Set.range (fun g : G => ρ g)) = ⊤)
    {L : Submodule R V} (hL : IsGLattice ρ L)
    (huniq : ∀ (L' : Submodule R V) (hL' : IsGLattice ρ L'),
      RepEquiv (redRep ρ L' hL') (redRep ρ L hL)) :
    IsIndecomposableRep (redRep ρ L hL) ∧
    ∃ (T : Submodule (R ⧸ IsLocalRing.maximalIdeal R) (RedSpace R L))
      (hT : IsSubrep (redRep ρ L hL) T),
      IsSimpleSocle (redRep ρ L hL) T ∧
      ∀ (A B : Submodule (R ⧸ IsLocalRing.maximalIdeal R) (RedSpace R L))
        (hA : IsSubrep (redRep ρ L hL) A) (hB : IsSubrep (redRep ρ L hL) B),
        A ≤ B →
        IsSimpleRep (subquotRep (redRep ρ L hL) A B hA hB) →
        RepEquiv (subquotRep (redRep ρ L hL) A B hA hB)
          (subrepRep (redRep ρ L hL) T hT) := by
  let _ : Field (R ⧸ IsLocalRing.maximalIdeal R) :=
    Ideal.Quotient.field (IsLocalRing.maximalIdeal R)
  have : Module.Finite R L := Module.Finite.iff_fg.2 hL.1
  have : Module.Finite R (RedSpace R L) :=
    Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)
  have : Module.Finite (R ⧸ IsLocalRing.maximalIdeal R) (RedSpace R L) :=
    Module.Finite.of_restrictScalars_finite R (R ⧸ IsLocalRing.maximalIdeal R) (RedSpace R L)
  have hRed_nt : Nontrivial (RedSpace R L) := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have hL_le : L ≤ IsLocalRing.maximalIdeal R • L := by
      intro x hx
      have h0 : (Submodule.Quotient.mk ⟨x, hx⟩ : RedSpace R L) = 0 := Subsingleton.elim _ _
      rw [Submodule.Quotient.mk_eq_zero] at h0
      obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
      have hx' := (mem_maxIdeal_smul_top_iff (K := K) hπ L ⟨x, hx⟩).1 h0
      rcases (scaleSubmodule_algebraMap_mem π L).1 hx' with ⟨y, hy, rfl⟩
      rw [hπ.maximalIdeal_eq]
      exact Submodule.smul_mem_smul (Ideal.subset_span rfl) hy
    have hjac : IsLocalRing.maximalIdeal R ≤ Ideal.jacobson ⊥ := by
      rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    have hbot : L = ⊥ :=
      le_antisymm (Submodule.le_of_le_smul_of_le_jacobson_bot hL.1 hjac (by simpa using hL_le)) bot_le
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have : v ∈ Submodule.span K (L : Set V) := hL.2.1.symm ▸ Submodule.mem_top
    rw [hbot] at this
    simp at this
    exact hv this
  have hex_min : ∃ d : ℕ, ∃ S : Submodule (R ⧸ IsLocalRing.maximalIdeal R) (RedSpace R L),
      IsSubrep (redRep ρ L hL) S ∧ S ≠ ⊥ ∧ Module.finrank (R ⧸ IsLocalRing.maximalIdeal R) S = d :=
    ⟨Module.finrank (R ⧸ IsLocalRing.maximalIdeal R)
        (⊤ : Submodule (R ⧸ IsLocalRing.maximalIdeal R) (RedSpace R L)), ⊤,
      fun _ _ _ => Submodule.mem_top, top_ne_bot, rfl⟩
  classical
  let d₀ := Nat.find hex_min
  obtain ⟨S₀, hS₀_sub, hS₀_ne, hS₀_dim⟩ := Nat.find_spec hex_min
  have hS₀_simp : IsSimpleRep (subquotRep (redRep ρ L hL) ⊥ S₀ (fun _ _ h => by simp at h; simp [h]) hS₀_sub) := by
    have hbot_eq : RepEquiv (subrepRep (redRep ρ L hL) S₀ hS₀_sub)
        (subquotRep (redRep ρ L hL) ⊥ S₀ (fun _ _ h => by simp at h; simp [h]) hS₀_sub) := by
      let f : S₀ →ₗ[R ⧸ IsLocalRing.maximalIdeal R] (S₀ ⧸ Submodule.comap S₀.subtype ⊥) := Submodule.mkQ _
      have hbij : Function.Bijective f := by
        refine ⟨fun x y hxy => ?_, Submodule.mkQ_surjective _⟩
        have h0 : f (x - y) = 0 := by rw [map_sub, hxy, sub_self]
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
          Submodule.coe_subtype, Submodule.mem_bot] at h0
        exact sub_eq_zero.1 (Subtype.ext h0)
      exact ⟨LinearEquiv.ofBijective f hbij, fun _ _ => rfl⟩
    apply simple_of_repEquiv (repEquiv_symm hbot_eq)
    refine ⟨?_, fun U hU => ?_⟩
    · by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      apply hS₀_ne
      rw [eq_bot_iff]
      intro x hx
      exact (Submodule.mem_bot (R ⧸ IsLocalRing.maximalIdeal R)).2
        (congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : S₀) 0))
    · by_cases hUbot : U = ⊥
      · exact Or.inl hUbot
      · right
        let U' : Submodule (R ⧸ IsLocalRing.maximalIdeal R) (RedSpace R L) := U.map S₀.subtype
        have hU'_sub : IsSubrep (redRep ρ L hL) U' := by
          rintro g _ ⟨x, hx, rfl⟩
          exact ⟨subrepRep (redRep ρ L hL) S₀ hS₀_sub g x, hU g x hx, rfl⟩
        have hU'_ne : U' ≠ ⊥ := by
          intro h0
          apply hUbot
          rw [eq_bot_iff]
          intro x hx
          have : x.1 ∈ U' := Submodule.mem_map_of_mem hx
          rw [h0, Submodule.mem_bot] at this
          exact (Submodule.mem_bot (R ⧸ IsLocalRing.maximalIdeal R)).2 (Subtype.ext this)
        have hU'_le : U' ≤ S₀ := by rintro _ ⟨x, _, rfl⟩; exact x.2
        have hge : d₀ ≤ Module.finrank (R ⧸ IsLocalRing.maximalIdeal R) U' :=
          Nat.find_min' hex_min ⟨U', hU'_sub, hU'_ne, rfl⟩
        have hle : Module.finrank (R ⧸ IsLocalRing.maximalIdeal R) U' ≤
            Module.finrank (R ⧸ IsLocalRing.maximalIdeal R) S₀ := Submodule.finrank_mono hU'_le
        have heq_dim : Module.finrank (R ⧸ IsLocalRing.maximalIdeal R) U' =
            Module.finrank (R ⧸ IsLocalRing.maximalIdeal R) S₀ := le_antisymm hle (hS₀_dim ▸ hge)
        have hU'_eq : U' = S₀ := Submodule.eq_of_le_of_finrank_eq hU'_le heq_dim
        rw [eq_top_iff]
        intro x _
        have hxU' : x.1 ∈ U' := hU'_eq.symm ▸ x.2
        rcases hxU' with ⟨y, hy, hyx⟩
        have : y = x := Subtype.ext hyx
        rwa [← this]
  obtain ⟨L₀, hL₀, T₀, hT₀, hsoc₀, hind₀, _⟩ :=
    part2b_aux habs hL ⊥ S₀ (fun _ _ h => by simp at h; simp [h]) hS₀_sub bot_le hS₀_simp
  have heq₀ : RepEquiv (redRep ρ L₀ hL₀) (redRep ρ L hL) := huniq L₀ hL₀
  have hindL : IsIndecomposableRep (redRep ρ L hL) :=
    indecomposable_of_repEquiv (repEquiv_symm heq₀) hind₀
  rcases heq₀ with ⟨e₀, he₀⟩
  let T : Submodule (R ⧸ IsLocalRing.maximalIdeal R) (RedSpace R L) := T₀.map e₀.toLinearMap
  have hT : IsSubrep (redRep ρ L hL) T := by
    rintro g _ ⟨x, hx, rfl⟩
    exact ⟨redRep ρ L₀ hL₀ g x, hT₀ g x hx, he₀ g x⟩
  have hsocT : IsSimpleSocle (redRep ρ L hL) T := by
    refine ⟨hT, ?_, fun U hU hUne => ?_⟩
    · intro hbot
      apply hsoc₀.2.1
      rw [eq_bot_iff]
      intro x hx
      exact (Submodule.mem_bot (R ⧸ IsLocalRing.maximalIdeal R)).2
        (e₀.map_eq_zero_iff.1 ((Submodule.mem_bot (R ⧸ IsLocalRing.maximalIdeal R)).1 (hbot ▸ Submodule.mem_map_of_mem hx)))
    · let U₀ : Submodule (R ⧸ IsLocalRing.maximalIdeal R) (RedSpace R L₀) := U.comap e₀.toLinearMap
      have hU₀ : IsSubrep (redRep ρ L₀ hL₀) U₀ := by
        intro g x hx
        change e₀ (redRep ρ L₀ hL₀ g x) ∈ U
        rw [he₀]; exact hU g (e₀ x) hx
      have hU₀_ne : U₀ ≠ ⊥ := by
        intro hbot
        apply hUne
        rw [eq_bot_iff]
        intro y hy
        have hmem : e₀.symm y ∈ U₀ := by
          change e₀ (e₀.symm y) ∈ U; rwa [e₀.apply_symm_apply]
        rw [hbot, Submodule.mem_bot] at hmem
        exact (Submodule.mem_bot (R ⧸ IsLocalRing.maximalIdeal R)).2 (by rw [← e₀.apply_symm_apply y, hmem, map_zero])
      have hle := hsoc₀.2.2 U₀ hU₀ hU₀_ne
      rintro _ ⟨x, hx, rfl⟩
      exact hle hx
  refine ⟨hindL, T, hT, hsocT, fun A B hA hB hAB hsimp => ?_⟩
  obtain ⟨L₁, hL₁, T₁, hT₁, hsoc₁, _, hT₁_eq⟩ := part2b_aux habs hL A B hA hB hAB hsimp
  rcases huniq L₁ hL₁ with ⟨e₁, he₁⟩
  let T' : Submodule (R ⧸ IsLocalRing.maximalIdeal R) (RedSpace R L) := T₁.map e₁.toLinearMap
  have hT' : IsSubrep (redRep ρ L hL) T' := by
    rintro g _ ⟨x, hx, rfl⟩
    exact ⟨redRep ρ L₁ hL₁ g x, hT₁ g x hx, he₁ g x⟩
  have hT'_ne : T' ≠ ⊥ := by
    intro hbot
    apply hsoc₁.2.1
    rw [eq_bot_iff]
    intro x hx
    exact (Submodule.mem_bot (R ⧸ IsLocalRing.maximalIdeal R)).2
      (e₁.map_eq_zero_iff.1 ((Submodule.mem_bot (R ⧸ IsLocalRing.maximalIdeal R)).1 (hbot ▸ Submodule.mem_map_of_mem hx)))
  have hT_le_T' : T ≤ T' := hsocT.2.2 T' hT' hT'_ne
  have hT'_le_T : T' ≤ T := by
    let Tpre : Submodule (R ⧸ IsLocalRing.maximalIdeal R) (RedSpace R L₁) := T.comap e₁.toLinearMap
    have hTpre : IsSubrep (redRep ρ L₁ hL₁) Tpre := by
      intro g x hx
      change e₁ (redRep ρ L₁ hL₁ g x) ∈ T
      rw [he₁]; exact hT g (e₁ x) hx
    have hTpre_ne : Tpre ≠ ⊥ := by
      intro hbot
      apply hsocT.2.1
      rw [eq_bot_iff]
      intro y hy
      have hmem : e₁.symm y ∈ Tpre := by
        change e₁ (e₁.symm y) ∈ T; rwa [e₁.apply_symm_apply]
      rw [hbot, Submodule.mem_bot] at hmem
      exact (Submodule.mem_bot (R ⧸ IsLocalRing.maximalIdeal R)).2 (by rw [← e₁.apply_symm_apply y, hmem, map_zero])
    have hle := hsoc₁.2.2 Tpre hTpre hTpre_ne
    rintro _ ⟨x, hx, rfl⟩
    exact hle hx
  have hT'_eq_T : T' = T := le_antisymm hT'_le_T hT_le_T'
  have hT₁_eq_T : RepEquiv (subrepRep (redRep ρ L₁ hL₁) T₁ hT₁) (subrepRep (redRep ρ L hL) T hT) := by
    let eT : T₁ ≃ₗ[R ⧸ IsLocalRing.maximalIdeal R] T :=
      { toFun := fun x => ⟨e₁ x.1, hT'_eq_T ▸ Submodule.mem_map_of_mem x.2⟩
        invFun := fun y =>
          ⟨e₁.symm y.1, by
            have hy : y.1 ∈ T' := hT'_eq_T.symm ▸ y.2
            rcases hy with ⟨x, hx, hxe⟩
            have : e₁.symm y.1 = x := e₁.injective (by rw [e₁.apply_symm_apply]; exact hxe.symm)
            rwa [this]⟩
        map_add' := fun x y => Subtype.ext (map_add e₁ x.1 y.1)
        map_smul' := fun c x => Subtype.ext (map_smul e₁ c x.1)
        left_inv := fun x => Subtype.ext (e₁.symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext (e₁.apply_symm_apply y.1) }
    exact ⟨eT, fun g x => Subtype.ext (he₁ g x.1)⟩
  exact repEquiv_trans (repEquiv_symm hT₁_eq) hT₁_eq_T

/-! ### Part 6: Feit's Lemma 18.2 (Splitting Filtrations Under Ramification) -/

omit [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
  [Module K V] [IsScalarTower R K V] in
private theorem fin_iSup_eq_sum {r : ℕ} (M : Fin r → Submodule R V) (x : V) :
    x ∈ ⨆ j : Fin r, M j ↔ ∃ f : Fin r → V, (∀ j, f j ∈ M j) ∧ ∑ j : Fin r, f j = x := by
  constructor
  · intro hx
    have hsup : (⨆ j : Fin r, M j) =
        { carrier := { y | ∃ f : Fin r → V, (∀ j, f j ∈ M j) ∧ ∑ j : Fin r, f j = y }
          add_mem' := by
            rintro _ _ ⟨f₁, hf₁, rfl⟩ ⟨f₂, hf₂, rfl⟩
            exact ⟨fun j => f₁ j + f₂ j, fun j => add_mem (hf₁ j) (hf₂ j),
              Finset.sum_add_distrib⟩
          zero_mem' := ⟨fun _ => 0, fun _ => zero_mem _, by simp⟩
          smul_mem' := by
            rintro c _ ⟨f, hf, rfl⟩
            exact ⟨fun j => c • f j, fun j => Submodule.smul_mem _ c (hf j),
              (Finset.smul_sum).symm⟩ } := by
      apply le_antisymm
      · refine iSup_le fun j y hy => ?_
        classical
        refine ⟨fun i => if i = j then y else 0, fun i => ?_, ?_⟩
        · by_cases hi : i = j
          · subst hi; simpa using hy
          · simp [hi]
        · simp
      · rintro _ ⟨f, hf, rfl⟩
        exact Submodule.sum_mem _ fun j _ => le_iSup M j (hf j)
    rw [hsup] at hx
    exact hx
  · rintro ⟨f, hf, rfl⟩
    exact Submodule.sum_mem _ fun j _ => le_iSup M j (hf j)

omit [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
  [Module K V] [IsScalarTower R K V] in
private theorem iSupIndep_eq_zero {r : ℕ} {E : Fin r → Submodule R V}
    (hind : iSupIndep E) {f : Fin r → V} (hf : ∀ j, f j ∈ E j)
    (hsum : ∑ j : Fin r, f j = 0) : ∀ j, f j = 0 := by
  intro j
  have h1 : f j = -(∑ i ∈ Finset.univ.erase j, f i) := by
    have hadd := Finset.add_sum_erase Finset.univ f (Finset.mem_univ j)
    rw [hsum] at hadd
    exact eq_neg_of_add_eq_zero_left hadd
  have hmem_other : f j ∈ ⨆ (i : Fin r) (_ : i ≠ j), E i := by
    rw [h1]
    refine Submodule.neg_mem _ (Submodule.sum_mem _ fun i hi => ?_)
    have hne : i ≠ j := (Finset.mem_erase.1 hi).1
    exact le_iSup₂ (f := fun (i : Fin r) (_ : i ≠ j) => E i) i hne (hf i)
  have hdisj : Disjoint (E j) (⨆ (i : Fin r) (_ : i ≠ j), E i) := hind j
  exact (Submodule.mem_bot R).1 ((disjoint_iff.1 hdisj) ▸ ⟨hf j, hmem_other⟩)

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
private theorem feit_htri_decomp {ϖ : R} {ρ : Representation K G V}
    {r : ℕ} {E : Fin r → Submodule R V}
    (htri : ∀ (g : G) (b : Fin r), ∀ x ∈ E b,
      ρ g x ∈ (⨆ a : Fin r, if a ≤ b then E a else ⊥) ⊔
        (⨆ a : Fin r, if b < a then scaleSubmodule (algebraMap R K (ϖ ^ r)) (E a) else ⊥))
    (g : G) (b : Fin r) (x : V) (hx : x ∈ E b) :
    ∃ (y : Fin r → V), (∀ a, y a ∈ E a) ∧
      ρ g x = (∑ a : Fin r, if a ≤ b then y a else 0) +
        (∑ a : Fin r, if b < a then (ϖ ^ r : R) • y a else 0) := by
  rcases Submodule.mem_sup.1 (htri g b x hx) with ⟨u, hu, v, hv, huv⟩
  rcases (fin_iSup_eq_sum (fun a => if a ≤ b then E a else ⊥) u).1 hu with ⟨f₁, hf₁, rfl⟩
  rcases (fin_iSup_eq_sum (fun a => if b < a then scaleSubmodule (algebraMap R K (ϖ ^ r)) (E a) else ⊥) v).1 hv with ⟨f₂, hf₂, rfl⟩
  classical
  have hf₂_ex : ∀ a : Fin r, b < a → ∃ z ∈ E a, (ϖ ^ r : R) • z = f₂ a := by
    intro a hba
    have hmem := hf₂ a
    rw [if_pos hba] at hmem
    exact (scaleSubmodule_algebraMap_mem (ϖ ^ r) (E a)).1 hmem
  let y : Fin r → V := fun a =>
    if ha : a ≤ b then f₁ a else if hba : b < a then (hf₂_ex a hba).choose else 0
  refine ⟨y, fun a => ?_, ?_⟩
  · by_cases ha : a ≤ b
    · simp only [y, dif_pos ha]
      have := hf₁ a; rwa [if_pos ha] at this
    · have hba : b < a := lt_of_not_ge ha
      simp only [y, dif_neg ha, dif_pos hba]
      exact (hf₂_ex a hba).choose_spec.1
  · rw [← huv]
    congr 1
    · refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : a ≤ b
      · simp [y, ha]
      · have h0 := hf₁ a; rw [if_neg ha, Submodule.mem_bot] at h0; simp [ha, h0]
    · refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hba : b < a
      · have ha : ¬ a ≤ b := not_le_of_gt hba
        simp only [y, if_pos hba, dif_neg ha, dif_pos hba]
        exact ((hf₂_ex a hba).choose_spec.2).symm
      · have h0 := hf₂ a; rw [if_neg hba, Submodule.mem_bot] at h0; simp [hba, h0]

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
private theorem feit_act_mod_pi {ϖ : R} {ρ : Representation K G V}
    {r : ℕ} {E : Fin r → Submodule R V}
    (g : G) (j : Fin r) (z : V) (y : Fin r → V) (hyE : ∀ a, y a ∈ E a)
    (hgz : ρ g z = (∑ a : Fin r, if a ≤ j then y a else 0) +
      (∑ a : Fin r, if j < a then (ϖ ^ r : R) • y a else 0)) :
    ρ g ((ϖ ^ j.1 : R) • z) - (ϖ ^ j.1 : R) • y j ∈
      scaleSubmodule (algebraMap R K ϖ) (⨆ a : Fin r, scaleSubmodule ((algebraMap R K ϖ) ^ a.1) (E a)) := by
  let F' : Fin r → Submodule R V := fun a => scaleSubmodule ((algebraMap R K ϖ) ^ a.1) (E a)
  let L' : Submodule R V := ⨆ a : Fin r, F' a
  change ρ g ((ϖ ^ j.1 : R) • z) - (ϖ ^ j.1 : R) • y j ∈ scaleSubmodule (algebraMap R K ϖ) L'
  rw [← algebraMap_smul K, map_smul, algebraMap_smul, hgz, smul_add,
    Finset.smul_sum, Finset.smul_sum]
  have hsplit : (∑ a : Fin r, (ϖ ^ j.1 : R) • if a ≤ j then y a else 0) - (ϖ ^ j.1 : R) • y j =
      ∑ a ∈ Finset.univ.erase j, (ϖ ^ j.1 : R) • if a ≤ j then y a else 0 := by
    rw [← Finset.add_sum_erase Finset.univ (fun a => (ϖ ^ j.1 : R) • if a ≤ j then y a else 0)
      (Finset.mem_univ j), if_pos le_rfl]
    abel
  have hrearr : (∑ a : Fin r, (ϖ ^ j.1 : R) • if a ≤ j then y a else 0) +
      (∑ a : Fin r, (ϖ ^ j.1 : R) • if j < a then (ϖ ^ r : R) • y a else 0) -
      (ϖ ^ j.1 : R) • y j =
      (∑ a ∈ Finset.univ.erase j, (ϖ ^ j.1 : R) • if a ≤ j then y a else 0) +
      (∑ a : Fin r, (ϖ ^ j.1 : R) • if j < a then (ϖ ^ r : R) • y a else 0) := by
    rw [← hsplit]; abel
  rw [hrearr]
  refine add_mem (Submodule.sum_mem _ fun a ha => ?_) (Submodule.sum_mem _ fun a _ => ?_)
  · by_cases haj : a ≤ j
    · rw [if_pos haj]
      have hlt : a.1 < j.1 := lt_of_le_of_ne haj (fun h => (Finset.mem_erase.1 ha).1 (Fin.ext h))
      have hpow : ϖ ^ j.1 = ϖ * ϖ ^ a.1 * ϖ ^ (j.1 - a.1 - 1) := by
        rw [← pow_succ', ← pow_add, show a.1 + 1 + (j.1 - a.1 - 1) = j.1 by omega]
      rw [hpow, mul_smul, mul_smul]
      refine (scaleSubmodule_algebraMap_mem ϖ L').2
        ⟨(ϖ ^ a.1 : R) • ((ϖ ^ (j.1 - a.1 - 1) : R) • y a), ?_, rfl⟩
      refine le_iSup F' a ?_
      rw [← algebraMap_smul K (ϖ ^ a.1), map_pow]
      exact mem_scaleSubmodule.2 ⟨(ϖ ^ (j.1 - a.1 - 1) : R) • y a, (E a).smul_mem _ (hyE a), rfl⟩
    · rw [if_neg haj, smul_zero]; exact zero_mem _
  · by_cases hja : j < a
    · rw [if_pos hja, smul_smul, ← pow_add]
      have hpow : ϖ ^ (j.1 + r) = ϖ * ϖ ^ a.1 * ϖ ^ (j.1 + r - a.1 - 1) := by
        rw [← pow_succ', ← pow_add, show a.1 + 1 + (j.1 + r - a.1 - 1) = j.1 + r by omega]
      rw [hpow, mul_smul, mul_smul]
      refine (scaleSubmodule_algebraMap_mem ϖ L').2
        ⟨(ϖ ^ a.1 : R) • ((ϖ ^ (j.1 + r - a.1 - 1) : R) • y a), ?_, rfl⟩
      refine le_iSup F' a ?_
      rw [← algebraMap_smul K (ϖ ^ a.1), map_pow]
      exact mem_scaleSubmodule.2 ⟨(ϖ ^ (j.1 + r - a.1 - 1) : R) • y a, (E a).smul_mem _ (hyE a), rfl⟩
    · rw [if_neg hja, smul_zero]; exact zero_mem _

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
private theorem feit_piL'_decomp {ϖ : R} {r : ℕ} (E : Fin r → Submodule R V) (x : V) :
    x ∈ scaleSubmodule (algebraMap R K ϖ) (⨆ j : Fin r, scaleSubmodule ((algebraMap R K ϖ) ^ j.1) (E j)) ↔
      ∃ f : Fin r → V, (∀ j, f j ∈ scaleSubmodule ((algebraMap R K ϖ) ^ (j.1 + 1)) (E j)) ∧
        ∑ j : Fin r, f j = x := by
  let F' : Fin r → Submodule R V := fun j => scaleSubmodule ((algebraMap R K ϖ) ^ j.1) (E j)
  constructor
  · intro hx
    rcases (scaleSubmodule_algebraMap_mem ϖ _).1 hx with ⟨y, hy, rfl⟩
    rcases (fin_iSup_eq_sum F' y).1 hy with ⟨f, hf, rfl⟩
    refine ⟨fun j => ϖ • f j, fun j => ?_, (Finset.smul_sum).symm⟩
    dsimp only
    rcases mem_scaleSubmodule.1 (hf j) with ⟨z, hz, hzf⟩
    rw [← hzf, ← algebraMap_smul K ϖ, smul_smul, ← pow_succ']
    exact mem_scaleSubmodule.2 ⟨z, hz, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    refine Submodule.sum_mem _ fun j _ => ?_
    rcases mem_scaleSubmodule.1 (hf j) with ⟨z, hz, hzf⟩
    rw [← hzf, pow_succ', mul_smul]
    exact mem_scaleSubmodule.2 ⟨((algebraMap R K ϖ) ^ j.1) • z,
      le_iSup F' j (mem_scaleSubmodule.2 ⟨z, hz, rfl⟩), rfl⟩

omit [IsFractionRing R K] in
private theorem feit_W_indep {ϖ : R} (hϖ : Irreducible ϖ)
    {r : ℕ} (E : Fin r → Submodule R V) (hind : iSupIndep E) :
    let F' : Fin r → Submodule R V := fun j => scaleSubmodule ((algebraMap R K ϖ) ^ j.1) (E j)
    let L' : Submodule R V := ⨆ j : Fin r, F' j
    let mkL' : L' →ₗ[R] RedSpace R L' :=
      Submodule.mkQ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R L'))
    let W : Fin r → Submodule (R ⧸ IsLocalRing.maximalIdeal R) (RedSpace R L') := fun j =>
      { carrier := mkL' '' (Submodule.comap L'.subtype (F' j))
        add_mem' := by rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩; exact ⟨x + y, add_mem hx hy, map_add mkL' x y⟩
        zero_mem' := ⟨0, zero_mem _, map_zero mkL'⟩
        smul_mem' := by
          rintro c _ ⟨x, hx, rfl⟩
          obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective c
          exact ⟨s • x, Submodule.smul_mem _ s hx, map_smul mkL' s x⟩ }
    iSupIndep W := by
  intro F' L' mkL' W j
  rw [disjoint_iff, eq_bot_iff]
  intro q ⟨hqj, hqother⟩
  rcases hqj with ⟨vj, hvj, rfl⟩
  let Sother : Submodule (R ⧸ IsLocalRing.maximalIdeal R) (RedSpace R L') :=
    { carrier := { z | ∃ (f : Fin r → V) (hf : ∀ i, f i ∈ F' i), f j = 0 ∧
        mkL' ⟨∑ i : Fin r, f i, Submodule.sum_mem L' fun i _ => le_iSup F' i (hf i)⟩ = z }
      add_mem' := by
        rintro _ _ ⟨f₁, hf₁, h1j, rfl⟩ ⟨f₂, hf₂, h2j, rfl⟩
        refine ⟨fun i => f₁ i + f₂ i, fun i => add_mem (hf₁ i) (hf₂ i), by simp [h1j, h2j], ?_⟩
        rw [← map_add]
        exact congrArg mkL' (Subtype.ext (by simp [Finset.sum_add_distrib]))
      zero_mem' := ⟨fun _ => 0, fun _ => zero_mem _, rfl, by
        have h0 : (⟨∑ _ : Fin r, (0 : V), Submodule.sum_mem L' fun _ _ => zero_mem L'⟩ : L') = 0 :=
          Subtype.ext (by simp)
        exact (congrArg mkL' h0).trans (map_zero mkL')⟩
      smul_mem' := by
        rintro c _ ⟨f, hf, hfj, rfl⟩
        obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective c
        refine ⟨fun i => s • f i, fun i => Submodule.smul_mem _ s (hf i), by simp [hfj], ?_⟩
        change mkL' ⟨∑ i, s • f i, _⟩ = s • mkL' ⟨∑ i, f i, _⟩
        rw [← map_smul]
        exact congrArg mkL' (Subtype.ext (by simp [Finset.smul_sum])) }
  have hother_sup : (⨆ (i : Fin r) (_ : i ≠ j), W i) ≤ Sother := by
    refine iSup₂_le fun i hij z hz => ?_
    rcases hz with ⟨vi, hvi, rfl⟩
    classical
    refine ⟨fun a => if a = i then vi.1 else 0, fun a => ?_, by simp [hij.symm], ?_⟩
    · by_cases ha : a = i
      · subst ha; simpa using hvi
      · simp [ha]
    · exact congrArg mkL' (Subtype.ext (by simp))
  rcases hother_sup hqother with ⟨f, hf, hfj, hfeq⟩
  have hdiff : vj.1 - ∑ i : Fin r, f i ∈ scaleSubmodule (algebraMap R K ϖ) L' :=
    (mkL_eq_mkL_iff K hϖ L' vj _).1 hfeq.symm
  rcases (feit_piL'_decomp E _).1 hdiff with ⟨g, hg, hgsum⟩
  classical
  let diff : Fin r → V := fun i => (if i = j then vj.1 else -f i) - g i
  have hdiff_mem : ∀ i : Fin r, diff i ∈ E i := by
    intro i
    refine sub_mem ?_ ?_
    · by_cases hi : i = j
      · subst hi
        rw [if_pos rfl]
        have : F' i ≤ E i := by
          change scaleSubmodule ((algebraMap R K ϖ) ^ i.1) (E i) ≤ E i
          rw [← map_pow]; exact scaleSubmodule_algebraMap_le _ _
        exact this hvj
      · rw [if_neg hi]
        have : F' i ≤ E i := by
          change scaleSubmodule ((algebraMap R K ϖ) ^ i.1) (E i) ≤ E i
          rw [← map_pow]; exact scaleSubmodule_algebraMap_le _ _
        exact (E i).neg_mem (this (hf i))
    · have := hg i
      rw [← map_pow] at this
      exact scaleSubmodule_algebraMap_le _ _ this
  have hdiff_sum : ∑ i : Fin r, diff i = 0 := by
    simp only [diff, Finset.sum_sub_distrib]
    have h1 : (∑ i : Fin r, if i = j then vj.1 else -f i) = vj.1 - ∑ i : Fin r, f i := by
      rw [← Finset.add_sum_erase Finset.univ (fun i => if i = j then vj.1 else -f i) (Finset.mem_univ j),
        if_pos rfl]
      have h2 : (∑ i ∈ Finset.univ.erase j, if i = j then vj.1 else -f i) =
          -(∑ i ∈ Finset.univ.erase j, f i) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [if_neg (Finset.mem_erase.1 hi).1]
      rw [h2, ← Finset.add_sum_erase Finset.univ f (Finset.mem_univ j), hfj, zero_add, sub_eq_add_neg]
    rw [h1, hgsum, sub_self]
  have hdj := iSupIndep_eq_zero hind hdiff_mem hdiff_sum j
  simp only [diff, if_true, sub_eq_zero] at hdj
  rw [Submodule.mem_bot, mkL_eq_zero_iff K hϖ L' vj, hdj]
  have hgj := hg j
  rcases mem_scaleSubmodule.1 hgj with ⟨z, hz, hzg⟩
  rw [← hzg, pow_succ', mul_smul]
  exact mem_scaleSubmodule.2 ⟨((algebraMap R K ϖ) ^ j.1) • z,
    le_iSup F' j (mem_scaleSubmodule.2 ⟨z, hz, rfl⟩), rfl⟩

private theorem part4_aux {ϖ : R} (hϖ : Irreducible ϖ)
    {ρ : Representation K G V} {L : Submodule R V} (hL : IsGLattice ρ L)
    (r : ℕ) (hr : 1 ≤ r) (E : Fin r → Submodule R V)
    (hsup : ⨆ j : Fin r, E j = L) (hind : iSupIndep E)
    (htri : ∀ (g : G) (b : Fin r), ∀ x ∈ E b,
      ρ g x ∈ (⨆ a : Fin r, if a ≤ b then E a else ⊥) ⊔
        (⨆ a : Fin r, if b < a then scaleSubmodule (algebraMap R K (ϖ ^ r)) (E a) else ⊥)) :
    let mkL : L →ₗ[R] RedSpace R L :=
      Submodule.mkQ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R L))
    let Fle : Fin r → Submodule (R ⧸ IsLocalRing.maximalIdeal R) (RedSpace R L) :=
      fun j =>
        { carrier := mkL '' (Submodule.comap L.subtype (⨆ a : Fin r, if a ≤ j then E a else ⊥))
          add_mem' := by
            rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
            exact ⟨x + y, add_mem hx hy, map_add mkL x y⟩
          zero_mem' := ⟨0, zero_mem _, map_zero mkL⟩
          smul_mem' := by
            rintro c _ ⟨x, hx, rfl⟩
            obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective c
            exact ⟨s • x, Submodule.smul_mem _ s hx, map_smul mkL s x⟩ }
    let Flt : Fin r → Submodule (R ⧸ IsLocalRing.maximalIdeal R) (RedSpace R L) :=
      fun j =>
        { carrier := mkL '' (Submodule.comap L.subtype (⨆ a : Fin r, if a < j then E a else ⊥))
          add_mem' := by
            rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
            exact ⟨x + y, add_mem hx hy, map_add mkL x y⟩
          zero_mem' := ⟨0, zero_mem _, map_zero mkL⟩
          smul_mem' := by
            rintro c _ ⟨x, hx, rfl⟩
            obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective c
            exact ⟨s • x, Submodule.smul_mem _ s hx, map_smul mkL s x⟩ }
    ∃ (L' : Submodule R V) (hL' : IsGLattice ρ L')
      (W : Fin r → Submodule (R ⧸ IsLocalRing.maximalIdeal R) (RedSpace R L')),
      (⨆ j : Fin r, W j = ⊤) ∧
      iSupIndep W ∧
      (∀ j : Fin r, ∃ (hWj : IsSubrep (redRep ρ L' hL') (W j))
        (hFlt : IsSubrep (redRep ρ L hL) (Flt j))
        (hFle : IsSubrep (redRep ρ L hL) (Fle j)),
        RepEquiv (subrepRep (redRep ρ L' hL') (W j) hWj)
          (subquotRep (redRep ρ L hL) (Flt j) (Fle j) hFlt hFle)) := by
  intro mkL Fle Flt
  have hϖK : algebraMap R K ϖ ≠ 0 := algebraMap_irr_ne_zero hϖ
  let F' : Fin r → Submodule R V := fun j => scaleSubmodule ((algebraMap R K ϖ) ^ j.1) (E j)
  let L' : Submodule R V := ⨆ j : Fin r, F' j
  have hE_le_L : ∀ j : Fin r, E j ≤ L := fun j => hsup ▸ le_iSup E j
  have hL'_le_L : L' ≤ L := by
    refine iSup_le fun j => ?_
    have : F' j ≤ E j := by
      change scaleSubmodule ((algebraMap R K ϖ) ^ j.1) (E j) ≤ E j
      rw [← map_pow]
      exact scaleSubmodule_algebraMap_le _ _
    exact this.trans (hE_le_L j)
  have hpirL_le_L' : scaleSubmodule ((algebraMap R K ϖ) ^ r) L ≤ L' := by
    intro x hx
    rw [← map_pow] at hx
    rcases (scaleSubmodule_algebraMap_mem (ϖ ^ r) L).1 hx with ⟨y, hy, rfl⟩
    rw [← hsup] at hy
    rcases (fin_iSup_eq_sum E y).1 hy with ⟨f, hf, rfl⟩
    rw [Finset.smul_sum]
    refine Submodule.sum_mem L' fun j _ => le_iSup F' j ?_
    have hpow : ϖ ^ r = ϖ ^ j.1 * ϖ ^ (r - j.1) := by
      rw [← pow_add, Nat.add_sub_cancel' (le_of_lt j.2)]
    rw [hpow, mul_smul, ← algebraMap_smul K (ϖ ^ j.1), map_pow]
    exact mem_scaleSubmodule.2 ⟨(ϖ ^ (r - j.1) : R) • f j, (E j).smul_mem _ (hf j), rfl⟩
  have hL'_G : ∀ g : G, ∀ x ∈ L', ρ g x ∈ L' := by
    intro g x hx
    rcases (fin_iSup_eq_sum F' x).1 hx with ⟨f, hf, rfl⟩
    rw [map_sum]
    refine Submodule.sum_mem L' fun b _ => ?_
    have hfb := hf b
    change f b ∈ scaleSubmodule ((algebraMap R K ϖ) ^ b.1) (E b) at hfb
    rw [← map_pow] at hfb
    rcases (scaleSubmodule_algebraMap_mem (ϖ ^ b.1) (E b)).1 hfb with ⟨z, hz, hzb⟩
    rw [← hzb]
    obtain ⟨y, hyE, hgz⟩ := feit_htri_decomp htri g b z hz
    have hmod := feit_act_mod_pi g b z y hyE hgz
    have hdiag : (ϖ ^ b.1 : R) • y b ∈ L' := by
      refine le_iSup F' b ?_
      rw [← algebraMap_smul K (ϖ ^ b.1), map_pow]
      exact mem_scaleSubmodule.2 ⟨y b, hyE b, rfl⟩
    have hsum := add_mem (scaleSubmodule_algebraMap_le ϖ L' hmod) hdiag
    simpa using hsum
  have hL' : IsGLattice ρ L' :=
    isGLattice_of_between (pow_ne_zero _ hϖK) hL hpirL_le_L' hL'_le_L hL'_G
  let mkL' : L' →ₗ[R] RedSpace R L' :=
    Submodule.mkQ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R L'))
  let W : Fin r → Submodule (R ⧸ IsLocalRing.maximalIdeal R) (RedSpace R L') := fun j =>
    { carrier := mkL' '' (Submodule.comap L'.subtype (F' j))
      add_mem' := by rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩; exact ⟨x + y, add_mem hx hy, map_add mkL' x y⟩
      zero_mem' := ⟨0, zero_mem _, map_zero mkL'⟩
      smul_mem' := by
        rintro c _ ⟨x, hx, rfl⟩
        obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective c
        exact ⟨s • x, Submodule.smul_mem _ s hx, map_smul mkL' s x⟩ }
  have hW_sup : ⨆ j : Fin r, W j = ⊤ := by
    rw [eq_top_iff]
    intro q _
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rcases (fin_iSup_eq_sum F' v.1).1 v.2 with ⟨f, hf, hsum⟩
    have hv_eq : v = ∑ j : Fin r, (⟨f j, le_iSup F' j (hf j)⟩ : L') := by
      apply Subtype.ext; rw [Submodule.coe_sum]; exact hsum.symm
    change mkL' v ∈ ⨆ j : Fin r, W j
    rw [hv_eq, map_sum]
    exact Submodule.sum_mem _ fun j _ => le_iSup W j ⟨⟨f j, le_iSup F' j (hf j)⟩, hf j, rfl⟩
  have hW_indep : iSupIndep W := feit_W_indep hϖ E hind
  refine ⟨L', hL', W, hW_sup, hW_indep, fun j => ?_⟩
  have hWj : IsSubrep (redRep ρ L' hL') (W j) := by
    rintro g _ ⟨x, hx, rfl⟩
    have hx' : x.1 ∈ scaleSubmodule ((algebraMap R K ϖ) ^ j.1) (E j) := hx
    rw [← map_pow] at hx'
    rcases (scaleSubmodule_algebraMap_mem (ϖ ^ j.1) (E j)).1 hx' with ⟨z, hz, hzx⟩
    obtain ⟨y, hyE, hgz⟩ := feit_htri_decomp htri g j z hz
    have htarget : (ϖ ^ j.1 : R) • y j ∈ F' j := by
      rw [← algebraMap_smul K, map_pow]
      exact mem_scaleSubmodule.2 ⟨y j, hyE j, rfl⟩
    refine ⟨⟨(ϖ ^ j.1 : R) • y j, le_iSup F' j htarget⟩, htarget, ?_⟩
    change mkL' ⟨(ϖ ^ j.1 : R) • y j, _⟩ = mkL' ⟨ρ g x.1, _⟩
    symm
    rw [mkL_eq_mkL_iff K hϖ L']
    change ρ g x.1 - (ϖ ^ j.1 : R) • y j ∈ scaleSubmodule (algebraMap R K ϖ) L'
    rw [← hzx]
    exact feit_act_mod_pi g j z y hyE hgz
  have hFlt : IsSubrep (redRep ρ L hL) (Flt j) := by
    rintro g _ ⟨x, hx, rfl⟩
    rcases (fin_iSup_eq_sum (fun a => if a < j then E a else ⊥) x.1).1 hx with ⟨f, hf, hfx⟩
    have hgx_mem : ∀ a : Fin r, ∃ u : V, u ∈ (⨆ c : Fin r, if c < j then E c else ⊥) ∧
        ρ g (f a) - u ∈ scaleSubmodule (algebraMap R K ϖ) L := by
      intro a
      by_cases haj : a < j
      · have hfa : f a ∈ E a := by have := hf a; rwa [if_pos haj] at this
        obtain ⟨y, hyE, hgf⟩ := feit_htri_decomp htri g a (f a) hfa
        refine ⟨∑ c : Fin r, if c ≤ a then y c else 0, ?_, ?_⟩
        · refine Submodule.sum_mem _ fun c _ => ?_
          by_cases hca : c ≤ a
          · rw [if_pos hca]
            exact le_iSup (fun c => if c < j then E c else ⊥) c
              (by rw [if_pos (lt_of_le_of_lt hca haj)]; exact hyE c)
          · rw [if_neg hca]; exact zero_mem _
        · rw [hgf, add_sub_cancel_left]
          refine Submodule.sum_mem _ fun c _ => ?_
          by_cases hac : a < c
          · rw [if_pos hac]
            have hpow : ϖ ^ r = ϖ * ϖ ^ (r - 1) := by rw [← pow_succ', Nat.sub_add_cancel hr]
            rw [hpow, mul_smul]
            exact (scaleSubmodule_algebraMap_mem ϖ L).2
              ⟨(ϖ ^ (r - 1) : R) • y c, L.smul_mem _ (hE_le_L c (hyE c)), rfl⟩
          · rw [if_neg hac]; exact zero_mem _
      · have hfa : f a = 0 := by have := hf a; rwa [if_neg haj, Submodule.mem_bot] at this
        exact ⟨0, zero_mem _, by simp [hfa]⟩
    let u : V := ∑ a : Fin r, (hgx_mem a).choose
    have hu_mem : u ∈ ⨆ c : Fin r, if c < j then E c else ⊥ :=
      Submodule.sum_mem _ fun a _ => (hgx_mem a).choose_spec.1
    have huL : u ∈ L := by
      have hle : (⨆ c : Fin r, if c < j then E c else ⊥) ≤ L := iSup_le fun c => by
        by_cases hc : c < j <;> simp [hc, hE_le_L c]
      exact hle hu_mem
    refine ⟨⟨u, huL⟩, hu_mem, ?_⟩
    symm
    change mkL ⟨ρ g x.1, _⟩ = mkL ⟨u, huL⟩
    rw [mkL_eq_mkL_iff K hϖ L]
    change ρ g x.1 - u ∈ scaleSubmodule (algebraMap R K ϖ) L
    rw [← hfx, map_sum]
    change (∑ a : Fin r, ρ g (f a)) - ∑ a : Fin r, (hgx_mem a).choose ∈
      scaleSubmodule (algebraMap R K ϖ) L
    rw [← Finset.sum_sub_distrib]
    exact Submodule.sum_mem _ fun a _ => (hgx_mem a).choose_spec.2
  have hFle : IsSubrep (redRep ρ L hL) (Fle j) := by
    rintro g _ ⟨x, hx, rfl⟩
    rcases (fin_iSup_eq_sum (fun a => if a ≤ j then E a else ⊥) x.1).1 hx with ⟨f, hf, hfx⟩
    have hgx_mem : ∀ a : Fin r, ∃ u : V, u ∈ (⨆ c : Fin r, if c ≤ j then E c else ⊥) ∧
        ρ g (f a) - u ∈ scaleSubmodule (algebraMap R K ϖ) L := by
      intro a
      by_cases haj : a ≤ j
      · have hfa : f a ∈ E a := by have := hf a; rwa [if_pos haj] at this
        obtain ⟨y, hyE, hgf⟩ := feit_htri_decomp htri g a (f a) hfa
        refine ⟨∑ c : Fin r, if c ≤ a then y c else 0, ?_, ?_⟩
        · refine Submodule.sum_mem _ fun c _ => ?_
          by_cases hca : c ≤ a
          · rw [if_pos hca]
            exact le_iSup (fun c => if c ≤ j then E c else ⊥) c
              (by rw [if_pos (le_trans hca haj)]; exact hyE c)
          · rw [if_neg hca]; exact zero_mem _
        · rw [hgf, add_sub_cancel_left]
          refine Submodule.sum_mem _ fun c _ => ?_
          by_cases hac : a < c
          · rw [if_pos hac]
            have hpow : ϖ ^ r = ϖ * ϖ ^ (r - 1) := by rw [← pow_succ', Nat.sub_add_cancel hr]
            rw [hpow, mul_smul]
            exact (scaleSubmodule_algebraMap_mem ϖ L).2
              ⟨(ϖ ^ (r - 1) : R) • y c, L.smul_mem _ (hE_le_L c (hyE c)), rfl⟩
          · rw [if_neg hac]; exact zero_mem _
      · have hfa : f a = 0 := by have := hf a; rwa [if_neg haj, Submodule.mem_bot] at this
        exact ⟨0, zero_mem _, by simp [hfa]⟩
    let u : V := ∑ a : Fin r, (hgx_mem a).choose
    have hu_mem : u ∈ ⨆ c : Fin r, if c ≤ j then E c else ⊥ :=
      Submodule.sum_mem _ fun a _ => (hgx_mem a).choose_spec.1
    have huL : u ∈ L := by
      have hle : (⨆ c : Fin r, if c ≤ j then E c else ⊥) ≤ L := iSup_le fun c => by
        by_cases hc : c ≤ j <;> simp [hc, hE_le_L c]
      exact hle hu_mem
    refine ⟨⟨u, huL⟩, hu_mem, ?_⟩
    symm
    change mkL ⟨ρ g x.1, _⟩ = mkL ⟨u, huL⟩
    rw [mkL_eq_mkL_iff K hϖ L]
    change ρ g x.1 - u ∈ scaleSubmodule (algebraMap R K ϖ) L
    rw [← hfx, map_sum]
    change (∑ a : Fin r, ρ g (f a)) - ∑ a : Fin r, (hgx_mem a).choose ∈
      scaleSubmodule (algebraMap R K ϖ) L
    rw [← Finset.sum_sub_distrib]
    exact Submodule.sum_mem _ fun a _ => (hgx_mem a).choose_spec.2
  refine ⟨hWj, hFlt, hFle, ?_⟩
  let φR : E j →ₗ[R] W j :=
    { toFun := fun x =>
        have hxF' : (ϖ ^ j.1 : R) • x.1 ∈ F' j := by
          rw [← algebraMap_smul K, map_pow]
          exact mem_scaleSubmodule.2 ⟨x.1, x.2, rfl⟩
        ⟨mkL' ⟨(ϖ ^ j.1 : R) • x.1, le_iSup F' j hxF'⟩, ⟨⟨(ϖ ^ j.1 : R) • x.1, le_iSup F' j hxF'⟩, hxF', rfl⟩⟩
      map_add' := fun x y => Subtype.ext (by
        change mkL' ⟨(ϖ ^ j.1 : R) • (x.1 + y.1), _⟩ =
          mkL' ⟨(ϖ ^ j.1 : R) • x.1, _⟩ + mkL' ⟨(ϖ ^ j.1 : R) • y.1, _⟩
        rw [← map_add]; exact congrArg mkL' (Subtype.ext (smul_add _ x.1 y.1)))
      map_smul' := fun s x => Subtype.ext (by
        change mkL' ⟨(ϖ ^ j.1 : R) • (s • x.1), _⟩ = s • mkL' ⟨(ϖ ^ j.1 : R) • x.1, _⟩
        rw [← map_smul]; exact congrArg mkL' (Subtype.ext (smul_comm _ s x.1))) }
  let ψR : E j →ₗ[R] (Fle j ⧸ Submodule.comap (Fle j).subtype (Flt j)) :=
    { toFun := fun x =>
        have hxFle : mkL ⟨x.1, hE_le_L j x.2⟩ ∈ Fle j :=
          ⟨⟨x.1, hE_le_L j x.2⟩, le_iSup (fun a => if a ≤ j then E a else ⊥) j (by rw [if_pos le_rfl]; exact x.2), rfl⟩
        Submodule.Quotient.mk ⟨mkL ⟨x.1, hE_le_L j x.2⟩, hxFle⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hker : ∀ x : E j, φR x = 0 ↔ ψR x = 0 := by
    intro x
    have h1 : φR x = 0 ↔ x.1 ∈ scaleSubmodule (algebraMap R K ϖ) (E j) := by
      rw [Subtype.ext_iff]
      change mkL' ⟨(ϖ ^ j.1 : R) • x.1, _⟩ = 0 ↔ _
      rw [mkL_eq_zero_iff K hϖ L']
      constructor
      · intro hmem
        rcases (feit_piL'_decomp E _).1 hmem with ⟨g, hg, hgsum⟩
        classical
        let d : Fin r → V := fun i => (if i = j then (ϖ ^ j.1 : R) • x.1 else 0) - g i
        have hd_mem : ∀ i, d i ∈ E i := fun i => by
          refine sub_mem ?_ ?_
          · by_cases hi : i = j
            · subst hi; rw [if_pos rfl]; exact (E i).smul_mem _ x.2
            · rw [if_neg hi]; exact zero_mem _
          · have := hg i; rw [← map_pow] at this; exact scaleSubmodule_algebraMap_le _ _ this
        have hd_sum : ∑ i, d i = 0 := by
          simp only [d, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
            hgsum, sub_self]
        have hdj := iSupIndep_eq_zero hind hd_mem hd_sum j
        simp only [d, if_true, sub_eq_zero] at hdj
        have hgj := hg j
        rw [← hdj, pow_succ', ← scaleSubmodule_mul, ← algebraMap_smul K, map_pow] at hgj
        have := (mem_scaleSubmodule_iff_inv (pow_ne_zero _ hϖK)).1
          (by
            rw [scaleSubmodule_mul, mul_comm, ← scaleSubmodule_mul] at hgj
            exact hgj)
        rwa [inv_smul_smul₀ (pow_ne_zero _ hϖK)] at this
      · intro hx
        change (ϖ ^ j.1 : R) • x.1 ∈ scaleSubmodule (algebraMap R K ϖ) L'
        rcases mem_scaleSubmodule.1 hx with ⟨y, hy, hyx⟩
        rw [← hyx, ← algebraMap_smul K (ϖ ^ j.1), map_pow, smul_smul, mul_comm, ← smul_smul]
        exact mem_scaleSubmodule.2 ⟨((algebraMap R K ϖ) ^ j.1) • y,
          le_iSup F' j (mem_scaleSubmodule.2 ⟨y, hy, rfl⟩), rfl⟩
    have h2 : ψR x = 0 ↔ x.1 ∈ scaleSubmodule (algebraMap R K ϖ) (E j) := by
      change (Submodule.Quotient.mk ⟨mkL ⟨x.1, hE_le_L j x.2⟩, _⟩ :
        Fle j ⧸ Submodule.comap (Fle j).subtype (Flt j)) = 0 ↔ _
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype]
      constructor
      · rintro ⟨y, hyFlt, hy_eq⟩
        have hdiff : x.1 - y.1 ∈ scaleSubmodule (algebraMap R K ϖ) L :=
          (mkL_eq_mkL_iff K hϖ L ⟨x.1, hE_le_L j x.2⟩ y).1 hy_eq.symm
        rcases (fin_iSup_eq_sum (fun a => if a < j then E a else ⊥) y.1).1 hyFlt with ⟨fy, hfy, hfysum⟩
        rcases (scaleSubmodule_algebraMap_mem ϖ L).1 hdiff with ⟨z, hzL, hzx⟩
        rw [← hsup] at hzL
        rcases (fin_iSup_eq_sum E z).1 hzL with ⟨fz, hfz, hfzsum⟩
        classical
        let d : Fin r → V := fun i => (if i = j then x.1 else 0) - fy i - ϖ • fz i
        have hd_mem : ∀ i, d i ∈ E i := fun i => by
          refine sub_mem (sub_mem ?_ ?_) ((E i).smul_mem ϖ (hfz i))
          · by_cases hi : i = j
            · subst hi; rw [if_pos rfl]; exact x.2
            · rw [if_neg hi]; exact zero_mem _
          · by_cases hij : i < j
            · have := hfy i; rwa [if_pos hij] at this
            · have := hfy i; rw [if_neg hij, Submodule.mem_bot] at this; rw [this]; exact zero_mem _
        have hd_sum : ∑ i, d i = 0 := by
          simp only [d, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
            hfysum, ← Finset.smul_sum, hfzsum, hzx, sub_self]
        have hdj := iSupIndep_eq_zero hind hd_mem hd_sum j
        have hfyj : fy j = 0 := by
          have := hfy j; rwa [if_neg (lt_irrefl j), Submodule.mem_bot] at this
        simp only [d, if_true, hfyj, sub_zero, sub_eq_zero] at hdj
        exact (scaleSubmodule_algebraMap_mem ϖ (E j)).2 ⟨fz j, hfz j, hdj.symm⟩
      · intro hx
        refine ⟨0, zero_mem _, ?_⟩
        symm
        change mkL ⟨x.1, hE_le_L j x.2⟩ = 0
        exact (mkL_eq_zero_iff K hϖ L ⟨x.1, hE_le_L j x.2⟩).2 (scaleSubmodule_mono (hE_le_L j) hx)
    exact h1.trans h2.symm
  have hφ_surj : Function.Surjective φR := by
    rintro ⟨_, ⟨x, hx, rfl⟩⟩
    have hx' : x.1 ∈ scaleSubmodule ((algebraMap R K ϖ) ^ j.1) (E j) := hx
    rw [← map_pow] at hx'
    rcases (scaleSubmodule_algebraMap_mem (ϖ ^ j.1) (E j)).1 hx' with ⟨y, hy, hyx⟩
    refine ⟨⟨y, hy⟩, Subtype.ext ?_⟩
    change mkL' ⟨(ϖ ^ j.1 : R) • y, _⟩ = mkL' x
    exact congrArg mkL' (Subtype.ext hyx)
  have hψ_surj : Function.Surjective ψR := by
    intro q
    obtain ⟨⟨_, ⟨x, hx, rfl⟩⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rcases (fin_iSup_eq_sum (fun a => if a ≤ j then E a else ⊥) x.1).1 hx with ⟨f, hf, hfx⟩
    have hfj : f j ∈ E j := by have := hf j; rwa [if_pos le_rfl] at this
    refine ⟨⟨f j, hfj⟩, ?_⟩
    change (Submodule.Quotient.mk ⟨mkL ⟨f j, hE_le_L j hfj⟩, _⟩ :
      Fle j ⧸ Submodule.comap (Fle j).subtype (Flt j)) =
      Submodule.Quotient.mk ⟨mkL x, _⟩
    rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_comap, Submodule.coe_subtype]
    have hsub : x.1 - f j ∈ ⨆ a : Fin r, if a < j then E a else ⊥ := by
      rw [← hfx, ← Finset.add_sum_erase Finset.univ f (Finset.mem_univ j), add_sub_cancel_left]
      refine Submodule.sum_mem _ fun a ha => ?_
      have hne : a ≠ j := (Finset.mem_erase.1 ha).1
      by_cases haj : a ≤ j
      · have hlt : a < j := lt_of_le_of_ne haj hne
        have hfa : f a ∈ E a := by have := hf a; rwa [if_pos haj] at this
        exact le_iSup (fun a => if a < j then E a else ⊥) a (by rw [if_pos hlt]; exact hfa)
      · have hfa : f a = 0 := by have := hf a; rwa [if_neg haj, Submodule.mem_bot] at this
        rw [hfa]; exact zero_mem _
    have hsubL : x.1 - f j ∈ L := sub_mem x.2 (hE_le_L j hfj)
    refine ⟨⟨-(x.1 - f j), L.neg_mem hsubL⟩, Submodule.neg_mem _ hsub, ?_⟩
    change mkL ⟨-(x.1 - f j), _⟩ = mkL ⟨f j, _⟩ - mkL x
    rw [← map_sub]
    exact congrArg mkL (Subtype.ext (by change -(x.1 - f j) = f j - x.1; abel))
  classical
  let fwd := fun w => ψR (hφ_surj w).choose
  let bwd := fun q => φR (hψ_surj q).choose
  have hfwd : ∀ x : E j, fwd (φR x) = ψR x := fun x => by
    have hd := (hker ((hφ_surj (φR x)).choose - x)).1 (by rw [map_sub, (hφ_surj (φR x)).choose_spec, sub_self])
    rw [map_sub, sub_eq_zero] at hd; exact hd
  have hbwd : ∀ x : E j, bwd (ψR x) = φR x := fun x => by
    have hd := (hker ((hψ_surj (ψR x)).choose - x)).2 (by rw [map_sub, (hψ_surj (ψR x)).choose_spec, sub_self])
    rw [map_sub, sub_eq_zero] at hd; exact hd
  let eqv : W j ≃ₗ[R ⧸ IsLocalRing.maximalIdeal R]
      (Fle j ⧸ Submodule.comap (Fle j).subtype (Flt j)) :=
    { toFun := fwd
      invFun := bwd
      map_add' := fun w₁ w₂ => by
        obtain ⟨x₁, rfl⟩ := hφ_surj w₁; obtain ⟨x₂, rfl⟩ := hφ_surj w₂
        rw [← map_add, hfwd, hfwd, hfwd, map_add]
      map_smul' := fun c w => by
        obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective c; obtain ⟨x, rfl⟩ := hφ_surj w
        have hsm : (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) s) • φR x = φR (s • x) := by
          rw [map_smul]; rfl
        rw [hsm, hfwd, hfwd]; exact map_smul ψR s x
      left_inv := fun w => by obtain ⟨x, rfl⟩ := hφ_surj w; rw [hfwd, hbwd]
      right_inv := fun q => by obtain ⟨x, rfl⟩ := hψ_surj q; rw [hbwd, hfwd] }
  refine ⟨eqv, fun g w => ?_⟩
  obtain ⟨x, rfl⟩ := hφ_surj w
  obtain ⟨y, hyE, hgx⟩ := feit_htri_decomp htri g j x.1 x.2
  have hW_act : subrepRep (redRep ρ L' hL') (W j) hWj g (φR x) = φR ⟨y j, hyE j⟩ := by
    apply Subtype.ext
    change mkL' ⟨ρ g ((ϖ ^ j.1 : R) • x.1), _⟩ = mkL' ⟨(ϖ ^ j.1 : R) • y j, _⟩
    rw [mkL_eq_mkL_iff K hϖ L']
    exact feit_act_mod_pi g j x.1 y hyE hgx
  have hQ_act : subquotRep (redRep ρ L hL) (Flt j) (Fle j) hFlt hFle g (ψR x) = ψR ⟨y j, hyE j⟩ := by
    change (Submodule.Quotient.mk ⟨mkL ⟨ρ g x.1, _⟩, _⟩ :
      Fle j ⧸ Submodule.comap (Fle j).subtype (Flt j)) =
      Submodule.Quotient.mk ⟨mkL ⟨y j, _⟩, _⟩
    rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_comap, Submodule.coe_subtype]
    let u : V := ∑ a ∈ Finset.univ.erase j, if a ≤ j then y a else 0
    have hu_mem : u ∈ ⨆ a : Fin r, if a < j then E a else ⊥ := by
      refine Submodule.sum_mem _ fun a ha => ?_
      by_cases haj : a ≤ j
      · rw [if_pos haj]
        have hlt : a < j := lt_of_le_of_ne haj (Finset.mem_erase.1 ha).1
        exact le_iSup (fun a => if a < j then E a else ⊥) a (by rw [if_pos hlt]; exact hyE a)
      · rw [if_neg haj]; exact zero_mem _
    have huL : u ∈ L := by
      have hle : (⨆ a : Fin r, if a < j then E a else ⊥) ≤ L := iSup_le fun a => by
        by_cases ha : a < j <;> simp [ha, hE_le_L a]
      exact hle hu_mem
    refine ⟨⟨u, huL⟩, hu_mem, ?_⟩
    symm
    change mkL ⟨ρ g x.1, _⟩ - mkL ⟨y j, _⟩ = mkL ⟨u, huL⟩
    rw [← map_sub, mkL_eq_mkL_iff K hϖ L]
    change (ρ g x.1 - y j) - u ∈ scaleSubmodule (algebraMap R K ϖ) L
    have heq : (ρ g x.1 - y j) - u = ∑ a : Fin r, if j < a then (ϖ ^ r : R) • y a else 0 := by
      rw [hgx, ← Finset.add_sum_erase Finset.univ (fun a => if a ≤ j then y a else 0) (Finset.mem_univ j),
        if_pos le_rfl]
      change (y j + u + ∑ a : Fin r, if j < a then (ϖ ^ r : R) • y a else 0) - y j - u = _
      abel
    rw [heq]
    refine Submodule.sum_mem _ fun a _ => ?_
    by_cases hja : j < a
    · rw [if_pos hja]
      have hpow : ϖ ^ r = ϖ * ϖ ^ (r - 1) := by rw [← pow_succ', Nat.sub_add_cancel hr]
      rw [hpow, mul_smul]
      exact (scaleSubmodule_algebraMap_mem ϖ L).2
        ⟨(ϖ ^ (r - 1) : R) • y a, L.smul_mem _ (hE_le_L a (hyE a)), rfl⟩
    · rw [if_neg hja]; exact zero_mem _
  change fwd (subrepRep (redRep ρ L' hL') (W j) hWj g (φR x)) =
    subquotRep (redRep ρ L hL) (Flt j) (Fle j) hFlt hFle g (fwd (φR x))
  rw [hW_act, hfwd, hfwd, hQ_act]

end Helpers

end OMA.S_mo_162432_c2.Proof

theorem OMA.solution : type_of% @OMA.S_mo_162432_c2.main :=
  ⟨OMA.S_mo_162432_c2.Proof.part1,
   ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hL A B hA hB hAB hsimp =>
      OMA.S_mo_162432_c2.Proof.part2a_aux hL A B hA hB hAB hsimp,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ habs _ hL A B hA hB hAB hsimp =>
      OMA.S_mo_162432_c2.Proof.part2b_aux habs hL A B hA hB hAB hsimp⟩,
   ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hπ _ _ hL hsimp L' hL' =>
      OMA.S_mo_162432_c2.Proof.part3a_aux hπ hL hsimp L' hL',
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcard L L' hL hL' =>
      OMA.S_mo_162432_c2.Proof.part3b_aux hcard L L' hL hL',
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ habs _ hL huniq =>
      OMA.S_mo_162432_c2.Proof.part3c_aux habs hL huniq⟩,
   fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hϖ _ _ hL r hr E hsup hind htri =>
     OMA.S_mo_162432_c2.Proof.part4_aux hϖ hL r hr E hsup hind htri⟩
