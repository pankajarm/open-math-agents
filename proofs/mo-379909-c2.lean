import OMAStatements.S_mo_379909_c2
import Mathlib

/-!
# Proof of `mo-379909-c2` (On Serre's Local Fields, Chapter V — complete edition)

Credit: @pankajarm; reusing the characteristic obstruction proof of @faddat (PR 205863) for the
first conjunct.
-/

open OMA.S_mo_379909_c2

section Helpers

private lemma part1 :
    ((∀ (K k : Type) [Field K] [Field k] [CharZero K]
      (p : ℕ) [CharP k p], p ≠ 0 →
      (¬ Nonempty (K →+* k)) ∧ (¬ Nonempty (Module K k))) ∧
    (∀ (p : ℕ) [Fact p.Prime],
      (¬ Nonempty (Padic p →+* IsLocalRing.ResidueField (PadicInt p))) ∧
      (¬ Nonempty (Module (Padic p) (IsLocalRing.ResidueField (PadicInt p)))))) := by
  have gen : ∀ (K k : Type) [Field K] [Field k] (p : ℕ), (p : K) ≠ 0 → (p : k) = 0 →
      (¬ Nonempty (K →+* k)) ∧ (¬ Nonempty (Module K k)) := by
    intro K k _ _ p hK hk
    refine ⟨fun ⟨f⟩ => ?_, fun ⟨m⟩ => ?_⟩
    · have : f (p : K) = 0 := by rw [map_natCast]; exact hk
      exact hK ((map_eq_zero f).1 this)
    · let _ := m
      have h1 : (p : K) • (1 : k) = 0 := by
        rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, mul_one]; exact hk
      have : (1 : k) = 0 := by
        have := congrArg (fun x => (p : K)⁻¹ • x) h1
        simp only [smul_zero, smul_smul, inv_mul_cancel₀ hK, one_smul] at this
        exact this
      exact one_ne_zero this
  refine ⟨fun K k _ _ _ p _ hp => gen K k p (by exact_mod_cast hp) (CharP.cast_eq_zero k p),
    fun p _ => ?_⟩
  apply gen _ _ p (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hmem : (p : PadicInt p) ∈ IsLocalRing.maximalIdeal (PadicInt p) := by
    rw [PadicInt.maximalIdeal_eq_span_p]; exact Ideal.subset_span rfl
  have := (IsLocalRing.residue_eq_zero_iff (p : PadicInt p)).2 hmem
  rw [map_natCast] at this
  exact this

private lemma residue_smul_mk {R : Type} [CommRing R] [IsLocalRing R] (n : ℕ)
    (r : R) (a : ↥((IsLocalRing.maximalIdeal R) ^ n)) :
    letI : Module (IsLocalRing.ResidueField R) (MaxIdealQuot R n) := maxIdealQuotModule R n
    (IsLocalRing.residue R r) • (Submodule.Quotient.mk a : MaxIdealQuot R n) =
    Submodule.Quotient.mk
      (⟨r * a.1, Ideal.mul_mem_left _ r a.2⟩ : ↥((IsLocalRing.maximalIdeal R) ^ n)) :=
  rfl

private noncomputable def unifEquiv (R : Type) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (n : ℕ) (π : R)
    (hπ_span : IsLocalRing.maximalIdeal R = Ideal.span {π}) (hπ_ne : π ≠ 0) :
    letI : Module (IsLocalRing.ResidueField R) (MaxIdealQuot R n) := maxIdealQuotModule R n
    IsLocalRing.ResidueField R ≃ₗ[IsLocalRing.ResidueField R] MaxIdealQuot R n := by
  letI : Module (IsLocalRing.ResidueField R) (MaxIdealQuot R n) := maxIdealQuotModule R n
  have hπ_mem : π ∈ IsLocalRing.maximalIdeal R := by
    rw [hπ_span]
    exact Ideal.subset_span rfl
  have hπn_mem : π ^ n ∈ (IsLocalRing.maximalIdeal R) ^ n := Ideal.pow_mem_pow hπ_mem n
  let gen : MaxIdealQuot R n := Submodule.Quotient.mk ⟨π ^ n, hπn_mem⟩
  let toF : IsLocalRing.ResidueField R →ₗ[IsLocalRing.ResidueField R] MaxIdealQuot R n :=
    { toFun := fun z => z • gen
      map_add' := fun z₁ z₂ => add_smul z₁ z₂ gen
      map_smul' := fun c z => mul_smul c z gen }
  refine LinearEquiv.ofBijective toF ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    change (IsLocalRing.residue R r) • gen = 0 at hz
    rw [residue_smul_mk (R := R)] at hz
    rw [Submodule.Quotient.mk_eq_zero] at hz
    change r * π ^ n ∈ (IsLocalRing.maximalIdeal R) ^ (n + 1) at hz
    rw [hπ_span, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hz
    obtain ⟨s, hs⟩ := hz
    have hmul : r * π ^ n = (π * s) * π ^ n := by
      rw [hs, pow_succ']
      ring
    have hr : r = π * s := mul_right_cancel₀ (pow_ne_zero n hπ_ne) hmul
    change IsLocalRing.residue R r = 0
    rw [IsLocalRing.residue_eq_zero_iff, hπ_span, Ideal.mem_span_singleton]
    exact ⟨s, hr⟩
  · intro q
    induction q using Submodule.Quotient.induction_on with
    | H a =>
      have ha : a.1 ∈ Ideal.span {π ^ n} := by
        rw [← Ideal.span_singleton_pow, ← hπ_span]
        exact a.2
      rw [Ideal.mem_span_singleton] at ha
      obtain ⟨r, hr⟩ := ha
      refine ⟨IsLocalRing.residue R r, ?_⟩
      change (IsLocalRing.residue R r) • gen = Submodule.Quotient.mk a
      rw [residue_smul_mk (R := R)]
      congr 1
      apply Subtype.ext
      change r * π ^ n = a.1
      rw [hr, mul_comm]

private lemma part2 (O_K O_L : Type) [CommRing O_K] [IsDomain O_K] [IsDiscreteValuationRing O_K]
    [CommRing O_L] [IsDomain O_L] [IsDiscreteValuationRing O_L]
    [Algebra O_K O_L] [IsLocalHom (algebraMap O_K O_L)]
    (hunram : Ideal.map (algebraMap O_K O_L) (IsLocalRing.maximalIdeal O_K) =
      IsLocalRing.maximalIdeal O_L)
    (n : ℕ) :
    letI : Module (IsLocalRing.ResidueField O_K) (MaxIdealQuot O_K n) :=
      maxIdealQuotModule O_K n
    letI : Module (IsLocalRing.ResidueField O_L) (MaxIdealQuot O_L n) :=
      maxIdealQuotModule O_L n
    (∃ Φ : TensorProduct (IsLocalRing.ResidueField O_K)
        (IsLocalRing.ResidueField O_L) (MaxIdealQuot O_K n) ≃ₗ[IsLocalRing.ResidueField O_L]
        MaxIdealQuot O_L n,
      ∀ (x : O_L) (a : ↥((IsLocalRing.maximalIdeal O_K) ^ n)),
        Φ (TensorProduct.tmul (IsLocalRing.ResidueField O_K)
            (IsLocalRing.residue O_L x) (Submodule.Quotient.mk a)) =
          Submodule.Quotient.mk (mapMaxIdealPow hunram n x a))
    ∧
    (∃ Ψ : TensorProduct O_K O_L (MaxIdealQuot O_K n) ≃ₗ[O_L] MaxIdealQuot O_L n,
      ∀ (x : O_L) (a : ↥((IsLocalRing.maximalIdeal O_K) ^ n)),
        Ψ (TensorProduct.tmul O_K x (Submodule.Quotient.mk a)) =
          Submodule.Quotient.mk (mapMaxIdealPow hunram n x a)) := by
  let _ : Module (IsLocalRing.ResidueField O_K) (MaxIdealQuot O_K n) :=
    maxIdealQuotModule O_K n
  let _ : Module (IsLocalRing.ResidueField O_L) (MaxIdealQuot O_L n) :=
    maxIdealQuotModule O_L n
  obtain ⟨π, hπ_irr⟩ := IsDiscreteValuationRing.exists_irreducible O_K
  have hπ_span : IsLocalRing.maximalIdeal O_K = Ideal.span {π} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ_irr
  have hπ_ne : π ≠ 0 := hπ_irr.ne_zero
  let πL : O_L := algebraMap O_K O_L π
  have hπL_span : IsLocalRing.maximalIdeal O_L = Ideal.span {πL} := by
    rw [← hunram, hπ_span, Ideal.map_span, Set.image_singleton]
  have hπL_ne : πL ≠ 0 := by
    intro h0
    obtain ⟨ϖ, hϖ_irr⟩ := IsDiscreteValuationRing.exists_irreducible O_L
    have hϖ_mem : ϖ ∈ IsLocalRing.maximalIdeal O_L := by
      rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ_irr]
      exact Ideal.subset_span rfl
    rw [hπL_span, h0, Ideal.span_singleton_zero, Ideal.mem_bot] at hϖ_mem
    exact hϖ_irr.ne_zero hϖ_mem
  have hπ_mem : π ∈ IsLocalRing.maximalIdeal O_K := by
    rw [hπ_span]; exact Ideal.subset_span rfl
  have hπn_mem : π ^ n ∈ (IsLocalRing.maximalIdeal O_K) ^ n := Ideal.pow_mem_pow hπ_mem n
  have hπL_mem : πL ∈ IsLocalRing.maximalIdeal O_L := by
    rw [hπL_span]; exact Ideal.subset_span rfl
  have hπLn_mem : πL ^ n ∈ (IsLocalRing.maximalIdeal O_L) ^ n := Ideal.pow_mem_pow hπL_mem n
  let αK : IsLocalRing.ResidueField O_K ≃ₗ[IsLocalRing.ResidueField O_K] MaxIdealQuot O_K n :=
    unifEquiv O_K n π hπ_span hπ_ne
  let αL : IsLocalRing.ResidueField O_L ≃ₗ[IsLocalRing.ResidueField O_L] MaxIdealQuot O_L n :=
    unifEquiv O_L n πL hπL_span hπL_ne
  have hαK_apply : ∀ r : O_K,
      αK (IsLocalRing.residue O_K r) =
        Submodule.Quotient.mk ⟨r * π ^ n, Ideal.mul_mem_left _ r hπn_mem⟩ := fun _ => rfl
  have hαL_apply : ∀ x : O_L,
      αL (IsLocalRing.residue O_L x) =
        Submodule.Quotient.mk ⟨x * πL ^ n, Ideal.mul_mem_left _ x hπLn_mem⟩ := fun _ => rfl
  have hmap_sub : ∀ (a : ↥((IsLocalRing.maximalIdeal O_K) ^ n)),
      a.1 ∈ (IsLocalRing.maximalIdeal O_K) ^ (n + 1) →
      (mapMaxIdealPow hunram n 1 a).1 ∈ (IsLocalRing.maximalIdeal O_L) ^ (n + 1) := by
    intro a ha
    change 1 * algebraMap O_K O_L a.1 ∈ (IsLocalRing.maximalIdeal O_L) ^ (n + 1)
    rw [one_mul, ← hunram, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem (algebraMap O_K O_L) ha
  let mapRaw : ↥((IsLocalRing.maximalIdeal O_K) ^ n) →ₗ[O_K] MaxIdealQuot O_L n :=
    { toFun := fun a => Submodule.Quotient.mk (mapMaxIdealPow hunram n 1 a)
      map_add' := fun a b => by
        change Submodule.Quotient.mk (mapMaxIdealPow hunram n 1 (a + b)) =
          Submodule.Quotient.mk (mapMaxIdealPow hunram n 1 a + mapMaxIdealPow hunram n 1 b)
        congr 1
        apply Subtype.ext
        change 1 * algebraMap O_K O_L (a.1 + b.1) =
          1 * algebraMap O_K O_L a.1 + 1 * algebraMap O_K O_L b.1
        rw [map_add, mul_add]
      map_smul' := fun r a => by
        change Submodule.Quotient.mk (mapMaxIdealPow hunram n 1 (r • a)) =
          Submodule.Quotient.mk (r • mapMaxIdealPow hunram n 1 a)
        congr 1
        apply Subtype.ext
        simp only [mapMaxIdealPow, SetLike.val_smul, smul_eq_mul, map_mul, one_mul]
        change algebraMap O_K O_L r * algebraMap O_K O_L a.1 = r • algebraMap O_K O_L a.1
        rw [Algebra.smul_def] }
  let mapQuotOK : MaxIdealQuot O_K n →ₗ[O_K] MaxIdealQuot O_L n :=
    Submodule.liftQ _ mapRaw (fun a ha => by
      change Submodule.Quotient.mk (mapMaxIdealPow hunram n 1 a) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact hmap_sub a ha)
  have hmapQuot_mk : ∀ a : ↥((IsLocalRing.maximalIdeal O_K) ^ n),
      mapQuotOK (Submodule.Quotient.mk a) = Submodule.Quotient.mk (mapMaxIdealPow hunram n 1 a) :=
    fun _ => rfl
  have hres_alg : ∀ r : O_K,
      algebraMap (IsLocalRing.ResidueField O_K) (IsLocalRing.ResidueField O_L)
        (IsLocalRing.residue O_K r) = IsLocalRing.residue O_L (algebraMap O_K O_L r) := fun r =>
    IsLocalRing.ResidueField.map_residue (algebraMap O_K O_L) r
  have hres_smul_mapQuot : ∀ (r : O_K) (q : MaxIdealQuot O_K n),
      mapQuotOK ((IsLocalRing.residue O_K r) • q) =
        (algebraMap (IsLocalRing.ResidueField O_K) (IsLocalRing.ResidueField O_L)
          (IsLocalRing.residue O_K r)) • mapQuotOK q := by
    intro r q
    induction q using Submodule.Quotient.induction_on with
    | H a =>
      rw [residue_smul_mk, hmapQuot_mk, hmapQuot_mk, hres_alg, residue_smul_mk]
      congr 1
      apply Subtype.ext
      change 1 * algebraMap O_K O_L (r * a.1) =
        algebraMap O_K O_L r * (1 * algebraMap O_K O_L a.1)
      rw [map_mul, one_mul, one_mul]
  constructor
  · let _ : Module (IsLocalRing.ResidueField O_K) (MaxIdealQuot O_L n) :=
      Module.compHom (MaxIdealQuot O_L n)
        (algebraMap (IsLocalRing.ResidueField O_K) (IsLocalRing.ResidueField O_L))
    have _ : IsScalarTower (IsLocalRing.ResidueField O_K) (IsLocalRing.ResidueField O_L)
        (MaxIdealQuot O_L n) :=
      ⟨fun c z q => by
        rw [Algebra.smul_def]
        exact mul_smul _ _ _⟩
    let B : IsLocalRing.ResidueField O_L →ₗ[IsLocalRing.ResidueField O_L]
        (MaxIdealQuot O_K n →ₗ[IsLocalRing.ResidueField O_K] MaxIdealQuot O_L n) :=
      { toFun := fun z =>
          { toFun := fun q => z • mapQuotOK q
            map_add' := fun q₁ q₂ => by rw [map_add, smul_add]
            map_smul' := fun c q => by
              obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
              change z • mapQuotOK ((IsLocalRing.residue O_K r) • q) =
                (algebraMap (IsLocalRing.ResidueField O_K) (IsLocalRing.ResidueField O_L)
                  (IsLocalRing.residue O_K r)) • (z • mapQuotOK q)
              rw [hres_smul_mapQuot, smul_comm] }
        map_add' := fun z₁ z₂ => LinearMap.ext fun q => add_smul z₁ z₂ (mapQuotOK q)
        map_smul' := fun c z => LinearMap.ext fun q => mul_smul c z (mapQuotOK q) }
    let toΦ : TensorProduct (IsLocalRing.ResidueField O_K)
        (IsLocalRing.ResidueField O_L) (MaxIdealQuot O_K n) →ₗ[IsLocalRing.ResidueField O_L]
        MaxIdealQuot O_L n :=
      TensorProduct.AlgebraTensorModule.lift B
    let genK : MaxIdealQuot O_K n := Submodule.Quotient.mk ⟨π ^ n, hπn_mem⟩
    let mkTmul : IsLocalRing.ResidueField O_L →ₗ[IsLocalRing.ResidueField O_L]
        TensorProduct (IsLocalRing.ResidueField O_K)
          (IsLocalRing.ResidueField O_L) (MaxIdealQuot O_K n) :=
      { toFun := fun z => TensorProduct.tmul (IsLocalRing.ResidueField O_K) z genK
        map_add' := fun z₁ z₂ => TensorProduct.add_tmul z₁ z₂ genK
        map_smul' := fun c z => by
          change TensorProduct.tmul (IsLocalRing.ResidueField O_K) (c • z) genK =
            c • TensorProduct.tmul (IsLocalRing.ResidueField O_K) z genK
          exact (TensorProduct.smul_tmul' c z genK).symm }
    let invΦ : MaxIdealQuot O_L n →ₗ[IsLocalRing.ResidueField O_L]
        TensorProduct (IsLocalRing.ResidueField O_K)
          (IsLocalRing.ResidueField O_L) (MaxIdealQuot O_K n) :=
      mkTmul.comp αL.symm.toLinearMap
    have htoΦ_tmul : ∀ (z : IsLocalRing.ResidueField O_L) (q : MaxIdealQuot O_K n),
        toΦ (TensorProduct.tmul (IsLocalRing.ResidueField O_K) z q) = z • mapQuotOK q :=
      fun _ _ => rfl
    have hright : toΦ.comp invΦ = LinearMap.id := by
      apply LinearMap.ext
      intro q
      obtain ⟨z, rfl⟩ := αL.surjective q
      change toΦ (mkTmul (αL.symm (αL z))) = αL z
      rw [αL.symm_apply_apply]
      change z • mapQuotOK genK = z • Submodule.Quotient.mk ⟨πL ^ n, hπLn_mem⟩
      dsimp only [genK]
      rw [hmapQuot_mk]
      congr 2
      apply Subtype.ext
      change 1 * algebraMap O_K O_L (π ^ n) = πL ^ n
      rw [one_mul, map_pow]
    have hleft : invΦ.comp toΦ = LinearMap.id := by
      apply LinearMap.restrictScalars_injective (IsLocalRing.ResidueField O_K)
      apply TensorProduct.ext'
      intro z q
      obtain ⟨c, rfl⟩ := αK.surjective q
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
      change invΦ (toΦ (TensorProduct.tmul (IsLocalRing.ResidueField O_K) z
          (αK (IsLocalRing.residue O_K r)))) =
        TensorProduct.tmul (IsLocalRing.ResidueField O_K) z (αK (IsLocalRing.residue O_K r))
      rw [htoΦ_tmul]
      have hval : z • mapQuotOK (αK (IsLocalRing.residue O_K r)) =
          αL (z * algebraMap (IsLocalRing.ResidueField O_K) (IsLocalRing.ResidueField O_L)
            (IsLocalRing.residue O_K r)) := by
        have hαL_smul : ∀ w : IsLocalRing.ResidueField O_L,
            αL w = w • Submodule.Quotient.mk
              (⟨πL ^ n, hπLn_mem⟩ : ↥((IsLocalRing.maximalIdeal O_L) ^ n)) := fun _ => rfl
        rw [hαK_apply, hmapQuot_mk, hαL_smul, mul_smul, hres_alg, residue_smul_mk]
        congr 2
        apply Subtype.ext
        change 1 * algebraMap O_K O_L (r * π ^ n) = algebraMap O_K O_L r * πL ^ n
        rw [one_mul, map_mul, map_pow]
      rw [hval]
      change mkTmul (αL.symm (αL (z * algebraMap (IsLocalRing.ResidueField O_K)
          (IsLocalRing.ResidueField O_L) (IsLocalRing.residue O_K r)))) =
        TensorProduct.tmul (IsLocalRing.ResidueField O_K) z (αK (IsLocalRing.residue O_K r))
      rw [αL.symm_apply_apply]
      change TensorProduct.tmul (IsLocalRing.ResidueField O_K)
          (z * algebraMap (IsLocalRing.ResidueField O_K) (IsLocalRing.ResidueField O_L)
            (IsLocalRing.residue O_K r)) genK = _
      have hmul : z * algebraMap (IsLocalRing.ResidueField O_K) (IsLocalRing.ResidueField O_L)
            (IsLocalRing.residue O_K r) = (IsLocalRing.residue O_K r) • z := by
        rw [Algebra.smul_def, mul_comm]
      rw [hmul, TensorProduct.smul_tmul]
      rfl
    let Φ : TensorProduct (IsLocalRing.ResidueField O_K)
        (IsLocalRing.ResidueField O_L) (MaxIdealQuot O_K n) ≃ₗ[IsLocalRing.ResidueField O_L]
        MaxIdealQuot O_L n :=
      LinearEquiv.ofLinearMap toΦ invΦ hright hleft
    refine ⟨Φ, fun x a => ?_⟩
    change (IsLocalRing.residue O_L x) • mapQuotOK (Submodule.Quotient.mk a) =
      Submodule.Quotient.mk (mapMaxIdealPow hunram n x a)
    rw [hmapQuot_mk, residue_smul_mk]
    congr 1
    apply Subtype.ext
    change x * (1 * algebraMap O_K O_L a.1) = x * algebraMap O_K O_L a.1
    rw [one_mul]
  · let B' : O_L →ₗ[O_L] (MaxIdealQuot O_K n →ₗ[O_K] MaxIdealQuot O_L n) :=
      { toFun := fun x =>
          { toFun := fun q => x • mapQuotOK q
            map_add' := fun q₁ q₂ => by rw [map_add, smul_add]
            map_smul' := fun r q => by
              change x • mapQuotOK (r • q) = r • (x • mapQuotOK q)
              rw [map_smul, smul_comm] }
        map_add' := fun x₁ x₂ => LinearMap.ext fun q => add_smul x₁ x₂ (mapQuotOK q)
        map_smul' := fun c x => LinearMap.ext fun q => mul_smul c x (mapQuotOK q) }
    let toΨ : TensorProduct O_K O_L (MaxIdealQuot O_K n) →ₗ[O_L] MaxIdealQuot O_L n :=
      TensorProduct.AlgebraTensorModule.lift B'
    have htoΨ_tmul : ∀ (x : O_L) (q : MaxIdealQuot O_K n),
        toΨ (TensorProduct.tmul O_K x q) = x • mapQuotOK q := fun _ _ => rfl
    let genK : MaxIdealQuot O_K n := Submodule.Quotient.mk ⟨π ^ n, hπn_mem⟩
    let mkTmulOL : O_L →ₗ[O_L] TensorProduct O_K O_L (MaxIdealQuot O_K n) :=
      { toFun := fun x => TensorProduct.tmul O_K x genK
        map_add' := fun x₁ x₂ => TensorProduct.add_tmul x₁ x₂ genK
        map_smul' := fun c x => by
          change TensorProduct.tmul O_K (c • x) genK = c • TensorProduct.tmul O_K x genK
          exact (TensorProduct.smul_tmul' c x genK).symm }
    let liftRes : IsLocalRing.ResidueField O_L →ₗ[O_L] TensorProduct O_K O_L (MaxIdealQuot O_K n) :=
      Submodule.liftQ (IsLocalRing.maximalIdeal O_L) mkTmulOL (fun x hx => by
        rw [hπL_span, Ideal.mem_span_singleton] at hx
        obtain ⟨y, rfl⟩ := hx
        change TensorProduct.tmul O_K (πL * y) genK = 0
        have hsm : πL * y = π • y := by rw [Algebra.smul_def]
        rw [hsm, TensorProduct.smul_tmul]
        have hzero : π • genK = 0 := by
          change Submodule.Quotient.mk
            (⟨π * π ^ n, Ideal.mul_mem_left _ π hπn_mem⟩ :
              ↥((IsLocalRing.maximalIdeal O_K) ^ n)) = 0
          rw [Submodule.Quotient.mk_eq_zero]
          change π * π ^ n ∈ (IsLocalRing.maximalIdeal O_K) ^ (n + 1)
          rw [← pow_succ']
          exact Ideal.pow_mem_pow hπ_mem (n + 1)
        rw [hzero, TensorProduct.tmul_zero])
    have hliftRes_apply : ∀ x : O_L,
        liftRes (IsLocalRing.residue O_L x) = TensorProduct.tmul O_K x genK := fun _ => rfl
    let αL_symm_OL : MaxIdealQuot O_L n →ₗ[O_L] IsLocalRing.ResidueField O_L :=
      { toFun := fun q => αL.symm q
        map_add' := fun q₁ q₂ => map_add αL.symm q₁ q₂
        map_smul' := fun x q => by
          have hsm : x • q = (IsLocalRing.residue O_L x) • q := by
            induction q using Submodule.Quotient.induction_on with
            | H b => rfl
          rw [hsm, map_smul]
          rfl }
    let invΨ : MaxIdealQuot O_L n →ₗ[O_L] TensorProduct O_K O_L (MaxIdealQuot O_K n) :=
      liftRes.comp αL_symm_OL
    have hright : toΨ.comp invΨ = LinearMap.id := by
      apply LinearMap.ext
      intro q
      obtain ⟨z, rfl⟩ := αL.surjective q
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
      change toΨ (liftRes (αL.symm (αL (IsLocalRing.residue O_L x)))) =
        αL (IsLocalRing.residue O_L x)
      rw [αL.symm_apply_apply, hliftRes_apply, htoΨ_tmul, hαL_apply]
      change Submodule.Quotient.mk
          (⟨x * (1 * algebraMap O_K O_L (π ^ n)), _⟩ : ↥((IsLocalRing.maximalIdeal O_L) ^ n)) =
        Submodule.Quotient.mk ⟨x * πL ^ n, _⟩
      congr 1
      apply Subtype.ext
      change x * (1 * algebraMap O_K O_L (π ^ n)) = x * πL ^ n
      rw [one_mul, map_pow]
    have hleft : invΨ.comp toΨ = LinearMap.id := by
      apply LinearMap.restrictScalars_injective O_K
      apply TensorProduct.ext'
      intro x q
      obtain ⟨c, rfl⟩ := αK.surjective q
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
      change invΨ (toΨ (TensorProduct.tmul O_K x (αK (IsLocalRing.residue O_K r)))) =
        TensorProduct.tmul O_K x (αK (IsLocalRing.residue O_K r))
      rw [htoΨ_tmul]
      have hval : x • mapQuotOK (αK (IsLocalRing.residue O_K r)) =
          αL (IsLocalRing.residue O_L (x * algebraMap O_K O_L r)) := by
        rw [hαK_apply, hmapQuot_mk, hαL_apply]
        change Submodule.Quotient.mk
            (⟨x * (1 * algebraMap O_K O_L (r * π ^ n)), _⟩ :
              ↥((IsLocalRing.maximalIdeal O_L) ^ n)) =
          Submodule.Quotient.mk ⟨x * algebraMap O_K O_L r * πL ^ n, _⟩
        congr 1
        apply Subtype.ext
        change x * (1 * algebraMap O_K O_L (r * π ^ n)) = x * algebraMap O_K O_L r * πL ^ n
        rw [one_mul, map_mul, map_pow, mul_assoc]
      rw [hval]
      change liftRes (αL.symm (αL (IsLocalRing.residue O_L (x * algebraMap O_K O_L r)))) =
        TensorProduct.tmul O_K x (αK (IsLocalRing.residue O_K r))
      rw [αL.symm_apply_apply, hliftRes_apply]
      have hmul : x * algebraMap O_K O_L r = r • x := by
        rw [Algebra.smul_def, mul_comm]
      rw [hmul, TensorProduct.smul_tmul]
      rfl
    let Ψ : TensorProduct O_K O_L (MaxIdealQuot O_K n) ≃ₗ[O_L] MaxIdealQuot O_L n :=
      LinearEquiv.ofLinearMap toΨ invΨ hright hleft
    refine ⟨Ψ, fun x a => ?_⟩
    change x • mapQuotOK (Submodule.Quotient.mk a) =
      Submodule.Quotient.mk (mapMaxIdealPow hunram n x a)
    rw [hmapQuot_mk]
    change Submodule.Quotient.mk (x • mapMaxIdealPow hunram n 1 a) =
      Submodule.Quotient.mk (mapMaxIdealPow hunram n x a)
    congr 1
    apply Subtype.ext
    change x * (1 * algebraMap O_K O_L a.1) = x * algebraMap O_K O_L a.1
    rw [one_mul]

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_379909_c2.main :=
  ⟨part1, part2⟩
