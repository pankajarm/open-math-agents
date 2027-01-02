import OMAStatements.S_mo_152939_c2

namespace OMA.S_mo_152939_c2.Proof

open Classical

/-! ### Part (1): Surjectivity (parent statement) and bijectivity for finite projective modules -/

private theorem part1_parent :
    ∀ (A B C : Type*) [CommRing A] [CommRing B] [CommRing C] [Algebra A B]
      [Algebra B C] [Algebra A C] [IsScalarTower A B C] [Module.Finite A B] [Module.Projective A B]
      [Module.Finite B C] [Module.Projective B C] (h : C →ₗ[A] A),
      ∃ (n : ℕ) (f : Fin n → (B →ₗ[A] A)) (g : Fin n → (C →ₗ[B] B)),
        h = ∑ i, (f i) ∘ₗ ((g i).restrictScalars A) := by
  intro A B C _ _ _ _ _ _ _ _ _ _ _ h
  obtain ⟨n, q, hq⟩ := Module.Finite.exists_fin' B C
  obtain ⟨s, hs⟩ := Module.projective_lifting_property q LinearMap.id hq
  let b := Pi.basisFun B (Fin n)
  refine ⟨n, fun i => h.comp ((LinearMap.toSpanSingleton B C (q (b i))).restrictScalars A),
    fun i => (b.coord i).comp s, ?_⟩
  ext x
  have hx : ∑ i, (b.coord i (s x)) • q (b i) = x := calc
    _ = q (∑ i, b.repr (s x) i • b i) := by
      rw [map_sum]
      simp only [map_smul, Module.Basis.coord_apply]
    _ = x := by
      rw [b.sum_repr]
      exact DFunLike.congr_fun hs x
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    LinearMap.toSpanSingleton_apply, ← map_sum, hx]

private theorem part1_bijective :
    ∀ (A B P : Type*) [CommRing A] [CommRing B] [Algebra A B]
      [AddCommGroup P] [Module A P] [Module B P] [IsScalarTower A B P]
      [Module.Finite B P] [Module.Projective B P],
      Function.Bijective (homCompMap A B P) := by
  intro A B P _ _ _ _ _ _ _ _ _
  obtain ⟨n, q, hq⟩ := Module.Finite.exists_fin' B P
  obtain ⟨s, hs⟩ := Module.projective_lifting_property q LinearMap.id hq
  let b := Pi.basisFun B (Fin n)
  let x : Fin n → P := fun i => q (b i)
  let α : Fin n → (P →ₗ[B] B) := fun i => (b.coord i).comp s
  have hdual : ∀ p : P, ∑ i, (α i p) • x i = p := by
    intro p
    calc ∑ i, (α i p) • x i
        = q (∑ i, b.repr (s p) i • b i) := by
          rw [map_sum]
          simp only [map_smul, Module.Basis.coord_apply, α, x, LinearMap.comp_apply]
      _ = p := by
          rw [b.sum_repr]
          exact DFunLike.congr_fun hs p
  let inv : DualMod A B P → TensorProduct B (DualMod A B B) (P →ₗ[B] B) :=
    fun h => ∑ i, TensorProduct.tmul B
      ⟨h.toLinearMap.comp ((LinearMap.toSpanSingleton B P (x i)).restrictScalars A)⟩ (α i)
  have hinv_add : ∀ h₁ h₂ : DualMod A B P, inv (h₁ + h₂) = inv h₁ + inv h₂ := by
    intro h₁ h₂
    simp only [inv, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← TensorProduct.add_tmul]
    congr 1
  have hinv_zero : inv 0 = 0 := by
    simp only [inv]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h0 : (⟨(0 : DualMod A B P).toLinearMap.comp
        ((LinearMap.toSpanSingleton B P (x i)).restrictScalars A)⟩ : DualMod A B B) = 0 :=
      congrArg DualMod.mk (by ext r; rfl)
    rw [h0, TensorProduct.zero_tmul]
  have hleft : Function.LeftInverse inv (homCompMap A B P) := by
    intro t
    refine TensorProduct.induction_on t ?_ ?_ ?_
    · rw [map_zero, hinv_zero]
    · intro f g
      have hfg : homCompMap A B P (TensorProduct.tmul B f g) =
          ⟨f.toLinearMap.comp (g.restrictScalars A)⟩ := rfl
      rw [hfg]
      simp only [inv]
      have hterm : ∀ i : Fin n,
          (⟨(f.toLinearMap.comp (g.restrictScalars A)).comp
            ((LinearMap.toSpanSingleton B P (x i)).restrictScalars A)⟩ : DualMod A B B) =
          (g (x i)) • f := by
        intro i
        apply congrArg DualMod.mk
        ext r
        change f.toLinearMap (g (r • x i)) = f.toLinearMap (g (x i) * r)
        rw [map_smul, smul_eq_mul, mul_comm]
      have hsum : ∑ i : Fin n,
          TensorProduct.tmul B
            (⟨(f.toLinearMap.comp (g.restrictScalars A)).comp
              ((LinearMap.toSpanSingleton B P (x i)).restrictScalars A)⟩ : DualMod A B B) (α i) =
          TensorProduct.tmul B f (∑ i : Fin n, (g (x i)) • α i) := by
        rw [TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hterm i, TensorProduct.smul_tmul]
      rw [hsum]
      congr 1
      ext p
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      calc ∑ i, g (x i) * α i p
          = ∑ i, α i p * g (x i) := Finset.sum_congr rfl fun i _ => mul_comm _ _
        _ = g (∑ i, (α i p) • x i) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_smul, smul_eq_mul]
        _ = g p := by rw [hdual p]
    · intro t₁ t₂ ht₁ ht₂
      rw [map_add, hinv_add, ht₁, ht₂]
  have hright : Function.RightInverse inv (homCompMap A B P) := by
    intro h
    apply congrArg DualMod.mk
    ext p
    let evalP : DualMod A B P →+ A :=
      { toFun := fun u => u.toLinearMap p
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    change evalP (homCompMap A B P (∑ i : Fin n, TensorProduct.tmul B
      ⟨h.toLinearMap.comp ((LinearMap.toSpanSingleton B P (x i)).restrictScalars A)⟩ (α i))) =
      h.toLinearMap p
    rw [map_sum, map_sum]
    have hterm : ∀ i : Fin n,
        evalP (homCompMap A B P (TensorProduct.tmul B
          ⟨h.toLinearMap.comp ((LinearMap.toSpanSingleton B P (x i)).restrictScalars A)⟩
          (α i))) = h.toLinearMap ((α i p) • x i) := fun _ => rfl
    simp_rw [hterm, ← map_sum, hdual p]
  exact ⟨hleft.injective, hright.surjective⟩

/-! ### Part (2): Artinian decomposition and exact fiber-sum rank formula -/

private noncomputable def artinianEquivPiLocalization (R : Type*) [CommRing R] [IsArtinianRing R] :
    R ≃ₐ[R] ∀ Q : PrimeSpectrum R, Localization.AtPrime Q.asIdeal := by
  let n : ℕ := Classical.choose (IsArtinianRing.isNilpotent_nilradical (R := R))
  have hn : nilradical R ^ n = ⊥ :=
    Classical.choose_spec (IsArtinianRing.isNilpotent_nilradical (R := R))
  let e₁ : R ≃ₐ[R] ∀ I : MaximalSpectrum R, R ⧸ I.asIdeal ^ n :=
    (AlgEquiv.quotientBot R R).symm.trans
      ((Ideal.quotientEquivAlgOfEq R hn.symm).trans (IsArtinianRing.quotNilradicalPowEquivPi R n))
  have hker : ∀ I : MaximalSpectrum R,
      RingHom.ker (algebraMap R (Localization.AtPrime I.asIdeal)) = I.asIdeal ^ n := by
    intro I
    have hne : I.asIdeal ^ n ≠ ⊤ := by
      cases hn0 : n with
      | zero =>
        rw [hn0, pow_zero, Ideal.one_eq_top] at hn
        exact (I.isMaximal.ne_top (top_le_iff.mp (hn.symm ▸ bot_le))).elim
      | succ m =>
        intro htop
        have hle : I.asIdeal ^ (m + 1) ≤ I.asIdeal := Ideal.pow_le_self (Nat.succ_ne_zero m)
        rw [htop] at hle
        exact I.isMaximal.ne_top (top_le_iff.mp hle)
    ext x
    simp only [RingHom.mem_ker]
    constructor
    · intro hx
      rw [IsLocalization.map_eq_zero_iff I.asIdeal.primeCompl] at hx
      obtain ⟨⟨s, hs⟩, hsx⟩ := hx
      have hcop : IsCoprime (Ideal.span ({s} : Set R)) I.asIdeal := by
        rw [Ideal.isCoprime_iff_sup_eq]
        by_contra htop
        have hle : I.asIdeal = Ideal.span ({s} : Set R) ⊔ I.asIdeal :=
          I.isMaximal.eq_of_le htop le_sup_right
        have : s ∈ I.asIdeal := by
          rw [hle]
          exact Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton s))
        exact hs this
      have hcopn : Ideal.span ({s} : Set R) ⊔ I.asIdeal ^ n = ⊤ :=
        Ideal.isCoprime_iff_sup_eq.mp hcop.pow_right
      have h1 : (1 : R) ∈ Ideal.span ({s} : Set R) ⊔ I.asIdeal ^ n := by
        rw [hcopn]
        trivial
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h1
      rw [Ideal.mem_span_singleton] at ha
      obtain ⟨r, rfl⟩ := ha
      have hx' : x = b * x := calc
        x = 1 * x := (one_mul x).symm
        _ = (s * r + b) * x := by rw [hab]
        _ = r * (s * x) + b * x := by ring
        _ = b * x := by rw [hsx, mul_zero, zero_add]
      rw [hx']
      exact Ideal.mul_mem_right x _ hb
    · intro hx
      rw [IsLocalization.map_eq_zero_iff I.asIdeal.primeCompl]
      let u : R := e₁.symm
        (Pi.single (M := fun J : MaximalSpectrum R => R ⧸ J.asIdeal ^ n) I (1 : R ⧸ I.asIdeal ^ n))
      have hu_apply : ∀ J : MaximalSpectrum R,
          e₁ u J = Pi.single (M := fun K : MaximalSpectrum R => R ⧸ K.asIdeal ^ n)
            I (1 : R ⧸ I.asIdeal ^ n) J := by
        intro J
        have : e₁ u = Pi.single (M := fun K : MaximalSpectrum R => R ⧸ K.asIdeal ^ n)
            I (1 : R ⧸ I.asIdeal ^ n) := e₁.apply_symm_apply _
        exact congrFun this J
      have hu_not_mem : u ∉ I.asIdeal := by
        intro huI
        have hun : u ^ n ∈ I.asIdeal ^ n := Ideal.pow_mem_pow huI n
        have hzero : e₁ (u ^ n) I = 0 := by
          change Ideal.Quotient.mk (I.asIdeal ^ n) (u ^ n) = 0
          exact Ideal.Quotient.eq_zero_iff_mem.mpr hun
        have hone : e₁ (u ^ n) I = 1 := by
          rw [map_pow, Pi.pow_apply, hu_apply I, Pi.single_eq_same, one_pow]
        have h01 : (0 : R ⧸ I.asIdeal ^ n) = 1 := hzero.symm.trans hone
        have _ : Nontrivial (R ⧸ I.asIdeal ^ n) := Ideal.Quotient.nontrivial_iff.mpr hne
        exact zero_ne_one h01
      refine ⟨⟨u, hu_not_mem⟩, ?_⟩
      apply e₁.injective
      ext J
      rw [map_mul, map_zero, Pi.mul_apply, Pi.zero_apply, hu_apply J]
      by_cases hJI : J = I
      · subst hJI
        rw [Pi.single_eq_same, one_mul]
        change Ideal.Quotient.mk (J.asIdeal ^ n) x = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
      · rw [Pi.single_eq_of_ne hJI, zero_mul]
  let locEquiv : ∀ I : MaximalSpectrum R, (R ⧸ I.asIdeal ^ n) ≃ₐ[R] Localization.AtPrime I.asIdeal :=
    fun I =>
      (Ideal.quotientEquivAlgOfEq R (hker I).symm).trans
        (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId R (Localization.AtPrime I.asIdeal))
          (IsArtinianRing.localization_surjective I.asIdeal.primeCompl _))
  let e₂ : R ≃ₐ[R] ∀ I : MaximalSpectrum R, Localization.AtPrime I.asIdeal :=
    e₁.trans (AlgEquiv.piCongrRight locEquiv)
  let maxEquivPrime : MaximalSpectrum R ≃ PrimeSpectrum R :=
    { toFun := fun I => ⟨I.asIdeal, I.isMaximal.isPrime⟩
      invFun := fun Q => ⟨Q.asIdeal, (IsArtinianRing.isPrime_iff_isMaximal (p := Q.asIdeal)).mp Q.isPrime⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact e₂.trans
    { toFun := fun f Q => f (maxEquivPrime.symm Q)
      invFun := fun g I => g (maxEquivPrime I)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }

/-- An `A`-algebra equivalence between two `κ(p)`-algebras is automatically `κ(p)`-linear. -/
private noncomputable def algEquivOfResidueField {A : Type*} [CommRing A] (p : Ideal A) [p.IsPrime]
    {E₁ E₂ : Type*} [Semiring E₁] [Semiring E₂]
    [Algebra A E₁] [Algebra A E₂]
    [Algebra p.ResidueField E₁] [Algebra p.ResidueField E₂]
    [IsScalarTower A p.ResidueField E₁] [IsScalarTower A p.ResidueField E₂]
    (e : E₁ ≃ₐ[A] E₂) : E₁ ≃ₐ[p.ResidueField] E₂ :=
  { toRingEquiv := e.toRingEquiv
    commutes' := by
      intro k
      obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective k
      obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl r
      have hs_eq : IsLocalRing.residue (Localization.AtPrime p) (algebraMap A _ (s : A)) =
          algebraMap A p.ResidueField (s : A) := rfl
      have ha_eq : IsLocalRing.residue (Localization.AtPrime p) (algebraMap A _ a) =
          algebraMap A p.ResidueField a := rfl
      have hs0 : algebraMap A p.ResidueField (s : A) ≠ 0 := by
        intro h
        rw [Ideal.algebraMap_residueField_eq_zero] at h
        exact s.2 h
      have hmul :
          IsLocalRing.residue (Localization.AtPrime p)
              (IsLocalization.mk' (Localization.AtPrime p) a s) *
            algebraMap A p.ResidueField (s : A) =
          algebraMap A p.ResidueField a := by
        rw [← hs_eq, ← ha_eq, ← map_mul, IsLocalization.mk'_spec]
      have hmk : IsLocalRing.residue (Localization.AtPrime p)
            (IsLocalization.mk' (Localization.AtPrime p) a s) =
          algebraMap A p.ResidueField a * (algebraMap A p.ResidueField (s : A))⁻¹ :=
        (eq_mul_inv_iff_mul_eq₀ hs0).mpr hmul
      rw [hmk, map_mul, map_mul]
      change e (algebraMap p.ResidueField E₁ (algebraMap A p.ResidueField a) *
          algebraMap p.ResidueField E₁ (algebraMap A p.ResidueField (s : A))⁻¹) = _
      rw [map_mul, ← IsScalarTower.algebraMap_apply A p.ResidueField E₁,
        ← IsScalarTower.algebraMap_apply A p.ResidueField E₂, e.commutes a]
      congr 1
      have hunit : IsUnit (algebraMap p.ResidueField E₂ (algebraMap A p.ResidueField (s : A))) :=
        (IsUnit.mk0 _ hs0).map _
      apply hunit.mul_right_cancel
      rw [← map_mul, inv_mul_cancel₀ hs0, map_one,
        ← IsScalarTower.algebraMap_apply A p.ResidueField E₂, ← e.commutes (s : A),
        IsScalarTower.algebraMap_apply A p.ResidueField E₁, ← map_mul, ← map_mul,
        inv_mul_cancel₀ hs0, map_one, map_one] }

/-- For `Q : PrimeSpectrum (p.asIdeal.Fiber B)` lying over `q : PrimeSpectrum B`,
`(p.asIdeal.Fiber B)_Q ≃ₐ[κ(p)] p.asIdeal.Fiber B_q`. -/
private noncomputable def fiberLocEquiv {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (p : PrimeSpectrum A) (Q : PrimeSpectrum (p.asIdeal.Fiber B)) :
    Localization.AtPrime Q.asIdeal ≃ₐ[p.asIdeal.ResidueField]
      p.asIdeal.Fiber
        (Localization.AtPrime (Q.comap Algebra.TensorProduct.includeRight.toRingHom).asIdeal) := by
  let q : PrimeSpectrum B := Q.comap Algebra.TensorProduct.includeRight.toRingHom
  let Bq := Localization.AtPrime q.asIdeal
  let Sp := Localization (Algebra.algebraMapSubmonoid Bq p.asIdeal.primeCompl)
  have e₁ : Localization.AtPrime Q.asIdeal ≃ₐ[A]
      Bq ⧸ (p.asIdeal.map (algebraMap A B)).map (algebraMap B Bq) :=
    Ideal.Fiber.algEquivAux₂ p.asIdeal Q.asIdeal
  have hunits : ∀ x ∈ Algebra.algebraMapSubmonoid Bq p.asIdeal.primeCompl, IsUnit x := by
    rintro _ ⟨a, ha, rfl⟩
    have haq : algebraMap A B a ∈ q.asIdeal.primeCompl := by
      intro hmem
      have hmemQ : Algebra.TensorProduct.includeRight (algebraMap A B a) ∈ Q.asIdeal := hmem
      have hEq : Algebra.TensorProduct.includeRight (R := A) (A := p.asIdeal.ResidueField) (B := B)
          (algebraMap A B a) = algebraMap A (p.asIdeal.Fiber B) a := by
        exact Algebra.TensorProduct.includeRight.commutes a
      rw [hEq] at hmemQ
      have h0 : algebraMap A p.asIdeal.ResidueField a ≠ 0 := by
        intro hzero
        rw [Ideal.algebraMap_residueField_eq_zero] at hzero
        exact ha hzero
      have hunitQ : IsUnit (algebraMap A (p.asIdeal.Fiber B) a) := by
        rw [IsScalarTower.algebraMap_apply A p.asIdeal.ResidueField (p.asIdeal.Fiber B)]
        exact (IsUnit.mk0 _ h0).map _
      exact Q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem Q.asIdeal hmemQ hunitQ)
    rw [IsScalarTower.algebraMap_apply A B Bq]
    exact IsLocalization.map_units Bq ⟨algebraMap A B a, haq⟩
  let eBq : Sp ≃ₐ[Bq] Bq :=
    (IsLocalization.atUnits Bq (Algebra.algebraMapSubmonoid Bq p.asIdeal.primeCompl) hunits).symm
  let _ : Algebra Bq (p.asIdeal.Fiber Bq) := Algebra.TensorProduct.rightAlgebra
  let I_Sp : Ideal Sp := (p.asIdeal.map (algebraMap A Bq)).map (algebraMap Bq Sp)
  let I_Bq : Ideal Bq := p.asIdeal.map (algebraMap A Bq)
  let e₂ : p.asIdeal.Fiber Bq ≃ₐ[Bq] (Sp ⧸ I_Sp) :=
    Ideal.Fiber.algEquivAux₁ p.asIdeal
  let e₃ : (Sp ⧸ I_Sp) ≃ₐ[Bq] (Bq ⧸ I_Bq) :=
    Ideal.quotientEquivAlg I_Sp I_Bq eBq (by
      dsimp only [I_Sp, I_Bq]
      rw [Ideal.map_map]
      have hcomp : (eBq : Sp →+* Bq).comp (algebraMap Bq Sp) = RingHom.id Bq := by
        ext x
        exact eBq.commutes x
      change Ideal.map (algebraMap A Bq) p.asIdeal =
        Ideal.map ((eBq : Sp →+* Bq).comp (algebraMap Bq Sp)) (Ideal.map (algebraMap A Bq) p.asIdeal)
      rw [hcomp, Ideal.map_id])
  let e₄ : (Bq ⧸ (p.asIdeal.map (algebraMap A B)).map (algebraMap B Bq)) ≃ₐ[A] (Bq ⧸ I_Bq) :=
    Ideal.quotientEquivAlgOfEq A (by
      dsimp only [I_Bq]
      rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq A B Bq])
  have _ : IsScalarTower A Bq (p.asIdeal.Fiber Bq) := IsScalarTower.of_algebraMap_eq (fun a => by
    change algebraMap A (p.asIdeal.Fiber Bq) a =
      Algebra.TensorProduct.includeRight (algebraMap A Bq a)
    exact (Algebra.TensorProduct.includeRight.commutes a).symm)
  let eA : Localization.AtPrime Q.asIdeal ≃ₐ[A] p.asIdeal.Fiber Bq :=
    e₁.trans (e₄.trans ((e₂.trans e₃).symm.restrictScalars A))
  exact algEquivOfResidueField p.asIdeal eA

/-- Tensor product commutes with a finite product on the left, linearly over an outer ring `κ`. -/
private noncomputable def tensorPiLeftEquiv {κ B : Type*} [CommRing κ] [CommRing B]
    {ι : Type*} [Fintype ι] (M : ι → Type*) [∀ i, AddCommGroup (M i)]
    [∀ i, Module κ (M i)] [∀ i, Module B (M i)]
    [∀ i, SMulCommClass B κ (M i)] [∀ i, SMulCommClass κ B (M i)]
    (N : Type*) [AddCommGroup N] [Module B N] :
    TensorProduct B (∀ i, M i) N ≃ₗ[κ] ∀ i, TensorProduct B (M i) N :=
  let eB : TensorProduct B (∀ i, M i) N ≃ₗ[B] ∀ i, TensorProduct B (M i) N :=
    TensorProduct.piLeft (R := B) (M := M) (N := N)
  { toAddEquiv := eB.toAddEquiv
    map_smul' := by
      intro c x
      have hpi : ∀ (g : ∀ i, M i) (m : N) (i : ι),
          eB (TensorProduct.tmul B g m) i = TensorProduct.tmul B (g i) m := fun g m i => by
        simp [eB, TensorProduct.piLeft]
      refine TensorProduct.induction_on x ?_ ?_ ?_
      · change eB (c • (0 : TensorProduct B (∀ i, M i) N)) = c • eB 0
        rw [smul_zero, map_zero, smul_zero]
      · intro f n
        ext i
        change eB (c • TensorProduct.tmul B f n) i = c • (eB (TensorProduct.tmul B f n) i)
        rw [TensorProduct.smul_tmul', hpi, hpi]
        exact (TensorProduct.smul_tmul' c (f i) n).symm
      · intro x y hx hy
        change eB (c • (x + y)) = c • eB (x + y)
        rw [smul_add, map_add, map_add, smul_add]
        exact congrArg₂ (· + ·) hx hy }

/-- Direct `κ`-linear equivalence `TensorProduct B (TensorProduct A κ B) C ≃ₗ[κ] TensorProduct A κ C`. -/
private noncomputable def fiberCancelEquiv {A B C κ : Type*} [CommRing A] [CommRing B] [CommRing κ]
    [Algebra A B] [Algebra A κ]
    [AddCommGroup C] [Module A C] [Module B C] [IsScalarTower A B C] :
    let _ : Algebra B (TensorProduct A κ B) := Algebra.TensorProduct.rightAlgebra
    TensorProduct B (TensorProduct A κ B) C ≃ₗ[κ] TensorProduct A κ C := by
  let _ : Algebra B (TensorProduct A κ B) := Algebra.TensorProduct.rightAlgebra
  let R := TensorProduct A κ B
  have _ : SMulCommClass κ B R := by
    refine ⟨fun c b x => ?_⟩
    rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
    ring
  have _ : SMulCommClass B κ R := SMulCommClass.symm κ B R
  -- Forward `B`-linear map `(k ⊗ₜ b) ⊗ₜ c ↦ k ⊗ₜ (b • c)`.
  let fwdMid : R →ₗ[A] (C →ₗ[A] TensorProduct A κ C) :=
    TensorProduct.lift
      { toFun := fun k =>
          { toFun := fun b =>
              { toFun := fun c => TensorProduct.tmul A k (b • c)
                map_add' := fun c₁ c₂ => by rw [smul_add, TensorProduct.tmul_add]
                map_smul' := fun a c => by
                  rw [RingHom.id_apply, smul_comm, TensorProduct.tmul_smul] }
            map_add' := fun b₁ b₂ => by
              apply LinearMap.ext; intro c
              change TensorProduct.tmul A k ((b₁ + b₂) • c) =
                TensorProduct.tmul A k (b₁ • c) + TensorProduct.tmul A k (b₂ • c)
              rw [add_smul, TensorProduct.tmul_add]
            map_smul' := fun a b => by
              apply LinearMap.ext; intro c
              change TensorProduct.tmul A k ((a • b) • c) = a • TensorProduct.tmul A k (b • c)
              rw [smul_assoc, TensorProduct.tmul_smul] }
        map_add' := fun k₁ k₂ => by
          apply LinearMap.ext; intro b; apply LinearMap.ext; intro c
          change TensorProduct.tmul A (k₁ + k₂) (b • c) =
            TensorProduct.tmul A k₁ (b • c) + TensorProduct.tmul A k₂ (b • c)
          rw [TensorProduct.add_tmul]
        map_smul' := fun a k => by
          apply LinearMap.ext; intro b; apply LinearMap.ext; intro c
          change TensorProduct.tmul A (a • k) (b • c) = a • TensorProduct.tmul A k (b • c)
          rw [TensorProduct.smul_tmul'] }
  let fwdB : TensorProduct B R C →+ TensorProduct A κ C :=
    TensorProduct.liftAddHom
      { toFun := fun r => (fwdMid r).toAddMonoidHom
        map_zero' := by ext c; simp
        map_add' := fun r₁ r₂ => by ext c; exact DFunLike.congr_fun (map_add fwdMid r₁ r₂) c }
      (fun b r c => by
        refine TensorProduct.induction_on r ?_ ?_ ?_
        · simp
        · intro k b'
          change fwdMid (b • TensorProduct.tmul A k b') c = fwdMid (TensorProduct.tmul A k b') (b • c)
          have hsm : b • TensorProduct.tmul A k b' = TensorProduct.tmul A k (b * b') := by
            rw [Algebra.smul_def]
            change TensorProduct.tmul A (1 : κ) b * TensorProduct.tmul A k b' = _
            rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
          rw [hsm]
          change TensorProduct.tmul A k ((b * b') • c) = TensorProduct.tmul A k (b' • (b • c))
          rw [mul_comm, mul_smul]
        · intro r₁ r₂ h₁ h₂
          change fwdMid (b • (r₁ + r₂)) c = fwdMid (r₁ + r₂) (b • c)
          rw [smul_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply]
          exact congrArg₂ (· + ·) h₁ h₂)
  let fwd : TensorProduct B R C →ₗ[κ] TensorProduct A κ C :=
    { toFun := fwdB
      map_add' := fwdB.map_add
      map_smul' := by
        intro a t
        refine TensorProduct.induction_on t ?_ ?_ ?_
        · change fwdB (a • 0) = a • fwdB 0
          rw [smul_zero, map_zero, smul_zero]
        · intro r c
          change fwdB (a • TensorProduct.tmul B r c) = a • fwdB (TensorProduct.tmul B r c)
          rw [TensorProduct.smul_tmul']
          change fwdMid (a • r) c = a • fwdMid r c
          refine TensorProduct.induction_on r ?_ ?_ ?_
          · simp
          · intro k b
            rw [TensorProduct.smul_tmul']
            change TensorProduct.tmul A (a * k) (b • c) = a • TensorProduct.tmul A k (b • c)
            exact (TensorProduct.smul_tmul' a k (b • c)).symm
          · intro r₁ r₂ h₁ h₂
            simp [smul_add, map_add, h₁, h₂]
        · intro t₁ t₂ h₁ h₂
          change fwdB (a • (t₁ + t₂)) = a • fwdB (t₁ + t₂)
          rw [smul_add, map_add, map_add, smul_add]
          exact congrArg₂ (· + ·) h₁ h₂ }
  -- Backward `κ`-linear map `k ⊗ₜ c ↦ (k ⊗ₜ 1) ⊗ₜ c`.
  have _ : SMulCommClass A B R := by
    refine ⟨fun a b x => ?_⟩
    rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
    ring
  have _ : SMulCommClass B A R := SMulCommClass.symm A B R
  let bwdA : TensorProduct A κ C →ₗ[A] TensorProduct B R C :=
    TensorProduct.lift
      { toFun := fun k =>
          { toFun := fun c => TensorProduct.tmul B (TensorProduct.tmul A k (1 : B)) c
            map_add' := fun c₁ c₂ => TensorProduct.tmul_add _ _ _
            map_smul' := fun a c => by
              rw [RingHom.id_apply, ← algebraMap_smul B a c, ← TensorProduct.smul_tmul]
              have hsm : (algebraMap A B a) • TensorProduct.tmul A k (1 : B) =
                  a • TensorProduct.tmul A k (1 : B) := by
                rw [Algebra.smul_def]
                change TensorProduct.tmul A (1 : κ) (algebraMap A B a) * TensorProduct.tmul A k (1 : B) = _
                rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
                  ← mul_one (algebraMap A B a), ← Algebra.smul_def, TensorProduct.tmul_smul]
              rw [hsm, ← TensorProduct.smul_tmul'] }
        map_add' := fun k₁ k₂ => by
          apply LinearMap.ext; intro c
          change TensorProduct.tmul B (TensorProduct.tmul A (k₁ + k₂) (1 : B)) c =
            TensorProduct.tmul B (TensorProduct.tmul A k₁ (1 : B)) c +
            TensorProduct.tmul B (TensorProduct.tmul A k₂ (1 : B)) c
          rw [TensorProduct.add_tmul, TensorProduct.add_tmul]
        map_smul' := fun a k => by
          apply LinearMap.ext; intro c
          change TensorProduct.tmul B (TensorProduct.tmul A (a • k) (1 : B)) c =
            a • TensorProduct.tmul B (TensorProduct.tmul A k (1 : B)) c
          rw [TensorProduct.smul_tmul' a (TensorProduct.tmul A k (1 : B)) c,
            TensorProduct.smul_tmul' a k (1 : B)] }
  let bwd : TensorProduct A κ C →ₗ[κ] TensorProduct B R C :=
    { toFun := bwdA
      map_add' := bwdA.map_add
      map_smul' := by
        intro a t
        refine TensorProduct.induction_on t ?_ ?_ ?_
        · change bwdA (a • 0) = a • bwdA 0
          rw [smul_zero, map_zero, smul_zero]
        · intro k c
          change bwdA (a • TensorProduct.tmul A k c) = a • bwdA (TensorProduct.tmul A k c)
          rw [TensorProduct.smul_tmul']
          change TensorProduct.tmul B (TensorProduct.tmul A (a * k) (1 : B)) c =
            a • TensorProduct.tmul B (TensorProduct.tmul A k (1 : B)) c
          rw [TensorProduct.smul_tmul' a (TensorProduct.tmul A k (1 : B)) c,
            TensorProduct.smul_tmul' a k (1 : B)]
          rfl
        · intro t₁ t₂ h₁ h₂
          change bwdA (a • (t₁ + t₂)) = a • bwdA (t₁ + t₂)
          rw [smul_add, map_add, map_add, smul_add]
          exact congrArg₂ (· + ·) h₁ h₂ }
  have hlr : fwd.comp bwd = LinearMap.id := by
    apply LinearMap.ext; intro t
    refine TensorProduct.induction_on t ?_ ?_ ?_
    · simp
    · intro k c
      change TensorProduct.tmul A k ((1 : B) • c) = TensorProduct.tmul A k c
      rw [one_smul]
    · intro t₁ t₂ h₁ h₂
      simp [map_add, h₁, h₂]
  have hrl : bwd.comp fwd = LinearMap.id := by
    apply LinearMap.ext; intro t
    refine TensorProduct.induction_on t ?_ ?_ ?_
    · simp
    · intro r c
      change bwd (fwdMid r c) = TensorProduct.tmul B r c
      refine TensorProduct.induction_on r ?_ ?_ ?_
      · simp
      · intro k b
        change TensorProduct.tmul B (TensorProduct.tmul A k (1 : B)) (b • c) =
          TensorProduct.tmul B (TensorProduct.tmul A k b) c
        rw [← TensorProduct.smul_tmul]
        congr 1
        rw [Algebra.smul_def]
        change TensorProduct.tmul A (1 : κ) b * TensorProduct.tmul A k 1 = TensorProduct.tmul A k b
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
      · intro r₁ r₂ h₁ h₂
        simp [map_add, TensorProduct.add_tmul, h₁, h₂]
    · intro t₁ t₂ h₁ h₂
      simp [map_add, h₁, h₂]
  exact LinearEquiv.ofLinearMap fwd bwd hlr hrl

set_option maxHeartbeats 800000 in
/-- Local rank calculation on each Artinian factor `Localization.AtPrime Q.asIdeal`:
returns both `Module.Finite κ` and the exact finrank product. -/
private theorem fiberFactor_finrank {A B C : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Module.Finite A B] [AddCommGroup C] [Module A C] [Module B C] [IsScalarTower A B C]
    [Module.Finite B C] [Module.Projective B C]
    (p : PrimeSpectrum A) (Q : PrimeSpectrum (p.asIdeal.Fiber B)) :
    let _ : Algebra B (p.asIdeal.Fiber B) := Algebra.TensorProduct.rightAlgebra
    Module.Finite p.asIdeal.ResidueField (TensorProduct B (Localization.AtPrime Q.asIdeal) C) ∧
    Module.finrank p.asIdeal.ResidueField (TensorProduct B (Localization.AtPrime Q.asIdeal) C) =
      Module.rankAtStalk (R := B) C (Q.comap Algebra.TensorProduct.includeRight.toRingHom) *
        Module.finrank p.asIdeal.ResidueField (Localization.AtPrime Q.asIdeal) := by
  dsimp only
  let _ : Algebra B (p.asIdeal.Fiber B) := Algebra.TensorProduct.rightAlgebra
  let κ := p.asIdeal.ResidueField
  let R := p.asIdeal.Fiber B
  have _ : Module.Finite κ R := inferInstance
  have _ : IsArtinianRing R := IsArtinianRing.of_finite κ R
  let q : PrimeSpectrum B := Q.comap Algebra.TensorProduct.includeRight.toRingHom
  let Bq := Localization.AtPrime q.asIdeal
  let RQ := Localization.AtPrime Q.asIdeal
  have _ : SMulCommClass κ B RQ := by
    refine ⟨fun c b x => ?_⟩
    rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
    ring
  have _ : SMulCommClass B κ RQ := SMulCommClass.symm κ B RQ
  have hq_units : ∀ s : q.asIdeal.primeCompl, IsUnit (algebraMap B RQ (s : B)) := by
    intro s
    have hsQ : algebraMap B R (s : B) ∈ Q.asIdeal.primeCompl := s.2
    rw [IsScalarTower.algebraMap_apply B R RQ]
    exact IsLocalization.map_units RQ ⟨algebraMap B R (s : B), hsQ⟩
  let _ : Algebra Bq RQ := (IsLocalization.lift hq_units).toAlgebra
  have _ : IsScalarTower B Bq RQ := IsScalarTower.of_algebraMap_eq (fun b => by
    change algebraMap B RQ b = IsLocalization.lift hq_units (algebraMap B Bq b)
    rw [IsLocalization.lift_eq])
  have _ : SMulCommClass κ Bq RQ := by
    refine ⟨fun c b x => ?_⟩
    rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
    ring
  have _ : SMulCommClass Bq κ RQ := SMulCommClass.symm κ Bq RQ
  let Cq := LocalizedModule q.asIdeal.primeCompl C
  have _ : Module.Finite Bq Cq := inferInstance
  have _ : Module.Flat Bq Cq := inferInstance
  have _ : Module.Free Bq Cq := Module.free_of_flat_of_isLocalRing
  let r : ℕ := Module.rankAtStalk (R := B) C q
  have hr : Module.finrank Bq Cq = r := rfl
  let eCqFree : Cq ≃ₗ[Bq] (Fin r → Bq) :=
    ((Module.Free.chooseBasis Bq Cq).repr.trans
      (Finsupp.linearEquivFunOnFinite Bq Bq _)).trans
      (LinearEquiv.funCongrLeft Bq Bq
        (Fintype.equivFinOfCardEq (by
          rw [← Module.finrank_eq_card_chooseBasisIndex (R := Bq) (M := Cq), hr])).symm)
  let eLocC : TensorProduct B Bq C ≃ₗ[Bq] Cq :=
    (IsLocalizedModule.isBaseChange q.asIdeal.primeCompl Bq
      (LocalizedModule.mkLinearMap q.asIdeal.primeCompl C)).equiv
  let e1 : TensorProduct Bq RQ (TensorProduct B Bq C) ≃ₗ[Bq] TensorProduct B RQ C :=
    TensorProduct.AlgebraTensorModule.cancelBaseChange B Bq Bq RQ C
  let e2 : TensorProduct Bq RQ (TensorProduct B Bq C) ≃ₗ[Bq] TensorProduct Bq RQ (Fin r → Bq) :=
    TensorProduct.congr (LinearEquiv.refl Bq RQ) (eLocC.trans eCqFree)
  let e3 : TensorProduct Bq RQ (Fin r → Bq) ≃ₗ[Bq] (Fin r → TensorProduct Bq RQ Bq) :=
    TensorProduct.piRight Bq Bq RQ (fun _ : Fin r => Bq)
  let e4 : (Fin r → TensorProduct Bq RQ Bq) ≃ₗ[Bq] (Fin r → RQ) :=
    LinearEquiv.piCongrRight fun _ => TensorProduct.rid Bq RQ
  let eAllBq : TensorProduct B RQ C ≃ₗ[Bq] (Fin r → RQ) :=
    e1.symm.trans (e2.trans (e3.trans e4))
  -- Upgrade `eAllBq` to `κ`-linear by checking `κ`-linearity on pure tensors.
  let eAllκ : TensorProduct B RQ C ≃ₗ[κ] (Fin r → RQ) :=
    { toAddEquiv := eAllBq.toAddEquiv
      map_smul' := by
        intro c t
        refine TensorProduct.induction_on t ?_ ?_ ?_
        · change eAllBq (c • 0) = c • eAllBq 0
          rw [smul_zero, eAllBq.map_zero, smul_zero]
        · intro x y
          change eAllBq (c • TensorProduct.tmul B x y) = c • eAllBq (TensorProduct.tmul B x y)
          rw [TensorProduct.smul_tmul']
          have heval : ∀ z : RQ, eAllBq (TensorProduct.tmul B z y) =
              fun i => (eCqFree (eLocC (TensorProduct.tmul B (1 : Bq) y)) i) • z := by
            intro z
            ext i
            have h1 : e1.symm (TensorProduct.tmul B z y) =
                TensorProduct.tmul Bq z (TensorProduct.tmul B (1 : Bq) y) := by
              apply e1.injective
              rw [e1.apply_symm_apply]
              change TensorProduct.tmul B z y = TensorProduct.tmul B ((1 : Bq) • z) y
              rw [one_smul]
            simp only [eAllBq, LinearEquiv.trans_apply, h1]
            change (TensorProduct.rid Bq RQ)
              (TensorProduct.tmul Bq z (eCqFree (eLocC (TensorProduct.tmul B (1 : Bq) y)) i)) = _
            rw [TensorProduct.rid_tmul]
          rw [heval (c • x), heval x]
          ext i
          exact smul_comm _ c x
        · intro t₁ t₂ h₁ h₂
          change eAllBq (c • (t₁ + t₂)) = c • eAllBq (t₁ + t₂)
          rw [smul_add, eAllBq.map_add, eAllBq.map_add, smul_add]
          exact congrArg₂ (· + ·) h₁ h₂ }
  have _ : Module.Finite κ RQ :=
    Module.Finite.of_surjective
      (IsScalarTower.toAlgHom κ R RQ).toLinearMap
      (IsArtinianRing.localization_surjective Q.asIdeal.primeCompl _)
  obtain ⟨eFin⟩ : Nonempty (TensorProduct B RQ C ≃ₗ[κ] (Fin r → RQ)) := ⟨eAllκ⟩
  refine ⟨Module.Finite.equiv eFin.symm, ?_⟩
  rw [eFin.finrank_eq, Module.finrank_pi_fintype κ]
  simp [r]
  rfl

set_option maxHeartbeats 800000 in
private theorem part2_main :
    ∀ (A B C : Type*) [CommRing A] [CommRing B] [Algebra A B]
      [Module.Finite A B] [Module.Projective A B]
      [AddCommGroup C] [Module A C] [Module B C] [IsScalarTower A B C]
      [Module.Finite B C] [Module.Projective B C],
      Module.Finite A C ∧ Module.Projective A C ∧
      IsLocallyConstant (Module.rankAtStalk (R := A) B) ∧
      IsLocallyConstant (Module.rankAtStalk (R := B) C) ∧
      IsLocallyConstant (Module.rankAtStalk (R := A) C) ∧
      ∀ p : PrimeSpectrum A,
        ∃ S : Finset (PrimeSpectrum B),
          (S : Set (PrimeSpectrum B)) = PrimeSpectrum.comap (algebraMap A B) ⁻¹' {p} ∧
          Module.rankAtStalk (R := A) B p =
            ∑ q ∈ S, Module.finrank p.asIdeal.ResidueField
              (p.asIdeal.Fiber (Localization.AtPrime q.asIdeal)) ∧
          Module.rankAtStalk (R := A) C p =
            ∑ q ∈ S, Module.rankAtStalk (R := B) C q *
              Module.finrank p.asIdeal.ResidueField
                (p.asIdeal.Fiber (Localization.AtPrime q.asIdeal)) ∧
          ∀ r : ℕ, (∀ q ∈ S, Module.rankAtStalk (R := B) C q = r) →
            Module.rankAtStalk (R := A) C p = r * Module.rankAtStalk (R := A) B p := by
  intro A B C _ _ _ _ _ _ _ _ _ _ _
  have hfinAC : Module.Finite A C := Module.Finite.trans B C
  have hprojAC : Module.Projective A C := by
    obtain ⟨n, qC, hqC⟩ := Module.Finite.exists_fin' B C
    obtain ⟨sC, hsC⟩ := Module.projective_lifting_property qC LinearMap.id hqC
    obtain ⟨m, qB, hqB⟩ := Module.Finite.exists_fin' A B
    obtain ⟨sB, hsB⟩ := Module.projective_lifting_property qB LinearMap.id hqB
    let qAB : (Fin n → Fin m → A) →ₗ[A] (Fin n → B) :=
      LinearMap.pi fun i => qB.comp (LinearMap.proj i)
    let sAB : (Fin n → B) →ₗ[A] (Fin n → Fin m → A) :=
      LinearMap.pi fun i => sB.comp (LinearMap.proj i)
    exact Module.Projective.of_split (sAB.comp (sC.restrictScalars A))
      ((qC.restrictScalars A).comp qAB) (by
        ext x
        simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearMap.id_apply]
        have h1 : qAB (sAB (sC x)) = sC x := by
          ext i
          exact DFunLike.congr_fun hsB (sC x i)
        rw [h1]
        exact DFunLike.congr_fun hsC x)
  have _ : Module.FinitePresentation A B := Module.finitePresentation_of_projective A B
  have _ : Module.FinitePresentation B C := Module.finitePresentation_of_projective B C
  have _ : Module.FinitePresentation A C := Module.finitePresentation_of_projective A C
  refine ⟨hfinAC, hprojAC, Module.isLocallyConstant_rankAtStalk,
    Module.isLocallyConstant_rankAtStalk, Module.isLocallyConstant_rankAtStalk, ?_⟩
  intro p
  let κ := p.asIdeal.ResidueField
  let R := p.asIdeal.Fiber B
  have _ : Module.Finite κ R := inferInstance
  have _ : IsArtinianRing R := IsArtinianRing.of_finite κ R
  have _ : Finite (PrimeSpectrum R) := by
    let maxEquivPrime : MaximalSpectrum R ≃ PrimeSpectrum R :=
      { toFun := fun I => ⟨I.asIdeal, I.isMaximal.isPrime⟩
        invFun := fun Q => ⟨Q.asIdeal, (IsArtinianRing.isPrime_iff_isMaximal (p := Q.asIdeal)).mp Q.isPrime⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Finite.of_equiv (MaximalSpectrum R) maxEquivPrime
  let _ : Fintype (PrimeSpectrum R) := Fintype.ofFinite (PrimeSpectrum R)
  let eFiber : PrimeSpectrum.comap (algebraMap A B) ⁻¹' {p} ≃ PrimeSpectrum R :=
    PrimeSpectrum.preimageEquivFiber A B p
  have hSfin : (PrimeSpectrum.comap (algebraMap A B) ⁻¹' {p}).Finite :=
    Set.finite_coe_iff.mp (Finite.of_equiv (PrimeSpectrum R) eFiber.symm)
  let _ : Fintype (PrimeSpectrum.comap (algebraMap A B) ⁻¹' {p}) :=
    Fintype.ofEquiv (PrimeSpectrum R) eFiber.symm
  let S : Finset (PrimeSpectrum B) := hSfin.toFinset
  have hScoe : (S : Set (PrimeSpectrum B)) = PrimeSpectrum.comap (algebraMap A B) ⁻¹' {p} :=
    hSfin.coe_toFinset
  let eArt : R ≃ₐ[R] ∀ Q : PrimeSpectrum R, Localization.AtPrime Q.asIdeal :=
    artinianEquivPiLocalization R
  let eArtκ : R ≃ₐ[κ] ∀ Q : PrimeSpectrum R, Localization.AtPrime Q.asIdeal :=
    eArt.restrictScalars κ
  have hloc_dim : ∀ Q : PrimeSpectrum R,
      Module.finrank κ (Localization.AtPrime Q.asIdeal) =
        Module.finrank κ (p.asIdeal.Fiber
          (Localization.AtPrime (Q.comap Algebra.TensorProduct.includeRight.toRingHom).asIdeal)) := by
    intro Q
    exact (fiberLocEquiv p Q).toLinearEquiv.finrank_eq
  have hreindex : ∀ (g : PrimeSpectrum B → ℕ),
      ∑ Q : PrimeSpectrum R, g (Q.comap Algebra.TensorProduct.includeRight.toRingHom) =
        ∑ q ∈ S, g q := by
    intro g
    let eS : (PrimeSpectrum.comap (algebraMap A B) ⁻¹' {p}) ≃ { x // x ∈ S } :=
      { toFun := fun q => ⟨q.1, hSfin.mem_toFinset.mpr q.2⟩
        invFun := fun q => ⟨q.1, hSfin.mem_toFinset.mp q.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    calc ∑ Q : PrimeSpectrum R, g (Q.comap Algebra.TensorProduct.includeRight.toRingHom)
        = ∑ Q : PrimeSpectrum R, g (eFiber.symm Q).1 := rfl
      _ = ∑ q : PrimeSpectrum.comap (algebraMap A B) ⁻¹' {p}, g q.1 :=
          Equiv.sum_comp eFiber.symm (fun q => g q.1)
      _ = ∑ q ∈ S, g q := by
          rw [← Finset.sum_attach S g]
          exact Fintype.sum_equiv eS (fun q => g q.1) (fun q => g q.1) (fun _ => rfl)
  have hrankB : Module.rankAtStalk (R := A) B p =
      ∑ q ∈ S, Module.finrank κ (p.asIdeal.Fiber (Localization.AtPrime q.asIdeal)) := by
    rw [Module.rankAtStalk_eq]
    have h1 : Module.finrank κ R =
        ∑ Q : PrimeSpectrum R, Module.finrank κ (Localization.AtPrime Q.asIdeal) := by
      rw [eArtκ.toLinearEquiv.finrank_eq]
      have _ : ∀ Q : PrimeSpectrum R, Module.Finite κ (Localization.AtPrime Q.asIdeal) := by
        intro Q
        exact Module.Finite.of_surjective
          (IsScalarTower.toAlgHom κ R (Localization.AtPrime Q.asIdeal)).toLinearMap
          (IsArtinianRing.localization_surjective Q.asIdeal.primeCompl _)
      exact Module.finrank_pi_fintype κ
    rw [h1]
    simp_rw [hloc_dim]
    exact hreindex (fun q => Module.finrank κ (p.asIdeal.Fiber (Localization.AtPrime q.asIdeal)))
  let _ : Algebra B R := Algebra.TensorProduct.rightAlgebra
  have _ : IsScalarTower A B R := IsScalarTower.of_algebraMap_eq (fun a => by
    change algebraMap A R a = Algebra.TensorProduct.includeRight (algebraMap A B a)
    exact (Algebra.TensorProduct.includeRight.commutes a).symm)
  have _ : SMulCommClass κ B R := by
    refine ⟨fun c b x => ?_⟩
    rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
    ring
  have _ : SMulCommClass B κ R := SMulCommClass.symm κ B R
  have _ : ∀ Q : PrimeSpectrum R, SMulCommClass κ B (Localization.AtPrime Q.asIdeal) := by
    intro Q
    refine ⟨fun c b x => ?_⟩
    rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
    ring
  have _ : ∀ Q : PrimeSpectrum R, SMulCommClass B κ (Localization.AtPrime Q.asIdeal) :=
    fun Q => SMulCommClass.symm κ B (Localization.AtPrime Q.asIdeal)
  let eCancel : TensorProduct B R C ≃ₗ[κ] p.asIdeal.Fiber C :=
    fiberCancelEquiv
  let eArtB : R ≃ₐ[B] ∀ Q : PrimeSpectrum R, Localization.AtPrime Q.asIdeal :=
    eArt.restrictScalars B
  let eTensorArt : TensorProduct B R C ≃ₗ[κ]
      TensorProduct B (∀ Q : PrimeSpectrum R, Localization.AtPrime Q.asIdeal) C :=
    { toAddEquiv := (TensorProduct.congr eArtB.toLinearEquiv (LinearEquiv.refl B C)).toAddEquiv
      map_smul' := by
        intro c t
        refine TensorProduct.induction_on t ?_ ?_ ?_
        · change TensorProduct.congr eArtB.toLinearEquiv (LinearEquiv.refl B C) (c • 0) =
            c • TensorProduct.congr eArtB.toLinearEquiv (LinearEquiv.refl B C) 0
          rw [smul_zero, map_zero, smul_zero]
        · intro r x
          change TensorProduct.congr eArtB.toLinearEquiv (LinearEquiv.refl B C)
              (c • TensorProduct.tmul B r x) =
            c • TensorProduct.congr eArtB.toLinearEquiv (LinearEquiv.refl B C)
              (TensorProduct.tmul B r x)
          rw [TensorProduct.smul_tmul', TensorProduct.congr_tmul, TensorProduct.congr_tmul,
            TensorProduct.smul_tmul']
          congr 1
          exact eArtκ.toLinearEquiv.map_smul c r
        · intro t₁ t₂ h₁ h₂
          change TensorProduct.congr eArtB.toLinearEquiv (LinearEquiv.refl B C) (c • (t₁ + t₂)) =
            c • TensorProduct.congr eArtB.toLinearEquiv (LinearEquiv.refl B C) (t₁ + t₂)
          rw [smul_add, map_add, map_add, smul_add]
          exact congrArg₂ (· + ·) h₁ h₂ }
  let ePi : TensorProduct B (∀ Q : PrimeSpectrum R, Localization.AtPrime Q.asIdeal) C ≃ₗ[κ]
      ∀ Q : PrimeSpectrum R, TensorProduct B (Localization.AtPrime Q.asIdeal) C :=
    tensorPiLeftEquiv (fun Q : PrimeSpectrum R => Localization.AtPrime Q.asIdeal) C
  have _ : ∀ Q : PrimeSpectrum R,
      Module.Finite κ (TensorProduct B (Localization.AtPrime Q.asIdeal) C) :=
    fun Q => (fiberFactor_finrank (C := C) p Q).1
  have _ : ∀ Q : PrimeSpectrum R,
      Module.Free κ (TensorProduct B (Localization.AtPrime Q.asIdeal) C) :=
    fun Q => Module.Free.of_divisionRing κ (TensorProduct B (Localization.AtPrime Q.asIdeal) C)
  have hrankC : Module.rankAtStalk (R := A) C p =
      ∑ q ∈ S, Module.rankAtStalk (R := B) C q *
        Module.finrank κ (p.asIdeal.Fiber (Localization.AtPrime q.asIdeal)) := by
    rw [Module.rankAtStalk_eq]
    obtain ⟨eMain⟩ : Nonempty (p.asIdeal.Fiber C ≃ₗ[κ]
        ∀ Q : PrimeSpectrum R, TensorProduct B (Localization.AtPrime Q.asIdeal) C) :=
      ⟨eCancel.symm.trans (eTensorArt.trans ePi)⟩
    rw [eMain.finrank_eq, Module.finrank_pi_fintype κ]
    have hfac : ∀ Q : PrimeSpectrum R,
        Module.finrank κ (TensorProduct B (Localization.AtPrime Q.asIdeal) C) =
          Module.rankAtStalk (R := B) C (Q.comap Algebra.TensorProduct.includeRight.toRingHom) *
            Module.finrank κ (Localization.AtPrime Q.asIdeal) :=
      fun Q => (fiberFactor_finrank (C := C) p Q).2
    simp_rw [hfac, hloc_dim]
    exact hreindex (fun q =>
      Module.rankAtStalk (R := B) C q *
        Module.finrank κ (p.asIdeal.Fiber (Localization.AtPrime q.asIdeal)))
  refine ⟨S, hScoe, hrankB, hrankC, ?_⟩
  intro r hr
  rw [hrankC, hrankB, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [hr q hq]

/-! ### Part (2), counterexample: refuting the naive product guess -/

private theorem part2_counterexample :
    ∃ (A B C : Type) (_ : CommRing A) (_ : CommRing B) (_ : CommRing C)
      (_ : Algebra A B) (_ : Algebra B C) (_ : Algebra A C) (_ : IsScalarTower A B C)
      (_ : Module.Finite A B) (_ : Module.Projective A B)
      (_ : Module.Finite B C) (_ : Module.Projective B C),
      Nonempty (PrimeSpectrum B) ∧
      (∃ q₁ q₂ : PrimeSpectrum B,
        Module.rankAtStalk (R := B) C q₁ ≠ Module.rankAtStalk (R := B) C q₂) ∧
      ∀ q : PrimeSpectrum B,
        Module.rankAtStalk (R := A) C (PrimeSpectrum.comap (algebraMap A B) q) ≠
          Module.rankAtStalk (R := A) B (PrimeSpectrum.comap (algebraMap A B) q) *
            Module.rankAtStalk (R := B) C q := by
  let algBC : Algebra (ℚ × ℚ) (ℚ × (ℚ × ℚ)) :=
    RingHom.toAlgebra
      { toFun := fun b => (b.1, (b.2, b.2))
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
  let _ : Algebra (ℚ × ℚ) (ℚ × (ℚ × ℚ)) := algBC
  have htower : IsScalarTower ℚ (ℚ × ℚ) (ℚ × (ℚ × ℚ)) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let surj : ((ℚ × ℚ) × (ℚ × ℚ)) →ₗ[ℚ × ℚ] (ℚ × (ℚ × ℚ)) :=
    { toFun := fun p => (p.1.1, (p.1.2, p.2.2))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let sect : (ℚ × (ℚ × ℚ)) →ₗ[ℚ × ℚ] ((ℚ × ℚ) × (ℚ × ℚ)) :=
    { toFun := fun c => ((c.1, c.2.1), (0, c.2.2))
      map_add' := fun _ _ => by ext <;> simp
      map_smul' := fun b c => by
        change ((b.1 * c.1, b.2 * c.2.1), ((0 : ℚ), b.2 * c.2.2)) =
          ((b.1 * c.1, b.2 * c.2.1), (b.1 * 0, b.2 * c.2.2))
        simp }
  have hsplit : surj.comp sect = LinearMap.id := by
    ext c <;> rfl
  have hfinBC : Module.Finite (ℚ × ℚ) (ℚ × (ℚ × ℚ)) :=
    Module.Finite.of_surjective surj (Function.RightInverse.surjective (DFunLike.congr_fun hsplit))
  have hprojBC : Module.Projective (ℚ × ℚ) (ℚ × (ℚ × ℚ)) :=
    Module.Projective.of_split sect surj hsplit
  refine ⟨ℚ, ℚ × ℚ, ℚ × (ℚ × ℚ), inferInstance, inferInstance, inferInstance,
    inferInstance, algBC, inferInstance, htower, inferInstance, inferInstance,
    hfinBC, hprojBC, ?_⟩
  let q₁ : PrimeSpectrum (ℚ × ℚ) := ⟨RingHom.ker (RingHom.fst ℚ ℚ), RingHom.ker_isPrime _⟩
  let q₂ : PrimeSpectrum (ℚ × ℚ) := ⟨RingHom.ker (RingHom.snd ℚ ℚ), RingHom.ker_isPrime _⟩
  have hrankQ : ∀ (M : Type) [AddCommGroup M] [Module ℚ M] [Module.Finite ℚ M]
      (p : PrimeSpectrum ℚ), Module.rankAtStalk (R := ℚ) M p = Module.finrank ℚ M := by
    intro M _ _ _ p
    rw [Module.rankAtStalk_eq]
    exact Module.finrank_baseChange
  have hsmul : ∀ (b : ℚ × ℚ) (c : ℚ × (ℚ × ℚ)),
      b • c = (b.1 * c.1, (b.2 * c.2.1, b.2 * c.2.2)) := fun _ _ => rfl
  have hq₁_rank : Module.rankAtStalk (R := ℚ × ℚ) (ℚ × (ℚ × ℚ)) q₁ = 1 := by
    have _ : q₁.asIdeal.IsPrime := q₁.isPrime
    rw [Module.rankAtStalk_eq]
    let κ₁ := q₁.asIdeal.ResidueField
    let _ : Algebra ℚ κ₁ := Algebra.compHom κ₁ (algebraMap ℚ (ℚ × ℚ))
    have _ : IsScalarTower ℚ (ℚ × ℚ) κ₁ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have h01 : algebraMap (ℚ × ℚ) κ₁ (0, 1) = 0 := by
      rw [Ideal.algebraMap_residueField_eq_zero]
      rfl
    have h10 : algebraMap (ℚ × ℚ) κ₁ (1, 0) = 1 := by
      have : (1, 0) + (0, 1) = (1 : ℚ × ℚ) := by ext <;> simp
      have hsum := congrArg (algebraMap (ℚ × ℚ) κ₁) this
      rw [map_add, map_one, h01, add_zero] at hsum
      exact hsum
    have hmap_b : ∀ b : ℚ × ℚ, algebraMap (ℚ × ℚ) κ₁ b = algebraMap ℚ κ₁ b.1 := by
      intro b
      have hsplitb : b = algebraMap ℚ (ℚ × ℚ) b.1 * (1, 0) + algebraMap ℚ (ℚ × ℚ) b.2 * (0, 1) := by
        ext <;> simp
      conv_lhs => rw [hsplitb]
      rw [map_add, map_mul, map_mul, h10, h01, mul_one, mul_zero, add_zero,
        ← IsScalarTower.algebraMap_apply ℚ (ℚ × ℚ) κ₁]
    let fwdB : q₁.asIdeal.Fiber (ℚ × (ℚ × ℚ)) →ₗ[ℚ × ℚ] κ₁ :=
      TensorProduct.lift
        { toFun := fun k =>
            { toFun := fun c => algebraMap ℚ κ₁ c.1 * k
              map_add' := fun c₁ c₂ => by
                change algebraMap ℚ κ₁ (c₁.1 + c₂.1) * k =
                  algebraMap ℚ κ₁ c₁.1 * k + algebraMap ℚ κ₁ c₂.1 * k
                rw [map_add, add_mul]
              map_smul' := fun b c => by
                rw [hsmul, RingHom.id_apply, Algebra.smul_def, hmap_b b]
                change algebraMap ℚ κ₁ (b.1 * c.1) * k =
                  algebraMap ℚ κ₁ b.1 * (algebraMap ℚ κ₁ c.1 * k)
                rw [map_mul, mul_assoc] }
          map_add' := fun k₁ k₂ => by
            apply LinearMap.ext; intro c
            change algebraMap ℚ κ₁ c.1 * (k₁ + k₂) =
              algebraMap ℚ κ₁ c.1 * k₁ + algebraMap ℚ κ₁ c.1 * k₂
            rw [mul_add]
          map_smul' := fun b k => by
            apply LinearMap.ext; intro c
            change algebraMap ℚ κ₁ c.1 * (b • k) = b • (algebraMap ℚ κ₁ c.1 * k)
            rw [Algebra.smul_def, Algebra.smul_def]
            ring }
    let fwd : q₁.asIdeal.Fiber (ℚ × (ℚ × ℚ)) →ₗ[κ₁] κ₁ :=
      { toFun := fwdB
        map_add' := fwdB.map_add
        map_smul' := by
          intro a t
          refine TensorProduct.induction_on t ?_ ?_ ?_
          · change fwdB (a • 0) = a * fwdB 0
            rw [smul_zero, map_zero, mul_zero]
          · intro k c
            change fwdB (a • TensorProduct.tmul (ℚ × ℚ) k c) =
              a * fwdB (TensorProduct.tmul (ℚ × ℚ) k c)
            rw [TensorProduct.smul_tmul']
            change algebraMap ℚ κ₁ c.1 * (a * k) = a * (algebraMap ℚ κ₁ c.1 * k)
            ring
          · intro t₁ t₂ h₁ h₂
            change fwdB (a • (t₁ + t₂)) = a * fwdB (t₁ + t₂)
            rw [smul_add, map_add, map_add, mul_add]
            exact congrArg₂ (· + ·) h₁ h₂ }
    let bwd : κ₁ →ₗ[κ₁] q₁.asIdeal.Fiber (ℚ × (ℚ × ℚ)) :=
      { toFun := fun k => TensorProduct.tmul (ℚ × ℚ) k (1, (0, 0))
        map_add' := fun k₁ k₂ => TensorProduct.add_tmul _ _ _
        map_smul' := fun a k => (TensorProduct.smul_tmul' a k _).symm }
    have hlr : fwd.comp bwd = LinearMap.id := by
      apply LinearMap.ext; intro k
      change algebraMap ℚ κ₁ 1 * k = k
      rw [map_one, one_mul]
    have hrl : bwd.comp fwd = LinearMap.id := by
      apply LinearMap.ext; intro t
      refine TensorProduct.induction_on t ?_ ?_ ?_
      · simp
      · intro k c
        change TensorProduct.tmul (ℚ × ℚ) (algebraMap ℚ κ₁ c.1 * k) (1, (0, 0)) =
          TensorProduct.tmul (ℚ × ℚ) k c
        have hc : c = (c.1, (0 : ℚ)) • ((1, (0, 0)) : ℚ × (ℚ × ℚ)) +
            ((0 : ℚ), (1 : ℚ)) • (((0 : ℚ), c.2) : ℚ × (ℚ × ℚ)) := by
          rw [hsmul, hsmul]
          ext <;> simp
        conv_rhs => rw [hc, TensorProduct.tmul_add]
        have hzero : TensorProduct.tmul (ℚ × ℚ) k (((0 : ℚ), (1 : ℚ)) • (((0 : ℚ), c.2) : ℚ × (ℚ × ℚ))) = 0 := by
          rw [← TensorProduct.smul_tmul, Algebra.smul_def, h01, zero_mul, TensorProduct.zero_tmul]
        rw [hzero, add_zero, ← TensorProduct.smul_tmul]
        congr 1
        rw [Algebra.smul_def, hmap_b (c.1, 0)]
      · intro t₁ t₂ h₁ h₂
        simp [map_add, h₁, h₂]
    rw [(LinearEquiv.ofLinearMap fwd bwd hlr hrl).finrank_eq, Module.finrank_self]
  have hq₂_rank : Module.rankAtStalk (R := ℚ × ℚ) (ℚ × (ℚ × ℚ)) q₂ = 2 := by
    have _ : q₂.asIdeal.IsPrime := q₂.isPrime
    rw [Module.rankAtStalk_eq]
    let κ₂ := q₂.asIdeal.ResidueField
    let _ : Algebra ℚ κ₂ := Algebra.compHom κ₂ (algebraMap ℚ (ℚ × ℚ))
    have _ : IsScalarTower ℚ (ℚ × ℚ) κ₂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have h10 : algebraMap (ℚ × ℚ) κ₂ (1, 0) = 0 := by
      rw [Ideal.algebraMap_residueField_eq_zero]
      rfl
    have h01 : algebraMap (ℚ × ℚ) κ₂ (0, 1) = 1 := by
      have : (1, 0) + (0, 1) = (1 : ℚ × ℚ) := by ext <;> simp
      have hsum := congrArg (algebraMap (ℚ × ℚ) κ₂) this
      rw [map_add, map_one, h10, zero_add] at hsum
      exact hsum
    have hmap_b : ∀ b : ℚ × ℚ, algebraMap (ℚ × ℚ) κ₂ b = algebraMap ℚ κ₂ b.2 := by
      intro b
      have hsplitb : b = algebraMap ℚ (ℚ × ℚ) b.1 * (1, 0) + algebraMap ℚ (ℚ × ℚ) b.2 * (0, 1) := by
        ext <;> simp
      conv_lhs => rw [hsplitb]
      rw [map_add, map_mul, map_mul, h10, h01, mul_zero, mul_one, zero_add,
        ← IsScalarTower.algebraMap_apply ℚ (ℚ × ℚ) κ₂]
    let fwdB : q₂.asIdeal.Fiber (ℚ × (ℚ × ℚ)) →ₗ[ℚ × ℚ] (κ₂ × κ₂) :=
      TensorProduct.lift
        { toFun := fun k =>
            { toFun := fun c => (algebraMap ℚ κ₂ c.2.1 * k, algebraMap ℚ κ₂ c.2.2 * k)
              map_add' := fun c₁ c₂ => by
                ext
                · change algebraMap ℚ κ₂ (c₁.2.1 + c₂.2.1) * k =
                    algebraMap ℚ κ₂ c₁.2.1 * k + algebraMap ℚ κ₂ c₂.2.1 * k
                  rw [map_add, add_mul]
                · change algebraMap ℚ κ₂ (c₁.2.2 + c₂.2.2) * k =
                    algebraMap ℚ κ₂ c₁.2.2 * k + algebraMap ℚ κ₂ c₂.2.2 * k
                  rw [map_add, add_mul]
              map_smul' := fun b c => by
                rw [hsmul, RingHom.id_apply]
                ext
                · change algebraMap ℚ κ₂ (b.2 * c.2.1) * k = b • (algebraMap ℚ κ₂ c.2.1 * k)
                  rw [Algebra.smul_def, hmap_b b, map_mul, mul_assoc]
                · change algebraMap ℚ κ₂ (b.2 * c.2.2) * k = b • (algebraMap ℚ κ₂ c.2.2 * k)
                  rw [Algebra.smul_def, hmap_b b, map_mul, mul_assoc] }
          map_add' := fun k₁ k₂ => by
            apply LinearMap.ext; intro c; ext
            · change algebraMap ℚ κ₂ c.2.1 * (k₁ + k₂) =
                algebraMap ℚ κ₂ c.2.1 * k₁ + algebraMap ℚ κ₂ c.2.1 * k₂
              rw [mul_add]
            · change algebraMap ℚ κ₂ c.2.2 * (k₁ + k₂) =
                algebraMap ℚ κ₂ c.2.2 * k₁ + algebraMap ℚ κ₂ c.2.2 * k₂
              rw [mul_add]
          map_smul' := fun b k => by
            apply LinearMap.ext; intro c; ext
            · change algebraMap ℚ κ₂ c.2.1 * (b • k) = b • (algebraMap ℚ κ₂ c.2.1 * k)
              rw [Algebra.smul_def, Algebra.smul_def]
              ring
            · change algebraMap ℚ κ₂ c.2.2 * (b • k) = b • (algebraMap ℚ κ₂ c.2.2 * k)
              rw [Algebra.smul_def, Algebra.smul_def]
              ring }
    let fwd : q₂.asIdeal.Fiber (ℚ × (ℚ × ℚ)) →ₗ[κ₂] (κ₂ × κ₂) :=
      { toFun := fwdB
        map_add' := fwdB.map_add
        map_smul' := by
          intro a t
          refine TensorProduct.induction_on t ?_ ?_ ?_
          · change fwdB (a • 0) = a • fwdB 0
            rw [smul_zero, map_zero, smul_zero]
          · intro k c
            change fwdB (a • TensorProduct.tmul (ℚ × ℚ) k c) =
              a • fwdB (TensorProduct.tmul (ℚ × ℚ) k c)
            rw [TensorProduct.smul_tmul']
            ext
            · change algebraMap ℚ κ₂ c.2.1 * (a * k) = a * (algebraMap ℚ κ₂ c.2.1 * k)
              ring
            · change algebraMap ℚ κ₂ c.2.2 * (a * k) = a * (algebraMap ℚ κ₂ c.2.2 * k)
              ring
          · intro t₁ t₂ h₁ h₂
            change fwdB (a • (t₁ + t₂)) = a • fwdB (t₁ + t₂)
            rw [smul_add, map_add, map_add, smul_add]
            exact congrArg₂ (· + ·) h₁ h₂ }
    let bwd : (κ₂ × κ₂) →ₗ[κ₂] q₂.asIdeal.Fiber (ℚ × (ℚ × ℚ)) :=
      { toFun := fun p =>
          TensorProduct.tmul (ℚ × ℚ) p.1 (0, (1, 0)) +
          TensorProduct.tmul (ℚ × ℚ) p.2 (0, (0, 1))
        map_add' := fun p₁ p₂ => by
          simp only [Prod.fst_add, Prod.snd_add, TensorProduct.add_tmul]
          abel
        map_smul' := fun a p => by
          simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_add,
            TensorProduct.smul_tmul'] }
    have hlr : fwd.comp bwd = LinearMap.id := by
      apply LinearMap.ext; intro p; ext
      · change algebraMap ℚ κ₂ 1 * p.1 + algebraMap ℚ κ₂ 0 * p.2 = p.1
        simp
      · change algebraMap ℚ κ₂ 0 * p.1 + algebraMap ℚ κ₂ 1 * p.2 = p.2
        simp
    have hrl : bwd.comp fwd = LinearMap.id := by
      apply LinearMap.ext; intro t
      refine TensorProduct.induction_on t ?_ ?_ ?_
      · simp
      · intro k c
        change TensorProduct.tmul (ℚ × ℚ) (algebraMap ℚ κ₂ c.2.1 * k) (0, (1, 0)) +
            TensorProduct.tmul (ℚ × ℚ) (algebraMap ℚ κ₂ c.2.2 * k) (0, (0, 1)) =
          TensorProduct.tmul (ℚ × ℚ) k c
        have hc : c = ((1 : ℚ), (0 : ℚ)) • ((c.1, (0, 0)) : ℚ × (ℚ × ℚ)) +
            ((0 : ℚ), c.2.1) • (((0 : ℚ), (1, 0)) : ℚ × (ℚ × ℚ)) +
            ((0 : ℚ), c.2.2) • (((0 : ℚ), (0, 1)) : ℚ × (ℚ × ℚ)) := by
          rw [hsmul, hsmul, hsmul]
          ext <;> simp
        conv_rhs => rw [hc, TensorProduct.tmul_add, TensorProduct.tmul_add]
        have hzero : TensorProduct.tmul (ℚ × ℚ) k (((1 : ℚ), (0 : ℚ)) • ((c.1, (0, 0)) : ℚ × (ℚ × ℚ))) = 0 := by
          rw [← TensorProduct.smul_tmul, Algebra.smul_def, h10, zero_mul, TensorProduct.zero_tmul]
        rw [hzero, zero_add, ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul]
        congr 1
        · congr 1
          rw [Algebra.smul_def, hmap_b (0, c.2.1)]
        · congr 1
          rw [Algebra.smul_def, hmap_b (0, c.2.2)]
      · intro t₁ t₂ h₁ h₂
        simp [map_add, h₁, h₂]
    rw [(LinearEquiv.ofLinearMap fwd bwd hlr hrl).finrank_eq, Module.finrank_prod, Module.finrank_self]
  refine ⟨⟨q₁⟩, ⟨q₁, q₂, by rw [hq₁_rank, hq₂_rank]; decide⟩, ?_⟩
  intro q
  rw [hrankQ (ℚ × (ℚ × ℚ)), hrankQ (ℚ × ℚ)]
  have hB : Module.finrank ℚ (ℚ × ℚ) = 2 := by
    rw [Module.finrank_prod, Module.finrank_self]
  have hC : Module.finrank ℚ (ℚ × (ℚ × ℚ)) = 3 := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self]
  rw [hB, hC]
  omega

end OMA.S_mo_152939_c2.Proof

theorem OMA.solution : type_of% @OMA.S_mo_152939_c2.main :=
  ⟨OMA.S_mo_152939_c2.Proof.part1_parent,
   OMA.S_mo_152939_c2.Proof.part1_bijective,
   OMA.S_mo_152939_c2.Proof.part2_main,
   OMA.S_mo_152939_c2.Proof.part2_counterexample⟩
