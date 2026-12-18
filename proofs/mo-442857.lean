import OMAStatements.S_mo_442857

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped ZeroObject
open OMA.S_mo_442857

-- Counterexample:
-- X = Spec PUnit (empty scheme, krullDim = ⊥)
-- Y = Spec (TrivSqZeroExt ℚ (ℕ →₀ ℚ)) (nonempty scheme, krullDim ≥ 0)
-- Both Coh X and Coh Y have only zero objects, so they are zero abelian categories
-- and their bounded derived categories are trivially triangulated-equivalent.

private abbrev R0 : Type := TrivSqZeroExt ℚ (ℕ →₀ ℚ)

private lemma R0_isUnit_of_fst_ne_zero {r : R0} (hr : r.fst ≠ 0) : IsUnit r := by
  refine ⟨⟨r, TrivSqZeroExt.inl r.fst⁻¹ + TrivSqZeroExt.inr (-(r.fst⁻¹ * r.fst⁻¹) • r.snd), ?_, ?_⟩, rfl⟩
  · apply TrivSqZeroExt.ext
    · simp [hr]
    · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
        TrivSqZeroExt.snd_inr, zero_add, TrivSqZeroExt.snd_one, op_smul_eq_smul, smul_neg,
        smul_smul]
      rw [← add_smul]
      have h1 : r.fst * -(r.fst⁻¹ * r.fst⁻¹) + r.fst⁻¹ = 0 := by field_simp [hr]; ring
      rw [h1, zero_smul]
  · apply TrivSqZeroExt.ext
    · simp [hr]
    · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
        TrivSqZeroExt.snd_inr, zero_add, TrivSqZeroExt.snd_one, op_smul_eq_smul,
        smul_smul]
      rw [← add_smul]
      have h1 : r.fst⁻¹ + r.fst * -(r.fst⁻¹ * r.fst⁻¹) = 0 := by field_simp [hr]; ring
      rw [h1, zero_smul]

private def mR0 : Ideal R0 where
  carrier := {r : R0 | r.fst = 0}
  add_mem' := fun ha hb => by simp only [Set.mem_setOf_eq] at ha hb ⊢; simp [ha, hb]
  zero_mem' := by simp
  smul_mem' := fun c _ hx => by simp only [Set.mem_setOf_eq] at hx ⊢; simp [hx]

private lemma mR0_not_fg : ¬ mR0.FG := by
  intro ⟨S, hS⟩
  let supp : Finset ℕ := S.biUnion (fun s => s.snd.support)
  obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset supp
  let e : R0 := TrivSqZeroExt.inr (Finsupp.single k (1 : ℚ))
  have he : e ∈ mR0 := show e.fst = 0 by simp [e]
  rw [← hS] at he
  rw [Ideal.span, Submodule.mem_span_finset] at he
  obtain ⟨f, hf⟩ := he
  have h0 : (∑ i ∈ S, f i • i).snd k = 0 := by
    rw [TrivSqZeroExt.snd_sum, Finsupp.finset_sum_apply]
    apply Finset.sum_eq_zero
    intro s hs
    have hs_mem : s ∈ mR0 := by
      rw [← hS]
      exact Ideal.subset_span hs
    have hsf : s.fst = 0 := hs_mem
    have hsk : s.snd k = 0 := by
      by_contra hne
      apply hk
      exact Finset.mem_biUnion.mpr ⟨s, hs, Finsupp.mem_support_iff.mpr hne⟩
    simp [smul_eq_mul, hsf, hsk]
  have h1 : e.snd k = 1 := by simp [e]
  rw [hf.2] at h0
  rw [h1] at h0
  norm_num at h0

private lemma subsingleton_of_coherent_R0 {N : ModuleCat.{0} R0} (hN : CoherentModule R0 N) :
    Subsingleton N := by
  by_contra hnot
  have : Nontrivial N := not_subsingleton_iff_nontrivial.mp hnot
  obtain ⟨x₁, x₂, hne⟩ := exists_pair_ne N
  have hex : ∃ x : N, x ≠ 0 ∧ ∀ r ∈ mR0, r • x = 0 := by
    by_cases hm : ∃ r ∈ mR0, ∃ y : N, r • y ≠ 0
    · obtain ⟨r, hr, y, hry⟩ := hm
      refine ⟨r • y, hry, fun s hs => ?_⟩
      rw [smul_smul]
      have hsr : s * r = 0 := by
        have hsf : s.fst = 0 := hs
        have hrf : r.fst = 0 := hr
        apply TrivSqZeroExt.ext <;> simp [hsf, hrf]
      rw [hsr, zero_smul]
    · push Not at hm
      exact ⟨x₁ - x₂, sub_ne_zero.mpr hne, fun r hr => hm r hr (x₁ - x₂)⟩
  obtain ⟨x, hx0, hmx⟩ := hex
  let f : (Fin 1 → R0) →ₗ[R0] N :=
    { toFun := fun v => v 0 • x
      map_add' := fun u v => by simp [add_smul]
      map_smul' := fun r v => by simp [smul_smul] }
  have hfg : (LinearMap.ker f).FG := hN.2 1 f
  -- Project ker f to R0 via v ↦ v 0, which equals mR0
  have hker_eq : (LinearMap.ker f).map (LinearMap.proj (R := R0) (0 : Fin 1)) = mR0 := by
    ext r
    simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.proj_apply]
    constructor
    · rintro ⟨v, hv, rfl⟩
      by_contra hnotm
      have hunit : IsUnit (v 0) := R0_isUnit_of_fst_ne_zero hnotm
      obtain ⟨u, hu⟩ := hunit
      have h1 : (u⁻¹ : R0ˣ) • ((v 0) • x) = 0 := by
        change (u⁻¹ : R0ˣ) • f v = 0
        rw [hv, smul_zero]
      rw [← hu, Units.smul_def, smul_smul, Units.inv_mul, one_smul] at h1
      exact hx0 h1
    · intro hr
      refine ⟨fun _ => r, ?_, rfl⟩
      exact hmx r hr
  have hm_fg : mR0.FG := by
    rw [← hker_eq]
    exact hfg.map _
  exact mR0_not_fg hm_fg

private lemma isZero_tilde_of_subsingleton {R : CommRingCat.{0}} (N : ModuleCat.{0} R)
    [Subsingleton N] : IsZero (tilde N) := by
  rw [IsZero.iff_id_eq_zero]
  apply ((tilde.adjunction (R := R)).homEquiv N (tilde N)).injective
  ext x
  have hx : x = 0 := Subsingleton.elim x 0
  simp [hx]

private lemma isZero_of_coh_empty (M : Coh (Spec (CommRingCat.of PUnit))) :
    IsZero M.obj := by
  obtain ⟨N, _, ⟨e⟩⟩ := M.property (CommRingCat.of PUnit) (𝟙 _)
  haveI : Subsingleton N := Module.subsingleton PUnit N
  have htilde0 : IsZero (tilde N) := isZero_tilde_of_subsingleton N
  have hres0 : IsZero (M.obj.restrict (𝟙 _)) := htilde0.of_iso e.symm
  exact hres0.of_iso (Scheme.Modules.restrictFunctorId.app M.obj).symm

private lemma isZero_of_coh_R0 (M : Coh (Spec (CommRingCat.of R0))) :
    IsZero M.obj := by
  obtain ⟨N, hN, ⟨e⟩⟩ := M.property (CommRingCat.of R0) (𝟙 _)
  haveI : Subsingleton N := subsingleton_of_coherent_R0 hN
  have htilde0 : IsZero (tilde N) := isZero_tilde_of_subsingleton N
  have hres0 : IsZero (M.obj.restrict (𝟙 _)) := htilde0.of_iso e.symm
  exact hres0.of_iso (Scheme.Modules.restrictFunctorId.app M.obj).symm

-- Any category with Nonempty C and ∀ A B : C, Unique (A ⟶ B) is Abelian.
private noncomputable def abelianOfUniqueHom (C : Type*) [Category C] [Nonempty C]
    (hU : ∀ A B : C, Unique (A ⟶ B)) : Abelian C := by
  haveI : ∀ A B : C, Unique (A ⟶ B) := hU
  letI : Preadditive C :=
    { homGroup := fun A B =>
        { zero := default
          add := fun _ _ => default
          neg := fun _ => default
          sub := fun _ _ => default
          nsmul := fun _ _ => default
          zsmul := fun _ _ => default
          add_assoc := fun _ _ _ => Subsingleton.elim _ _
          zero_add := fun _ => Subsingleton.elim _ _
          add_zero := fun _ => Subsingleton.elim _ _
          nsmul_zero := fun _ => Subsingleton.elim _ _
          nsmul_succ := fun _ _ => Subsingleton.elim _ _
          zsmul_zero' := fun _ => Subsingleton.elim _ _
          zsmul_succ' := fun _ _ => Subsingleton.elim _ _
          zsmul_neg' := fun _ _ => Subsingleton.elim _ _
          neg_add_cancel := fun _ => Subsingleton.elim _ _
          add_comm := fun _ _ => Subsingleton.elim _ _ }
      add_comp := fun _ _ _ _ _ _ => Subsingleton.elim _ _
      comp_add := fun _ _ _ _ _ _ => Subsingleton.elim _ _ }
  have hZ : ∀ A : C, IsZero A := fun A => ⟨fun _ => ⟨hU _ _⟩, fun _ => ⟨hU _ _⟩⟩
  letI : HasZeroObject C := ⟨⟨Classical.arbitrary C, hZ _⟩⟩
  letI : HasFiniteBiproducts C :=
    { out := fun n =>
        { has_biproduct := fun f =>
            ⟨⟨{ bicone :=
                  { pt := Classical.arbitrary C
                    π := fun _ => default
                    ι := fun _ => default
                    ι_π := fun _ _ => Subsingleton.elim _ _ }
                isBilimit :=
                  { isLimit :=
                      { lift := fun _ => default
                        fac := fun _ _ => Subsingleton.elim _ _
                        uniq := fun _ _ _ => Subsingleton.elim _ _ }
                    isColimit :=
                      { desc := fun _ => default
                        fac := fun _ _ => Subsingleton.elim _ _
                        uniq := fun _ _ _ => Subsingleton.elim _ _ } } }⟩⟩ } }
  letI : HasKernels C :=
    ⟨fun _ => ⟨⟨{ cone := KernelFork.ofι (default : Classical.arbitrary C ⟶ _) (Subsingleton.elim _ _)
                  isLimit := KernelFork.IsLimit.ofι _ _ (fun _ _ => default)
                    (fun _ _ => Subsingleton.elim _ _) (fun _ _ _ _ => Subsingleton.elim _ _) }⟩⟩⟩
  letI : HasCokernels C :=
    ⟨fun _ => ⟨⟨{ cocone := CokernelCofork.ofπ (default : _ ⟶ Classical.arbitrary C) (Subsingleton.elim _ _)
                  isColimit := CokernelCofork.IsColimit.ofπ _ _ (fun _ _ => default)
                    (fun _ _ => Subsingleton.elim _ _) (fun _ _ _ _ => Subsingleton.elim _ _) }⟩⟩⟩
  exact
    { normalMonoOfMono := fun f _ =>
        ⟨{ Z := Classical.arbitrary C
           g := default
           w := Subsingleton.elim _ _
           isLimit := KernelFork.IsLimit.ofι _ _ (fun _ _ => default)
             (fun _ _ => Subsingleton.elim _ _) (fun _ _ _ _ => Subsingleton.elim _ _) }⟩
      normalEpiOfEpi := fun f _ =>
        ⟨{ W := Classical.arbitrary C
           g := default
           w := Subsingleton.elim _ _
           isColimit := CokernelCofork.IsColimit.ofπ _ _ (fun _ _ => default)
             (fun _ _ => Subsingleton.elim _ _) (fun _ _ _ _ => Subsingleton.elim _ _) }⟩ }

private lemma derivedEquivalent_of_all_zero {X Y : Scheme.{0}}
    (hX : ∀ M : Coh X, IsZero M.obj) (hY : ∀ M : Coh Y, IsZero M.obj) :
    derivedEquivalent X Y := by
  have h0X : Nonempty (Coh X) := ⟨⟨(0 : X.Modules), fun R j _ =>
    ⟨ModuleCat.of R PUnit, ⟨inferInstance, fun n f => by
      have : LinearMap.ker f = ⊤ := by ext x; simp [Subsingleton.elim (f x) 0]
      rw [this]; exact Module.Finite.fg_top⟩,
      ⟨(isZero_tilde_of_subsingleton (ModuleCat.of R PUnit)).iso
        ((Scheme.Modules.restrictFunctor j).map_isZero (isZero_zero _))⟩⟩⟩⟩
  have h0Y : Nonempty (Coh Y) := ⟨⟨(0 : Y.Modules), fun R j _ =>
    ⟨ModuleCat.of R PUnit, ⟨inferInstance, fun n f => by
      have : LinearMap.ker f = ⊤ := by ext x; simp [Subsingleton.elim (f x) 0]
      rw [this]; exact Module.Finite.fg_top⟩,
      ⟨(isZero_tilde_of_subsingleton (ModuleCat.of R PUnit)).iso
        ((Scheme.Modules.restrictFunctor j).map_isZero (isZero_zero _))⟩⟩⟩⟩
  have hUX : ∀ A B : Coh X, Unique (A ⟶ B) := fun A B =>
    { default := ⟨0⟩
      uniq := fun f => by rcases f with ⟨f⟩; congr 1; exact (hX A).eq_of_src f 0 }
  have hUY : ∀ A B : Coh Y, Unique (A ⟶ B) := fun A B =>
    { default := ⟨0⟩
      uniq := fun f => by rcases f with ⟨f⟩; congr 1; exact (hY A).eq_of_src f 0 }
  let a : Abelian (Coh X) := abelianOfUniqueHom (Coh X) hUX
  let b : Abelian (Coh Y) := abelianOfUniqueHom (Coh Y) hUY
  refine ⟨a, b, ?_⟩
  letI := a
  letI := b
  letI := HasDerivedCategory.standard (Coh X)
  letI := HasDerivedCategory.standard (Coh Y)
  have hZ_bounded : ∀ (C : Type 1) [Category.{0} C] [Abelian C] [HasDerivedCategory C],
      (∀ A : C, IsZero A) → ∀ A : DerivedCategory.Bounded C, IsZero A := by
    intro C _ _ _ hZC A
    have hZ_DC : IsZero A.obj := by
      let K : CochainComplex C ℤ := DerivedCategory.Q.objPreimage A.obj
      have hK : IsZero K := by
        rw [IsZero.iff_id_eq_zero]
        ext i
        exact (hZC (K.X i)).eq_of_src _ _
      exact (DerivedCategory.Q.map_isZero hK).of_iso (DerivedCategory.Q.objObjPreimageIso A.obj).symm
    rw [IsZero.iff_id_eq_zero]
    ext
    exact hZ_DC.eq_of_src _ _
  have hZX : ∀ A : DerivedCategory.Bounded (Coh X), IsZero A :=
    hZ_bounded (Coh X) (fun A => ⟨fun _ => ⟨hUX _ _⟩, fun _ => ⟨hUX _ _⟩⟩)
  have hZY : ∀ A : DerivedCategory.Bounded (Coh Y), IsZero A :=
    hZ_bounded (Coh Y) (fun A => ⟨fun _ => ⟨hUY _ _⟩, fun _ => ⟨hUY _ _⟩⟩)
  let F : DerivedCategory.Bounded (Coh X) ⥤ DerivedCategory.Bounded (Coh Y) :=
    { obj := fun _ => 0
      map := fun _ => 0 }
  let G : DerivedCategory.Bounded (Coh Y) ⥤ DerivedCategory.Bounded (Coh X) :=
    { obj := fun _ => 0
      map := fun _ => 0 }
  let e : DerivedCategory.Bounded (Coh X) ≌ DerivedCategory.Bounded (Coh Y) :=
    { functor := F
      inverse := G
      unitIso := NatIso.ofComponents (fun A => (hZX A).iso (hZX (G.obj (F.obj A))))
        (fun _ => (hZX _).eq_of_src _ _)
      counitIso := NatIso.ofComponents (fun B => (hZY (F.obj (G.obj B))).iso (hZY B))
        (fun _ => (hZY _).eq_of_src _ _) }
  let s : e.functor.CommShift ℤ :=
    { commShiftIso := fun _ => NatIso.ofComponents (fun A => (hZY _).iso (hZY _))
        (fun _ => (hZY _).eq_of_src _ _)
      commShiftIso_zero := Iso.ext (NatTrans.ext (funext fun A => (hZY _).eq_of_src _ _))
      commShiftIso_add := fun _ _ => Iso.ext (NatTrans.ext (funext fun A => (hZY _).eq_of_src _ _)) }
  refine ⟨e, s, ?_⟩
  letI := s
  constructor
  intro T _
  refine Pretriangulated.isomorphic_distinguished _
    (Pretriangulated.contractible_distinguished (0 : DerivedCategory.Bounded (Coh Y))) _ ?_
  exact Pretriangulated.Triangle.isoMk _ _
    ((hZY _).iso (hZY _)) ((hZY _).iso (hZY _)) ((hZY _).iso (hZY _))
    ((hZY _).eq_of_src _ _) ((hZY _).eq_of_src _ _) ((hZY _).eq_of_src _ _)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_442857.main) := by
  intro hmain
  let X : Scheme.{0} := Spec (CommRingCat.of PUnit)
  let Y : Scheme.{0} := Spec (CommRingCat.of R0)
  have heq : Order.krullDim X = Order.krullDim Y :=
    hmain X Y (derivedEquivalent_of_all_zero isZero_of_coh_empty isZero_of_coh_R0)
  have hX_dim : Order.krullDim X = ⊥ := by
    have : IsEmpty X := inferInstance
    exact Order.krullDim_eq_bot_iff.mpr this
  have hY_ne : Order.krullDim Y ≠ ⊥ := by
    intro hbot
    have hemp : IsEmpty Y := Order.krullDim_eq_bot_iff.mp hbot
    haveI : Nontrivial R0 := inferInstance
    have : Nonempty (PrimeSpectrum R0) := inferInstance
    exact hemp.false this.some
  exact hY_ne (heq.symm.trans hX_dim)
