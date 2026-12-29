import OMAStatements.S_mo_30838_c2

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace OMA.S_mo_30838_c2

private lemma isPrimaryRing_of_injective {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Injective f) (hS : IsPrimaryRing S) :
    IsPrimaryRing R := by
  refine ⟨?_, fun a ⟨b, hb, hab⟩ ↦ ?_⟩
  · have : Nontrivial S := hS.1
    exact f.domain_nontrivial
  · have hfb : f b ≠ 0 := fun h ↦ hb (hf (h.trans (map_zero f).symm))
    obtain ⟨n, hn⟩ := hS.2 (f a) ⟨f b, hfb, by rw [← map_mul, hab, map_zero]⟩
    exact ⟨n, hf (by rw [map_pow, hn, map_zero])⟩

private lemma nilradical_isPrime_of_isPrimaryRing {R : Type} [CommRing R] (hR : IsPrimaryRing R) :
    (nilradical R).IsPrime := by
  have : Nontrivial R := hR.1
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : R) ∈ nilradical R := htop.symm ▸ Submodule.mem_top
    obtain ⟨n, hn⟩ := h1
    rw [one_pow] at hn
    exact one_ne_zero hn
  · intro a b hab
    by_cases hb : b ∈ nilradical R
    · exact Or.inr hb
    · left
      obtain ⟨n, hn⟩ := hab
      rw [mul_pow] at hn
      have hbn : b ^ n ≠ 0 := fun h ↦ hb ⟨n, h⟩
      obtain ⟨m, hm⟩ := hR.2 (a ^ n) ⟨b ^ n, hbn, hn⟩
      exact ⟨n * m, by rwa [pow_mul]⟩

private lemma isPrimaryScheme_Spec (R : Type) [CommRing R] (hR : IsPrimaryRing R) :
    IsPrimaryScheme (Spec (CommRingCat.of R)) := by
  have : Nontrivial R := hR.1
  have hP : (nilradical R).IsPrime := nilradical_isPrime_of_isPrimaryRing hR
  let p0 : PrimeSpectrum R := ⟨nilradical R, hP⟩
  have hp0_mem : ∀ (U : (Spec (CommRingCat.of R)).Opens),
      (U : Set (Spec (CommRingCat.of R))).Nonempty → p0 ∈ U := by
    intro U ⟨q, hq⟩
    let q' : PrimeSpectrum R := q
    have hsp : p0 ⤳ q' :=
      (PrimeSpectrum.le_iff_specializes p0 q').mp (nilradical_le_prime q'.asIdeal)
    exact hsp.mem_open U.isOpen hq
  have hmk_zero : ∀ {a : R} {s : p0.asIdeal.primeCompl},
      LocalizedModule.mk (M := R) a s = 0 → a = 0 := by
    intro a s hzero
    have hzero' : LocalizedModule.mk (M := R) a s = LocalizedModule.mk (M := R) 0 1 :=
      hzero.trans (LocalizedModule.zero_mk 1).symm
    rw [LocalizedModule.mk_eq] at hzero'
    obtain ⟨u, hu⟩ := hzero'
    simp only [Submonoid.smul_def, smul_eq_mul, OneMemClass.coe_one, one_mul, mul_zero] at hu
    by_contra ha
    exact u.2 (hR.2 u.1 ⟨a, ha, hu⟩)
  have hloc_prim : IsPrimaryRing (LocalizedModule p0.asIdeal.primeCompl R) := by
    refine ⟨?_, ?_⟩
    · refine ⟨⟨1, 0, fun h10 ↦ ?_⟩⟩
      have h10' : LocalizedModule.mk (M := R) (1 : R) (1 : p0.asIdeal.primeCompl) = 0 := by
        simpa [OreLocalization.one_def] using h10
      exact one_ne_zero (hmk_zero h10')
    · intro x ⟨y, hy, hxy⟩
      induction x using LocalizedModule.induction_on with
      | h a s =>
        induction y using LocalizedModule.induction_on with
        | h b t =>
          have hb : b ≠ 0 := by
            intro hb0
            apply hy
            subst hb0
            exact LocalizedModule.zero_mk t
          have hab_mk : LocalizedModule.mk (M := R) (a * b) (s * t) = 0 := by
            rw [← LocalizedModule.mk_mul_mk]
            exact hxy
          have hab : a * b = 0 := hmk_zero hab_mk
          obtain ⟨n, hn⟩ := hR.2 a ⟨b, hb, hab⟩
          have hpow : ∀ m : ℕ, (LocalizedModule.mk (M := R) a s) ^ m =
              LocalizedModule.mk (M := R) (a ^ m) (s ^ m) := by
            intro m
            induction m with
            | zero =>
              rw [pow_zero, pow_zero, pow_zero]
              exact OreLocalization.one_def
            | succ k ih =>
              rw [pow_succ, ih, pow_succ, pow_succ]
              exact LocalizedModule.mk_mul_mk (a₁ := a ^ k) (a₂ := a)
                (s₁ := s ^ k) (s₂ := s)
          refine ⟨n, ?_⟩
          rw [hpow n, hn]
          exact LocalizedModule.zero_mk (s ^ n)
  refine ⟨?_, ?_⟩
  · exact
      { isPreirreducible_univ := fun U V hU hV ⟨u, _, hu⟩ ⟨v, _, hv⟩ ↦
          ⟨p0, trivial, hp0_mem ⟨U, hU⟩ ⟨u, hu⟩, hp0_mem ⟨V, hV⟩ ⟨v, hv⟩⟩
        toNonempty := ⟨p0⟩ }
  · intro U hU
    have hp0U : p0 ∈ U := hp0_mem U hU
    let ev : (Spec (CommRingCat.of R)).presheaf.obj (op U) →+*
        LocalizedModule p0.asIdeal.primeCompl R :=
      { toFun := fun s ↦ s.1 ⟨p0, hp0U⟩
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    have hev : Function.Injective ev := by
      rw [injective_iff_map_eq_zero]
      intro s hs
      apply Subtype.ext
      funext x
      obtain ⟨V, hxV, hVU, a, r, hfrac⟩ := s.2 x
      have hp0V : p0 ∈ V := hp0_mem V ⟨x.1, hxV⟩
      obtain ⟨hr0, h0⟩ := hfrac ⟨p0, hp0V⟩
      change s.1 ⟨p0, hp0U⟩ = LocalizedModule.mk (M := R) a ⟨r, hr0⟩ at h0
      have ha0 : a = 0 := hmk_zero (h0.symm.trans hs)
      obtain ⟨hrx, hx⟩ := hfrac ⟨x.1, hxV⟩
      change s.1 x = LocalizedModule.mk (M := R) a ⟨r, hrx⟩ at hx
      change s.1 x = 0
      rw [hx, ha0]
      exact LocalizedModule.zero_mk ⟨r, hrx⟩
    exact isPrimaryRing_of_injective ev hev hloc_prim

private lemma isPrimaryRing_quotient {A : Type} [CommRing A] {q : Ideal A} (hq : q.IsPrimary) :
    IsPrimaryRing (A ⧸ q) := by
  have : Nontrivial (A ⧸ q) := Ideal.Quotient.nontrivial_iff.mpr hq.ne_top
  refine ⟨inferInstance, fun x ⟨y, hy, hxy⟩ ↦ ?_⟩
  rcases Ideal.Quotient.mk_surjective x with ⟨a, rfl⟩
  rcases Ideal.Quotient.mk_surjective y with ⟨b, rfl⟩
  have hab : b * a ∈ q := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, mul_comm]
    exact hxy
  have hb : b ∉ q := fun h ↦ hy ((Ideal.Quotient.eq_zero_iff_mem).mpr h)
  rcases (Ideal.isPrimary_iff.mp hq).2 hab with hb' | ⟨n, hn⟩
  · exact absurd hb' hb
  · exact ⟨n, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact hn⟩

private lemma isPrimaryScheme_image {Z X : Scheme.{0}} (f : Z ⟶ X) [QuasiCompact f]
    (hZ : IsPrimaryScheme Z) : IsPrimaryScheme f.image := by
  have : IrreducibleSpace Z := hZ.1
  have hdense : DenseRange f.toImage := f.toImage.denseRange
  refine ⟨?_, ?_⟩
  · exact
      { isPreirreducible_univ := fun U V hU hV ⟨u, _, hu⟩ ⟨v, _, hv⟩ ↦ by
          obtain ⟨z1, hz1⟩ := hdense.exists_mem_open hU ⟨u, hu⟩
          obtain ⟨z2, hz2⟩ := hdense.exists_mem_open hV ⟨v, hv⟩
          obtain ⟨z, _, hzU, hzV⟩ := PreirreducibleSpace.isPreirreducible_univ
            (f.toImage ⁻¹' U) (f.toImage ⁻¹' V)
            (hU.preimage f.toImage.continuous) (hV.preimage f.toImage.continuous)
            ⟨z1, trivial, hz1⟩ ⟨z2, trivial, hz2⟩
          exact ⟨f.toImage z, trivial, hzU, hzV⟩
        toNonempty := ⟨f.toImage (Classical.arbitrary Z)⟩ }
  · intro V hV
    obtain ⟨z, hz⟩ := hdense.exists_mem_open V.isOpen hV
    have hinj : Function.Injective (f.toImage.app V).hom :=
      TopCat.Presheaf.app_injective_of_stalkFunctor_map_injective (F := f.image.sheaf)
        f.toImage.c V (fun x _ ↦ f.stalkFunctor_toImage_injective x)
    exact isPrimaryRing_of_injective (f.toImage.app V).hom hinj (hZ.2 (f.toImage ⁻¹ᵁ V) ⟨z, hz⟩)

private lemma exists_mem_le_of_finset_inf_le {A : Type} [CommRing A]
    (s : Finset (Ideal A)) {p : Ideal A} [hp : p.IsPrime] (h : s.inf id ≤ p) :
    ∃ q ∈ s, q ≤ p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exfalso
    rw [Finset.inf_empty] at h
    exact hp.ne_top (top_le_iff.mp h)
  | insert q s hq ih =>
    rw [Finset.inf_insert] at h
    rcases hp.inf_le.mp h with hqp | hsp
    · exact ⟨q, Finset.mem_insert_self q s, hqp⟩
    · obtain ⟨q', hq's, hq'p⟩ := ih hsp
      exact ⟨q', Finset.mem_insert_of_mem hq's, hq'p⟩

private lemma mem_finset_inf_of_forall {A : Type} [CommRing A]
    (s : Finset (Ideal A)) {b : A} (h : ∀ q ∈ s, b ∈ q) :
    b ∈ s.inf id := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.inf_empty]
    exact Submodule.mem_top
  | insert q s _ ih =>
    rw [Finset.inf_insert]
    exact ⟨h q (Finset.mem_insert_self q s),
      ih fun q' hq' ↦ h q' (Finset.mem_insert_of_mem hq')⟩

private lemma quasiCompact_sigma_desc {X : Scheme.{0}} [NoetherianSpace X]
    {r : ℕ} (Y : Fin r → Scheme.{0}) (ι : ∀ k : Fin r, Y k ⟶ X)
    (hι : ∀ k, IsClosedImmersion (ι k)) :
    QuasiCompact (Sigma.desc ι) := by
  have hnoeth_Y : ∀ k : Fin r, NoetherianSpace (Y k) := fun k ↦ by
    have : IsClosedImmersion (ι k) := hι k
    exact (noetherianSpace_iff_of_homeomorph
      (ι k).isClosedEmbedding.isEmbedding.toHomeomorph).mpr inferInstance
  have hnoeth_sigma : NoetherianSpace (Σ k : Fin r, Y k) := by
    let β : Fin r → Type := fun j ↦ Y j
    change NoetherianSpace (Σ k : Fin r, β k)
    apply TopologicalSpace.noetherian_univ_iff.mp
    have huniv : (Set.univ : Set (Σ k : Fin r, β k)) =
        ⋃ k : Fin r, Set.range (Sigma.mk k) := by
      ext ⟨k, y⟩
      simp
    rw [huniv]
    have : ∀ k : Fin r, NoetherianSpace (Set.range (Sigma.mk k : β k → Σ j : Fin r, β j)) := by
      intro k
      have : NoetherianSpace (β k) := hnoeth_Y k
      exact (noetherianSpace_iff_of_homeomorph
        (Topology.IsEmbedding.sigmaMk (ι := Fin r) (σ := β) (i := k)).toHomeomorph).mp inferInstance
    exact NoetherianSpace.iUnion _
  have : NoetherianSpace (∐ Y :) :=
    (noetherianSpace_iff_of_homeomorph (AlgebraicGeometry.sigmaMk Y)).mp hnoeth_sigma
  infer_instance

private lemma mem_of_specMap_quotient_fromSpec_app_eq_zero {X : Scheme.{0}}
    {U : X.Opens} (hU : IsAffineOpen U) (q : Ideal Γ(X, U)) (b : Γ(X, U))
    (h : (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk q)) ≫ hU.fromSpec).app U b = 0) :
    b ∈ q := by
  let π : Γ(X, U) ⟶ CommRingCat.of (Γ(X, U) ⧸ q) := CommRingCat.ofHom (Ideal.Quotient.mk q)
  have hpre : (Spec.map π) ⁻¹ᵁ (hU.fromSpec ⁻¹ᵁ U) = ⊤ := by
    rw [hU.fromSpec_preimage_self, Scheme.Hom.preimage_top]
  have hnat : (Spec Γ(X, U)).presheaf.map (eqToHom hU.fromSpec_preimage_self).op ≫
      (Spec.map π).app (hU.fromSpec ⁻¹ᵁ U) =
      (Spec.map π).appTop ≫ (Spec (CommRingCat.of (Γ(X, U) ⧸ q))).presheaf.map
        (eqToHom hpre).op := by
    have h0 := (Spec.map π).naturality (eqToHom hU.fromSpec_preimage_self).op
    refine h0.trans ?_
    change (Spec.map π).appTop ≫ _ = _
    congr 1
  have h1 : (hU.fromSpec.app U ≫ (Spec.map π).app (hU.fromSpec ⁻¹ᵁ U)) ≫
      (Spec (CommRingCat.of (Γ(X, U) ⧸ q))).presheaf.map (eqToHom hpre.symm).op ≫
      (Scheme.ΓSpecIso (CommRingCat.of (Γ(X, U) ⧸ q))).hom = π := by
    rw [hU.fromSpec_app_self, Category.assoc, Category.assoc, reassoc_of% hnat,
      ← Functor.map_comp_assoc, ← op_comp, eqToHom_trans, eqToHom_refl, op_id,
      CategoryTheory.Functor.map_id, Category.id_comp, ← Scheme.ΓSpecIso_inv_naturality_assoc,
      Iso.inv_hom_id, Category.comp_id]
  have hπb : π b = 0 := by
    have h' : (hU.fromSpec.app U ≫ (Spec.map π).app (hU.fromSpec ⁻¹ᵁ U)) b = 0 := h
    have happly := congrArg (fun f ↦ f b) h1
    change ((Spec (CommRingCat.of (Γ(X, U) ⧸ q))).presheaf.map (eqToHom hpre.symm).op ≫
      (Scheme.ΓSpecIso (CommRingCat.of (Γ(X, U) ⧸ q))).hom)
      ((hU.fromSpec.app U ≫ (Spec.map π).app (hU.fromSpec ⁻¹ᵁ U)) b) = π b at happly
    rw [← happly, h', map_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.mp hπb

private lemma sigmaDesc_image_apply {X : Scheme.{0}} {r : ℕ}
    (Z : Fin r → Scheme.{0}) (f : ∀ k : Fin r, Z k ⟶ X) (k : Fin r) (z : Z k) :
    (Sigma.desc (fun j ↦ (f j).imageι)).base
      ((Sigma.ι (fun j ↦ (f j).image) k) ((f k).toImage z)) = f k z := by
  have h : (f k).toImage ≫ Sigma.ι (fun j ↦ (f j).image) k ≫
      Sigma.desc (fun j ↦ (f j).imageι) = f k := by
    rw [Sigma.ι_desc, (f k).toImage_imageι]
  exact congrArg (fun (m : Z k ⟶ X) ↦ m.base z) h

private lemma sigmaDesc_image_app_eq_zero {X : Scheme.{0}} {r : ℕ}
    (Z : Fin r → Scheme.{0}) (f : ∀ k : Fin r, Z k ⟶ X) (k : Fin r)
    (W : X.Opens) (b : Γ(X, W))
    (hb : (Sigma.desc (fun j ↦ (f j).imageι)).app W b = 0) :
    (f k).app W b = 0 := by
  let g0 : Z k ⟶ X := (f k).toImage ≫ Sigma.ι (fun j ↦ (f j).image) k ≫
    Sigma.desc (fun j ↦ (f j).imageι)
  have h : g0 = f k := by
    dsimp only [g0]
    rw [Sigma.ι_desc, (f k).toImage_imageι]
  have hpre : g0 ⁻¹ᵁ W = f k ⁻¹ᵁ W := by rw [h]
  have happ : g0.app W ≫ (Z k).presheaf.map (eqToHom hpre.symm).op = (f k).app W := by
    rw [Scheme.Hom.congr_app h W, Category.assoc, ← Functor.map_comp, ← op_comp,
      eqToHom_trans, eqToHom_refl, op_id, CategoryTheory.Functor.map_id, Category.comp_id]
  have hg0 : g0.app W b = 0 := by
    change ((f k).toImage.app _) ((Sigma.ι (fun j ↦ (f j).image) k).app _
      ((Sigma.desc (fun j ↦ (f j).imageι)).app W b)) = 0
    rw [hb, map_zero, map_zero]
  rw [← happ]
  change ((Z k).presheaf.map (eqToHom hpre.symm).op) (g0.app W b) = 0
  rw [hg0, map_zero]

private lemma hasPrimaryDecomposition_of_isNoetherian (X : Scheme.{0}) [IsNoetherian X] :
    HasPrimaryDecomposition X := by
  classical
  let 𝒰 := X.affineCover.finiteSubcover
  let U : 𝒰.I₀ → X.affineOpens :=
    fun i ↦ ⟨(𝒰.f i).opensRange, isAffineOpen_opensRange (𝒰.f i)⟩
  have hU_cover : (⨆ i, (U i).1) = ⊤ := 𝒰.iSup_opensRange
  have hNoeth : ∀ i : 𝒰.I₀, IsNoetherianRing Γ(X, U i) :=
    fun i ↦ IsLocallyNoetherian.component_noetherian (U i)
  have hLasker : ∀ i : 𝒰.I₀, ∃ S : Finset (Ideal Γ(X, U i)),
      S.inf id = ⊥ ∧ ∀ ⦃q⦄, q ∈ S → q.IsPrimary := fun i ↦ by
    have : IsNoetherianRing Γ(X, U i) := hNoeth i
    exact Submodule.isLasker (R := Γ(X, U i)) (M := Γ(X, U i)) (⊥ : Ideal Γ(X, U i))
  choose S hS_inf hS_prim using hLasker
  let Idx := Σ i : 𝒰.I₀, { q : Ideal Γ(X, U i) // q ∈ S i }
  let e : Idx ≃ Fin (Fintype.card Idx) := Fintype.equivFin Idx
  let π : ∀ idx : Idx, Γ(X, U idx.1) ⟶ CommRingCat.of (Γ(X, U idx.1) ⧸ idx.2.1) :=
    fun idx ↦ CommRingCat.ofHom (Ideal.Quotient.mk idx.2.1)
  let Z0 : Idx → Scheme.{0} := fun idx ↦ Spec (CommRingCat.of (Γ(X, U idx.1) ⧸ idx.2.1))
  let g : ∀ idx : Idx, Z0 idx ⟶ X := fun idx ↦ Spec.map (π idx) ≫ (U idx.1).2.fromSpec
  have hg_qc : ∀ idx : Idx, QuasiCompact (g idx) := fun idx ↦ by
    have : IsNoetherianRing Γ(X, U idx.1) := hNoeth idx.1
    infer_instance
  let r : ℕ := Fintype.card Idx
  let Z : Fin r → Scheme.{0} := fun k ↦ Z0 (e.symm k)
  let f : ∀ k : Fin r, Z k ⟶ X := fun k ↦ g (e.symm k)
  let Y : Fin r → Scheme.{0} := fun k ↦ (f k).image
  let ι : ∀ k : Fin r, Y k ⟶ X := fun k ↦ (f k).imageι
  let φ : (∐ Y) ⟶ X := Sigma.desc ι
  have hι_closed : ∀ k, IsClosedImmersion (ι k) := fun _ ↦ inferInstance
  have hY_prim : ∀ k, IsPrimaryScheme (Y k) := fun k ↦ by
    have : QuasiCompact (f k) := hg_qc (e.symm k)
    refine isPrimaryScheme_image (f k) ?_
    exact isPrimaryScheme_Spec _ (isPrimaryRing_quotient (hS_prim _ (e.symm k).2.2))
  have hmem_idx : ∀ (idx : Idx) (z : Z0 idx), ∃ y : (∐ Y : Scheme.{0}), φ.base y = g idx z := by
    intro idx
    obtain ⟨k, rfl⟩ := e.symm.surjective idx
    intro z
    exact ⟨(Sigma.ι Y k) ((f k).toImage z), sigmaDesc_image_apply Z f k z⟩
  have hsurj : Function.Surjective φ.base := by
    intro x
    have hx_top : x ∈ (⨆ i, (U i).1 : X.Opens) := by rw [hU_cover]; trivial
    rw [Opens.mem_iSup] at hx_top
    obtain ⟨i, hxi⟩ := hx_top
    let p : PrimeSpectrum Γ(X, U i) := (U i).2.primeIdealOf ⟨x, hxi⟩
    have hinf_le : (S i).inf id ≤ p.asIdeal := by rw [hS_inf i]; exact bot_le
    obtain ⟨q, hqS, hqp⟩ := exists_mem_le_of_finset_inf_le (S i) hinf_le
    let idx : Idx := ⟨i, q, hqS⟩
    have hker_le : RingHom.ker (Ideal.Quotient.mk q) ≤ p.asIdeal := by
      simpa [Ideal.mk_ker] using hqp
    let p' : PrimeSpectrum (Γ(X, U i) ⧸ q) :=
      ⟨p.asIdeal.map (Ideal.Quotient.mk q),
        Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker_le⟩
    have hp' : PrimeSpectrum.comap (Ideal.Quotient.mk q) p' = p := by
      ext a
      change Ideal.Quotient.mk q a ∈ p.asIdeal.map (Ideal.Quotient.mk q) ↔ a ∈ p.asIdeal
      rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
      refine ⟨?_, fun ha ↦ ⟨a, ha, rfl⟩⟩
      rintro ⟨a', ha', heq⟩
      have hsub : a - a' ∈ q := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, heq, sub_self]
      have : a = (a - a') + a' := by ring
      rw [this]
      exact p.asIdeal.add_mem (hqp hsub) ha'
    have hgp' : g idx p' = x := by
      change (U i).2.fromSpec (Spec.map (π idx) p') = x
      have hspec : Spec.map (π idx) p' = p := hp'
      rw [hspec]
      exact (U i).2.fromSpec_primeIdealOf ⟨x, hxi⟩
    obtain ⟨y, hy⟩ := hmem_idx idx p'
    exact ⟨y, hy.trans hgp'⟩
  have hφ_qc : QuasiCompact φ := quasiCompact_sigma_desc Y ι hι_closed
  have hgb_idx : ∀ (idx : Idx) (W : X.Opens) (b : Γ(X, W)),
      φ.app W b = 0 → (g idx).app W b = 0 := by
    intro idx
    obtain ⟨k, rfl⟩ := e.symm.surjective idx
    intro W b hb
    exact sigmaDesc_image_app_eq_zero Z f k W b hb
  have hφ_dom : IsSchemeTheoreticallyDominant φ := by
    refine ⟨Scheme.IdealSheafData.ext_of_iSup_eq_top U hU_cover fun i ↦ ?_⟩
    rw [φ.ker_apply (U i), Scheme.IdealSheafData.ideal_bot, Pi.bot_apply, eq_bot_iff]
    intro b hb
    rw [RingHom.mem_ker] at hb
    rw [← hS_inf i]
    refine mem_finset_inf_of_forall (S i) fun q hqS ↦ ?_
    exact mem_of_specMap_quotient_fromSpec_app_eq_zero (U i).2 q b
      (hgb_idx ⟨i, q, hqS⟩ (U i).1 b hb)
  exact ⟨r, Y, ι, hι_closed, hY_prim, hsurj, fun W ↦ φ.app_injective W⟩

end OMA.S_mo_30838_c2

theorem OMA.solution : type_of% @OMA.S_mo_30838_c2.main :=
  ⟨OMA.S_mo_30838_c2.hasPrimaryDecomposition_of_isNoetherian, OMA.S_mo_30838_c2.isPrimaryScheme_Spec⟩
