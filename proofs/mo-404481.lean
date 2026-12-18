import OMAStatements.S_mo_404481

open OMA.S_mo_404481
open CategoryTheory Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj

universe u

noncomputable section

private def pbIso {X Y : Scheme.{u}} (g : X ⟶ Y) {L₁ L₂ : Y.Modules} (e : L₁ ≅ L₂) :
    pb g L₁ ≅ pb g L₂ :=
  (Scheme.Modules.pullback g).mapIso e

private def pbComp {X Y Z : Scheme.{u}} (g : X ⟶ Y) (h : Y ⟶ Z) (L : Z.Modules) :
    pb (g ≫ h) L ≅ pb g (pb h L) :=
  ((Scheme.Modules.pullbackComp g h).app L).symm

private def pbId {X : Scheme.{u}} (L : X.Modules) :
    pb (𝟙 X) L ≅ L :=
  (Scheme.Modules.pullbackId X).app L

private def pbCongr {X Y : Scheme.{u}} {g₁ g₂ : X ⟶ Y} (h : g₁ = g₂) (L : Y.Modules) :
    pb g₁ L ≅ pb g₂ L :=
  (Scheme.Modules.pullbackCongr h).app L

private lemma trivial_of_iso {X : Scheme.{u}} {L₁ L₂ : X.Modules} (e : L₁ ≅ L₂)
    (h : Trivial L₂) : Trivial L₁ := by
  obtain ⟨e₂⟩ := h
  exact ⟨e ≪≫ e₂⟩

private lemma trivial_pb {X Y : Scheme.{u}} (g : X ⟶ Y) {L : Y.Modules} (h : Trivial L) :
    Trivial (pb g L) := by
  obtain ⟨e⟩ := h
  have : (SheafOfModules.pushforward g.toRingCatSheafHom).IsRightAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction g).isRightAdjoint
  have : (TopologicalSpace.Opens.map g.base).Final := by
    refine ⟨fun d => ?_⟩
    let topObj : StructuredArrow d (TopologicalSpace.Opens.map g.base) :=
      StructuredArrow.mk (Y := (⊤ : Y.Opens)) (homOfLE le_top)
    have : Nonempty (StructuredArrow d (TopologicalSpace.Opens.map g.base)) := ⟨topObj⟩
    refine zigzag_isConnected fun a b => ?_
    have ha : Zigzag a topObj := Relation.ReflTransGen.single (Or.inl ⟨StructuredArrow.homMk
      (homOfLE le_top) (Subsingleton.elim _ _)⟩)
    have hb : Zigzag b topObj := Relation.ReflTransGen.single (Or.inl ⟨StructuredArrow.homMk
      (homOfLE le_top) (Subsingleton.elim _ _)⟩)
    exact ha.trans hb.symm
  have hiso : IsIso (SheafOfModules.pullbackObjUnitToUnit g.toRingCatSheafHom) := by
    rw [isIso_iff_coyoneda_map_bijective]
    intro M
    rw [← ((SheafOfModules.pullbackPushforwardAdjunction g.toRingCatSheafHom).homEquiv _ _).bijective.of_comp_iff',
      ← (SheafOfModules.unitHomEquiv _).bijective.of_comp_iff']
    convert! (SheafOfModules.bijective_pushforwardSections g.toRingCatSheafHom M).comp
      (SheafOfModules.unitHomEquiv _).bijective
    ext f : 1
    dsimp
    exact (congrArg ((SheafOfModules.pushforward g.toRingCatSheafHom).obj M).unitHomEquiv
      ((Adjunction.homEquiv_naturality_right
        (SheafOfModules.pullbackPushforwardAdjunction g.toRingCatSheafHom)
        (SheafOfModules.pullbackObjUnitToUnit g.toRingCatSheafHom) f).trans
      (congrArg (· ≫ (SheafOfModules.pushforward g.toRingCatSheafHom).map f)
        (SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
          g.toRingCatSheafHom)))).trans
      (SheafOfModules.pushforwardSections_unitHomEquiv g.toRingCatSheafHom f).symm
  exact ⟨pbIso g e ≪≫ @asIso _ _ _ _ _ hiso⟩

private lemma isLineBundle_of_iso {X : Scheme.{u}} {L₁ L₂ : X.Modules} (e : L₁ ≅ L₂)
    (h : IsLineBundle L₂) : IsLineBundle L₁ := by
  intro x
  obtain ⟨U, hx, hU⟩ := h x
  exact ⟨U, hx, trivial_of_iso (pbIso U.ι e) hU⟩

private lemma isLineBundle_pb {X Y : Scheme.{u}} (g : X ⟶ Y) {L : Y.Modules}
    (h : IsLineBundle L) : IsLineBundle (pb g L) := by
  intro x
  obtain ⟨U, hx, hU⟩ := h (g.base x)
  refine ⟨g ⁻¹ᵁ U, hx, ?_⟩
  have hcomm : (g ⁻¹ᵁ U).ι ≫ g = g.resLE U (g ⁻¹ᵁ U) le_rfl ≫ U.ι :=
    (Scheme.Hom.resLE_comp_ι g le_rfl).symm
  have e : pb (g ⁻¹ᵁ U).ι (pb g L) ≅ pb (g.resLE U (g ⁻¹ᵁ U) le_rfl) (pb U.ι L) :=
    (pbComp (g ⁻¹ᵁ U).ι g L).symm ≪≫ pbCongr hcomm L ≪≫ pbComp (g.resLE U (g ⁻¹ᵁ U) le_rfl) U.ι L
  exact trivial_of_iso e (trivial_pb (g.resLE U (g ⁻¹ᵁ U) le_rfl) hU)

private lemma fiberwiseAlgTrivial_of_iso {T : Scheme.{u}} {F : PointedFamily T}
    {L₁ L₂ : F.total.Modules} (e : L₁ ≅ L₂) (h : FiberwiseAlgTrivial F L₂) :
    FiberwiseAlgTrivial F L₁ := by
  intro k _ _ t
  obtain ⟨C, c, h1, h2, h3, x, y, hx, hy, M, hM, ⟨eM⟩, htriv⟩ := h k t
  exact ⟨C, c, h1, h2, h3, x, y, hx, hy, M, hM,
    ⟨eM ≪≫ (pbIso (pullback.fst F.proj t) e).symm⟩, htriv⟩

private lemma isPicZero_of_iso {T : Scheme.{u}} {F : PointedFamily T}
    {L₁ L₂ : F.total.Modules} (e : L₁ ≅ L₂) (h : IsPicZero F L₂) :
    IsPicZero F L₁ :=
  ⟨isLineBundle_of_iso e h.1,
   trivial_of_iso (pbIso F.zero e) h.2.1,
   fiberwiseAlgTrivial_of_iso e h.2.2⟩

private lemma isPicZero_pb_family {T₁ T₂ : Scheme.{u}}
    {F₁ : PointedFamily T₁} {F₂ : PointedFamily T₂}
    (φ : F₁.total ⟶ F₂.total) (ψ : T₁ ⟶ T₂)
    (hproj : φ ≫ F₂.proj = F₁.proj ≫ ψ)
    (hzero : F₁.zero ≫ φ = ψ ≫ F₂.zero)
    {L : F₂.total.Modules} (hL : IsPicZero F₂ L) :
    IsPicZero F₁ (pb φ L) := by
  refine ⟨isLineBundle_pb φ hL.1, ?_, ?_⟩
  · have e : pb F₁.zero (pb φ L) ≅ pb ψ (pb F₂.zero L) :=
      (pbComp F₁.zero φ L).symm ≪≫ pbCongr hzero L ≪≫ pbComp ψ F₂.zero L
    exact trivial_of_iso e (trivial_pb ψ hL.2.1)
  · intro k _ _ t
    obtain ⟨C, c, h1, h2, h3, x, y, hx, hy, M, hM, ⟨eM⟩, htriv⟩ := hL.2.2 k (t ≫ ψ)
    let q : pullback F₁.proj (c ≫ t) ⟶ pullback F₂.proj (c ≫ t ≫ ψ) :=
      pullback.map F₁.proj (c ≫ t) F₂.proj (c ≫ t ≫ ψ) φ (𝟙 C) ψ
        hproj.symm (by simp [Category.assoc])
    let q0 : pullback F₁.proj t ⟶ pullback F₂.proj (t ≫ ψ) :=
      pullback.map F₁.proj t F₂.proj (t ≫ ψ) φ (𝟙 (Spec (.of k))) ψ
        hproj.symm (by simp)
    have hqx : along F₁.proj t (c ≫ t) x (by simp [← Category.assoc, hx]) ≫ q =
        q0 ≫ along F₂.proj (t ≫ ψ) (c ≫ t ≫ ψ) x (by simp [← Category.assoc, hx]) := by
      apply pullback.hom_ext
      · simp only [along, q, q0, pullback.map, Category.assoc,
          pullback.lift_fst, pullback.lift_fst_assoc, Category.comp_id]
      · simp only [along, q, q0, pullback.map, Category.assoc,
          pullback.lift_snd, pullback.lift_snd_assoc, Category.comp_id]
    have hqy : along F₁.proj t (c ≫ t) y (by simp [← Category.assoc, hy]) ≫ q =
        q0 ≫ along F₂.proj (t ≫ ψ) (c ≫ t ≫ ψ) y (by simp [← Category.assoc, hy]) := by
      apply pullback.hom_ext
      · simp only [along, q, q0, pullback.map, Category.assoc,
          pullback.lift_fst, pullback.lift_fst_assoc, Category.comp_id]
      · simp only [along, q, q0, pullback.map, Category.assoc,
          pullback.lift_snd, pullback.lift_snd_assoc, Category.comp_id]
    have hq0 : q0 ≫ pullback.fst F₂.proj (t ≫ ψ) = pullback.fst F₁.proj t ≫ φ :=
      pullback.lift_fst _ _ _
    refine ⟨C, c, h1, h2, h3, x, y, hx, hy, pb q M, isLineBundle_pb q hM, ⟨?_⟩, ?_⟩
    · exact (pbComp _ q M).symm ≪≫ pbCongr hqx M ≪≫ pbComp q0 _ M ≪≫
        pbIso q0 eM ≪≫ (pbComp q0 _ L).symm ≪≫ pbCongr hq0 L ≪≫ pbComp _ φ L
    · have ey : pb (along F₁.proj t (c ≫ t) y (by simp [← Category.assoc, hy])) (pb q M) ≅
          pb q0 (pb (along F₂.proj (t ≫ ψ) (c ≫ t ≫ ψ) y (by simp [← Category.assoc, hy])) M) :=
        (pbComp _ q M).symm ≪≫ pbCongr hqy M ≪≫ pbComp q0 _ M
      exact trivial_of_iso ey (trivial_pb q0 htriv)

private lemma abelianScheme_baseChange_zero {S R : Scheme.{u}} (f : S ⟶ R) (A : AbelianScheme R) :
    (A.baseChange f).zero =
      pullback.lift (f ≫ A.zero) (𝟙 S) (by simp [A.zero_comp]) := by
  apply pullback.hom_ext
  · have hε : (Functor.LaxMonoidal.ε (Over.pullback f)).left ≫ pullback.fst (𝟙 R) f = f := by
      have h1 : (Functor.LaxMonoidal.ε (Over.pullback f)).left ≫ pullback.fst (𝟙 R) f ≫ 𝟙 R =
          (Functor.LaxMonoidal.ε (Over.pullback f)).left ≫ pullback.snd (𝟙 R) f ≫ f := by
        rw [pullback.condition]
      simpa [← Category.assoc, Over.w] using h1
    change (Functor.LaxMonoidal.ε (Over.pullback f) ≫ (Over.pullback f).map η[A.obj]).left ≫
        pullback.fst A.obj.hom f =
      pullback.lift (f ≫ A.zero) (𝟙 S) _ ≫ pullback.fst A.obj.hom f
    rw [Over.comp_left, Category.assoc, pullback.lift_fst]
    have hmap : ((Over.pullback f).map η[A.obj]).left ≫ pullback.fst A.obj.hom f =
        pullback.fst (𝟙 R) f ≫ A.zero :=
      pullback.lift_fst _ _ _
    rw [hmap, ← Category.assoc, hε]
  · exact (A.baseChange f).zero_comp.trans (pullback.lift_snd _ _ _).symm

private def baseChangeFamilyIso {S R T : Scheme.{u}} (f : S ⟶ R) (A : AbelianScheme R)
    (t : T ⟶ S) :
    ((A.baseChange f).family t).total ≅ (A.family (t ≫ f)).total :=
  pullbackLeftPullbackSndIso A.obj.hom f t

theorem OMA.solution : type_of% @OMA.S_mo_404481.main := by
  intro S₁ S₂ f A₁ D₁ A₂ D₂ P₁ P₂ pol₂ m
  dsimp only
  set totalMap := (underlying m).left ≫ pullback.fst A₂.obj.hom f
  have htotal : totalMap ≫ A₂.obj.hom = A₁.obj.hom ≫ f :=
    (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) pullback.condition).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) (Over.w (underlying m)))))
  refine ⟨?_, ?_, ?_⟩
  · intro g
    constructor
    · intro hg
      have h1 : A₁.zero ≫ (totalMap ≫ A₂.obj.hom) = A₁.zero ≫ (A₁.obj.hom ≫ g) := by rw [hg]
      rw [htotal, ← Category.assoc, ← Category.assoc, A₁.zero_comp, Category.id_comp,
        Category.id_comp] at h1
      exact h1.symm
    · intro hg
      rw [hg, htotal]
  · refine ⟨underlying m, rfl, ?_⟩
    intro m' hm'
    ext
    apply pullback.hom_ext
    · exact hm'
    · exact (Over.w m').trans (Over.w (underlying m)).symm
  · -- Construct Q : PicZeroPresentation (A₂.baseChange f) (D₂.baseChange f)
    have hbp_proj : bothProjections f A₂ D₂ ≫ (A₂.family D₂.obj.hom).proj =
        ((A₂.baseChange f).family (D₂.baseChange f).obj.hom).proj ≫ pullback.fst D₂.obj.hom f :=
      pullback.lift_snd _ _ _
    have hbp_zero : ((A₂.baseChange f).family (D₂.baseChange f).obj.hom).zero ≫
        bothProjections f A₂ D₂ =
        pullback.fst D₂.obj.hom f ≫ (A₂.family D₂.obj.hom).zero := by
      apply pullback.hom_ext
      · refine (Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
        refine (pullback.lift_fst_assoc _ _ _ _).trans ?_
        rw [abelianScheme_baseChange_zero]
        exact (Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
            ((Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ A₂.zero) pullback.condition.symm).trans
                ((Category.assoc _ _ _).trans
                  ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _).symm).trans
                    (Category.assoc _ _ _).symm)))))
      · exact (Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
            ((pullback.lift_snd_assoc _ _ _ _).trans
              ((Category.id_comp _).trans
                ((Category.comp_id _).symm.trans
                  ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _).symm).trans
                    (Category.assoc _ _ _).symm)))))
    let Q : PicZeroPresentation (A₂.baseChange f) (D₂.baseChange f) :=
      { universal := pb (bothProjections f A₂ D₂) P₂.universal
        good := isPicZero_pb_family (bothProjections f A₂ D₂) (pullback.fst D₂.obj.hom f)
          hbp_proj hbp_zero P₂.good
        classifies := by
          intro T t L hL
          let e := baseChangeFamilyIso f A₂ t
          have he_hom_proj : e.hom ≫ (A₂.family (t ≫ f)).proj =
              ((A₂.baseChange f).family t).proj :=
            pullbackLeftPullbackSndIso_hom_snd A₂.obj.hom f t
          have he_inv_proj : e.inv ≫ ((A₂.baseChange f).family t).proj =
              (A₂.family (t ≫ f)).proj ≫ 𝟙 T := by
            rw [← he_hom_proj, Iso.inv_hom_id_assoc, Category.comp_id]
          have he_hom_zero : ((A₂.baseChange f).family t).zero ≫ e.hom =
              (A₂.family (t ≫ f)).zero := by
            apply pullback.hom_ext
            · refine (Category.assoc _ _ _).trans
                ((congrArg (_ ≫ ·) (pullbackLeftPullbackSndIso_hom_fst A₂.obj.hom f t)).trans ?_)
              refine (pullback.lift_fst_assoc _ _ _ _).trans ?_
              rw [abelianScheme_baseChange_zero]
              exact (Category.assoc _ _ _).trans
                ((congrArg (t ≫ ·) (pullback.lift_fst _ _ _)).trans
                  ((Category.assoc _ _ _).symm.trans (pullback.lift_fst _ _ _).symm))
            · exact (Category.assoc _ _ _).trans
                ((congrArg (_ ≫ ·) (pullbackLeftPullbackSndIso_hom_snd A₂.obj.hom f t)).trans
                  ((pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm))
          have he_inv_zero : (A₂.family (t ≫ f)).zero ≫ e.inv =
              𝟙 T ≫ ((A₂.baseChange f).family t).zero := by
            rw [← he_hom_zero, Category.assoc, e.hom_inv_id, Category.comp_id, Category.id_comp]
          have hL' : IsPicZero (A₂.family (t ≫ f)) (pb e.inv L) :=
            isPicZero_pb_family e.inv (𝟙 T) he_inv_proj he_inv_zero hL
          obtain ⟨d₂, ⟨hd₂⟩, hd₂_uniq⟩ := P₂.classifies (t ≫ f) (pb e.inv L) hL'
          let d : Over.mk t ⟶ (D₂.baseChange f).obj :=
            Over.homMk (pullback.lift d₂.left t (by exact Over.w d₂)) (pullback.lift_snd _ _ _)
          let projD (d' : Over.mk t ⟶ (D₂.baseChange f).obj) : Over.mk (t ≫ f) ⟶ D₂.obj :=
            let d'L : T ⟶ pullback D₂.obj.hom f := d'.left
            Over.homMk (d'L ≫ pullback.fst D₂.obj.hom f)
              (by
                rw [Category.assoc, pullback.condition, ← Category.assoc]
                exact congrArg (· ≫ f) (Over.w d'))
          have hcomm_d : ∀ (d' : Over.mk t ⟶ (D₂.baseChange f).obj),
              pointMap (A₂.baseChange f) d' ≫ bothProjections f A₂ D₂ =
              e.hom ≫ pointMap A₂ (projD d') := by
            intro d'
            apply pullback.hom_ext
            · dsimp only [pointMap, bothProjections, familyMap, e, baseChangeFamilyIso,
                AbelianScheme.family, projD]
              simp only [pullback.map, Category.assoc, pullback.lift_fst, Category.comp_id]
              exact (pullback.lift_fst_assoc _ _ _ _).trans
                (pullbackLeftPullbackSndIso_hom_fst _ _ _).symm
            · dsimp only [pointMap, bothProjections, familyMap, e, baseChangeFamilyIso,
                AbelianScheme.family, projD]
              simp only [pullback.map, Category.assoc, pullback.lift_snd]
              exact (pullback.lift_snd_assoc _ _ _ _).trans
                ((Category.assoc _ _ _).trans
                  (pullbackLeftPullbackSndIso_hom_snd_assoc _ _ _ _).symm)
          refine ⟨d, ⟨?_⟩, ?_⟩
          · have hd_eq : projD d = d₂ := by
              ext
              exact pullback.lift_fst _ _ _
            have h1 : L ≅ pb e.hom (pb e.inv L) :=
              (pbId L).symm ≪≫ pbCongr e.hom_inv_id.symm L ≪≫ pbComp e.hom e.inv L
            have h2 : pb e.hom (pb e.inv L) ≅
                pb e.hom (pb (pointMap A₂ d₂) P₂.universal) := pbIso e.hom hd₂
            have h3 : pb e.hom (pb (pointMap A₂ d₂) P₂.universal) ≅
                pb (pointMap (A₂.baseChange f) d) (pb (bothProjections f A₂ D₂) P₂.universal) :=
              (pbComp e.hom (pointMap A₂ d₂) P₂.universal).symm ≪≫
                pbCongr (by rw [← hd_eq]; exact (hcomm_d d).symm) P₂.universal ≪≫
                pbComp (pointMap (A₂.baseChange f) d) (bothProjections f A₂ D₂) P₂.universal
            exact h1 ≪≫ h2 ≪≫ h3
          · intro d' ⟨hd'⟩
            let d₂' : Over.mk (t ≫ f) ⟶ D₂.obj := projD d'
            have hd₂'_iso : Nonempty (pb e.inv L ≅ pb (pointMap A₂ d₂') P₂.universal) := by
              refine ⟨pbIso e.inv hd' ≪≫
                (pbComp e.inv (pointMap (A₂.baseChange f) d') _).symm ≪≫
                pbIso (e.inv ≫ pointMap (A₂.baseChange f) d') (Iso.refl _) ≪≫ ?_⟩
              have hcomp : (e.inv ≫ pointMap (A₂.baseChange f) d') ≫ bothProjections f A₂ D₂ =
                  pointMap A₂ d₂' := by
                rw [Category.assoc, hcomm_d d', Iso.inv_hom_id_assoc]
              exact (pbComp _ (bothProjections f A₂ D₂) P₂.universal).symm ≪≫
                pbCongr hcomp P₂.universal
            have heq₂ : d₂' = d₂ := hd₂_uniq d₂' hd₂'_iso
            ext
            apply pullback.hom_ext
            · exact (congrArg CommaMorphism.left heq₂).trans (pullback.lift_fst _ _ _).symm
            · exact (Over.w d').trans (Over.w d).symm }
    refine ⟨Q, ⟨Iso.refl _⟩, ?_⟩
    -- Now construct unique d : (D₂.baseChange f).obj ⟶ D₁.obj
    have hm_zero : A₁.zero ≫ (underlying m).left = (A₂.baseChange f).zero :=
      congrArg CommaMorphism.left (IsMonHom.one_hom (f := m.hom.hom.hom))
    have hpm_proj : pairMap (A := A₁) (B := A₂.baseChange f) (underlying m)
        (𝟙 (D₂.baseChange f).obj) ≫ ((A₂.baseChange f).family (D₂.baseChange f).obj.hom).proj =
        (A₁.family (D₂.baseChange f).obj.hom).proj ≫ 𝟙 (D₂.baseChange f).obj.left := by
      dsimp only [pairMap, familyMap, AbelianScheme.family]
      rw [pullback.map, pullback.lift_snd, Over.id_left]
    have hpm_zero : (A₁.family (D₂.baseChange f).obj.hom).zero ≫
        pairMap (A := A₁) (B := A₂.baseChange f) (underlying m) (𝟙 (D₂.baseChange f).obj) =
        𝟙 (D₂.baseChange f).obj.left ≫ ((A₂.baseChange f).family (D₂.baseChange f).obj.hom).zero := by
      apply pullback.hom_ext
      · dsimp only [pairMap, familyMap, AbelianScheme.family]
        rw [pullback.map, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
          Category.id_comp, pullback.lift_fst, Category.assoc, hm_zero]
      · dsimp only [pairMap, familyMap, AbelianScheme.family]
        rw [pullback.map, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
          Category.assoc, pullback.lift_snd, Over.id_left, Category.id_comp]
    have hL_trans : IsPicZero (A₁.family (D₂.baseChange f).obj.hom)
        (pb (pairMap (A := A₁) (B := A₂.baseChange f) (underlying m)
          (𝟙 (D₂.baseChange f).obj)) Q.universal) :=
      isPicZero_pb_family _ (𝟙 _) hpm_proj hpm_zero Q.good
    obtain ⟨d, hd_iso, hd_uniq⟩ := P₁.classifies (D₂.baseChange f).obj.hom _ hL_trans
    refine ⟨d, ⟨?_, ?_⟩, ?_⟩
    · exact hd_iso
    · intro p
      let q : A₁.obj ⟶ (D₂.baseChange f).obj :=
        underlying m ≫ (Over.pullback f).map (underlying pol₂.hom)
      have hpair : pairMap (A := A₁) (B := A₂.baseChange f) (underlying m) q =
          pointMap A₁ (Over.homMk q.left (Over.w q)) ≫
            pairMap (A := A₁) (B := A₂.baseChange f) (underlying m) (𝟙 (D₂.baseChange f).obj) := by
        apply pullback.hom_ext
        · dsimp only [pairMap, pointMap, familyMap, AbelianScheme.family]
          rw [pullback.map, pullback.map, pullback.map, Category.assoc,
            pullback.lift_fst, pullback.lift_fst, pullback.lift_fst_assoc,
            Category.comp_id]
        · dsimp only [pairMap, pointMap, familyMap, AbelianScheme.family]
          rw [pullback.map, pullback.map, pullback.map, Category.assoc,
            pullback.lift_snd, pullback.lift_snd, pullback.lift_snd_assoc,
            Over.id_left, Category.comp_id]
          rfl
      have hpt : pointMap A₁ (Over.homMk q.left (Over.w q)) ≫
          pointMap A₁ (Over.homMk d.left (Over.w d)) =
          pointMap A₁ (Over.homMk (q ≫ d).left (Over.w (q ≫ d))) := by
        apply pullback.hom_ext
        · dsimp only [pointMap, familyMap, AbelianScheme.family, AbelianScheme.obj]
          rw [pullback.map, pullback.map, pullback.map, Category.assoc,
            pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_fst,
            Category.comp_id, Category.comp_id]
        · dsimp only [pointMap, familyMap, AbelianScheme.family, AbelianScheme.obj]
          rw [pullback.map, pullback.map, pullback.map, Category.assoc,
            pullback.lift_snd, pullback.lift_snd_assoc, pullback.lift_snd,
            Category.assoc]
          rfl
      have hpb_q : Nonempty (pb (pairMap (A := A₁) (B := A₂.baseChange f) (underlying m) q)
          Q.universal ≅ pb (pointMap A₁ (Over.homMk (q ≫ d).left (Over.w (q ≫ d)))) P₁.universal) := by
        obtain ⟨ed⟩ := hd_iso
        refine ⟨pbCongr hpair Q.universal ≪≫
          pbComp (pointMap A₁ (Over.homMk q.left (Over.w q))) _ Q.universal ≪≫
          pbIso _ ed ≪≫
          (pbComp (pointMap A₁ (Over.homMk q.left (Over.w q))) _ P₁.universal).symm ≪≫
          pbCongr hpt P₁.universal⟩
      constructor
      · intro hp
        have hpic : IsPicZero (A₁.family A₁.obj.hom)
            (pb (pairMap (A := A₁) (B := A₂.baseChange f) (underlying m) q) Q.universal) := by
          obtain ⟨ep⟩ := hp
          have hp_proj : pointMap A₁ (Over.homMk p.left (Over.w p)) ≫
              (A₁.family D₁.obj.hom).proj = (A₁.family A₁.obj.hom).proj ≫ p.left := by
            dsimp only [pointMap, familyMap, AbelianScheme.family, AbelianScheme.obj]
            exact pullback.lift_snd _ _ _
          have hp_zero : (A₁.family A₁.obj.hom).zero ≫
              pointMap A₁ (Over.homMk p.left (Over.w p)) =
              p.left ≫ (A₁.family D₁.obj.hom).zero := by
            apply pullback.hom_ext
            · dsimp only [pointMap, familyMap, AbelianScheme.family, AbelianScheme.obj]
              rw [pullback.map, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
                Category.comp_id, Category.assoc, pullback.lift_fst, ← Category.assoc, Over.w p]
            · dsimp only [pointMap, familyMap, AbelianScheme.family, AbelianScheme.obj]
              rw [pullback.map, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
                Category.assoc, pullback.lift_snd, Category.id_comp, Category.comp_id]
              rfl
          exact isPicZero_of_iso ep (isPicZero_pb_family _ p.left hp_proj hp_zero P₁.good)
        obtain ⟨u, _, hu_uniq⟩ := P₁.classifies A₁.obj.hom _ hpic
        have h1 : Over.homMk p.left (Over.w p) = u := hu_uniq _ hp
        have h2 : Over.homMk (q ≫ d).left (Over.w (q ≫ d)) = u := hu_uniq _ hpb_q
        have h3 : Over.homMk p.left (Over.w p) = Over.homMk (q ≫ d).left (Over.w (q ≫ d)) :=
          h1.trans h2.symm
        ext
        exact congrArg CommaMorphism.left h3
      · intro hp
        rw [hp]
        exact hpb_q
    · intro d' ⟨hd', _⟩
      exact hd_uniq d' hd'

end
