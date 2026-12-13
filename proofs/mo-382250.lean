import OMAStatements.S_mo_382250

open CategoryTheory CategoryTheory.Limits Opposite

namespace W31Q

universe u v u'

section

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v} D]
  [HasLimitsOfSize.{v, max u v} D]

theorem pbπ (QCoh : Cᵒᵖ ⥤ D) {X Y : Cᵒᵖ ⥤ Type v} (α : X ⟶ Y) (S : Cᵒᵖ) (y : X.obj S) :
    OMA.S_mo_382250.qcohPullback QCoh α ≫
        limit.π (CategoryOfElements.π X ⋙ QCoh) (X.elementsMk S y) =
      limit.π (CategoryOfElements.π Y ⋙ QCoh) (Y.elementsMk S (α.app S y)) := by
  unfold OMA.S_mo_382250.qcohPullback
  exact limit.lift_π _ _

theorem limw (QCoh : Cᵒᵖ ⥤ D) (X : Cᵒᵖ ⥤ Type v) {S T : Cᵒᵖ} (g : S ⟶ T) (x : X.obj S) :
    limit.π (CategoryOfElements.π X ⋙ QCoh) (X.elementsMk S x) ≫ QCoh.map g =
      limit.π (CategoryOfElements.π X ⋙ QCoh) (X.elementsMk T (X.map g x)) :=
  limit.w (CategoryOfElements.π X ⋙ QCoh)
    (CategoryOfElements.homMk (X.elementsMk S x) (X.elementsMk T (X.map g x)) g rfl)

noncomputable def toNat (QCoh : Cᵒᵖ ⥤ D) (Z : D) (X : Cᵒᵖ ⥤ Type v)
    (f : Z ⟶ OMA.S_mo_382250.qcohPrestack QCoh X) : X ⟶ (QCoh ⋙ coyoneda.obj (op Z)) where
  app S := TypeCat.ofHom (fun x => f ≫ limit.π (CategoryOfElements.π X ⋙ QCoh) (X.elementsMk S x))
  naturality S T g := by
    ext x
    change f ≫ limit.π (CategoryOfElements.π X ⋙ QCoh) (X.elementsMk T (X.map g x)) =
      (f ≫ limit.π (CategoryOfElements.π X ⋙ QCoh) (X.elementsMk S x)) ≫ QCoh.map g
    rw [Category.assoc, limw]
    rfl

noncomputable def ofNat (QCoh : Cᵒᵖ ⥤ D) (Z : D) (X : Cᵒᵖ ⥤ Type v)
    (η : X ⟶ (QCoh ⋙ coyoneda.obj (op Z))) : Z ⟶ OMA.S_mo_382250.qcohPrestack QCoh X :=
  limit.lift (CategoryOfElements.π X ⋙ QCoh)
    { pt := Z
      π := { app := fun e => η.app e.1 e.2
             naturality := fun e e' g => by
               have h1 := ConcreteCategory.congr_hom (η.naturality g.1) e.2
               exact (Category.id_comp _).trans
                 ((congrArg (fun y => η.app e'.1 y) g.2).symm.trans h1) } }

theorem ofNat_π (QCoh : Cᵒᵖ ⥤ D) (Z : D) (X : Cᵒᵖ ⥤ Type v)
    (η : X ⟶ (QCoh ⋙ coyoneda.obj (op Z))) (e : X.Elements) :
    ofNat QCoh Z X η ≫ limit.π (CategoryOfElements.π X ⋙ QCoh) e = η.app e.1 e.2 := by
  unfold ofNat
  exact limit.lift_π _ _

theorem toNat_ofNat (QCoh : Cᵒᵖ ⥤ D) (Z : D) (X : Cᵒᵖ ⥤ Type v)
    (η : X ⟶ (QCoh ⋙ coyoneda.obj (op Z))) : toNat QCoh Z X (ofNat QCoh Z X η) = η := by
  ext S x
  exact ofNat_π QCoh Z X η (X.elementsMk S x)

theorem ofNat_toNat (QCoh : Cᵒᵖ ⥤ D) (Z : D) (X : Cᵒᵖ ⥤ Type v)
    (f : Z ⟶ OMA.S_mo_382250.qcohPrestack QCoh X) : ofNat QCoh Z X (toNat QCoh Z X f) = f := by
  apply limit.hom_ext
  intro e
  exact ofNat_π QCoh Z X _ e

noncomputable def eqv (QCoh : Cᵒᵖ ⥤ D) (Z : D) (X : Cᵒᵖ ⥤ Type v) :
    (Z ⟶ OMA.S_mo_382250.qcohPrestack QCoh X) ≃ (X ⟶ (QCoh ⋙ coyoneda.obj (op Z))) where
  toFun := toNat QCoh Z X
  invFun := ofNat QCoh Z X
  left_inv f := ofNat_toNat QCoh Z X f
  right_inv η := toNat_ofNat QCoh Z X η

theorem toNat_pb (QCoh : Cᵒᵖ ⥤ D) (Z : D) {X Y : Cᵒᵖ ⥤ Type v} (α : X ⟶ Y)
    (g : Z ⟶ OMA.S_mo_382250.qcohPrestack QCoh Y)
    (g' : Z ⟶ OMA.S_mo_382250.qcohPrestack QCoh X)
    (h : g ≫ OMA.S_mo_382250.qcohPullback QCoh α = g') :
    α ≫ toNat QCoh Z Y g = toNat QCoh Z X g' := by
  subst h
  ext S x
  change g ≫ limit.π (CategoryOfElements.π Y ⋙ QCoh) (Y.elementsMk S (α.app S x)) =
    (g ≫ OMA.S_mo_382250.qcohPullback QCoh α) ≫
      limit.π (CategoryOfElements.π X ⋙ QCoh) (X.elementsMk S x)
  rw [Category.assoc, pbπ]
  rfl

noncomputable def coc (QCoh : Cᵒᵖ ⥤ D) {I : Type u} [Category.{v} I] {F : I ⥤ (Cᵒᵖ ⥤ Type v)}
    (s : Cone (OMA.S_mo_382250.qcohDiagram QCoh F)) : Cocone F where
  pt := QCoh ⋙ coyoneda.obj (op s.pt)
  ι := { app := fun i => toNat QCoh s.pt (F.obj i) (s.π.app (op i))
         naturality := fun i j f =>
           (toNat_pb QCoh s.pt (F.map f) (s.π.app (op j)) (s.π.app (op i)) (s.w f.op)).trans
             (Category.comp_id _).symm }

theorem uniq_aux (QCoh : Cᵒᵖ ⥤ D) {I : Type u} [Category.{v} I] {F : I ⥤ (Cᵒᵖ ⥤ Type v)}
    {c : Cocone F} (hc : IsColimit c) (s : Cone (OMA.S_mo_382250.qcohDiagram QCoh F))
    (m : s.pt ⟶ OMA.S_mo_382250.qcohPrestack QCoh c.pt)
    (hm : ∀ i : I, m ≫ OMA.S_mo_382250.qcohPullback QCoh (X := F.obj i) (Y := c.pt) (c.ι.app i) =
      s.π.app (op i)) :
    m = ofNat QCoh s.pt c.pt (hc.desc (coc QCoh s)) := by
  have key : toNat QCoh s.pt c.pt m = hc.desc (coc QCoh s) :=
    hc.hom_ext (fun i => (toNat_pb QCoh s.pt (X := F.obj i) (Y := c.pt) (c.ι.app i) m
      (s.π.app (op i)) (hm i)).trans (hc.fac (coc QCoh s) i).symm)
  calc m = ofNat QCoh s.pt c.pt (toNat QCoh s.pt c.pt m) := (ofNat_toNat QCoh s.pt c.pt m).symm
    _ = ofNat QCoh s.pt c.pt (hc.desc (coc QCoh s)) := congrArg (ofNat QCoh s.pt c.pt) key

noncomputable def isLim (QCoh : Cᵒᵖ ⥤ D) {I : Type u} [Category.{v} I] {F : I ⥤ (Cᵒᵖ ⥤ Type v)}
    {c : Cocone F} (hc : IsColimit c) : IsLimit (OMA.S_mo_382250.qcohCoconeCone QCoh c) where
  lift s := ofNat QCoh s.pt c.pt (hc.desc (coc QCoh s))
  fac s j := by
    apply (eqv QCoh s.pt (F.obj j.unop)).injective
    have h1 := toNat_pb QCoh s.pt (X := F.obj j.unop) (Y := c.pt) (c.ι.app j.unop)
      (ofNat QCoh s.pt c.pt (hc.desc (coc QCoh s))) _ rfl
    exact h1.symm.trans ((congrArg (fun t => c.ι.app j.unop ≫ t)
      (toNat_ofNat QCoh s.pt c.pt _)).trans (hc.fac (coc QCoh s) j.unop))
  uniq s m hm := uniq_aux QCoh hc s m (fun i => hm (op i))

end

end W31Q

theorem OMA.solution : type_of% @OMA.S_mo_382250.main := by
  intro C _ D _ _ _ QCoh
  refine ⟨fun Z X => ⟨W31Q.eqv QCoh Z X, fun f S x => rfl⟩, ?_⟩
  intro I _ F c hc
  have hl := W31Q.isLim QCoh hc
  refine ⟨⟨hl⟩, hl.conePointUniqueUpToIso (limit.isLimit _), fun i => ?_⟩
  exact hl.conePointUniqueUpToIso_hom_comp (limit.isLimit _) (op i)
