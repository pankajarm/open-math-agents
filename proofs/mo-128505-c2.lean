import OMAStatements.S_mo_128505_c2

open CategoryTheory Opposite CategoryTheory.Bicategory
open CategoryTheory.Pseudofunctor CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat

namespace CoverReflection
universe u v u' v' t
variable {C : Type u} [Category.{v} C]
  {F G : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'}}
  (a : Pseudofunctor.StrongTrans F G)

abbrev fib (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'}) (X : C) :=
  F.obj (.mk (op X))

abbrev atF (X : C) := (a.app (.mk (op X))).toFunctor

abbrev res (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'}) {X Y : C} (f : Y ⟶ X) :=
  (F.map f.op.toLoc).toFunctor

def cmp {X Y : C} (f : Y ⟶ X) : res F f ⋙ atF a Y ≅ atF a X ⋙ res G f :=
  Cat.Hom.toNatIso (a.naturality f.op.toLoc)

abbrev assocIso (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'})
    {X Y Z : C} (f : Y ⟶ X) (g : Z ⟶ Y) (k : Z ⟶ X) (e : g ≫ f = k) :
    res F k ≅ res F f ⋙ res F g :=
  Cat.Hom.toNatIso (F.mapComp' f.op.toLoc g.op.toLoc k.op.toLoc
    (by subst k; rfl))

lemma coherence {X Y Z : C} (f : Y ⟶ X) (g : Z ⟶ Y) (k : Z ⟶ X) (e : g ≫ f = k)
    (M : fib F X) :
    (cmp a k).hom.app M ≫ (assocIso G f g k e).hom.app ((atF a X).obj M) =
    (atF a Z).map ((assocIso F f g k e).hom.app M) ≫
      (cmp a g).hom.app ((res F f).obj M) ≫ (res G g).map ((cmp a f).hom.app M) := by
  subst k
  have h := congrArg (fun t => (Cat.Hom₂.toNatTrans t).app M)
    (a.naturality_comp f.op.toLoc g.op.toLoc)
  change _ ≫ _ = _ ≫ 𝟙 _ ≫ _ ≫ 𝟙 _ ≫ _ ≫ 𝟙 _ at h
  simp only [Category.id_comp, Category.comp_id] at h
  unfold assocIso
  erw [G.mapComp'_eq_mapComp f.op.toLoc g.op.toLoc, F.mapComp'_eq_mapComp f.op.toLoc g.op.toLoc]
  exact h

lemma coherenceInv {X Y Z : C} (f : Y ⟶ X) (g : Z ⟶ Y) (k : Z ⟶ X) (e : g ≫ f = k)
    (M : fib F X) :
    (assocIso G f g k e).hom.app ((atF a X).obj M) ≫ (res G g).map ((cmp a f).inv.app M) =
    (cmp a k).inv.app M ≫ (atF a Z).map ((assocIso F f g k e).hom.app M) ≫
      (cmp a g).hom.app ((res F f).obj M) := by
  rw [← cancel_epi ((cmp a k).hom.app M), ← Category.assoc, coherence a f g k e M]
  simp [Category.assoc, ← Functor.map_comp]

lemma coherenceBack {X Y Z : C} (f : Y ⟶ X) (g : Z ⟶ Y) (k : Z ⟶ X) (e : g ≫ f = k)
    (M : fib F X) :
    (res G g).map ((cmp a f).hom.app M) ≫
      (assocIso G f g k e).inv.app ((atF a X).obj M) =
    (cmp a g).inv.app ((res F f).obj M) ≫
      (atF a Z).map ((assocIso F f g k e).inv.app M) ≫ (cmp a k).hom.app M := by
  rw [← cancel_mono ((assocIso G f g k e).hom.app ((atF a X).obj M))]
  simp only [Category.assoc, Iso.inv_hom_id_app, coherence a f g k e M]
  rw [← Category.assoc ((atF a Z).map _), ← Functor.map_comp]
  simp

section
variable {U V W Y : C} {M : fib F U} {N : fib F V} {P : fib F W}
def cross (s : Y ⟶ U) (t : Y ⟶ V)
    (φ : (res F s).obj M ⟶ (res F t).obj N) :
    (res G s).obj ((atF a U).obj M) ⟶ (res G t).obj ((atF a V).obj N) :=
  (cmp a s).inv.app M ≫ (atF a Y).map φ ≫ (cmp a t).hom.app N

lemma cross_id (s : Y ⟶ U) (M : fib F U) :
    cross a s s (𝟙 ((res F s).obj M)) = 𝟙 _ := by simp [cross]

lemma cross_comp (s : Y ⟶ U) (t : Y ⟶ V) (r : Y ⟶ W)
    (φ : (res F s).obj M ⟶ (res F t).obj N)
    (ψ : (res F t).obj N ⟶ (res F r).obj P) :
    cross a s r (φ ≫ ψ) = cross a s t φ ≫ cross a t r ψ := by
  simp [cross]

lemma cross_res {M' : fib F U} (s : Y ⟶ U) (φ : M ⟶ M') :
    cross a s s ((res F s).map φ) = (res G s).map ((atF a U).map φ) := by
  unfold cross
  rw [← Category.assoc]
  change ((cmp a s).inv.app M ≫ (res F s ⋙ atF a Y).map φ) ≫ _ = _
  rw [← (cmp a s).inv.naturality φ, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  rfl

lemma cross_inj (s : Y ⟶ U) (t : Y ⟶ V) [(atF a Y).Faithful]
    {φ ψ : (res F s).obj M ⟶ (res F t).obj N}
    (e : cross a s t φ = cross a s t ψ) : φ = ψ := by
  unfold cross at e
  apply (atF a Y).map_injective
  exact (cancel_mono _).mp ((cancel_epi _).mp e)

lemma cross_pull (s : Y ⟶ U) (t : Y ⟶ V)
    (φ : (res F s).obj M ⟶ (res F t).obj N) {Z : C} (g : Z ⟶ Y)
    (gs : Z ⟶ U) (gt : Z ⟶ V) (hs : g ≫ s = gs) (ht : g ≫ t = gt) :
    cross a gs gt (pullHom φ g gs gt hs ht) =
      pullHom (cross a s t φ) g gs gt hs ht := by
  change cross a gs gt ((assocIso F s g gs hs).hom.app M ≫ (res F g).map φ ≫
    (assocIso F t g gt ht).inv.app N) =
    (assocIso G s g gs hs).hom.app _ ≫ (res G g).map (cross a s t φ) ≫
    (assocIso G t g gt ht).inv.app _
  unfold cross
  simp only [Functor.map_comp, Category.assoc]
  rw [← Category.assoc ((assocIso G s g gs hs).hom.app _), coherenceInv, coherenceBack]
  have h := (cmp a g).hom.naturality φ
  change (atF a Z).map ((res F g).map φ) ≫ _ = _ ≫ (res G g).map ((atF a Y).map φ) at h
  simp only [Category.assoc]
  rw [← Category.assoc ((cmp a g).hom.app _), ← h]
  simp
end

variable {ι : Type t} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}

def pushObj (D : F.DescentData f) : G.DescentData f where
  obj i := (atF a (X i)).obj (D.obj i)
  hom Y q i j s t hs ht := cross a s t (D.hom q s t hs ht)
  pullHom_hom Y' Y g q q' hq i j s t hs ht gs gt hgs hgt := by
    rw [← cross_pull a s t _ g gs gt hgs hgt, D.pullHom_hom g q q' hq s t hs ht gs gt hgs hgt]
  hom_self Y q i s hs := by rw [D.hom_self q s hs, cross_id]
  hom_comp Y q i j k s t r hs ht hr := by
    rw [← cross_comp, D.hom_comp q s t r hs ht hr]

def push (f : ∀ i, X i ⟶ S) : F.DescentData f ⥤ G.DescentData f where
  obj := pushObj a
  map {D E} m :=
    { hom i := (atF a (X i)).map (m.hom i)
      comm Y q i j s t hs ht := by
        change (res G s).map ((atF a (X i)).map (m.hom i)) ≫
          cross a s t (E.hom q s t hs ht) = cross a s t (D.hom q s t hs ht) ≫
          (res G t).map ((atF a (X j)).map (m.hom j))
        rw [← cross_res, ← cross_res a t, ← cross_comp, ← cross_comp,
          m.comm q s t hs ht] }
  map_id D := DescentData.hom_ext (fun i => (atF a (X i)).map_id _)
  map_comp m n := DescentData.hom_ext (fun i => (atF a (X i)).map_comp _ _)

variable (f) (h : ∀ (i : ι) (Y : C) (_ : Y ⟶ X i), (atF a Y).IsEquivalence)

include h in
lemma faithful : (push a f).Faithful where
  map_injective {D E} m n e := by
    apply DescentData.hom_ext
    intro i
    have := h i _ (𝟙 _)
    apply (atF a (X i)).map_injective
    exact congrArg (fun v : (push a f).obj D ⟶ (push a f).obj E => v.hom i) e

include h in
lemma full : (push a f).Full where
  map_surjective {D E} m := by
    have : ∀ i, (atF a (X i)).IsEquivalence := fun i => h i _ (𝟙 _)
    let u (i : ι) : D.obj i ⟶ E.obj i := (atF a (X i)).preimage (m.hom i)
    have eq (i : ι) : (atF a (X i)).map (u i) = m.hom i := Functor.map_preimage _ _
    refine ⟨{ hom := u, comm := ?_ }, DescentData.hom_ext eq⟩
    intro Y q i j s t hs ht
    have := h i Y s
    apply cross_inj a s t
    rw [cross_comp a s s t, cross_comp a s t t, cross_res, cross_res, eq, eq]
    exact m.comm q s t hs ht

section
variable {U V W Y : C} {M : fib F U} {N : fib F V} {P : fib F W}
    {Z : C} (g : Z ⟶ Y) (s : Y ⟶ U) (t : Y ⟶ V) (r : Y ⟶ W)
    (gs : Z ⟶ U) (gt : Z ⟶ V) (gr : Z ⟶ W)
    (hs : g ≫ s = gs) (ht : g ≫ t = gt) (hr : g ≫ r = gr)

lemma pull_res {M' : fib F U} (φ : M ⟶ M') :
    pullHom ((res F s).map φ) g gs gs hs hs = (res F gs).map φ := by
  change (assocIso F s g gs hs).hom.app _ ≫
    (res F s ⋙ res F g).map φ ≫ (assocIso F s g gs hs).inv.app _ = _
  rw [← Category.assoc, ← (assocIso F s g gs hs).hom.naturality,
    Category.assoc, Iso.hom_inv_id_app, Category.comp_id]

lemma pull_comp (φ : (res F s).obj M ⟶ (res F t).obj N)
    (ψ : (res F t).obj N ⟶ (res F r).obj P) :
    pullHom (φ ≫ ψ) g gs gr hs hr =
      pullHom φ g gs gt hs ht ≫ pullHom ψ g gt gr ht hr := by
  change (assocIso F s g gs hs).hom.app M ≫ (res F g).map (φ ≫ ψ) ≫
    (assocIso F r g gr hr).inv.app P =
    ((assocIso F s g gs hs).hom.app M ≫ (res F g).map φ ≫
    (assocIso F t g gt ht).inv.app N) ≫ (assocIso F t g gt ht).hom.app N ≫
    (res F g).map ψ ≫ (assocIso F r g gr hr).inv.app P
  simp
end

variable {f} in
abbrev transport (D : G.DescentData f) (u : ∀ i, fib G (X i)) (e : ∀ i, u i ≅ D.obj i) :
    G.DescentData f where
  obj := u
  hom Y q i j s t hs ht :=
    (res G s).map (e i).hom ≫ D.hom q s t hs ht ≫ (res G t).map (e j).inv
  pullHom_hom Y' Y g q q' hq i j s t hs ht gs gt hgs hgt := by
    rw [pull_comp g s s t gs gs gt hgs hgs hgt, pull_res, pull_comp g s t t gs gt gt hgs hgt hgt,
      pull_res, D.pullHom_hom g q q' hq s t hs ht gs gt hgs hgt]
  hom_self Y q i s hs := by
    rw [D.hom_self q s hs, Category.id_comp, ← Functor.map_comp, Iso.hom_inv_id, (res G s).map_id]
  hom_comp Y q i j k s t r hs ht hr := by
    simp only [Category.assoc, Iso.map_inv_hom_id_assoc]
    rw [← Category.assoc (D.hom q s t hs ht), D.hom_comp q s t r hs ht hr]

noncomputable def invCross {U V Y : C} (s : Y ⟶ U) (t : Y ⟶ V) [(atF a Y).Full]
    {M : fib F U} {N : fib F V}
    (φ : (res G s).obj ((atF a U).obj M) ⟶ (res G t).obj ((atF a V).obj N)) :
    (res F s).obj M ⟶ (res F t).obj N :=
  (atF a Y).preimage ((cmp a s).hom.app M ≫ φ ≫ (cmp a t).inv.app N)

lemma cross_eq {U V Y : C} (s : Y ⟶ U) (t : Y ⟶ V) [(atF a Y).Full]
    {M : fib F U} {N : fib F V}
    (φ : (res G s).obj ((atF a U).obj M) ⟶ (res G t).obj ((atF a V).obj N)) :
    cross a s t (invCross a s t φ) = φ := by
  simp [cross, invCross]

variable {f} in
noncomputable def liftData
    (localEq : ∀ (i : ι) (Y : C) (_ : Y ⟶ X i), (atF a Y).IsEquivalence)
    (D : G.DescentData f) (u : ∀ i, fib F (X i))
    (e : ∀ i, (atF a (X i)).obj (u i) ≅ D.obj i) : F.DescentData f :=
  let E := transport D (fun i => (atF a (X i)).obj (u i)) e
  { obj := u
    hom Y q i j s t hs ht := by
      have := localEq i Y s
      exact invCross a s t (M := u i) (N := u j) (E.hom q s t hs ht)
    pullHom_hom Y' Y g q q' hq i j s t hs ht gs gt hgs hgt := by
      have := localEq i Y s
      have := localEq i Y' gs
      apply cross_inj a gs gt
      erw [cross_pull a s t _ g gs gt hgs hgt, cross_eq, cross_eq]
      exact E.pullHom_hom g q q' hq s t hs ht gs gt hgs hgt
    hom_self Y q i s hs := by
      have := localEq i Y s
      apply cross_inj a s s
      erw [cross_eq, cross_id]
      exact E.hom_self q s hs
    hom_comp Y q i j k s t r hs ht hr := by
      have := localEq i Y s
      apply cross_inj a s r
      erw [cross_comp a s t r, cross_eq, cross_eq, cross_eq]
      exact E.hom_comp q s t r hs ht hr }

include h in
lemma surjective : (push a f).EssSurj where
  mem_essImage D := by
    have : ∀ i, (atF a (X i)).IsEquivalence := fun i => h i _ (𝟙 _)
    let u (i : ι) := (atF a (X i)).objPreimage (D.obj i)
    let e (i : ι) : (atF a (X i)).obj (u i) ≅ D.obj i :=
      (atF a (X i)).objObjPreimageIso (D.obj i)
    refine ⟨liftData a h D u e, ⟨DescentData.isoMk e ?_⟩⟩
    intro Y q i j s t hs ht
    have := h i Y s
    let m := (res G s).map (e i).hom ≫ D.hom q s t hs ht ≫ (res G t).map (e j).inv
    change _ = cross a s t (invCross a s t (M := u i) (N := u j) m) ≫ (res G t).map (e j).hom
    erw [cross_eq]
    dsimp only [m]
    rw [Category.assoc, Category.assoc, ← (res G t).map_comp, Iso.inv_hom_id,
      (res G t).map_id, Category.comp_id]
    rfl

def comparison (M : fib F S) :
    (push a f).obj ((F.toDescentData f).obj M) ≅
      (G.toDescentData f).obj ((atF a S).obj M) := by
  refine DescentData.isoMk (fun i => (cmp a (f i)).app M) ?_
  intro Y q i j s t hs ht
  change (res G s).map ((cmp a (f i)).hom.app M) ≫
    (assocIso G (f i) s q hs).inv.app ((atF a S).obj M) ≫
    (assocIso G (f j) t q ht).hom.app ((atF a S).obj M) =
      cross a s t ((assocIso F (f i) s q hs).inv.app M ≫ (assocIso F (f j) t q ht).hom.app M) ≫
        (res G t).map ((cmp a (f j)).hom.app M)
  rw [← Category.assoc, coherenceBack]
  unfold cross
  simp only [Category.assoc, coherence, CategoryTheory.Functor.map_comp]

def comparisonIso :
    F.toDescentData f ⋙ push a f ≅ atF a S ⋙ G.toDescentData f :=
  NatIso.ofComponents (comparison a f) (by
    intro M N m
    apply DescentData.hom_ext
    intro i
    exact (cmp a (f i)).hom.naturality m)
end CoverReflection

open CoverReflection

theorem OMA.solution : type_of% @OMA.S_mo_128505_c2.main := by
  intro C inst J F G hF hG a S ι X f hf h
  have := F.isEquivalence_toDescentData f hf
  have := G.isEquivalence_toDescentData f hf
  have : (push a f).IsEquivalence :=
    ⟨faithful a f h, full a f h, surjective a f h⟩
  have := Functor.isEquivalence_of_iso (comparisonIso a f)
  exact Functor.isEquivalence_of_comp_right (atF a S) (G.toDescentData f)
