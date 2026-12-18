import OMAStatements.S_mo_247609

namespace OMA_mo_247609

open OMA.S_mo_247609

-- ============================================================================
-- Helper lemmas: extensionality, IsIso, NatIso, IsEquiv
-- ============================================================================

private lemma functor_ext {C D : SmallCat} {F G : Functor C D}
    (hobj : F.obj = G.obj)
    (hmap : ∀ {X Y : C.Obj} (f : C.Hom X Y),
      @Eq.ndrec (C.Obj → D.Obj) F.obj (fun o => D.Hom (o X) (o Y)) (F.map f) G.obj hobj = G.map f) :
    F = G := by
  cases F with
  | mk Fo Fm _ _ =>
    cases G with
    | mk Go Gm _ _ =>
      dsimp only at hobj hmap
      subst hobj
      congr 1
      funext X Y f
      exact hmap f

private lemma relFunctor_ext {A B : RelCat} {F G : RelFunctor A B}
    (h : F.toFunctor = G.toFunctor) : F = G := by
  cases F; cases G; congr 1

private lemma iso_inv_unique {C : SmallCat} {X Y : C.Obj} {f : C.Hom X Y}
    {g₁ g₂ : C.Hom Y X} (h1 : C.comp f g₁ = C.id X) (h2 : C.comp g₂ f = C.id Y) :
    g₁ = g₂ := by
  have h : C.comp g₂ (C.comp f g₁) = C.comp (C.comp g₂ f) g₁ := (C.comp_assoc g₂ f g₁).symm
  rw [h1, C.comp_id, h2, C.id_comp] at h
  exact h.symm

private def natIsoRefl {C D : SmallCat} (F : Functor C D) : NatIso F F where
  hom X := D.id (F.obj X)
  inv X := D.id (F.obj X)
  hom_inv_id X := D.id_comp _
  inv_hom_id X := D.id_comp _
  naturality f := by rw [D.comp_id, D.id_comp]

private def natIsoWhiskerLeft {C D E : SmallCat} (H : Functor C D) {F G : Functor D E}
    (α : NatIso F G) : NatIso (Functor.comp H F) (Functor.comp H G) where
  hom X := α.hom (H.obj X)
  inv X := α.inv (H.obj X)
  hom_inv_id X := α.hom_inv_id (H.obj X)
  inv_hom_id X := α.inv_hom_id (H.obj X)
  naturality f := α.naturality (H.map f)

private def natIsoWhiskerRight {C D E : SmallCat} {F G : Functor C D}
    (α : NatIso F G) (H : Functor D E) : NatIso (Functor.comp F H) (Functor.comp G H) where
  hom X := H.map (α.hom X)
  inv X := H.map (α.inv X)
  hom_inv_id X := (H.map_comp (α.hom X) (α.inv X)).symm.trans
    ((congrArg H.map (α.hom_inv_id X)).trans (H.map_id _))
  inv_hom_id X := (H.map_comp (α.inv X) (α.hom X)).symm.trans
    ((congrArg H.map (α.inv_hom_id X)).trans (H.map_id _))
  naturality f := (H.map_comp (F.map f) (α.hom _)).symm.trans
    ((congrArg H.map (α.naturality f)).trans (H.map_comp (α.hom _) (G.map f)))

private lemma isEquiv_of_iso_right {C D E : SmallCat} (F : Functor C D) (I : Functor D E)
    (J : Functor E D) (hIJ : Functor.comp I J = Functor.id D)
    (hJI : Functor.comp J I = Functor.id E) :
    IsEquiv F ↔ IsEquiv (Functor.comp F I) := by
  constructor
  · rintro ⟨G, ⟨η⟩, ⟨ε⟩⟩
    refine ⟨Functor.comp J G, ⟨?_⟩, ⟨?_⟩⟩
    · have hcomp : Functor.comp (Functor.comp F I) (Functor.comp J G) = Functor.comp F G := by
        have h1 : Functor.comp (Functor.comp F I) (Functor.comp J G) =
            Functor.comp F (Functor.comp (Functor.comp I J) G) := rfl
        rw [h1, hIJ]; rfl
      rw [hcomp]; exact η
    · have h1 : Functor.comp (Functor.comp J G) (Functor.comp F I) =
          Functor.comp J (Functor.comp (Functor.comp G F) I) := rfl
      rw [h1]
      have h2 := natIsoWhiskerLeft J (natIsoWhiskerRight ε I)
      have h3 : Functor.comp J (Functor.comp (Functor.id D) I) = Functor.id E := hJI
      rw [← h3]
      exact h2
  · rintro ⟨G, ⟨η⟩, ⟨ε⟩⟩
    refine ⟨Functor.comp I G, ⟨η⟩, ⟨?_⟩⟩
    have h1 : Functor.comp (Functor.comp I G) F =
        Functor.comp I (Functor.comp (Functor.comp G (Functor.comp F I)) J) := by
      have h2 : Functor.comp (Functor.comp G (Functor.comp F I)) J =
          Functor.comp G (Functor.comp F (Functor.comp I J)) := rfl
      rw [h2, hIJ]; rfl
    rw [h1]
    have h3 := natIsoWhiskerLeft I (natIsoWhiskerRight ε J)
    have h4 : Functor.comp I (Functor.comp (Functor.id E) J) = Functor.id D := hIJ
    rw [← h4]
    exact h3

-- ============================================================================
-- Part 1: Adjunction h ⊣ i and Quillen equivalence
-- ============================================================================

private noncomputable def evalZigZag {R : RelCat} {C : SmallCat}
    (f : RelFunctor R (isoRel C)) {X Y : R.cat.Obj} :
    ZigZag R X Y → C.Hom (f.toFunctor.obj X) (f.toFunctor.obj Y)
  | .nil X => C.id (f.toFunctor.obj X)
  | .fwd a p => C.comp (f.toFunctor.map a) (evalZigZag f p)
  | .bwd _w hw p => C.comp (Classical.choose (f.map_W hw)) (evalZigZag f p)

private lemma evalZigZag_append {R : RelCat} {C : SmallCat}
    (f : RelFunctor R (isoRel C)) {X Y Z : R.cat.Obj}
    (p : ZigZag R X Y) (q : ZigZag R Y Z) :
    evalZigZag f (p.append q) = C.comp (evalZigZag f p) (evalZigZag f q) := by
  induction p with
  | nil _ => exact (C.id_comp _).symm
  | fwd a p ih =>
    simp only [ZigZag.append, evalZigZag, ih]
    exact (C.comp_assoc (f.toFunctor.map a) (evalZigZag f p) (evalZigZag f q)).symm
  | bwd w hw p ih =>
    simp only [ZigZag.append, evalZigZag, ih]
    exact (C.comp_assoc (Classical.choose (f.map_W hw)) (evalZigZag f p) (evalZigZag f q)).symm

private lemma evalZigZag_step {R : RelCat} {C : SmallCat}
    (f : RelFunctor R (isoRel C)) {X Y : R.cat.Obj} {p q : ZigZag R X Y}
    (h : LocStep R p q) : evalZigZag f p = evalZigZag f q := by
  induction h with
  | id_fwd p =>
    simp only [evalZigZag, f.toFunctor.map_id]
    exact C.id_comp _
  | comp_fwd a b p =>
    simp only [evalZigZag, f.toFunctor.map_comp]
    exact C.comp_assoc (f.toFunctor.map a) (f.toFunctor.map b) (evalZigZag f p)
  | fwd_bwd w hw p =>
    let fw : C.Hom (f.toFunctor.obj _) (f.toFunctor.obj _) := f.toFunctor.map w
    let wi : C.Hom (f.toFunctor.obj _) (f.toFunctor.obj _) := Classical.choose (f.map_W hw)
    have h1 : C.comp fw wi = C.id _ := (Classical.choose_spec (f.map_W hw)).1
    exact ((C.comp_assoc fw wi (evalZigZag f p)).symm.trans
      (congrArg (fun k => C.comp k (evalZigZag f p)) h1)).trans (C.id_comp _)
  | bwd_fwd w hw p =>
    let fw : C.Hom (f.toFunctor.obj _) (f.toFunctor.obj _) := f.toFunctor.map w
    let wi : C.Hom (f.toFunctor.obj _) (f.toFunctor.obj _) := Classical.choose (f.map_W hw)
    have h2 : C.comp wi fw = C.id _ := (Classical.choose_spec (f.map_W hw)).2
    exact ((C.comp_assoc wi fw (evalZigZag f p)).symm.trans
      (congrArg (fun k => C.comp k (evalZigZag f p)) h2)).trans (C.id_comp _)
  | fwd_congr a _ ih =>
    simp only [evalZigZag, ih]
  | bwd_congr w hw _ ih =>
    simp only [evalZigZag, ih]

private noncomputable def adjunct {R : RelCat} {C : SmallCat}
    (f : RelFunctor R (isoRel C)) : Functor (hoCat R) C where
  obj := f.toFunctor.obj
  map := Quot.lift (evalZigZag f) (fun _ _ h => evalZigZag_step f h)
  map_id _ := rfl
  map_comp p q := by
    induction p using Quot.ind with
    | _ p =>
      induction q using Quot.ind with
      | _ q => exact evalZigZag_append f p q

private lemma adjunct_fac {R : RelCat} {C : SmallCat} (f : RelFunctor R (isoRel C)) :
    RelFunctor.comp (unitRel R) (isoRelMap (adjunct f)) = f := by
  apply relFunctor_ext
  apply functor_ext (by rfl)
  intro X Y a
  change C.comp (f.toFunctor.map a) (C.id _) = f.toFunctor.map a
  exact C.comp_id _

private lemma adjunct_uniq {R : RelCat} {C : SmallCat} (f : RelFunctor R (isoRel C))
    (g' : Functor (hoCat R) C)
    (hg' : RelFunctor.comp (unitRel R) (isoRelMap g') = f) : g' = adjunct f := by
  cases hg'
  apply functor_ext (by rfl)
  intro X Y u
  dsimp only
  induction u using Quot.ind with
  | _ p =>
    induction p with
    | nil X => exact g'.map_id X
    | fwd a p ih =>
      let u1 : (hoCat R).Hom _ _ := Quot.mk _ (ZigZag.fwd a (.nil _))
      let u2 : (hoCat R).Hom _ _ := Quot.mk _ p
      have hm := g'.map_comp u1 u2
      exact hm.trans (congrArg (C.comp (g'.map u1)) ih)
    | bwd w hw p ih =>
      let u1 : (hoCat R).Hom _ _ := Quot.mk _ (ZigZag.bwd w hw (.nil _))
      let u2 : (hoCat R).Hom _ _ := Quot.mk _ p
      have hm := g'.map_comp u1 u2
      have h1 : g'.map u1 = Classical.choose
          ((RelFunctor.comp (unitRel R) (isoRelMap g')).map_W hw) := by
        have ha : C.comp (g'.map (Quot.mk _ (ZigZag.fwd w (.nil _)))) (g'.map u1) = C.id _ :=
          (g'.map_comp _ u1).symm.trans
            ((congrArg g'.map (Quot.sound (LocStep.fwd_bwd w hw (.nil _)))).trans (g'.map_id _))
        have hb := (Classical.choose_spec
          ((RelFunctor.comp (unitRel R) (isoRelMap g')).map_W hw)).2
        exact iso_inv_unique ha hb
      exact hm.trans ((congrArg (fun k => C.comp k (g'.map u2)) h1).trans
        (congrArg (C.comp _) ih))

private noncomputable def counitCat (C : SmallCat) : Functor (hoCat (isoRel C)) C :=
  adjunct (R := isoRel C) { toFunctor := Functor.id C, map_W := fun h => h }

private lemma counit_loc (C : SmallCat) :
    Functor.comp (locFunctor (isoRel C)) (counitCat C) = Functor.id C :=
  congrArg RelFunctor.toFunctor
    (adjunct_fac (R := isoRel C) { toFunctor := Functor.id C, map_W := fun h => h })

private lemma loc_counit (C : SmallCat) :
    Functor.comp (counitCat C) (locFunctor (isoRel C)) = Functor.id (hoCat (isoRel C)) := by
  apply functor_ext (by rfl)
  intro X Y u
  dsimp only
  induction u using Quot.ind with
  | _ p =>
    induction p with
    | nil X => exact (locFunctor (isoRel C)).map_id X
    | fwd a p ih =>
      let u1 : (hoCat (isoRel C)).Hom _ _ := Quot.mk _ (ZigZag.fwd a (.nil _))
      let u2 : (hoCat (isoRel C)).Hom _ _ := Quot.mk _ p
      have hm := (Functor.comp (counitCat C) (locFunctor (isoRel C))).map_comp u1 u2
      have h1 : (Functor.comp (counitCat C) (locFunctor (isoRel C))).map u1 = u1 :=
        congrArg (fun k => Quot.mk (LocStep (isoRel C)) (ZigZag.fwd k (ZigZag.nil _))) (C.comp_id a)
      exact hm.trans ((congrArg (fun k => (hoCat (isoRel C)).comp k _) h1).trans
        (congrArg ((hoCat (isoRel C)).comp u1) ih))
    | bwd w hw p ih =>
      let u1 : (hoCat (isoRel C)).Hom _ _ := Quot.mk _ (ZigZag.bwd w hw (.nil _))
      let u2 : (hoCat (isoRel C)).Hom _ _ := Quot.mk _ p
      have hm := (Functor.comp (counitCat C) (locFunctor (isoRel C))).map_comp u1 u2
      have h1 : (Functor.comp (counitCat C) (locFunctor (isoRel C))).map u1 = u1 := by
        have hspec := Classical.choose_spec hw
        let wi := Classical.choose hw
        have ha : (hoCat (isoRel C)).comp ((locFunctor (isoRel C)).map w)
            ((locFunctor (isoRel C)).map wi) = (hoCat (isoRel C)).id _ :=
          ((locFunctor (isoRel C)).map_comp w wi).symm.trans
            ((congrArg (locFunctor (isoRel C)).map hspec.1).trans ((locFunctor (isoRel C)).map_id _))
        have hb : (hoCat (isoRel C)).comp u1 ((locFunctor (isoRel C)).map w) =
            (hoCat (isoRel C)).id _ :=
          Quot.sound (LocStep.bwd_fwd w hw (.nil _))
        exact (congrArg (fun k => Quot.mk (LocStep (isoRel C)) (ZigZag.fwd k (ZigZag.nil _)))
          (C.comp_id wi)).trans (iso_inv_unique ha hb)
      exact hm.trans ((congrArg (fun k => (hoCat (isoRel C)).comp k _) h1).trans
        (congrArg ((hoCat (isoRel C)).comp u1) ih))

private lemma hoMap_comp_counit {R : RelCat} {C : SmallCat} (f : RelFunctor R (isoRel C)) :
    Functor.comp (hoMap f) (counitCat C) = adjunct f := by
  apply adjunct_uniq f
  apply relFunctor_ext
  apply functor_ext (by rfl)
  intro X Y a
  change C.comp (f.toFunctor.map a) (C.id _) = f.toFunctor.map a
  exact C.comp_id _

private lemma part1 (R : RelCat) (C : SmallCat) (f : RelFunctor R (isoRel C)) :
    ∃ (g : Functor (hoCat R) C),
      RelFunctor.comp (unitRel R) (isoRelMap g) = f ∧
      (∀ (g' : Functor (hoCat R) C),
        RelFunctor.comp (unitRel R) (isoRelMap g') = f → g' = g) ∧
      (IsWeakEquiv f ↔ IsEquiv g) := by
  refine ⟨adjunct f, adjunct_fac f, adjunct_uniq f, ?_⟩
  rw [← hoMap_comp_counit f]
  exact isEquiv_of_iso_right (hoMap f) (counitCat C) (locFunctor (isoRel C))
    (loc_counit C) (counit_loc C)

-- ============================================================================
-- Part 2: Collapse to 1-categories
-- ============================================================================

private lemma part2 (R : RelCat) : IsWeakEquiv (unitRel R) := by
  obtain ⟨g, hfac, huniq, heqv⟩ := part1 R (hoCat R) (unitRel R)
  have hg : Functor.id (hoCat R) = g := huniq (Functor.id (hoCat R)) (by
    apply relFunctor_ext
    apply functor_ext (by rfl)
    intro X Y a; rfl)
  rw [heqv, ← hg]
  exact ⟨Functor.id (hoCat R), ⟨natIsoRefl _⟩, ⟨natIsoRefl _⟩⟩

-- ============================================================================
-- Part 3: Exact characterization of fibrant objects
-- ============================================================================

-- Walking isomorphism I_iso on Bool (false ≅ true)
private def walkIsoCat : SmallCat where
  Obj := Bool
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

private def walkIsoMin : RelCat where
  cat := walkIsoCat
  W {X Y} _ := X = Y
  id_mem _ := rfl
  comp_mem h1 h2 := h1.trans h2

private def walkIsoMax : RelCat where
  cat := walkIsoCat
  W _ := True
  id_mem _ := trivial
  comp_mem _ _ := trivial

-- Walking arrow (false → true)
private def walkArrowCat : SmallCat where
  Obj := Bool
  Hom X Y := if X = true ∧ Y = false then Empty else Unit
  id X := by cases X <;> exact ()
  comp {X Y Z} f g := by
    cases X <;> cases Y <;> cases Z
    · exact ()
    · exact ()
    · exact ()
    · exact ()
    · exact Empty.elim f
    · exact ()
    · exact Empty.elim g
    · exact ()
  id_comp {X Y} f := by cases X <;> cases Y <;> first | rfl | exact Empty.elim f
  comp_id {X Y} f := by cases X <;> cases Y <;> first | rfl | exact Empty.elim f
  comp_assoc {W X Y Z} f g h := by
    cases W <;> cases X <;> cases Y <;> cases Z <;>
      first | rfl | exact Empty.elim f | exact Empty.elim g | exact Empty.elim h

private def walkArrowMax : RelCat where
  cat := walkArrowCat
  W _ := True
  id_mem _ := trivial
  comp_mem _ _ := trivial

private lemma hoCat_walkIsoMin_subsingleton {X Y : Bool}
    (u v : (hoCat walkIsoMin).Hom X Y) : u = v := by
  have hall : ∀ {A B : walkIsoMin.cat.Obj} (p : ZigZag walkIsoMin A B),
      (Quot.mk (LocStep walkIsoMin) p : (hoCat walkIsoMin).Hom A B) =
        Quot.mk _ (.fwd (R := walkIsoMin) (X := A) (Y := B) (Z := B) () (ZigZag.nil (R := walkIsoMin) B)) := by
    intro A B p
    induction p with
    | nil A => exact (Quot.sound (LocStep.id_fwd (.nil A))).symm
    | fwd f p ih =>
      rename_i A B C
      have hsplit : (Quot.mk (LocStep walkIsoMin) (ZigZag.fwd f p) : (hoCat walkIsoMin).Hom A C) =
          (hoCat walkIsoMin).comp (Quot.mk _ (.fwd f (.nil B))) (Quot.mk _ p) := rfl
      rw [hsplit, ih]
      exact (Quot.sound (LocStep.comp_fwd f (g := ()) (.nil C))).symm
    | bwd w hw p ih =>
      rename_i A B C
      cases hw
      have hsplit : (Quot.mk (LocStep walkIsoMin) (ZigZag.bwd w rfl p) : (hoCat walkIsoMin).Hom A C) =
          (hoCat walkIsoMin).comp (Quot.mk _ (.bwd w rfl (.nil A))) (Quot.mk _ p) := rfl
      rw [hsplit, ih]
      have h1 : (hoCat walkIsoMin).comp (Quot.mk _ (.fwd w (.nil A)))
          (Quot.mk _ (.bwd w rfl (.nil A))) = (hoCat walkIsoMin).id A :=
        Quot.sound (LocStep.fwd_bwd w rfl (.nil A))
      have h2 : (hoCat walkIsoMin).comp (Quot.mk _ (.fwd (X := A) (Y := A) () (.nil A)))
          (Quot.mk _ (.fwd w (.nil A))) = (hoCat walkIsoMin).id A :=
        (Quot.sound (LocStep.comp_fwd (X := A) (Y := A) (Z := A) () w (.nil A))).symm.trans
          (Quot.sound (LocStep.id_fwd (.nil A)))
      have heq : (Quot.mk _ (.bwd w rfl (.nil A)) : (hoCat walkIsoMin).Hom A A) =
          Quot.mk _ (.fwd () (.nil A)) := iso_inv_unique h1 h2
      rw [heq]
      exact (Quot.sound (LocStep.comp_fwd (X := A) (Y := A) (Z := C) () () (.nil C))).symm
  induction u using Quot.ind with
  | _ p =>
    induction v using Quot.ind with
    | _ q => exact (hall p).trans (hall q).symm

private lemma hoCat_walkIsoMax_subsingleton {X Y : Bool}
    (u v : (hoCat walkIsoMax).Hom X Y) : u = v := by
  have hall : ∀ {A B : walkIsoMax.cat.Obj} (p : ZigZag walkIsoMax A B),
      (Quot.mk (LocStep walkIsoMax) p : (hoCat walkIsoMax).Hom A B) =
        Quot.mk _ (.fwd (R := walkIsoMax) (X := A) (Y := B) (Z := B) () (ZigZag.nil (R := walkIsoMax) B)) := by
    intro A B p
    induction p with
    | nil A => exact (Quot.sound (LocStep.id_fwd (.nil A))).symm
    | fwd f p ih =>
      rename_i A B C
      have hsplit : (Quot.mk (LocStep walkIsoMax) (ZigZag.fwd f p) : (hoCat walkIsoMax).Hom A C) =
          (hoCat walkIsoMax).comp (Quot.mk _ (.fwd f (.nil B))) (Quot.mk _ p) := rfl
      rw [hsplit, ih]
      exact (Quot.sound (LocStep.comp_fwd f (g := ()) (.nil C))).symm
    | bwd w hw p ih =>
      rename_i A B C
      have hsplit : (Quot.mk (LocStep walkIsoMax) (ZigZag.bwd w hw p) : (hoCat walkIsoMax).Hom A C) =
          (hoCat walkIsoMax).comp (Quot.mk _ (.bwd w hw (.nil B))) (Quot.mk _ p) := rfl
      rw [hsplit, ih]
      have h1 : (hoCat walkIsoMax).comp (Quot.mk _ (.fwd w (.nil A)))
          (Quot.mk _ (.bwd w hw (.nil B))) = (hoCat walkIsoMax).id B :=
        Quot.sound (LocStep.fwd_bwd w hw (.nil B))
      have h2 : (hoCat walkIsoMax).comp (Quot.mk _ (.fwd (X := A) (Y := B) () (.nil B)))
          (Quot.mk _ (.fwd w (.nil A))) = (hoCat walkIsoMax).id A :=
        (Quot.sound (LocStep.comp_fwd (X := A) (Y := B) (Z := A) () w (.nil A))).symm.trans
          (Quot.sound (LocStep.id_fwd (.nil A)))
      have heq : (Quot.mk _ (.bwd w hw (.nil B)) : (hoCat walkIsoMax).Hom A B) =
          Quot.mk _ (.fwd () (.nil B)) := iso_inv_unique h1 h2
      rw [heq]
      exact (Quot.sound (LocStep.comp_fwd (X := A) (Y := B) (Z := C) () () (.nil C))).symm
  induction u using Quot.ind with
  | _ p =>
    induction v using Quot.ind with
    | _ q => exact (hall p).trans (hall q).symm

private lemma hoCat_walkArrowMax_subsingleton {X Y : Bool}
    (u v : (hoCat walkArrowMax).Hom X Y) : u = v := by
  let fwd01 : walkArrowCat.Hom false true := ()
  let canon : (A B : Bool) → (hoCat walkArrowMax).Hom A B
    | false, false => (hoCat walkArrowMax).id false
    | false, true => Quot.mk _ (.fwd (R := walkArrowMax) (X := false) (Y := true) (Z := true) fwd01 (ZigZag.nil (R := walkArrowMax) true))
    | true, false => Quot.mk _ (.bwd (R := walkArrowMax) (X := true) (Y := false) (Z := false) fwd01 trivial (ZigZag.nil (R := walkArrowMax) false))
    | true, true => (hoCat walkArrowMax).id true
  have hcanon_comp : ∀ (A B C : Bool),
      (hoCat walkArrowMax).comp (canon A B) (canon B C) = canon A C := by
    intro A B C
    cases A <;> cases B <;> cases C
    · exact (hoCat walkArrowMax).id_comp _
    · exact (hoCat walkArrowMax).id_comp _
    · exact Quot.sound (LocStep.fwd_bwd (R := walkArrowMax) fwd01 trivial (ZigZag.nil (R := walkArrowMax) false))
    · exact (hoCat walkArrowMax).comp_id _
    · exact (hoCat walkArrowMax).comp_id _
    · exact Quot.sound (LocStep.bwd_fwd (R := walkArrowMax) fwd01 trivial (ZigZag.nil (R := walkArrowMax) true))
    · exact (hoCat walkArrowMax).id_comp _
    · exact (hoCat walkArrowMax).id_comp _
  have hall : ∀ {A B : walkArrowMax.cat.Obj} (p : ZigZag walkArrowMax A B),
      (Quot.mk (LocStep walkArrowMax) p : (hoCat walkArrowMax).Hom A B) = canon A B := by
    intro A B p
    induction p with
    | nil A => cases A <;> rfl
    | fwd f p ih =>
      rename_i A B C
      have hsplit : (Quot.mk (LocStep walkArrowMax) (ZigZag.fwd f p) : (hoCat walkArrowMax).Hom _ _) =
          (hoCat walkArrowMax).comp (Quot.mk _ (.fwd f (.nil _))) (Quot.mk _ p) := rfl
      rw [hsplit, ih]
      have hf : (Quot.mk _ (.fwd f (.nil _)) : (hoCat walkArrowMax).Hom A B) = canon A B := by
        cases A <;> cases B
        · cases f; exact Quot.sound (LocStep.id_fwd (R := walkArrowMax) (ZigZag.nil (R := walkArrowMax) false))
        · cases f; rfl
        · exact Empty.elim f
        · cases f; exact Quot.sound (LocStep.id_fwd (R := walkArrowMax) (ZigZag.nil (R := walkArrowMax) true))
      rw [hf]; exact hcanon_comp A B C
    | bwd w hw p ih =>
      rename_i A B C
      have hsplit : (Quot.mk (LocStep walkArrowMax) (ZigZag.bwd w hw p) : (hoCat walkArrowMax).Hom _ _) =
          (hoCat walkArrowMax).comp (Quot.mk _ (.bwd w hw (.nil _))) (Quot.mk _ p) := rfl
      rw [hsplit, ih]
      have hw' : (Quot.mk _ (.bwd w hw (.nil _)) : (hoCat walkArrowMax).Hom A B) = canon A B := by
        cases A <;> cases B
        · cases w
          have h1 : (hoCat walkArrowMax).comp (Quot.mk _ (.fwd (R := walkArrowMax) (walkArrowCat.id false) (ZigZag.nil (R := walkArrowMax) false)))
              (Quot.mk _ (.bwd (R := walkArrowMax) (walkArrowCat.id false) hw (ZigZag.nil (R := walkArrowMax) false))) = (hoCat walkArrowMax).id false :=
            Quot.sound (LocStep.fwd_bwd (R := walkArrowMax) (walkArrowCat.id false) hw (ZigZag.nil (R := walkArrowMax) false))
          have h2 : (hoCat walkArrowMax).comp (canon false false)
              (Quot.mk _ (.fwd (R := walkArrowMax) (walkArrowCat.id false) (ZigZag.nil (R := walkArrowMax) false))) = (hoCat walkArrowMax).id false :=
            ((hoCat walkArrowMax).id_comp _).trans (Quot.sound (LocStep.id_fwd (R := walkArrowMax) (ZigZag.nil (R := walkArrowMax) false)))
          exact iso_inv_unique h1 h2
        · exact Empty.elim w
        · cases w; rfl
        · cases w
          have h1 : (hoCat walkArrowMax).comp (Quot.mk _ (.fwd (R := walkArrowMax) (walkArrowCat.id true) (ZigZag.nil (R := walkArrowMax) true)))
              (Quot.mk _ (.bwd (R := walkArrowMax) (walkArrowCat.id true) hw (ZigZag.nil (R := walkArrowMax) true))) = (hoCat walkArrowMax).id true :=
            Quot.sound (LocStep.fwd_bwd (R := walkArrowMax) (walkArrowCat.id true) hw (ZigZag.nil (R := walkArrowMax) true))
          have h2 : (hoCat walkArrowMax).comp (canon true true)
              (Quot.mk _ (.fwd (R := walkArrowMax) (walkArrowCat.id true) (ZigZag.nil (R := walkArrowMax) true))) = (hoCat walkArrowMax).id true :=
            ((hoCat walkArrowMax).id_comp _).trans (Quot.sound (LocStep.id_fwd (R := walkArrowMax) (ZigZag.nil (R := walkArrowMax) true)))
          exact iso_inv_unique h1 h2
      rw [hw']; exact hcanon_comp A B C
  induction u using Quot.ind with
  | _ p =>
    induction v using Quot.ind with
    | _ q => exact (hall p).trans (hall q).symm

private lemma part3 (X : RelCat) :
    IsFibrant X ↔ (∀ {x y : X.cat.Obj} (f : X.cat.Hom x y), X.W f ↔ IsIso f) := by
  constructor
  · intro hfib x y f
    constructor
    · -- X.W f → IsIso f via walkArrowMax ↪ walkIsoMax
      intro hf
      let j : RelFunctor walkArrowMax walkIsoMax :=
        { toFunctor :=
            { obj := fun b => b
              map := fun {a b} _ => ()
              map_id := fun _ => rfl
              map_comp := fun _ _ => rfl }
          map_W := fun _ => trivial }
      have hj_ac : IsAcyclicCofib j := by
        refine ⟨fun _ _ h => h, ?_⟩
        let fwd01 : walkArrowCat.Hom false true := ()
        let G : Functor (hoCat walkIsoMax) (hoCat walkArrowMax) :=
          { obj := fun b => b
            map := fun {a b} _ =>
              match a, b with
              | false, false => (hoCat walkArrowMax).id false
              | false, true => Quot.mk _ (.fwd (R := walkArrowMax) (X := false) (Y := true) (Z := true) fwd01 (ZigZag.nil (R := walkArrowMax) true))
              | true, false => Quot.mk _ (.bwd (R := walkArrowMax) (X := true) (Y := false) (Z := false) fwd01 trivial (ZigZag.nil (R := walkArrowMax) false))
              | true, true => (hoCat walkArrowMax).id true
            map_id := fun _ => hoCat_walkArrowMax_subsingleton _ _
            map_comp := fun _ _ => hoCat_walkArrowMax_subsingleton _ _ }
        refine ⟨G, ⟨{
          hom := fun b => (hoCat walkArrowMax).id b
          inv := fun b => (hoCat walkArrowMax).id b
          hom_inv_id := fun b => hoCat_walkArrowMax_subsingleton _ _
          inv_hom_id := fun b => hoCat_walkArrowMax_subsingleton _ _
          naturality := fun _ => hoCat_walkArrowMax_subsingleton _ _ }⟩, ⟨{
          hom := fun b => (hoCat walkIsoMax).id b
          inv := fun b => (hoCat walkIsoMax).id b
          hom_inv_id := fun b => hoCat_walkIsoMax_subsingleton _ _
          inv_hom_id := fun b => hoCat_walkIsoMax_subsingleton _ _
          naturality := fun _ => hoCat_walkIsoMax_subsingleton _ _ }⟩⟩
      let F : RelFunctor walkArrowMax X :=
        { toFunctor :=
            { obj := fun b => match b with | false => x | true => y
              map := fun {a b} u =>
                match a, b, u with
                | false, false, _ => X.cat.id x
                | false, true, _ => f
                | true, false, u => Empty.elim u
                | true, true, _ => X.cat.id y
              map_id := fun a => by cases a <;> rfl
              map_comp := fun {a b c} u v => by
                cases a <;> cases b <;> cases c
                · exact (X.cat.id_comp _).symm
                · exact (X.cat.id_comp _).symm
                · exact Empty.elim v
                · exact (X.cat.comp_id _).symm
                · exact Empty.elim u
                · exact Empty.elim u
                · exact Empty.elim v
                · exact (X.cat.id_comp _).symm }
          map_W := fun {a b} {u} _ => by
            cases a <;> cases b
            · exact X.id_mem x
            · exact hf
            · exact Empty.elim u
            · exact X.id_mem y }
      obtain ⟨l, hl⟩ := hfib j hj_ac F
      have hlF : Functor.comp j.toFunctor l.toFunctor = F.toFunctor :=
        congrArg RelFunctor.toFunctor hl
      have hiso_l : IsIso ((Functor.comp j.toFunctor l.toFunctor).map (X := false) (Y := true) ()) := by
        refine ⟨l.toFunctor.map (X := true) (Y := false) (), ?_, ?_⟩
        · exact (l.toFunctor.map_comp (X := false) (Y := true) (Z := false) () ()).symm.trans
            (l.toFunctor.map_id false)
        · exact (l.toFunctor.map_comp (X := true) (Y := false) (Z := true) () ()).symm.trans
            (l.toFunctor.map_id true)
      have h : ∀ (K₁ K₂ : Functor walkArrowCat X.cat) (heq : K₁ = K₂),
          IsIso (K₁.map (X := false) (Y := true) ()) →
          IsIso (K₂.map (X := false) (Y := true) ()) := by
        intro K₁ K₂ heq h1; subst heq; exact h1
      exact h (Functor.comp j.toFunctor l.toFunctor) F.toFunctor hlF hiso_l
    · -- IsIso f → X.W f via walkIsoMin ↪ walkIsoMax
      rintro ⟨g, hfg, hgf⟩
      let j : RelFunctor walkIsoMin walkIsoMax :=
        { toFunctor := Functor.id walkIsoCat
          map_W := fun _ => trivial }
      have hj_ac : IsAcyclicCofib j := by
        refine ⟨fun _ _ h => h, ?_⟩
        let G : Functor (hoCat walkIsoMax) (hoCat walkIsoMin) :=
          { obj := fun b => b
            map := fun _ => Quot.mk _ (.fwd () (.nil _))
            map_id := fun _ => hoCat_walkIsoMin_subsingleton _ _
            map_comp := fun _ _ => hoCat_walkIsoMin_subsingleton _ _ }
        refine ⟨G, ⟨{
          hom := fun b => (hoCat walkIsoMin).id b
          inv := fun b => (hoCat walkIsoMin).id b
          hom_inv_id := fun b => hoCat_walkIsoMin_subsingleton _ _
          inv_hom_id := fun b => hoCat_walkIsoMin_subsingleton _ _
          naturality := fun _ => hoCat_walkIsoMin_subsingleton _ _ }⟩, ⟨{
          hom := fun b => (hoCat walkIsoMax).id b
          inv := fun b => (hoCat walkIsoMax).id b
          hom_inv_id := fun b => hoCat_walkIsoMax_subsingleton _ _
          inv_hom_id := fun b => hoCat_walkIsoMax_subsingleton _ _
          naturality := fun _ => hoCat_walkIsoMax_subsingleton _ _ }⟩⟩
      let F : RelFunctor walkIsoMin X :=
        { toFunctor :=
            { obj := fun b => match b with | false => x | true => y
              map := fun {a b} _ =>
                match a, b with
                | false, false => X.cat.id x
                | false, true => f
                | true, false => g
                | true, true => X.cat.id y
              map_id := fun a => by cases a <;> rfl
              map_comp := fun {a b c} _ _ => by
                cases a <;> cases b <;> cases c
                · exact (X.cat.id_comp _).symm
                · exact (X.cat.id_comp _).symm
                · exact hfg.symm
                · exact (X.cat.comp_id _).symm
                · exact (X.cat.comp_id _).symm
                · exact hgf.symm
                · exact (X.cat.id_comp _).symm
                · exact (X.cat.id_comp _).symm }
          map_W := fun {a b} {_} hab => by
            cases hab; cases a <;> exact X.id_mem _ }
      obtain ⟨l, hl⟩ := hfib j hj_ac F
      have hlF : Functor.comp j.toFunctor l.toFunctor = F.toFunctor :=
        congrArg RelFunctor.toFunctor hl
      have hw : X.W (l.toFunctor.map (X := false) (Y := true) ()) := l.map_W trivial
      have h : ∀ (K₁ K₂ : Functor walkIsoCat X.cat) (heq : K₁ = K₂),
          X.W (K₁.map (X := false) (Y := true) ()) → X.W (K₂.map (X := false) (Y := true) ()) := by
        intro K₁ K₂ heq h1; subst heq; exact h1
      exact h (Functor.comp j.toFunctor l.toFunctor) F.toFunctor hlF hw
  · -- (←) If X.W ↔ IsIso, then X is fibrant
    intro hX A B j ⟨hinj, ⟨K, ⟨η⟩, ⟨ε⟩⟩⟩ f
    let fIso : RelFunctor A (isoRel X.cat) :=
      { toFunctor := f.toFunctor
        map_W := fun hw => (hX _).mp (f.map_W hw) }
    let g : Functor (hoCat A) X.cat := adjunct fIso
    have hg_fac : Functor.comp (locFunctor A) g = f.toFunctor :=
      congrArg RelFunctor.toFunctor (adjunct_fac fIso)
    classical
    let objL : B.cat.Obj → X.cat.Obj := fun b =>
      if h : ∃ a : A.cat.Obj, j.toFunctor.obj a = b then
        g.obj (Classical.choose h)
      else
        g.obj (K.obj b)
    -- Isomorphism α b : objL b ≅ g.obj (K.obj b)
    let αHom (b : B.cat.Obj) : X.cat.Hom (objL b) (g.obj (K.obj b)) :=
      if h : ∃ a : A.cat.Obj, j.toFunctor.obj a = b then
        have heq : objL b = g.obj (Classical.choose h) := dif_pos h
        have hjb : j.toFunctor.obj (Classical.choose h) = b := Classical.choose_spec h
        Eq.ndrec (motive := fun x => X.cat.Hom x (g.obj (K.obj b)))
          (Eq.ndrec (motive := fun y => X.cat.Hom (g.obj (Classical.choose h)) (g.obj (K.obj y)))
            (g.map (η.hom (Classical.choose h))) hjb)
          heq.symm
      else
        have heq : objL b = g.obj (K.obj b) := dif_neg h
        Eq.ndrec (motive := fun x => X.cat.Hom x (g.obj (K.obj b)))
          (X.cat.id (g.obj (K.obj b))) heq.symm
    let αInv (b : B.cat.Obj) : X.cat.Hom (g.obj (K.obj b)) (objL b) :=
      if h : ∃ a : A.cat.Obj, j.toFunctor.obj a = b then
        have heq : objL b = g.obj (Classical.choose h) := dif_pos h
        have hjb : j.toFunctor.obj (Classical.choose h) = b := Classical.choose_spec h
        Eq.ndrec (motive := fun x => X.cat.Hom (g.obj (K.obj b)) x)
          (Eq.ndrec (motive := fun y => X.cat.Hom (g.obj (K.obj y)) (g.obj (Classical.choose h)))
            (g.map (η.inv (Classical.choose h))) hjb)
          heq.symm
      else
        have heq : objL b = g.obj (K.obj b) := dif_neg h
        Eq.ndrec (motive := fun x => X.cat.Hom (g.obj (K.obj b)) x)
          (X.cat.id (g.obj (K.obj b))) heq.symm
    have hα_hi : ∀ b, X.cat.comp (αHom b) (αInv b) = X.cat.id (objL b) := by
      intro b
      by_cases h : ∃ a : A.cat.Obj, j.toFunctor.obj a = b
      · simp only [αHom, αInv, dif_pos h]
        have hstep : ∀ (a : A.cat.Obj) (b' : B.cat.Obj) (hjb : j.toFunctor.obj a = b')
            (x : X.cat.Obj) (heq : x = g.obj a),
            X.cat.comp
              (Eq.ndrec (motive := fun x => X.cat.Hom x (g.obj (K.obj b')))
                (Eq.ndrec (motive := fun y => X.cat.Hom (g.obj a) (g.obj (K.obj y)))
                  (g.map (η.hom a)) hjb) heq.symm)
              (Eq.ndrec (motive := fun x => X.cat.Hom (g.obj (K.obj b')) x)
                (Eq.ndrec (motive := fun y => X.cat.Hom (g.obj (K.obj y)) (g.obj a))
                  (g.map (η.inv a)) hjb) heq.symm) = X.cat.id x := by
          intro a b' hjb x heq; subst hjb; subst heq
          dsimp only
          exact (g.map_comp _ _).symm.trans ((congrArg g.map (η.hom_inv_id a)).trans (g.map_id a))
        exact hstep (Classical.choose h) b (Classical.choose_spec h) (objL b) (dif_pos h)
      · simp only [αHom, αInv, dif_neg h]
        have hstep : ∀ (x : X.cat.Obj) (heq : x = g.obj (K.obj b)),
            X.cat.comp
              (Eq.ndrec (motive := fun x => X.cat.Hom x (g.obj (K.obj b)))
                (X.cat.id (g.obj (K.obj b))) heq.symm)
              (Eq.ndrec (motive := fun x => X.cat.Hom (g.obj (K.obj b)) x)
                (X.cat.id (g.obj (K.obj b))) heq.symm) = X.cat.id x := by
          intro x heq; subst heq; exact X.cat.id_comp _
        exact hstep (objL b) (dif_neg h)
    have hα_ih : ∀ b, X.cat.comp (αInv b) (αHom b) = X.cat.id (g.obj (K.obj b)) := by
      intro b
      by_cases h : ∃ a : A.cat.Obj, j.toFunctor.obj a = b
      · simp only [αHom, αInv, dif_pos h]
        have hstep : ∀ (a : A.cat.Obj) (b' : B.cat.Obj) (hjb : j.toFunctor.obj a = b')
            (x : X.cat.Obj) (heq : x = g.obj a),
            X.cat.comp
              (Eq.ndrec (motive := fun x => X.cat.Hom (g.obj (K.obj b')) x)
                (Eq.ndrec (motive := fun y => X.cat.Hom (g.obj (K.obj y)) (g.obj a))
                  (g.map (η.inv a)) hjb) heq.symm)
              (Eq.ndrec (motive := fun x => X.cat.Hom x (g.obj (K.obj b')))
                (Eq.ndrec (motive := fun y => X.cat.Hom (g.obj a) (g.obj (K.obj y)))
                  (g.map (η.hom a)) hjb) heq.symm) = X.cat.id (g.obj (K.obj b')) := by
          intro a b' hjb x heq; subst hjb; subst heq
          dsimp only
          exact (g.map_comp _ _).symm.trans ((congrArg g.map (η.inv_hom_id a)).trans (g.map_id _))
        exact hstep (Classical.choose h) b (Classical.choose_spec h) (objL b) (dif_pos h)
      · simp only [αHom, αInv, dif_neg h]
        have hstep : ∀ (x : X.cat.Obj) (heq : x = g.obj (K.obj b)),
            X.cat.comp
              (Eq.ndrec (motive := fun x => X.cat.Hom (g.obj (K.obj b)) x)
                (X.cat.id (g.obj (K.obj b))) heq.symm)
              (Eq.ndrec (motive := fun x => X.cat.Hom x (g.obj (K.obj b)))
                (X.cat.id (g.obj (K.obj b))) heq.symm) = X.cat.id (g.obj (K.obj b)) := by
          intro x heq; subst heq; exact X.cat.id_comp _
        exact hstep (objL b) (dif_neg h)
    let g' : Functor (hoCat B) X.cat :=
      { obj := objL
        map := fun {b₁ b₂} u => X.cat.comp (αHom b₁) (X.cat.comp (g.map (K.map u)) (αInv b₂))
        map_id := fun b => by
          rw [K.map_id, g.map_id, X.cat.id_comp]
          exact hα_hi b
        map_comp := fun {b₁ b₂ b₃} u v => by
          rw [K.map_comp, g.map_comp, X.cat.comp_assoc, X.cat.comp_assoc,
            X.cat.comp_assoc (g.map (K.map u)), ← X.cat.comp_assoc (αInv b₂)]
          exact (congrArg (fun k => X.cat.comp (αHom b₁) (X.cat.comp (g.map (K.map u)) k))
            ((congrArg (fun m => X.cat.comp m (X.cat.comp (g.map (K.map v)) (αInv b₃)))
              (hα_ih b₂)).trans (X.cat.id_comp _))).symm }
    let l : RelFunctor B X :=
      { toFunctor := Functor.comp (locFunctor B) g'
        map_W := fun {b₁ b₂} {w} hw => by
          rw [hX]
          have hiso := (unitRel B).map_W hw
          rcases hiso with ⟨wi, h1, h2⟩
          let wi' : (hoCat B).Hom b₂ b₁ := wi
          let fw : (hoCat B).Hom b₁ b₂ := (locFunctor B).map w
          have h1' : (hoCat B).comp fw wi' = (hoCat B).id b₁ := h1
          have h2' : (hoCat B).comp wi' fw = (hoCat B).id b₂ := h2
          refine ⟨g'.map wi', ?_, ?_⟩
          · exact (g'.map_comp fw wi').symm.trans ((congrArg g'.map h1').trans (g'.map_id b₁))
          · exact (g'.map_comp wi' fw).symm.trans ((congrArg g'.map h2').trans (g'.map_id b₂)) }
    refine ⟨l, ?_⟩
    apply relFunctor_ext
    have hobj_l : ∀ a : A.cat.Obj, objL (j.toFunctor.obj a) = g.obj a := by
      intro a
      have hex : ∃ a' : A.cat.Obj, j.toFunctor.obj a' = j.toFunctor.obj a := ⟨a, rfl⟩
      simp only [objL, dif_pos hex]
      exact congrArg g.obj (hinj (Classical.choose_spec hex))
    have hα_at : ∀ a : A.cat.Obj,
        Eq.ndrec (motive := fun x => X.cat.Hom x (g.obj (K.obj (j.toFunctor.obj a))))
          (αHom (j.toFunctor.obj a)) (hobj_l a) = g.map (η.hom a) := by
      intro a
      have hex : ∃ a' : A.cat.Obj, j.toFunctor.obj a' = j.toFunctor.obj a := ⟨a, rfl⟩
      simp only [αHom, dif_pos hex]
      have hstep : ∀ (a' : A.cat.Obj) (ha : a' = a) (hjb : j.toFunctor.obj a' = j.toFunctor.obj a)
          (x : X.cat.Obj) (heq1 : x = g.obj a') (heq2 : x = g.obj a),
          Eq.ndrec (motive := fun x => X.cat.Hom x (g.obj (K.obj (j.toFunctor.obj a))))
            (Eq.ndrec (motive := fun x => X.cat.Hom x (g.obj (K.obj (j.toFunctor.obj a))))
              (Eq.ndrec (motive := fun y => X.cat.Hom (g.obj a') (g.obj (K.obj y)))
                (g.map (η.hom a')) hjb) heq1.symm) heq2 = g.map (η.hom a) := by
        intro a' ha hjb x heq1 heq2; subst ha; subst heq1; rfl
      exact hstep (Classical.choose hex) (hinj (Classical.choose_spec hex))
        (Classical.choose_spec hex) (objL (j.toFunctor.obj a)) (dif_pos hex) (hobj_l a)
    have hαinv_at : ∀ a : A.cat.Obj,
        Eq.ndrec (motive := fun x => X.cat.Hom (g.obj (K.obj (j.toFunctor.obj a))) x)
          (αInv (j.toFunctor.obj a)) (hobj_l a) = g.map (η.inv a) := by
      intro a
      have hex : ∃ a' : A.cat.Obj, j.toFunctor.obj a' = j.toFunctor.obj a := ⟨a, rfl⟩
      simp only [αInv, dif_pos hex]
      have hstep : ∀ (a' : A.cat.Obj) (ha : a' = a) (hjb : j.toFunctor.obj a' = j.toFunctor.obj a)
          (x : X.cat.Obj) (heq1 : x = g.obj a') (heq2 : x = g.obj a),
          Eq.ndrec (motive := fun x => X.cat.Hom (g.obj (K.obj (j.toFunctor.obj a))) x)
            (Eq.ndrec (motive := fun x => X.cat.Hom (g.obj (K.obj (j.toFunctor.obj a))) x)
              (Eq.ndrec (motive := fun y => X.cat.Hom (g.obj (K.obj y)) (g.obj a'))
                (g.map (η.inv a')) hjb) heq1.symm) heq2 = g.map (η.inv a) := by
        intro a' ha hjb x heq1 heq2; subst ha; subst heq1; rfl
      exact hstep (Classical.choose hex) (hinj (Classical.choose_spec hex))
        (Classical.choose_spec hex) (objL (j.toFunctor.obj a)) (dif_pos hex) (hobj_l a)
    have hcomp_eq : Functor.comp (hoMap j) g' = g := by
      apply functor_ext (funext hobj_l)
      intro a₁ a₂ u
      let η1 : (hoCat A).Hom a₁ (K.obj (j.toFunctor.obj a₁)) := η.hom a₁
      let η2 : (hoCat A).Hom a₂ (K.obj (j.toFunctor.obj a₂)) := η.hom a₂
      let η2inv : (hoCat A).Hom (K.obj (j.toFunctor.obj a₂)) a₂ := η.inv a₂
      let ku : (hoCat A).Hom (K.obj (j.toFunctor.obj a₁)) (K.obj (j.toFunctor.obj a₂)) :=
        K.map ((hoMap j).map u)
      have hnat : (hoCat A).comp u η2 = (hoCat A).comp η1 ku := η.naturality u
      have h2inv : (hoCat A).comp η2 η2inv = (hoCat A).id a₂ := η.hom_inv_id a₂
      have h1 : X.cat.comp (g.map η1) (X.cat.comp (g.map ku) (g.map η2inv)) = g.map u := by
        rw [← g.map_comp, ← g.map_comp, ← (hoCat A).comp_assoc, ← hnat,
          (hoCat A).comp_assoc, h2inv, (hoCat A).comp_id]
      have h2 := hα_at a₁
      have h3 := hαinv_at a₂
      have hobj_fn : (fun a => objL (j.toFunctor.obj a)) = g.obj := funext hobj_l
      revert h2 h3
      have hfun : ∀ (F₁ : (hoCat A).Obj → X.cat.Obj) (heq : F₁ = g.obj),
          ∀ (x₁ : X.cat.Hom (F₁ a₁) (g.obj (K.obj (j.toFunctor.obj a₁))))
            (x₂ : X.cat.Hom (g.obj (K.obj (j.toFunctor.obj a₂))) (F₁ a₂)),
          (Eq.ndrec (motive := fun x => X.cat.Hom x _) x₁ (congrFun heq a₁) = g.map η1) →
          (Eq.ndrec (motive := fun x => X.cat.Hom _ x) x₂ (congrFun heq a₂) = g.map η2inv) →
          Eq.ndrec (motive := fun o => X.cat.Hom (o a₁) (o a₂))
            (X.cat.comp x₁ (X.cat.comp (g.map ku) x₂)) heq = g.map u := by
        intro F₁ heq; subst heq
        intro x₁ x₂ hx₁ hx₂
        dsimp only at hx₁ hx₂ ⊢
        rw [hx₁, hx₂]
        exact h1
      exact hfun _ hobj_fn (αHom (j.toFunctor.obj a₁)) (αInv (j.toFunctor.obj a₂))
    have hcomm : Functor.comp j.toFunctor (locFunctor B) =
        Functor.comp (locFunctor A) (hoMap j) := rfl
    calc Functor.comp j.toFunctor (Functor.comp (locFunctor B) g')
        = Functor.comp (Functor.comp j.toFunctor (locFunctor B)) g' := rfl
      _ = Functor.comp (Functor.comp (locFunctor A) (hoMap j)) g' := by rw [hcomm]
      _ = Functor.comp (locFunctor A) (Functor.comp (hoMap j) g') := rfl
      _ = Functor.comp (locFunctor A) g := by rw [hcomp_eq]
      _ = f.toFunctor := hg_fac

-- ============================================================================
-- Part 4 & 5: Fibrant → Saturated, and Saturated ⊬ Fibrant
-- ============================================================================

private lemma part4 (X : RelCat) (hfib : IsFibrant X) : IsSaturated X := by
  intro x y f hiso
  have hX : ∀ {x y : X.cat.Obj} (f : X.cat.Hom x y), X.W f ↔ IsIso f := (part3 X).mp hfib
  rw [hX]
  let equiv : RelFunctor X (isoRel X.cat) :=
    { toFunctor := Functor.id X.cat
      map_W := fun hw => (hX _).mp hw }
  let g : Functor (hoCat X) X.cat := adjunct equiv
  rcases hiso with ⟨gi, h1, h2⟩
  let lf : (hoCat X).Hom x y := (locFunctor X).map f
  let gi' : (hoCat X).Hom y x := gi
  have h1' : (hoCat X).comp lf gi' = (hoCat X).id x := h1
  have h2' : (hoCat X).comp gi' lf = (hoCat X).id y := h2
  have hm : g.map lf = f := X.cat.comp_id f
  refine ⟨g.map gi', ?_, ?_⟩
  · exact (congrArg (fun k => X.cat.comp k (g.map gi')) hm.symm).trans
      ((g.map_comp lf gi').symm.trans ((congrArg g.map h1').trans (g.map_id x)))
  · exact (congrArg (fun k => X.cat.comp (g.map gi') k) hm.symm).trans
      ((g.map_comp gi' lf).symm.trans ((congrArg g.map h2').trans (g.map_id y)))

private lemma part5 : ∃ (X : RelCat), IsSaturated X ∧ ¬ IsFibrant X := by
  refine ⟨walkArrowMax, fun _ _ => trivial, ?_⟩
  intro hfib
  let f01 : walkArrowMax.cat.Hom false true := ()
  have hiso : IsIso f01 := ((part3 walkArrowMax).mp hfib f01).mp trivial
  rcases hiso with ⟨g, _, _⟩
  exact Empty.elim g

lemma main_proof : type_of% @OMA.S_mo_247609.main :=
  ⟨part1, part2, part3, part4, part5⟩

end OMA_mo_247609

theorem OMA.solution : type_of% @OMA.S_mo_247609.main :=
  OMA_mo_247609.main_proof
