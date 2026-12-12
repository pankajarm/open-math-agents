import OMAStatements.S_mo_514550
import Mathlib
-- Credit: @pankajarm

namespace OMA.P514550

open OMA.S_mo_514550

section General

variable {D : SmallCat} {C : Cat}

theorem cone_ext {F : DiagramFunctor D C} {X Y : C.Obj} {a b : Cone F X Y}
    (h : ∀ d, a.leg d = b.leg d) : a = b := by
  obtain ⟨al, ac⟩ := a
  obtain ⟨bl, bc⟩ := b
  have : al = bl := funext h
  subst this; rfl

theorem cocone_ext {G : OpDiagramFunctor D C} {X Y : C.Obj} {a b : Cocone G X Y}
    (h : ∀ d, a.leg d = b.leg d) : a = b := by
  obtain ⟨al, ac⟩ := a
  obtain ⟨bl, bc⟩ := b
  have : al = bl := funext h
  subst this; rfl

theorem bij_inv_eq {α β : Type} (e : Bijection α β) {a : α} {b : β} (h : e.toFun a = b) :
    e.invFun b = a := by
  rw [← h, e.left_inv]

theorem bij_inj {α β : Type} (e : Bijection α β) {a b : α} (h : e.toFun a = e.toFun b) :
    a = b := by
  rw [← e.left_inv a, h, e.left_inv]

/-! ## Part 1 -/

section P1
variable {F : DiagramFunctor D C} {G : OpDiagramFunctor D C}

theorem L_inv_precomp (L : LimitData F) {X' X Y : C.Obj} (f : C.Hom X' X) (θ : Cone F X Y) :
    (L.univ X' Y).invFun (θ.precomp f) = C.comp f ((L.univ X Y).invFun θ) := by
  apply bij_inv_eq
  rw [L.natural_left, (L.univ X Y).right_inv]

theorem L_inv_postcomp (L : LimitData F) {X Y Y' : C.Obj} (θ : Cone F X Y) (g : C.Hom Y Y') :
    (L.univ X Y').invFun (θ.postcomp g) = C.comp ((L.univ X Y).invFun θ) (L.limF.map g) := by
  apply bij_inv_eq
  rw [L.natural_right, (L.univ X Y).right_inv]

theorem K_inv_precomp (K : ColimitData G) {X' X Y : C.Obj} (f : C.Hom X' X)
    (ψ : Cocone G X Y) :
    (K.univ X' Y).invFun (ψ.precomp f) = C.comp (K.colimG.map f) ((K.univ X Y).invFun ψ) := by
  apply bij_inv_eq
  rw [K.natural_left, (K.univ X Y).right_inv]

theorem K_inv_postcomp (K : ColimitData G) {X Y Y' : C.Obj} (ψ : Cocone G X Y)
    (g : C.Hom Y Y') :
    (K.univ X Y').invFun (ψ.postcomp g) = C.comp ((K.univ X Y).invFun ψ) g := by
  apply bij_inv_eq
  rw [K.natural_right, (K.univ X Y).right_inv]

/-- adjunction from the star condition -/
def starToAdj (L : LimitData F) (K : ColimitData G) (S : StarEquiv F G) :
    Adjunction K.colimG L.limF where
  homEquiv X Y :=
    { toFun := fun h => (L.univ X Y).invFun ((S.equiv X Y).toFun ((K.univ X Y).toFun h))
      invFun := fun k => (K.univ X Y).invFun ((S.equiv X Y).invFun ((L.univ X Y).toFun k))
      left_inv := fun h => by
        simp only [(L.univ X Y).right_inv, (S.equiv X Y).left_inv, (K.univ X Y).left_inv]
      right_inv := fun k => by
        simp only [(K.univ X Y).right_inv, (S.equiv X Y).right_inv, (L.univ X Y).left_inv] }
  natural_left f h := by
    simp only
    rw [K.natural_left, S.natural_left, L_inv_precomp]
  natural_right h g := by
    simp only
    rw [K.natural_right, S.natural_right, L_inv_postcomp]

/-- star condition from the adjunction -/
def adjToStar (L : LimitData F) (K : ColimitData G) (A : Adjunction K.colimG L.limF) :
    StarEquiv F G where
  equiv X Y :=
    { toFun := fun ψ => (L.univ X Y).toFun ((A.homEquiv X Y).toFun ((K.univ X Y).invFun ψ))
      invFun := fun θ => (K.univ X Y).toFun ((A.homEquiv X Y).invFun ((L.univ X Y).invFun θ))
      left_inv := fun ψ => by
        simp only [(L.univ X Y).left_inv, (A.homEquiv X Y).left_inv, (K.univ X Y).right_inv]
      right_inv := fun θ => by
        simp only [(K.univ X Y).left_inv, (A.homEquiv X Y).right_inv, (L.univ X Y).right_inv] }
  natural_left f ψ := by
    simp only
    rw [K_inv_precomp, A.natural_left, L.natural_left]
  natural_right ψ g := by
    simp only
    rw [K_inv_postcomp, A.natural_right, L.natural_right]

end P1

/-! ## Part 2 -/

/-- star condition from an adjunction diagram -/
def adjDiagStar (A : AdjDiagram D C) : StarEquiv A.F A.G where
  equiv X Y :=
    { toFun := fun ψ =>
        { leg := fun d => ((A.adj d).homEquiv X Y).toFun (ψ.leg d)
          comm := fun {d d'} α =>
            (A.mate α X Y (ψ.leg d)).symm.trans
              (congrArg ((A.adj d').homEquiv X Y).toFun (ψ.comm α)) }
      invFun := fun θ =>
        { leg := fun d => ((A.adj d).homEquiv X Y).invFun (θ.leg d)
          comm := fun {d d'} α => by
            refine (bij_inv_eq ((A.adj d').homEquiv X Y) ?_).symm
            refine (A.mate α X Y _).trans ?_
            erw [((A.adj d).homEquiv X Y).right_inv]
            exact θ.comm α }
      left_inv := fun ψ => cocone_ext fun d => ((A.adj d).homEquiv X Y).left_inv _
      right_inv := fun θ => cone_ext fun d => ((A.adj d).homEquiv X Y).right_inv _ }
  natural_left f ψ := cone_ext fun d => (A.adj d).natural_left f (ψ.leg d)
  natural_right ψ g := cone_ext fun d => (A.adj d).natural_right (ψ.leg d) g

theorem part2b (F : DiagramFunctor D C)
    (Gobj : D.Obj → EndoFunctor C)
    (adj : ∀ d : D.Obj, Adjunction (Gobj d) (F.eval d)) :
    ∃ (mapD : ∀ {d d' : D.Obj}, D.Hom d d' → ∀ X : C.Obj, C.Hom ((Gobj d').obj X) ((Gobj d).obj X)),
      (∀ (d : D.Obj) (X : C.Obj), mapD (D.id d) X = C.id ((Gobj d).obj X)) ∧
      (∀ {a b c : D.Obj} (α : D.Hom a b) (β : D.Hom b c) (X : C.Obj),
        mapD (D.comp α β) X = C.comp (mapD β X) (mapD α X)) ∧
      (∀ {d d' : D.Obj} (α : D.Hom d d') {X Y : C.Obj} (f : C.Hom X Y),
        C.comp (mapD α X) ((Gobj d).map f) = C.comp ((Gobj d').map f) (mapD α Y)) ∧
      (∀ {d d' : D.Obj} (α : D.Hom d d') (X Y : C.Obj) (h : C.Hom ((Gobj d).obj X) Y),
        ((adj d').homEquiv X Y).toFun (C.comp (mapD α X) h) =
          C.comp (((adj d).homEquiv X Y).toFun h) (F.mapD α Y)) ∧
      (∀ (mapD' : ∀ {d d' : D.Obj}, D.Hom d d' → ∀ X : C.Obj, C.Hom ((Gobj d').obj X) ((Gobj d).obj X)),
        (∀ {d d' : D.Obj} (α : D.Hom d d') (X Y : C.Obj) (h : C.Hom ((Gobj d).obj X) Y),
          ((adj d').homEquiv X Y).toFun (C.comp (mapD' α X) h) =
            C.comp (((adj d).homEquiv X Y).toFun h) (F.mapD α Y)) →
        ∀ {d d' : D.Obj} (α : D.Hom d d') (X : C.Obj),
          mapD' α X = mapD α X) := by
  -- unit
  let u : ∀ (d : D.Obj) (X : C.Obj), C.Hom X (F.obj d ((Gobj d).obj X)) :=
    fun d X => ((adj d).homEquiv X ((Gobj d).obj X)).toFun (C.id _)
  let m : ∀ {d d' : D.Obj}, D.Hom d d' → ∀ X : C.Obj, C.Hom ((Gobj d').obj X) ((Gobj d).obj X) :=
    fun {d d'} α X => ((adj d').homEquiv X ((Gobj d).obj X)).invFun
      (C.comp (u d X) (F.mapD α ((Gobj d).obj X)))
  have hm : ∀ {d d' : D.Obj} (α : D.Hom d d') (X : C.Obj),
      ((adj d').homEquiv X ((Gobj d).obj X)).toFun (m α X) =
        C.comp (u d X) (F.mapD α ((Gobj d).obj X)) :=
    fun α X => ((adj _).homEquiv _ _).right_inv _
  -- toFun of h equals unit followed by F h
  have hu : ∀ (d : D.Obj) (X Y : C.Obj) (h : C.Hom ((Gobj d).obj X) Y),
      ((adj d).homEquiv X Y).toFun h = C.comp (u d X) (F.mapC d h) := by
    intro d X Y h
    have := (adj d).natural_right (C.id ((Gobj d).obj X)) h
    rw [C.id_comp] at this
    exact this
  have mate : ∀ {d d' : D.Obj} (α : D.Hom d d') (X Y : C.Obj) (h : C.Hom ((Gobj d).obj X) Y),
      ((adj d').homEquiv X Y).toFun (C.comp (m α X) h) =
        C.comp (((adj d).homEquiv X Y).toFun h) (F.mapD α Y) := by
    intro d d' α X Y h
    have := (adj d').natural_right (m α X) h
    rw [this, hm, hu]
    change C.comp (C.comp (u d X) (F.mapD α _)) (F.mapC d' h) = _
    rw [C.comp_assoc, ← F.interchange]
    exact (C.comp_assoc _ _ _).symm
  refine ⟨m, ?_, ?_, ?_, mate, ?_⟩
  · intro d X
    apply bij_inv_eq
    rw [F.mapD_id]
    exact (C.comp_id _).symm
  · intro a b c α β X
    apply bij_inj ((adj c).homEquiv X ((Gobj a).obj X))
    rw [hm, mate, hm, F.mapD_comp]
    exact (C.comp_assoc _ _ _).symm
  · intro d d' α X Y f
    apply bij_inj ((adj d').homEquiv X ((Gobj d).obj Y))
    rw [mate, (adj d').natural_left, hm]
    have h1 := (adj d).natural_left f (C.id ((Gobj d).obj Y))
    rw [C.comp_id] at h1
    change ((adj d).homEquiv X ((Gobj d).obj Y)).toFun ((Gobj d).map f) = _ at h1
    rw [h1]
    exact C.comp_assoc _ _ _
  · intro m' hm' d d' α X
    apply bij_inj ((adj d').homEquiv X ((Gobj d).obj X))
    have h1 := hm' α X _ (C.id _)
    rw [C.comp_id] at h1
    rw [h1, hm]
    rfl

/-! ## Part 3 -/

section P3
variable (I : InitialObj D) {F : DiagramFunctor D C} {G : OpDiagramFunctor D C}

theorem toObj_init : I.toObj I.init = D.id I.init := (I.unique _ _).symm

/-- cone from a leg at the initial object -/
def coneOf {X Y : C.Obj} (k : C.Hom X (F.obj I.init Y)) : Cone F X Y where
  leg d := C.comp k (F.mapD (I.toObj d) Y)
  comm {d d'} α := by
    rw [C.comp_assoc, ← F.mapD_comp, I.unique d' (D.comp (I.toObj d) α)]

/-- cocone from a leg at the initial object -/
def coconeOf {X Y : C.Obj} (h : C.Hom (G.obj I.init X) Y) : Cocone G X Y where
  leg d := C.comp (G.mapD (I.toObj d) X) h
  comm {d d'} α := by
    rw [← C.comp_assoc, ← G.mapD_comp, I.unique d' (D.comp (I.toObj d) α)]

theorem coneOf_leg {X Y : C.Obj} (k : C.Hom X (F.obj I.init Y)) :
    (coneOf I k).leg I.init = k := by
  change C.comp k (F.mapD (I.toObj I.init) Y) = k
  rw [toObj_init, F.mapD_id, C.comp_id]

theorem coconeOf_leg {X Y : C.Obj} (h : C.Hom (G.obj I.init X) Y) :
    (coconeOf I h).leg I.init = h := by
  change C.comp (G.mapD (I.toObj I.init) X) h = h
  rw [toObj_init, G.mapD_id, C.id_comp]

theorem coneOf_round {X Y : C.Obj} (θ : Cone F X Y) : coneOf I (θ.leg I.init) = θ :=
  cone_ext fun d => θ.comm (I.toObj d)

theorem coconeOf_round {X Y : C.Obj} (ψ : Cocone G X Y) : coconeOf I (ψ.leg I.init) = ψ :=
  cocone_ext fun d => ψ.comm (I.toObj d)

/-- star to adjunction at the initial object -/
def starToAdjInit (S : StarEquiv F G) : Adjunction (G.eval I.init) (F.eval I.init) where
  homEquiv X Y :=
    { toFun := fun h => ((S.equiv X Y).toFun (coconeOf I h)).leg I.init
      invFun := fun k => ((S.equiv X Y).invFun (coneOf (F := F) I k)).leg I.init
      left_inv := fun h => by
        erw [coneOf_round, (S.equiv X Y).left_inv, coconeOf_leg]
      right_inv := fun k => by
        erw [coconeOf_round, (S.equiv X Y).right_inv, coneOf_leg] }
  natural_left {X' X Y} f h := by
    have : coconeOf (G := G) I (C.comp ((G.eval I.init).map f) h) = (coconeOf I h).precomp f := by
      apply cocone_ext
      intro d
      change C.comp (G.mapD (I.toObj d) X') (C.comp (G.mapC I.init f) h) =
        C.comp (G.mapC d f) (C.comp (G.mapD (I.toObj d) X) h)
      erw [← C.comp_assoc, G.interchange, C.comp_assoc]
    exact (congrArg (fun ψ => ((S.equiv X' Y).toFun ψ).leg I.init) this).trans
      (congrArg (fun θ => θ.leg I.init) (S.natural_left f (coconeOf I h)))
  natural_right {X Y Y'} h g := by
    have : coconeOf (G := G) I (C.comp h g) = (coconeOf I h).postcomp g := by
      apply cocone_ext
      intro d
      exact (C.comp_assoc _ _ _).symm
    exact (congrArg (fun ψ => ((S.equiv X Y').toFun ψ).leg I.init) this).trans
      (congrArg (fun θ => θ.leg I.init) (S.natural_right (coconeOf I h) g))

/-- adjunction at the initial object to star -/
def adjInitToStar (A : Adjunction (G.eval I.init) (F.eval I.init)) : StarEquiv F G where
  equiv X Y :=
    { toFun := fun ψ => coneOf I ((A.homEquiv X Y).toFun (ψ.leg I.init))
      invFun := fun θ => coconeOf I ((A.homEquiv X Y).invFun (θ.leg I.init))
      left_inv := fun ψ => by
        erw [coneOf_leg, (A.homEquiv X Y).left_inv, coconeOf_round]
      right_inv := fun θ => by
        erw [coconeOf_leg, (A.homEquiv X Y).right_inv, coneOf_round] }
  natural_left {X' X Y} f ψ := by
    simp only
    have h1 : (ψ.precomp f).leg I.init = C.comp ((G.eval I.init).map f) (ψ.leg I.init) := rfl
    erw [h1, A.natural_left]
    apply cone_ext
    intro d
    exact C.comp_assoc _ _ _
  natural_right {X Y Y'} ψ g := by
    simp only
    have h1 : (ψ.postcomp g).leg I.init = C.comp (ψ.leg I.init) g := rfl
    erw [h1, A.natural_right]
    apply cone_ext
    intro d
    change C.comp (C.comp _ (F.mapC I.init g)) (F.mapD (I.toObj d) Y') =
      C.comp (C.comp _ (F.mapD (I.toObj d) Y)) (F.mapC d g)
    erw [C.comp_assoc, F.interchange, C.comp_assoc]

end P3

end General

/-! ## Part 3 examples -/

theorem arrow_absurd (h : arrowCat.Hom true false) : False := by
  rcases h with ⟨h⟩
  simp at h

/-- the arrow category has an initial object -/
def arrowInit : InitialObj arrowCat where
  init := false
  toObj _ := ⟨Or.inl rfl⟩
  unique _ α := by cases α; rfl

/-- the constant diagram with value the exponential functor -/
def expF : DiagramFunctor arrowCat typeCat where
  obj _ X := Bool → X
  mapD _ X := fun x => x
  mapC _ {_ _} f := fun k b => f (k b)
  mapD_id := by intros; rfl
  mapD_comp := by intros; rfl
  mapC_id := by intros; rfl
  mapC_comp := by intros; rfl
  interchange := by intros; rfl

/-- the constant diagram with value the product functor -/
def prodG : OpDiagramFunctor arrowCat typeCat where
  obj _ X := X × Bool
  mapD _ X := fun x => x
  mapC _ {_ _} f := fun p => (f p.1, p.2)
  mapD_id := by intros; rfl
  mapD_comp := by intros; rfl
  mapC_id := by intros; rfl
  mapC_comp := by intros; rfl
  interchange := by intros; rfl

/-- currying adjunction -/
def curryAdj (d : Bool) : Adjunction (prodG.eval d) (expF.eval d) where
  homEquiv X Y :=
    { toFun := fun h x b => h (x, b)
      invFun := fun k p => k p.1 p.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  natural_left _ _ := rfl
  natural_right _ _ := rfl

/-- the adjunction diagram -/
def curryDiag : AdjDiagram arrowCat typeCat where
  F := expF
  G := prodG
  adj := curryAdj
  mate _ _ _ _ := rfl

theorem no_bij_fun_bool : ¬ Nonempty (Bijection (Bool → Bool) Bool) := by
  rintro ⟨e⟩
  have := Fintype.card_congr (⟨e.toFun, e.invFun, e.left_inv, e.right_inv⟩ : (Bool → Bool) ≃ Bool)
  simp at this

theorem no_bij_fun_unit : ¬ Nonempty (Bijection (Bool → Bool) Unit) := by
  rintro ⟨e⟩
  have := Fintype.card_congr (⟨e.toFun, e.invFun, e.left_inv, e.right_inv⟩ : (Bool → Bool) ≃ Unit)
  simp at this

/-- identity diagram -/
def idF : DiagramFunctor arrowCat typeCat where
  obj _ X := X
  mapD _ X := fun x => x
  mapC _ {_ _} f := f
  mapD_id := by intros; rfl
  mapD_comp := by intros; rfl
  mapC_id := by intros; rfl
  mapC_comp := by intros; rfl
  interchange := by intros; rfl

/-- object part of the degenerate op-diagram -/
def gObj (d : Bool) (X : Type) : Type := cond d Empty X

/-- structure maps of the degenerate op-diagram -/
def gMapD : ∀ (d d' : Bool), arrowCat.Hom d d' → ∀ X : Type, gObj d' X → gObj d X
  | false, false, _, _ => fun x => x
  | false, true, _, _ => fun e => Empty.elim e
  | true, true, _, _ => fun x => x
  | true, false, h, _ => False.elim (arrow_absurd h)

/-- functorial maps of the degenerate op-diagram -/
def gMapC : ∀ (d : Bool) {X Y : Type}, (X → Y) → gObj d X → gObj d Y
  | false, _, _, f => f
  | true, _, _, _ => fun e => e

/-- the degenerate op-diagram -/
def degG : OpDiagramFunctor arrowCat typeCat where
  obj := gObj
  mapD {d d'} α X := gMapD d d' α X
  mapC d {_ _} f := gMapC d f
  mapD_id d _ := by cases d <;> rfl
  mapD_comp {a b c} α β _ := by
    cases a <;> cases b <;> cases c <;>
      first
        | rfl
        | (funext e; exact Empty.elim e)
        | exact False.elim (arrow_absurd α)
        | exact False.elim (arrow_absurd β)
  mapC_id d _ := by cases d <;> rfl
  mapC_comp d {_ _ _} _ _ := by cases d <;> rfl
  interchange {d d'} α {_ _} _ := by
    cases d <;> cases d' <;>
      first
        | rfl
        | (funext e; exact Empty.elim e)
        | exact False.elim (arrow_absurd α)

/-- identity adjunction at `false` -/
def idAdjFalse : Adjunction (degG.eval false) (idF.eval false) where
  homEquiv X Y :=
    { toFun := fun h => h
      invFun := fun h => h
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  natural_left _ _ := rfl
  natural_right _ _ := rfl

theorem no_adj_true : ¬ Nonempty (Adjunction (degG.eval true) (idF.eval true)) := by
  rintro ⟨A⟩
  have k : Unit → Empty := (A.homEquiv Unit Empty).toFun (fun e => e)
  exact (k ()).elim

/-! ## Part 4 -/

section P4
variable (P : PointedCat)

/-- canonical span cone -/
def spanCone (X Y : P.cat.Obj) : Cone (pointedSpanF P) X Y where
  leg d := match d with
    | SpanObj.left => P.toZero X
    | SpanObj.right => P.toZero X
    | SpanObj.center => P.cat.comp (P.toZero X) (P.fromZero Y)
  comm {d d'} α := by
    rcases α with _ | _ | _
    · cases d <;> exact P.cat.comp_id _
    · rfl
    · rfl

/-- canonical span cocone -/
def spanCocone (X Y : P.cat.Obj) : Cocone (pointedSpanG P) X Y where
  leg d := match d with
    | SpanObj.left => P.fromZero Y
    | SpanObj.right => P.fromZero Y
    | SpanObj.center => P.cat.comp (P.toZero X) (P.fromZero Y)
  comm {d d'} α := by
    rcases α with _ | _ | _
    · cases d <;> exact P.cat.id_comp _
    · rfl
    · rfl

theorem spanCone_sub {X Y : P.cat.Obj} (a b : Cone (pointedSpanF P) X Y) : a = b := by
  have hl : a.leg SpanObj.left = b.leg SpanObj.left :=
    (P.toZero_unique X _).trans (P.toZero_unique X _).symm
  have hr : a.leg SpanObj.right = b.leg SpanObj.right :=
    (P.toZero_unique X _).trans (P.toZero_unique X _).symm
  apply cone_ext
  intro d
  cases d with
  | left => exact hl
  | right => exact hr
  | center =>
    rw [← a.comm (d := SpanObj.left) (d' := SpanObj.center) SpanHom.leftToCenter,
      ← b.comm (d := SpanObj.left) (d' := SpanObj.center) SpanHom.leftToCenter, hl]

theorem spanCocone_sub {X Y : P.cat.Obj} (a b : Cocone (pointedSpanG P) X Y) : a = b := by
  have hl : a.leg SpanObj.left = b.leg SpanObj.left :=
    (P.fromZero_unique Y _).trans (P.fromZero_unique Y _).symm
  have hr : a.leg SpanObj.right = b.leg SpanObj.right :=
    (P.fromZero_unique Y _).trans (P.fromZero_unique Y _).symm
  apply cocone_ext
  intro d
  cases d with
  | left => exact hl
  | right => exact hr
  | center =>
    rw [← a.comm (d := SpanObj.left) (d' := SpanObj.center) SpanHom.leftToCenter,
      ← b.comm (d := SpanObj.left) (d' := SpanObj.center) SpanHom.leftToCenter, hl]

/-- span star -/
def spanStar : StarEquiv (pointedSpanF P) (pointedSpanG P) where
  equiv X Y :=
    { toFun := fun _ => spanCone P X Y
      invFun := fun _ => spanCocone P X Y
      left_inv := fun _ => spanCocone_sub P _ _
      right_inv := fun _ => spanCone_sub P _ _ }
  natural_left _ _ := spanCone_sub P _ _
  natural_right _ _ := spanCone_sub P _ _

theorem rigid {D : SmallCat} (F : DiagramFunctor D P.cat) (G : OpDiagramFunctor D P.cat)
    (S : StarEquiv F G) :
    (∀ X : P.cat.Obj, Nonempty (Cone F X P.zero) ∧ ∀ θ₁ θ₂ : Cone F X P.zero, θ₁ = θ₂) ∧
    (∀ Y : P.cat.Obj, Nonempty (Cocone G P.zero Y) ∧ ∀ ψ₁ ψ₂ : Cocone G P.zero Y, ψ₁ = ψ₂) := by
  constructor
  · intro X
    have hsub : ∀ a b : Cocone G X P.zero, a = b := fun a b =>
      cocone_ext fun d => (P.toZero_unique _ _).trans (P.toZero_unique _ _).symm
    refine ⟨⟨(S.equiv X P.zero).toFun
      { leg := fun d => P.toZero _
        comm := fun _ => (P.toZero_unique _ _).trans (P.toZero_unique _ _).symm }⟩, ?_⟩
    intro θ₁ θ₂
    rw [← (S.equiv X P.zero).right_inv θ₁, ← (S.equiv X P.zero).right_inv θ₂,
      hsub ((S.equiv X P.zero).invFun θ₁)]
  · intro Y
    have hsub : ∀ a b : Cone F P.zero Y, a = b := fun a b =>
      cone_ext fun d => (P.fromZero_unique _ _).trans (P.fromZero_unique _ _).symm
    refine ⟨⟨(S.equiv P.zero Y).invFun
      { leg := fun d => P.fromZero _
        comm := fun _ => (P.fromZero_unique _ _).trans (P.fromZero_unique _ _).symm }⟩, ?_⟩
    intro ψ₁ ψ₂
    rw [← (S.equiv P.zero Y).left_inv ψ₁, ← (S.equiv P.zero Y).left_inv ψ₂,
      hsub ((S.equiv P.zero Y).toFun ψ₁)]

end P4

/-- discrete star -/
def discStar (C : Cat) : StarEquiv (discreteDiagF C) (discreteDiagG C) where
  equiv X Y :=
    { toFun := fun ψ =>
        { leg := ψ.leg
          comm := fun {d d'} α => by
            obtain ⟨h⟩ := α
            subst h
            exact C.comp_id _ }
      invFun := fun θ =>
        { leg := θ.leg
          comm := fun {d d'} α => by
            obtain ⟨h⟩ := α
            subst h
            exact C.id_comp _ }
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  natural_left _ _ := rfl
  natural_right _ _ := rfl

theorem solution' :
    (∀ (D : SmallCat) (C : Cat) (F : DiagramFunctor D C) (G : OpDiagramFunctor D C)
       (L : LimitData F) (K : ColimitData G),
       Nonempty (StarEquiv F G) ↔ Nonempty (Adjunction K.colimG L.limF)) ∧
    ((∀ (D : SmallCat) (C : Cat) (A : AdjDiagram D C), Nonempty (StarEquiv A.F A.G)) ∧
     (∀ (D : SmallCat) (C : Cat) (F : DiagramFunctor D C)
        (Gobj : D.Obj → EndoFunctor C)
        (adj : ∀ d : D.Obj, Adjunction (Gobj d) (F.eval d)),
        ∃ (mapD : ∀ {d d' : D.Obj}, D.Hom d d' → ∀ X : C.Obj, C.Hom ((Gobj d').obj X) ((Gobj d).obj X)),
          (∀ (d : D.Obj) (X : C.Obj), mapD (D.id d) X = C.id ((Gobj d).obj X)) ∧
          (∀ {a b c : D.Obj} (α : D.Hom a b) (β : D.Hom b c) (X : C.Obj),
            mapD (D.comp α β) X = C.comp (mapD β X) (mapD α X)) ∧
          (∀ {d d' : D.Obj} (α : D.Hom d d') {X Y : C.Obj} (f : C.Hom X Y),
            C.comp (mapD α X) ((Gobj d).map f) = C.comp ((Gobj d').map f) (mapD α Y)) ∧
          (∀ {d d' : D.Obj} (α : D.Hom d d') (X Y : C.Obj) (h : C.Hom ((Gobj d).obj X) Y),
            ((adj d').homEquiv X Y).toFun (C.comp (mapD α X) h) =
              C.comp (((adj d).homEquiv X Y).toFun h) (F.mapD α Y)) ∧
          (∀ (mapD' : ∀ {d d' : D.Obj}, D.Hom d d' → ∀ X : C.Obj, C.Hom ((Gobj d').obj X) ((Gobj d).obj X)),
            (∀ {d d' : D.Obj} (α : D.Hom d d') (X Y : C.Obj) (h : C.Hom ((Gobj d).obj X) Y),
              ((adj d').homEquiv X Y).toFun (C.comp (mapD' α X) h) =
                C.comp (((adj d).homEquiv X Y).toFun h) (F.mapD α Y)) →
            ∀ {d d' : D.Obj} (α : D.Hom d d') (X : C.Obj),
              mapD' α X = mapD α X))) ∧
    ((∀ (D : SmallCat) (I : InitialObj D) (C : Cat)
        (F : DiagramFunctor D C) (G : OpDiagramFunctor D C),
        Nonempty (StarEquiv F G) ↔ Nonempty (Adjunction (G.eval I.init) (F.eval I.init))) ∧
     (∃ (A : AdjDiagram arrowCat typeCat),
        (∃ X : Type, ¬Nonempty (Bijection (A.F.obj false X) X) ∧
          ¬Nonempty (Bijection (A.F.obj false X) Unit)) ∧
        Nonempty (StarEquiv A.F A.G)) ∧
     (∃ (F : DiagramFunctor arrowCat typeCat) (G : OpDiagramFunctor arrowCat typeCat),
        Nonempty (StarEquiv F G) ∧
        ¬Nonempty (Adjunction (G.eval true) (F.eval true)))) ∧
    ((∀ (P : PointedCat), Nonempty (StarEquiv (pointedSpanF P) (pointedSpanG P))) ∧
     (∀ (C : Cat), Nonempty (StarEquiv (discreteDiagF C) (discreteDiagG C))) ∧
     (∀ (P : PointedCat) (D : SmallCat)
        (F : DiagramFunctor D P.cat) (G : OpDiagramFunctor D P.cat),
        Nonempty (StarEquiv F G) →
        (∀ X : P.cat.Obj, Nonempty (Cone F X P.zero) ∧ ∀ θ₁ θ₂ : Cone F X P.zero, θ₁ = θ₂) ∧
        (∀ Y : P.cat.Obj, Nonempty (Cocone G P.zero Y) ∧ ∀ ψ₁ ψ₂ : Cocone G P.zero Y, ψ₁ = ψ₂))) := by
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro D C F G L K
    exact ⟨fun ⟨S⟩ => ⟨starToAdj L K S⟩, fun ⟨A⟩ => ⟨adjToStar L K A⟩⟩
  · intro D C A
    exact ⟨adjDiagStar A⟩
  · intro D C F Gobj adj
    exact part2b F Gobj adj
  · intro D I C F G
    exact ⟨fun ⟨S⟩ => ⟨starToAdjInit I S⟩, fun ⟨A⟩ => ⟨adjInitToStar I A⟩⟩
  · exact ⟨curryDiag, ⟨Bool, no_bij_fun_bool, no_bij_fun_unit⟩, ⟨adjDiagStar curryDiag⟩⟩
  · exact ⟨idF, degG, ⟨adjInitToStar arrowInit idAdjFalse⟩, no_adj_true⟩
  · intro P
    exact ⟨spanStar P⟩
  · intro C
    exact ⟨discStar C⟩
  · intro P D F G ⟨S⟩
    exact rigid P F G S

end OMA.P514550

theorem OMA.solution : type_of% @OMA.S_mo_514550.main := OMA.P514550.solution'
