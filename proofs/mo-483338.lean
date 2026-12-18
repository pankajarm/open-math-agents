import OMAStatements.S_mo_483338

namespace OMA_mo_483338

open OMA.S_mo_483338

/-! ### Helper lemmas for `HEq` -/

private theorem heq_of_eq_rec {α : Type 0} {P : α → Type 0} {a b : α} (h : a = b) (x : P a) :
    HEq (h ▸ x) x := by
  subst h; rfl

private theorem cast_heq_right {α β : Type 0} (h : α = β) (x : α) :
    HEq x (cast h x) := by
  subst h; rfl

/-! ### Part 1: `(Cat, ×)-Cat ≃ 2-Cat` -/

private def toTwoCatOn (Ob : Type 0) (E : CatEnrichedOn Ob) : TwoCatOn Ob where
  Hom1 X Y := (E.HomCat X Y).Obj
  Hom2 f g := (E.HomCat _ _).Hom f g
  id1 := E.idObj
  comp1 := E.compObj
  id1_comp1 := E.idObj_compObj
  comp1_id1 := E.compObj_idObj
  assoc1 := E.assocObj
  id2 f := (E.HomCat _ _).id f
  vcomp β α := (E.HomCat _ _).comp β α
  id2_vcomp α := (E.HomCat _ _).id_comp α
  vcomp_id2 α := (E.HomCat _ _).comp_id α
  vassoc γ β α := (E.HomCat _ _).assoc γ β α
  hcomp := E.compMap
  hcomp_id2 := E.compMap_id
  interchange := E.compMap_comp
  id1_hcomp := E.idObj_compMap
  hcomp_id1 := E.compMap_idObj
  hassoc := E.assocMap

private def fromTwoCatOn (Ob : Type 0) (T : TwoCatOn Ob) : CatEnrichedOn Ob where
  HomCat X Y := {
    Obj := T.Hom1 X Y
    Hom := T.Hom2
    id := T.id2
    comp := T.vcomp
    id_comp := T.id2_vcomp
    comp_id := T.vcomp_id2
    assoc := T.vassoc
  }
  idObj := T.id1
  compObj := T.comp1
  compMap := T.hcomp
  compMap_id := T.hcomp_id2
  compMap_comp := T.interchange
  idObj_compObj := T.id1_comp1
  compObj_idObj := T.comp1_id1
  assocObj := T.assoc1
  idObj_compMap := T.id1_hcomp
  compMap_idObj := T.hcomp_id1
  assocMap := T.hassoc

private theorem part1 (Ob : Type 0) :
    ∃ (toTwo : CatEnrichedOn Ob → TwoCatOn Ob) (fromTwo : TwoCatOn Ob → CatEnrichedOn Ob),
      (∀ E, fromTwo (toTwo E) = E) ∧ (∀ T, toTwo (fromTwo T) = T) :=
  ⟨toTwoCatOn Ob, fromTwoCatOn Ob, fun E => by cases E; rfl, fun T => by cases T; rfl⟩

/-! ### Part 2: `SqGray` vs `SqCart` -/

private def sqGray : TwoCat where
  Obj := Unit
  Hom1 _ _ := Bool
  Hom2 _ _ := Unit
  id1 _ := true
  comp1 a b := a && b
  id1_comp1 f := by cases f <;> rfl
  comp1_id1 f := by cases f <;> rfl
  assoc1 h g f := by cases h <;> cases g <;> cases f <;> rfl
  id2 _ := ()
  vcomp _ _ := ()
  id2_vcomp _ := rfl
  vcomp_id2 _ := rfl
  vassoc _ _ _ := rfl
  hcomp _ _ := ()
  hcomp_id2 _ _ := rfl
  interchange _ _ _ _ := rfl
  id1_hcomp _ := HEq.rfl
  hcomp_id1 _ := HEq.rfl
  hassoc _ _ _ := HEq.rfl

private def sqCart : TwoCat where
  Obj := Unit
  Hom1 _ _ := Unit
  Hom2 _ _ := Unit
  id1 _ := ()
  comp1 _ _ := ()
  id1_comp1 _ := rfl
  comp1_id1 _ := rfl
  assoc1 _ _ _ := rfl
  id2 _ := ()
  vcomp _ _ := ()
  id2_vcomp _ := rfl
  vcomp_id2 _ := rfl
  vassoc _ _ _ := rfl
  hcomp _ _ := ()
  hcomp_id2 _ _ := rfl
  interchange _ _ _ _ := rfl
  id1_hcomp _ := HEq.rfl
  hcomp_id1 _ := HEq.rfl
  hassoc _ _ _ := HEq.rfl

private def sqProj : Strict2Functor sqGray sqCart where
  obj _ := ()
  map1 _ := ()
  map2 _ := ()
  map1_id _ := rfl
  map1_comp _ _ := rfl
  map2_id _ := rfl
  map2_vcomp _ _ := rfl
  map2_hcomp _ _ := HEq.rfl

private theorem part2 :
    ∃ (SqGray SqCart : TwoCat) (q : Strict2Functor SqGray SqCart),
      (∃ g : SqCart.Obj → SqGray.Obj,
        (∀ X, g (q.obj X) = X) ∧ (∀ Y, q.obj (g Y) = Y)) ∧
      (∀ (X Y : SqGray.Obj) (f : SqCart.Hom1 (q.obj X) (q.obj Y)),
        ∃ f' : SqGray.Hom1 X Y, q.map1 f' = f) ∧
      IsLocalEquiv SqGray SqCart q ∧
      ¬ IsStrict2Iso SqGray SqCart q := by
  refine ⟨sqGray, sqCart, sqProj, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun _ => (), fun _ => rfl, fun _ => rfl⟩
  · intro _ _ f; exact ⟨true, by cases f; rfl⟩
  · refine ⟨fun _ _ g => ⟨true, (), (), rfl, rfl⟩, fun _ _ _ _ β => ⟨(), by cases β; rfl, fun α' _ => by cases α'; rfl⟩⟩
  · intro ⟨_, hinj, _, _⟩
    have h := hinj () () true false rfl
    exact Bool.noConfusion h

/-! ### Part 3: Full and Faithful Change of Base for Enriched Categories -/

private theorem smallCat_comp_heq {C : SmallCat}
    {A A' B B' D D' : C.Obj}
    (hA : A = A') (hB : B = B') (hD : D = D')
    {g : C.Hom B D} {g' : C.Hom B' D'}
    {f : C.Hom A B} {f' : C.Hom A' B'}
    (hg : HEq g g') (hf : HEq f f') :
    HEq (C.comp g f) (C.comp g' f') := by
  subst hA; subst hB; subst hD
  cases hg; cases hf; rfl

private theorem smallCat_id_heq {C : SmallCat} {A A' : C.Obj} (h : A = A') :
    HEq (C.id A) (C.id A') := by
  subst h; rfl

private theorem smallFunctor_map_heq {C D : SmallCat} (F : SmallFunctor C D)
    {A A' B B' : C.Obj} (hA : A = A') (hB : B = B')
    {f : C.Hom A B} {f' : C.Hom A' B'} (hf : HEq f f') :
    HEq (F.map f) (F.map f') := by
  subst hA; subst hB; cases hf; rfl

private def changeOfBaseObj {V W : StrictMonCat} (F : LaxMonFunctor V W) (A : VCat V) : VCat W where
  Ob := A.Ob
  Hom X Y := F.F.obj (A.Hom X Y)
  id X := W.C.comp (F.F.map (A.id X)) F.eps
  comp {X Y Z} := W.C.comp (F.F.map (@A.comp X Y Z)) (F.mu (A.Hom Y Z) (A.Hom X Y))
  id_comp {X Y} := by
    have hid : W.C.id (F.F.obj (A.Hom X Y)) = W.C.comp (F.F.map (V.C.id (A.Hom X Y))) (W.C.id (F.F.obj (A.Hom X Y))) := by
      rw [F.F.map_id, W.C.id_comp]
    have h1 : W.C.comp (W.C.comp (F.F.map (@A.comp X Y Y)) (F.mu (A.Hom Y Y) (A.Hom X Y)))
        (W.tensorHom (W.C.comp (F.F.map (A.id Y)) F.eps) (W.C.id (F.F.obj (A.Hom X Y)))) =
        W.C.comp (F.F.map (V.C.comp (@A.comp X Y Y) (V.tensorHom (A.id Y) (V.C.id (A.Hom X Y)))))
          (W.C.comp (F.mu V.unit (A.Hom X Y)) (W.tensorHom F.eps (W.C.id (F.F.obj (A.Hom X Y))))) := by
      calc W.C.comp (W.C.comp (F.F.map (@A.comp X Y Y)) (F.mu (A.Hom Y Y) (A.Hom X Y)))
            (W.tensorHom (W.C.comp (F.F.map (A.id Y)) F.eps) (W.C.id (F.F.obj (A.Hom X Y))))
          = W.C.comp (W.C.comp (F.F.map (@A.comp X Y Y)) (F.mu (A.Hom Y Y) (A.Hom X Y)))
              (W.tensorHom (W.C.comp (F.F.map (A.id Y)) F.eps)
                (W.C.comp (F.F.map (V.C.id (A.Hom X Y))) (W.C.id (F.F.obj (A.Hom X Y))))) := by rw [← hid]
        _ = W.C.comp (W.C.comp (F.F.map (@A.comp X Y Y)) (F.mu (A.Hom Y Y) (A.Hom X Y)))
              (W.C.comp (W.tensorHom (F.F.map (A.id Y)) (F.F.map (V.C.id (A.Hom X Y))))
                (W.tensorHom F.eps (W.C.id (F.F.obj (A.Hom X Y))))) := by rw [W.tensor_comp]
        _ = W.C.comp (W.C.comp (F.F.map (@A.comp X Y Y))
              (W.C.comp (F.mu (A.Hom Y Y) (A.Hom X Y))
                (W.tensorHom (F.F.map (A.id Y)) (F.F.map (V.C.id (A.Hom X Y))))))
              (W.tensorHom F.eps (W.C.id (F.F.obj (A.Hom X Y)))) := by rw [← W.C.assoc, W.C.assoc (F.F.map (@A.comp X Y Y))]
        _ = W.C.comp (W.C.comp (F.F.map (@A.comp X Y Y))
              (W.C.comp (F.F.map (V.tensorHom (A.id Y) (V.C.id (A.Hom X Y)))) (F.mu V.unit (A.Hom X Y))))
              (W.tensorHom F.eps (W.C.id (F.F.obj (A.Hom X Y)))) := by rw [← F.mu_nat]
        _ = W.C.comp (F.F.map (V.C.comp (@A.comp X Y Y) (V.tensorHom (A.id Y) (V.C.id (A.Hom X Y)))))
              (W.C.comp (F.mu V.unit (A.Hom X Y)) (W.tensorHom F.eps (W.C.id (F.F.obj (A.Hom X Y))))) := by
            rw [← W.C.assoc (F.F.map (@A.comp X Y Y)), ← F.F.map_comp, W.C.assoc]
    rw [h1]
    have h2 : HEq (F.F.map (V.C.comp (@A.comp X Y Y) (V.tensorHom (A.id Y) (V.C.id (A.Hom X Y)))))
        (W.C.id (F.F.obj (A.Hom X Y))) := by
      have ha := smallFunctor_map_heq F.F (V.unit_tensor (A.Hom X Y)) rfl (@A.id_comp X Y)
      rw [F.F.map_id] at ha
      exact ha
    have h3 := smallCat_comp_heq (W.unit_tensor (F.F.obj (A.Hom X Y)))
      (congrArg F.F.obj (V.unit_tensor (A.Hom X Y))) rfl h2 (F.left_unital (A.Hom X Y))
    rw [W.C.id_comp] at h3
    exact h3
  comp_id {X Y} := by
    have hid : W.C.id (F.F.obj (A.Hom X Y)) = W.C.comp (F.F.map (V.C.id (A.Hom X Y))) (W.C.id (F.F.obj (A.Hom X Y))) := by
      rw [F.F.map_id, W.C.id_comp]
    have h1 : W.C.comp (W.C.comp (F.F.map (@A.comp X X Y)) (F.mu (A.Hom X Y) (A.Hom X X)))
        (W.tensorHom (W.C.id (F.F.obj (A.Hom X Y))) (W.C.comp (F.F.map (A.id X)) F.eps)) =
        W.C.comp (F.F.map (V.C.comp (@A.comp X X Y) (V.tensorHom (V.C.id (A.Hom X Y)) (A.id X))))
          (W.C.comp (F.mu (A.Hom X Y) V.unit) (W.tensorHom (W.C.id (F.F.obj (A.Hom X Y))) F.eps)) := by
      calc W.C.comp (W.C.comp (F.F.map (@A.comp X X Y)) (F.mu (A.Hom X Y) (A.Hom X X)))
            (W.tensorHom (W.C.id (F.F.obj (A.Hom X Y))) (W.C.comp (F.F.map (A.id X)) F.eps))
          = W.C.comp (W.C.comp (F.F.map (@A.comp X X Y)) (F.mu (A.Hom X Y) (A.Hom X X)))
              (W.tensorHom (W.C.comp (F.F.map (V.C.id (A.Hom X Y))) (W.C.id (F.F.obj (A.Hom X Y))))
                (W.C.comp (F.F.map (A.id X)) F.eps)) := by rw [← hid]
        _ = W.C.comp (W.C.comp (F.F.map (@A.comp X X Y)) (F.mu (A.Hom X Y) (A.Hom X X)))
              (W.C.comp (W.tensorHom (F.F.map (V.C.id (A.Hom X Y))) (F.F.map (A.id X)))
                (W.tensorHom (W.C.id (F.F.obj (A.Hom X Y))) F.eps)) := by rw [W.tensor_comp]
        _ = W.C.comp (W.C.comp (F.F.map (@A.comp X X Y))
              (W.C.comp (F.mu (A.Hom X Y) (A.Hom X X))
                (W.tensorHom (F.F.map (V.C.id (A.Hom X Y))) (F.F.map (A.id X)))))
              (W.tensorHom (W.C.id (F.F.obj (A.Hom X Y))) F.eps) := by rw [← W.C.assoc, W.C.assoc (F.F.map (@A.comp X X Y))]
        _ = W.C.comp (W.C.comp (F.F.map (@A.comp X X Y))
              (W.C.comp (F.F.map (V.tensorHom (V.C.id (A.Hom X Y)) (A.id X))) (F.mu (A.Hom X Y) V.unit)))
              (W.tensorHom (W.C.id (F.F.obj (A.Hom X Y))) F.eps) := by rw [← F.mu_nat]
        _ = W.C.comp (F.F.map (V.C.comp (@A.comp X X Y) (V.tensorHom (V.C.id (A.Hom X Y)) (A.id X))))
              (W.C.comp (F.mu (A.Hom X Y) V.unit) (W.tensorHom (W.C.id (F.F.obj (A.Hom X Y))) F.eps)) := by
            rw [← W.C.assoc (F.F.map (@A.comp X X Y)), ← F.F.map_comp, W.C.assoc]
    rw [h1]
    have h2 : HEq (F.F.map (V.C.comp (@A.comp X X Y) (V.tensorHom (V.C.id (A.Hom X Y)) (A.id X))))
        (W.C.id (F.F.obj (A.Hom X Y))) := by
      have ha := smallFunctor_map_heq F.F (V.tensor_unit (A.Hom X Y)) rfl (@A.comp_id X Y)
      rw [F.F.map_id] at ha
      exact ha
    have h3 := smallCat_comp_heq (W.tensor_unit (F.F.obj (A.Hom X Y)))
      (congrArg F.F.obj (V.tensor_unit (A.Hom X Y))) rfl h2 (F.right_unital (A.Hom X Y))
    rw [W.C.id_comp] at h3
    exact h3
  assoc {W₀ X Y Z} := by
    have hidL : W.C.id (F.F.obj (A.Hom W₀ X)) = W.C.comp (F.F.map (V.C.id (A.Hom W₀ X))) (W.C.id (F.F.obj (A.Hom W₀ X))) := by
      rw [F.F.map_id, W.C.id_comp]
    have hL : W.C.comp (W.C.comp (F.F.map (@A.comp W₀ X Z)) (F.mu (A.Hom X Z) (A.Hom W₀ X)))
        (W.tensorHom (W.C.comp (F.F.map (@A.comp X Y Z)) (F.mu (A.Hom Y Z) (A.Hom X Y)))
          (W.C.id (F.F.obj (A.Hom W₀ X)))) =
        W.C.comp (F.F.map (V.C.comp (@A.comp W₀ X Z) (V.tensorHom (@A.comp X Y Z) (V.C.id (A.Hom W₀ X)))))
          (W.C.comp (F.mu (V.tensorObj (A.Hom Y Z) (A.Hom X Y)) (A.Hom W₀ X))
            (W.tensorHom (F.mu (A.Hom Y Z) (A.Hom X Y)) (W.C.id (F.F.obj (A.Hom W₀ X))))) := by
      calc W.C.comp (W.C.comp (F.F.map (@A.comp W₀ X Z)) (F.mu (A.Hom X Z) (A.Hom W₀ X)))
            (W.tensorHom (W.C.comp (F.F.map (@A.comp X Y Z)) (F.mu (A.Hom Y Z) (A.Hom X Y)))
              (W.C.id (F.F.obj (A.Hom W₀ X))))
          = W.C.comp (W.C.comp (F.F.map (@A.comp W₀ X Z)) (F.mu (A.Hom X Z) (A.Hom W₀ X)))
              (W.tensorHom (W.C.comp (F.F.map (@A.comp X Y Z)) (F.mu (A.Hom Y Z) (A.Hom X Y)))
                (W.C.comp (F.F.map (V.C.id (A.Hom W₀ X))) (W.C.id (F.F.obj (A.Hom W₀ X))))) := by rw [← hidL]
        _ = W.C.comp (W.C.comp (F.F.map (@A.comp W₀ X Z)) (F.mu (A.Hom X Z) (A.Hom W₀ X)))
              (W.C.comp (W.tensorHom (F.F.map (@A.comp X Y Z)) (F.F.map (V.C.id (A.Hom W₀ X))))
                (W.tensorHom (F.mu (A.Hom Y Z) (A.Hom X Y)) (W.C.id (F.F.obj (A.Hom W₀ X))))) := by rw [W.tensor_comp]
        _ = W.C.comp (W.C.comp (F.F.map (@A.comp W₀ X Z))
              (W.C.comp (F.mu (A.Hom X Z) (A.Hom W₀ X))
                (W.tensorHom (F.F.map (@A.comp X Y Z)) (F.F.map (V.C.id (A.Hom W₀ X))))))
              (W.tensorHom (F.mu (A.Hom Y Z) (A.Hom X Y)) (W.C.id (F.F.obj (A.Hom W₀ X)))) := by
            rw [← W.C.assoc, W.C.assoc (F.F.map (@A.comp W₀ X Z))]
        _ = W.C.comp (W.C.comp (F.F.map (@A.comp W₀ X Z))
              (W.C.comp (F.F.map (V.tensorHom (@A.comp X Y Z) (V.C.id (A.Hom W₀ X))))
                (F.mu (V.tensorObj (A.Hom Y Z) (A.Hom X Y)) (A.Hom W₀ X))))
              (W.tensorHom (F.mu (A.Hom Y Z) (A.Hom X Y)) (W.C.id (F.F.obj (A.Hom W₀ X)))) := by rw [← F.mu_nat]
        _ = W.C.comp (F.F.map (V.C.comp (@A.comp W₀ X Z) (V.tensorHom (@A.comp X Y Z) (V.C.id (A.Hom W₀ X)))))
              (W.C.comp (F.mu (V.tensorObj (A.Hom Y Z) (A.Hom X Y)) (A.Hom W₀ X))
                (W.tensorHom (F.mu (A.Hom Y Z) (A.Hom X Y)) (W.C.id (F.F.obj (A.Hom W₀ X))))) := by
            rw [← W.C.assoc (F.F.map (@A.comp W₀ X Z)), ← F.F.map_comp, W.C.assoc]
    have hidR : W.C.id (F.F.obj (A.Hom Y Z)) = W.C.comp (F.F.map (V.C.id (A.Hom Y Z))) (W.C.id (F.F.obj (A.Hom Y Z))) := by
      rw [F.F.map_id, W.C.id_comp]
    have hR : W.C.comp (W.C.comp (F.F.map (@A.comp W₀ Y Z)) (F.mu (A.Hom Y Z) (A.Hom W₀ Y)))
        (W.tensorHom (W.C.id (F.F.obj (A.Hom Y Z)))
          (W.C.comp (F.F.map (@A.comp W₀ X Y)) (F.mu (A.Hom X Y) (A.Hom W₀ X)))) =
        W.C.comp (F.F.map (V.C.comp (@A.comp W₀ Y Z) (V.tensorHom (V.C.id (A.Hom Y Z)) (@A.comp W₀ X Y))))
          (W.C.comp (F.mu (A.Hom Y Z) (V.tensorObj (A.Hom X Y) (A.Hom W₀ X)))
            (W.tensorHom (W.C.id (F.F.obj (A.Hom Y Z))) (F.mu (A.Hom X Y) (A.Hom W₀ X)))) := by
      calc W.C.comp (W.C.comp (F.F.map (@A.comp W₀ Y Z)) (F.mu (A.Hom Y Z) (A.Hom W₀ Y)))
            (W.tensorHom (W.C.id (F.F.obj (A.Hom Y Z)))
              (W.C.comp (F.F.map (@A.comp W₀ X Y)) (F.mu (A.Hom X Y) (A.Hom W₀ X))))
          = W.C.comp (W.C.comp (F.F.map (@A.comp W₀ Y Z)) (F.mu (A.Hom Y Z) (A.Hom W₀ Y)))
              (W.tensorHom (W.C.comp (F.F.map (V.C.id (A.Hom Y Z))) (W.C.id (F.F.obj (A.Hom Y Z))))
                (W.C.comp (F.F.map (@A.comp W₀ X Y)) (F.mu (A.Hom X Y) (A.Hom W₀ X)))) := by rw [← hidR]
        _ = W.C.comp (W.C.comp (F.F.map (@A.comp W₀ Y Z)) (F.mu (A.Hom Y Z) (A.Hom W₀ Y)))
              (W.C.comp (W.tensorHom (F.F.map (V.C.id (A.Hom Y Z))) (F.F.map (@A.comp W₀ X Y)))
                (W.tensorHom (W.C.id (F.F.obj (A.Hom Y Z))) (F.mu (A.Hom X Y) (A.Hom W₀ X)))) := by rw [W.tensor_comp]
        _ = W.C.comp (W.C.comp (F.F.map (@A.comp W₀ Y Z))
              (W.C.comp (F.mu (A.Hom Y Z) (A.Hom W₀ Y))
                (W.tensorHom (F.F.map (V.C.id (A.Hom Y Z))) (F.F.map (@A.comp W₀ X Y)))))
              (W.tensorHom (W.C.id (F.F.obj (A.Hom Y Z))) (F.mu (A.Hom X Y) (A.Hom W₀ X))) := by
            rw [← W.C.assoc, W.C.assoc (F.F.map (@A.comp W₀ Y Z))]
        _ = W.C.comp (W.C.comp (F.F.map (@A.comp W₀ Y Z))
              (W.C.comp (F.F.map (V.tensorHom (V.C.id (A.Hom Y Z)) (@A.comp W₀ X Y)))
                (F.mu (A.Hom Y Z) (V.tensorObj (A.Hom X Y) (A.Hom W₀ X)))))
              (W.tensorHom (W.C.id (F.F.obj (A.Hom Y Z))) (F.mu (A.Hom X Y) (A.Hom W₀ X))) := by rw [← F.mu_nat]
        _ = W.C.comp (F.F.map (V.C.comp (@A.comp W₀ Y Z) (V.tensorHom (V.C.id (A.Hom Y Z)) (@A.comp W₀ X Y))))
              (W.C.comp (F.mu (A.Hom Y Z) (V.tensorObj (A.Hom X Y) (A.Hom W₀ X)))
                (W.tensorHom (W.C.id (F.F.obj (A.Hom Y Z))) (F.mu (A.Hom X Y) (A.Hom W₀ X)))) := by
            rw [← W.C.assoc (F.F.map (@A.comp W₀ Y Z)), ← F.F.map_comp, W.C.assoc]
    rw [hL, hR]
    exact smallCat_comp_heq
      (W.tensor_assoc (F.F.obj (A.Hom Y Z)) (F.F.obj (A.Hom X Y)) (F.F.obj (A.Hom W₀ X)))
      (congrArg F.F.obj (V.tensor_assoc (A.Hom Y Z) (A.Hom X Y) (A.Hom W₀ X)))
      rfl
      (smallFunctor_map_heq F.F (V.tensor_assoc (A.Hom Y Z) (A.Hom X Y) (A.Hom W₀ X)) rfl (@A.assoc W₀ X Y Z))
      (F.assoc_coh (A.Hom Y Z) (A.Hom X Y) (A.Hom W₀ X))

private def changeOfBaseFun {V W : StrictMonCat} (F : LaxMonFunctor V W)
    {A B : VCat V} (Φ : VFunctor A B) :
    VFunctor (changeOfBaseObj F A) (changeOfBaseObj F B) where
  obj := Φ.obj
  map {X Y} := F.F.map (@Φ.map X Y)
  map_id X := by
    dsimp only [changeOfBaseObj]
    rw [← W.C.assoc, ← F.F.map_comp, Φ.map_id X]
  map_comp {X Y Z} := by
    dsimp only [changeOfBaseObj]
    rw [← W.C.assoc, ← F.F.map_comp, @Φ.map_comp X Y Z, F.F.map_comp, W.C.assoc, F.mu_nat, ← W.C.assoc]

private theorem vfunctor_ext {V : StrictMonCat} {A B : VCat V} (Φ₁ Φ₂ : VFunctor A B)
    (hobj : Φ₁.obj = Φ₂.obj)
    (hmap : ∀ (X Y : A.Ob), HEq (@Φ₁.map X Y) (@Φ₂.map X Y)) : Φ₁ = Φ₂ := by
  cases Φ₁ with
  | mk o1 m1 _ _ =>
    cases Φ₂ with
    | mk o2 m2 _ _ =>
      dsimp only at hobj hmap
      subst hobj
      have hm : @m1 = @m2 := by
        funext X Y
        exact eq_of_heq (hmap X Y)
      subst hm
      rfl

private theorem part3 (V W : StrictMonCat) (F : LaxMonFunctor V W)
    (hFaith : ∀ {A B : V.C.Obj} (f₁ f₂ : V.C.Hom A B), F.F.map f₁ = F.F.map f₂ → f₁ = f₂)
    (hFull : ∀ {A B : V.C.Obj} (g : W.C.Hom (F.F.obj A) (F.F.obj B)),
      ∃ f : V.C.Hom A B, F.F.map f = g)
    (hMuEpi : ∀ A B : V.C.Obj, IsEpi W.C (F.mu A B))
    (hEpsEpi : IsEpi W.C F.eps) :
    ∃ (onCat : VCat V → VCat W),
      ∀ (A B : VCat V),
        ∃ (onFun : VFunctor A B → VFunctor (onCat A) (onCat B)),
          (∀ Φ₁ Φ₂, onFun Φ₁ = onFun Φ₂ → Φ₁ = Φ₂) ∧
          (∀ Ψ : VFunctor (onCat A) (onCat B), ∃ Φ : VFunctor A B, onFun Φ = Ψ) := by
  refine ⟨changeOfBaseObj F, fun A B => ⟨changeOfBaseFun F, ?_, ?_⟩⟩
  · intro Φ₁ Φ₂ heq
    have hobj : Φ₁.obj = Φ₂.obj :=
      congrArg (fun (Φ : VFunctor (changeOfBaseObj F A) (changeOfBaseObj F B)) => Φ.obj) heq
    apply vfunctor_ext Φ₁ Φ₂ hobj
    intro X Y
    cases Φ₁ with
    | mk o1 m1 _ _ =>
      cases Φ₂ with
      | mk o2 m2 _ _ =>
        dsimp only at hobj
        subst hobj
        have hmap : F.F.map (@m1 X Y) = F.F.map (@m2 X Y) := by
          injection heq with _ hmap_eq
          exact congrFun (congrFun hmap_eq X) Y
        exact heq_of_eq (hFaith _ _ hmap)
  · intro Ψ
    let liftMap : ∀ {X Y : A.Ob}, V.C.Hom (A.Hom X Y) (B.Hom (Ψ.obj X) (Ψ.obj Y)) :=
      fun {X Y} => Classical.choose (hFull (@Ψ.map X Y))
    have hlift : ∀ {X Y : A.Ob}, F.F.map (@liftMap X Y) = @Ψ.map X Y :=
      fun {X Y} => Classical.choose_spec (hFull (@Ψ.map X Y))
    refine ⟨{
      obj := Ψ.obj
      map := @liftMap
      map_id := fun X => by
        apply hFaith
        apply hEpsEpi
        rw [F.F.map_comp, W.C.assoc, hlift]
        exact Ψ.map_id X
      map_comp := fun {X Y Z} => by
        apply hFaith
        apply hMuEpi
        rw [F.F.map_comp, W.C.assoc, hlift]
        have h := @Ψ.map_comp X Y Z
        dsimp only [changeOfBaseObj] at h
        rw [h, F.F.map_comp, W.C.assoc, W.C.assoc, ← @hlift Y Z, ← @hlift X Y, ← F.mu_nat]
    }, ?_⟩
    apply vfunctor_ext (changeOfBaseFun F _) Ψ rfl
    intro X Y
    exact heq_of_eq hlift

/-! ### Part 4: Strictification Adjunction `L ⊣ R` and Non-Strictness -/

private inductive Rel2 (G : GrayModel) : G.Cell2 → G.Cell2 → Prop where
  | inter (a b c d : G.Cell2) :
      Rel2 G (G.vcomp2 (G.hcomp2 a b) (G.hcomp2 c d)) (G.hcomp2 (G.vcomp2 a c) (G.vcomp2 b d))
  | hcong_l {a a' : G.Cell2} (h : Rel2 G a a') (b : G.Cell2) :
      Rel2 G (G.hcomp2 a b) (G.hcomp2 a' b)
  | hcong_r (a : G.Cell2) {b b' : G.Cell2} (h : Rel2 G b b') :
      Rel2 G (G.hcomp2 a b) (G.hcomp2 a b')
  | vcong_l {a a' : G.Cell2} (h : Rel2 G a a') (b : G.Cell2) :
      Rel2 G (G.vcomp2 a b) (G.vcomp2 a' b)
  | vcong_r (a : G.Cell2) {b b' : G.Cell2} (h : Rel2 G b b') :
      Rel2 G (G.vcomp2 a b) (G.vcomp2 a b')

private abbrev Q2 (G : GrayModel) : Type 0 := Quot (Rel2 G)

private def q2Mk {G : GrayModel} (a : G.Cell2) : Q2 G := Quot.mk (Rel2 G) a

private def quotLift₂ {α β γ : Type 0} {r : α → α → Prop} {s : β → β → Prop}
    (f : α → β → γ)
    (hs : ∀ a b₁ b₂, s b₁ b₂ → f a b₁ = f a b₂)
    (hr : ∀ a₁ a₂ b, r a₁ a₂ → f a₁ b = f a₂ b)
    (x : Quot r) (y : Quot s) : γ :=
  Quot.lift (fun a => Quot.lift (f a) (hs a) y)
    (fun a₁ a₂ h => by
      induction y using Quot.ind with
      | _ b => exact hr a₁ a₂ b h) x

private def q2Hcomp {G : GrayModel} : Q2 G → Q2 G → Q2 G :=
  quotLift₂ (fun a b => q2Mk (G.hcomp2 a b))
    (fun a _ _ h => Quot.sound (Rel2.hcong_r a h))
    (fun _ _ b h => Quot.sound (Rel2.hcong_l h b))

private def q2Vcomp {G : GrayModel} : Q2 G → Q2 G → Q2 G :=
  quotLift₂ (fun a b => q2Mk (G.vcomp2 a b))
    (fun a _ _ h => Quot.sound (Rel2.vcong_r a h))
    (fun _ _ b h => Quot.sound (Rel2.vcong_l h b))

private theorem q2_interchange {G : GrayModel} (a b c d : Q2 G) :
    q2Vcomp (q2Hcomp a b) (q2Hcomp c d) = q2Hcomp (q2Vcomp a c) (q2Vcomp b d) := by
  induction a using Quot.ind with
  | _ a =>
    induction b using Quot.ind with
    | _ b =>
      induction c using Quot.ind with
      | _ c =>
        induction d using Quot.ind with
        | _ d => exact Quot.sound (Rel2.inter a b c d)

private inductive Expr3 (G : GrayModel) : Q2 G → Q2 G → Type 0 where
  | of {a b : G.Cell2} (x : G.Cell3 a b) : Expr3 G (q2Mk a) (q2Mk b)
  | id (a : Q2 G) : Expr3 G a a
  | comp {a b c : Q2 G} (y : Expr3 G b c) (x : Expr3 G a b) : Expr3 G a c
  | hcomp {a a' b b' : Q2 G} (x : Expr3 G a a') (y : Expr3 G b b') :
      Expr3 G (q2Hcomp a b) (q2Hcomp a' b')
  | vcomp {a a' b b' : Q2 G} (x : Expr3 G a a') (y : Expr3 G b b') :
      Expr3 G (q2Vcomp a b) (q2Vcomp a' b')

private def castExpr3R {G : GrayModel} {a b b' : Q2 G} (hb : b = b') (e : Expr3 G a b) : Expr3 G a b' :=
  hb ▸ e

private def castExpr3L {G : GrayModel} {a a' b : Q2 G} (ha : a = a') (e : Expr3 G a b) : Expr3 G a' b :=
  ha ▸ e

private inductive Rel3 (G : GrayModel) : ∀ {a b : Q2 G}, Expr3 G a b → Expr3 G a b → Prop where
  | id_comp {a b : Q2 G} (x : Expr3 G a b) : Rel3 G (Expr3.comp (Expr3.id b) x) x
  | comp_id {a b : Q2 G} (x : Expr3 G a b) : Rel3 G (Expr3.comp x (Expr3.id a)) x
  | assoc {a b c d : Q2 G} (z : Expr3 G c d) (y : Expr3 G b c) (x : Expr3 G a b) :
      Rel3 G (Expr3.comp (Expr3.comp z y) x) (Expr3.comp z (Expr3.comp y x))
  | hcomp_id (a b : Q2 G) :
      Rel3 G (Expr3.hcomp (Expr3.id a) (Expr3.id b)) (Expr3.id (q2Hcomp a b))
  | vcomp_id (a b : Q2 G) :
      Rel3 G (Expr3.vcomp (Expr3.id a) (Expr3.id b)) (Expr3.id (q2Vcomp a b))
  | hcomp_comp {a a' a'' b b' b'' : Q2 G}
      (x₂ : Expr3 G a' a'') (x₁ : Expr3 G a a') (y₂ : Expr3 G b' b'') (y₁ : Expr3 G b b') :
      Rel3 G (Expr3.comp (Expr3.hcomp x₂ y₂) (Expr3.hcomp x₁ y₁))
        (Expr3.hcomp (Expr3.comp x₂ x₁) (Expr3.comp y₂ y₁))
  | vcomp_comp {a a' a'' b b' b'' : Q2 G}
      (x₂ : Expr3 G a' a'') (x₁ : Expr3 G a a') (y₂ : Expr3 G b' b'') (y₁ : Expr3 G b b') :
      Rel3 G (Expr3.comp (Expr3.vcomp x₂ y₂) (Expr3.vcomp x₁ y₁))
        (Expr3.vcomp (Expr3.comp x₂ x₁) (Expr3.comp y₂ y₁))
  | comp_l {a b c : Q2 G} {y y' : Expr3 G b c} (h : Rel3 G y y') (x : Expr3 G a b) :
      Rel3 G (Expr3.comp y x) (Expr3.comp y' x)
  | comp_r {a b c : Q2 G} (y : Expr3 G b c) {x x' : Expr3 G a b} (h : Rel3 G x x') :
      Rel3 G (Expr3.comp y x) (Expr3.comp y x')
  | hcomp_l {a a' b b' : Q2 G} {x x' : Expr3 G a a'} (h : Rel3 G x x') (y : Expr3 G b b') :
      Rel3 G (Expr3.hcomp x y) (Expr3.hcomp x' y)
  | hcomp_r {a a' b b' : Q2 G} (x : Expr3 G a a') {y y' : Expr3 G b b'} (h : Rel3 G y y') :
      Rel3 G (Expr3.hcomp x y) (Expr3.hcomp x y')
  | vcomp_l {a a' b b' : Q2 G} {x x' : Expr3 G a a'} (h : Rel3 G x x') (y : Expr3 G b b') :
      Rel3 G (Expr3.vcomp x y) (Expr3.vcomp x' y)
  | vcomp_r {a a' b b' : Q2 G} (x : Expr3 G a a') {y y' : Expr3 G b b'} (h : Rel3 G y y') :
      Rel3 G (Expr3.vcomp x y) (Expr3.vcomp x y')
  | of_id (a : G.Cell2) : Rel3 G (Expr3.of (G.id3 a)) (Expr3.id (q2Mk a))
  | of_comp {a b c : G.Cell2} (y : G.Cell3 b c) (x : G.Cell3 a b) :
      Rel3 G (Expr3.of (G.comp3 y x)) (Expr3.comp (Expr3.of y) (Expr3.of x))
  | of_hcomp {a a' b b' : G.Cell2} (x : G.Cell3 a a') (y : G.Cell3 b b') :
      Rel3 G (Expr3.of (G.hcomp3 x y)) (Expr3.hcomp (Expr3.of x) (Expr3.of y))
  | of_vcomp {a a' b b' : G.Cell2} (x : G.Cell3 a a') (y : G.Cell3 b b') :
      Rel3 G (Expr3.of (G.vcomp3 x y)) (Expr3.vcomp (Expr3.of x) (Expr3.of y))
  | of_interchange (a b c d : G.Cell2) :
      Rel3 G (Expr3.of (G.interchange a b c d))
        (castExpr3R (q2_interchange (q2Mk a) (q2Mk b) (q2Mk c) (q2Mk d))
          (Expr3.id (q2Vcomp (q2Hcomp (q2Mk a) (q2Mk b)) (q2Hcomp (q2Mk c) (q2Mk d)))))

private abbrev Q3 (G : GrayModel) (a b : Q2 G) : Type 0 := Quot (@Rel3 G a b)

private def q3Mk {G : GrayModel} {a b : Q2 G} (e : Expr3 G a b) : Q3 G a b := Quot.mk _ e

private def q3Comp {G : GrayModel} {a b c : Q2 G} : Q3 G b c → Q3 G a b → Q3 G a c :=
  quotLift₂ (fun y x => q3Mk (Expr3.comp y x))
    (fun y _ _ h => Quot.sound (Rel3.comp_r y h))
    (fun _ _ x h => Quot.sound (Rel3.comp_l h x))

private def q3Hcomp {G : GrayModel} {a a' b b' : Q2 G} :
    Q3 G a a' → Q3 G b b' → Q3 G (q2Hcomp a b) (q2Hcomp a' b') :=
  quotLift₂ (fun x y => q3Mk (Expr3.hcomp x y))
    (fun x _ _ h => Quot.sound (Rel3.hcomp_r x h))
    (fun _ _ y h => Quot.sound (Rel3.hcomp_l h y))

private def q3Vcomp {G : GrayModel} {a a' b b' : Q2 G} :
    Q3 G a a' → Q3 G b b' → Q3 G (q2Vcomp a b) (q2Vcomp a' b') :=
  quotLift₂ (fun x y => q3Mk (Expr3.vcomp x y))
    (fun x _ _ h => Quot.sound (Rel3.vcomp_r x h))
    (fun _ _ y h => Quot.sound (Rel3.vcomp_l h y))

private theorem castExpr3_left {G : GrayModel} {a b : Q2 G} (h : a = b) :
    q3Comp (q3Mk (castExpr3L h (Expr3.id a))) (q3Mk (castExpr3R h (Expr3.id a))) = q3Mk (Expr3.id a) := by
  subst h; exact Quot.sound (Rel3.id_comp (Expr3.id a))

private theorem castExpr3_right {G : GrayModel} {a b : Q2 G} (h : a = b) :
    q3Comp (q3Mk (castExpr3R h (Expr3.id a))) (q3Mk (castExpr3L h (Expr3.id a))) = q3Mk (Expr3.id b) := by
  subst h; exact Quot.sound (Rel3.id_comp (Expr3.id a))

private theorem castExpr3_heq_id {G : GrayModel} {a b : Q2 G} (h : a = b) :
    HEq (q3Mk (castExpr3R h (Expr3.id a))) (q3Mk (Expr3.id a)) := by
  subst h; rfl

private def strictifyBase (G : GrayModel) : GrayModel where
  Cell2 := Q2 G
  Cell3 := Q3 G
  id3 a := q3Mk (Expr3.id a)
  comp3 := q3Comp
  id3_comp3 x := by
    induction x using Quot.ind with
    | _ e => exact Quot.sound (Rel3.id_comp e)
  comp3_id3 x := by
    induction x using Quot.ind with
    | _ e => exact Quot.sound (Rel3.comp_id e)
  assoc3 z y x := by
    induction z using Quot.ind with
    | _ ez =>
      induction y using Quot.ind with
      | _ ey =>
        induction x using Quot.ind with
        | _ ex => exact Quot.sound (Rel3.assoc ez ey ex)
  hcomp2 := q2Hcomp
  vcomp2 := q2Vcomp
  hcomp3 := q3Hcomp
  vcomp3 := q3Vcomp
  hcomp3_id a b := Quot.sound (Rel3.hcomp_id a b)
  vcomp3_id a b := Quot.sound (Rel3.vcomp_id a b)
  hcomp3_comp x₂ x₁ y₂ y₁ := by
    induction x₂ using Quot.ind with
    | _ ex₂ =>
      induction x₁ using Quot.ind with
      | _ ex₁ =>
        induction y₂ using Quot.ind with
        | _ ey₂ =>
          induction y₁ using Quot.ind with
          | _ ey₁ => exact Quot.sound (Rel3.hcomp_comp ex₂ ex₁ ey₂ ey₁)
  vcomp3_comp x₂ x₁ y₂ y₁ := by
    induction x₂ using Quot.ind with
    | _ ex₂ =>
      induction x₁ using Quot.ind with
      | _ ex₁ =>
        induction y₂ using Quot.ind with
        | _ ey₂ =>
          induction y₁ using Quot.ind with
          | _ ey₁ => exact Quot.sound (Rel3.vcomp_comp ex₂ ex₁ ey₂ ey₁)
  interchange a b c d := q3Mk (castExpr3R (q2_interchange a b c d) (Expr3.id (q2Vcomp (q2Hcomp a b) (q2Hcomp c d))))
  interchangeInv a b c d := q3Mk (castExpr3L (q2_interchange a b c d) (Expr3.id (q2Vcomp (q2Hcomp a b) (q2Hcomp c d))))
  interchange_left a b c d := castExpr3_left (q2_interchange a b c d)
  interchange_right a b c d := castExpr3_right (q2_interchange a b c d)

private def strictify (G : GrayModel) : Strict3Model where
  base := strictifyBase G
  strict_interchange_obj := q2_interchange
  strict_interchange_cell a b c d := castExpr3_heq_id (q2_interchange a b c d)

private def strictifyUnit (G : GrayModel) : GrayHom G (strictify G).base where
  map2 := q2Mk
  map3 x := q3Mk (Expr3.of x)
  map3_id a := Quot.sound (Rel3.of_id a)
  map3_comp y x := Quot.sound (Rel3.of_comp y x)
  map2_hcomp _ _ := rfl
  map2_vcomp _ _ := rfl
  map3_hcomp x y := heq_of_eq (Quot.sound (Rel3.of_hcomp x y))
  map3_vcomp x y := heq_of_eq (Quot.sound (Rel3.of_vcomp x y))
  map3_interchange a b c d := heq_of_eq (Quot.sound (Rel3.of_interchange a b c d))

private theorem rel2_map2 {G : GrayModel} {S : Strict3Model} (f : GrayHom G S.base)
    {a b : G.Cell2} (h : Rel2 G a b) : f.map2 a = f.map2 b := by
  induction h with
  | inter a b c d =>
    rw [f.map2_vcomp, f.map2_hcomp, f.map2_hcomp, f.map2_hcomp, f.map2_vcomp, f.map2_vcomp]
    exact S.strict_interchange_obj _ _ _ _
  | hcong_l _ b ih => rw [f.map2_hcomp, f.map2_hcomp, ih]
  | hcong_r a _ ih => rw [f.map2_hcomp, f.map2_hcomp, ih]
  | vcong_l _ b ih => rw [f.map2_vcomp, f.map2_vcomp, ih]
  | vcong_r a _ ih => rw [f.map2_vcomp, f.map2_vcomp, ih]

private def liftMap2 {G : GrayModel} {S : Strict3Model} (f : GrayHom G S.base) :
    Q2 G → S.base.Cell2 :=
  Quot.lift f.map2 (fun _ _ h => rel2_map2 f h)

private theorem liftMap2_hcomp {G : GrayModel} {S : Strict3Model} (f : GrayHom G S.base)
    (a b : Q2 G) : liftMap2 f (q2Hcomp a b) = S.base.hcomp2 (liftMap2 f a) (liftMap2 f b) := by
  induction a using Quot.ind with
  | _ a =>
    induction b using Quot.ind with
    | _ b => exact f.map2_hcomp a b

private theorem liftMap2_vcomp {G : GrayModel} {S : Strict3Model} (f : GrayHom G S.base)
    (a b : Q2 G) : liftMap2 f (q2Vcomp a b) = S.base.vcomp2 (liftMap2 f a) (liftMap2 f b) := by
  induction a using Quot.ind with
  | _ a =>
    induction b using Quot.ind with
    | _ b => exact f.map2_vcomp a b

private def castCell3 {H : GrayModel} {a a' b b' : H.Cell2}
    (ha : a = a') (hb : b = b') (x : H.Cell3 a b) : H.Cell3 a' b' :=
  ha ▸ hb ▸ x

private theorem castCell3_heq {H : GrayModel} {a a' b b' : H.Cell2}
    (ha : a = a') (hb : b = b') (x : H.Cell3 a b) :
    HEq (castCell3 ha hb x) x := by
  subst ha; subst hb; rfl

private theorem hcomp3_heq {H : GrayModel} {a₁ a₂ a₁' a₂' b₁ b₂ b₁' b₂' : H.Cell2}
    (ha : a₁ = a₂) (ha' : a₁' = a₂') (hb : b₁ = b₂) (hb' : b₁' = b₂')
    {x₁ : H.Cell3 a₁ a₁'} {x₂ : H.Cell3 a₂ a₂'}
    {y₁ : H.Cell3 b₁ b₁'} {y₂ : H.Cell3 b₂ b₂'}
    (hx : HEq x₁ x₂) (hy : HEq y₁ y₂) :
    HEq (H.hcomp3 x₁ y₁) (H.hcomp3 x₂ y₂) := by
  subst ha; subst ha'; subst hb; subst hb'; cases hx; cases hy; rfl

private theorem vcomp3_heq {H : GrayModel} {a₁ a₂ a₁' a₂' b₁ b₂ b₁' b₂' : H.Cell2}
    (ha : a₁ = a₂) (ha' : a₁' = a₂') (hb : b₁ = b₂) (hb' : b₁' = b₂')
    {x₁ : H.Cell3 a₁ a₁'} {x₂ : H.Cell3 a₂ a₂'}
    {y₁ : H.Cell3 b₁ b₁'} {y₂ : H.Cell3 b₂ b₂'}
    (hx : HEq x₁ x₂) (hy : HEq y₁ y₂) :
    HEq (H.vcomp3 x₁ y₁) (H.vcomp3 x₂ y₂) := by
  subst ha; subst ha'; subst hb; subst hb'; cases hx; cases hy; rfl

private theorem comp3_heq {H : GrayModel} {a a' b b' c c' : H.Cell2}
    (ha : a = a') (hb : b = b') (hc : c = c')
    {y : H.Cell3 b c} {y' : H.Cell3 b' c'}
    {x : H.Cell3 a b} {x' : H.Cell3 a' b'}
    (hy : HEq y y') (hx : HEq x x') :
    HEq (H.comp3 y x) (H.comp3 y' x') := by
  subst ha; subst hb; subst hc; cases hy; cases hx; rfl

private def evalExpr3 {G : GrayModel} {S : Strict3Model} (f : GrayHom G S.base) :
    ∀ {a b : Q2 G}, Expr3 G a b → S.base.Cell3 (liftMap2 f a) (liftMap2 f b)
  | _, _, Expr3.of x => f.map3 x
  | _, _, Expr3.id a => S.base.id3 (liftMap2 f a)
  | _, _, Expr3.comp y x => S.base.comp3 (evalExpr3 f y) (evalExpr3 f x)
  | _, _, Expr3.hcomp (a := a) (a' := a') (b := b) (b' := b') x y =>
    castCell3 (liftMap2_hcomp f a b).symm (liftMap2_hcomp f a' b').symm
      (S.base.hcomp3 (evalExpr3 f x) (evalExpr3 f y))
  | _, _, Expr3.vcomp (a := a) (a' := a') (b := b) (b' := b') x y =>
    castCell3 (liftMap2_vcomp f a b).symm (liftMap2_vcomp f a' b').symm
      (S.base.vcomp3 (evalExpr3 f x) (evalExpr3 f y))

private theorem evalExpr3_castExpr3R {G : GrayModel} {S : Strict3Model} (f : GrayHom G S.base)
    {a b : Q2 G} (h : a = b) :
    HEq (evalExpr3 f (castExpr3R h (Expr3.id a))) (S.base.id3 (liftMap2 f a)) := by
  subst h; rfl

private theorem rel3_evalExpr3 {G : GrayModel} {S : Strict3Model} (f : GrayHom G S.base)
    {a b : Q2 G} {e₁ e₂ : Expr3 G a b} (h : Rel3 G e₁ e₂) :
    evalExpr3 f e₁ = evalExpr3 f e₂ := by
  induction h with
  | id_comp x => exact S.base.id3_comp3 _
  | comp_id x => exact S.base.comp3_id3 _
  | assoc z y x => exact S.base.assoc3 _ _ _
  | hcomp_id a b =>
    apply eq_of_heq
    dsimp only [evalExpr3]
    refine (castCell3_heq _ _ _).trans ?_
    rw [S.base.hcomp3_id]
    have h := (liftMap2_hcomp f a b).symm
    generalize liftMap2 f (q2Hcomp a b) = lhs at h ⊢
    subst h; rfl
  | vcomp_id a b =>
    apply eq_of_heq
    dsimp only [evalExpr3]
    refine (castCell3_heq _ _ _).trans ?_
    rw [S.base.vcomp3_id]
    have h := (liftMap2_vcomp f a b).symm
    generalize liftMap2 f (q2Vcomp a b) = lhs at h ⊢
    subst h; rfl
  | hcomp_comp x₂ x₁ y₂ y₁ =>
    apply eq_of_heq
    refine (comp3_heq (liftMap2_hcomp f _ _) (liftMap2_hcomp f _ _) (liftMap2_hcomp f _ _)
      (castCell3_heq _ _ _) (castCell3_heq _ _ _)).trans ?_
    rw [S.base.hcomp3_comp]
    exact (castCell3_heq _ _ _).symm
  | vcomp_comp x₂ x₁ y₂ y₁ =>
    apply eq_of_heq
    refine (comp3_heq (liftMap2_vcomp f _ _) (liftMap2_vcomp f _ _) (liftMap2_vcomp f _ _)
      (castCell3_heq _ _ _) (castCell3_heq _ _ _)).trans ?_
    rw [S.base.vcomp3_comp]
    exact (castCell3_heq _ _ _).symm
  | comp_l _ x ih => dsimp only [evalExpr3]; rw [ih]
  | comp_r y _ ih => dsimp only [evalExpr3]; rw [ih]
  | hcomp_l _ y ih => dsimp only [evalExpr3]; rw [ih]
  | hcomp_r x _ ih => dsimp only [evalExpr3]; rw [ih]
  | vcomp_l _ y ih => dsimp only [evalExpr3]; rw [ih]
  | vcomp_r x _ ih => dsimp only [evalExpr3]; rw [ih]
  | of_id a => exact f.map3_id a
  | of_comp y x => exact f.map3_comp y x
  | of_hcomp x y =>
    apply eq_of_heq
    exact (f.map3_hcomp x y).trans (castCell3_heq _ _ _).symm
  | of_vcomp x y =>
    apply eq_of_heq
    exact (f.map3_vcomp x y).trans (castCell3_heq _ _ _).symm
  | of_interchange a b c d =>
    apply eq_of_heq
    have h1 : HEq (f.map3 (G.interchange a b c d))
        (S.base.id3 (S.base.vcomp2 (S.base.hcomp2 (f.map2 a) (f.map2 b))
          (S.base.hcomp2 (f.map2 c) (f.map2 d)))) :=
      (f.map3_interchange a b c d).trans (S.strict_interchange_cell _ _ _ _)
    have h2 := evalExpr3_castExpr3R f (q2_interchange (q2Mk a) (q2Mk b) (q2Mk c) (q2Mk d))
    refine h1.trans ?_
    refine HEq.trans ?_ h2.symm
    have h3 : S.base.vcomp2 (S.base.hcomp2 (f.map2 a) (f.map2 b)) (S.base.hcomp2 (f.map2 c) (f.map2 d)) =
        liftMap2 f (q2Vcomp (q2Hcomp (q2Mk a) (q2Mk b)) (q2Hcomp (q2Mk c) (q2Mk d))) := by
      rw [liftMap2_vcomp, liftMap2_hcomp, liftMap2_hcomp]; rfl
    rw [h3]

private def liftHom {G : GrayModel} {S : Strict3Model} (f : GrayHom G S.base) :
    GrayHom (strictify G).base S.base where
  map2 := liftMap2 f
  map3 := Quot.lift (evalExpr3 f) (fun _ _ h => rel3_evalExpr3 f h)
  map3_id _ := rfl
  map3_comp y x := by
    induction y using Quot.ind with
    | _ ey =>
      induction x using Quot.ind with
      | _ ex => rfl
  map2_hcomp := liftMap2_hcomp f
  map2_vcomp := liftMap2_vcomp f
  map3_hcomp x y := by
    induction x using Quot.ind with
    | _ ex =>
      induction y using Quot.ind with
      | _ ey => exact castCell3_heq _ _ _
  map3_vcomp x y := by
    induction x using Quot.ind with
    | _ ex =>
      induction y using Quot.ind with
      | _ ey => exact castCell3_heq _ _ _
  map3_interchange a b c d := by
    dsimp only [strictify, strictifyBase]
    have h1 := evalExpr3_castExpr3R f (q2_interchange a b c d)
    refine h1.trans ?_
    refine HEq.trans ?_ (S.strict_interchange_cell (liftMap2 f a) (liftMap2 f b) (liftMap2 f c) (liftMap2 f d)).symm
    have h2 : liftMap2 f (q2Vcomp (q2Hcomp a b) (q2Hcomp c d)) =
        S.base.vcomp2 (S.base.hcomp2 (liftMap2 f a) (liftMap2 f b))
          (S.base.hcomp2 (liftMap2 f c) (liftMap2 f d)) := by
      rw [liftMap2_vcomp, liftMap2_hcomp f a b, liftMap2_hcomp f c d]
    rw [h2]

private theorem grayHom_ext {G H : GrayModel} (f g : GrayHom G H)
    (h2 : f.map2 = g.map2)
    (h3 : ∀ {a b : G.Cell2} (x : G.Cell3 a b), HEq (f.map3 x) (g.map3 x)) : f = g := by
  cases f with
  | mk m2 m3 _ _ _ _ _ _ _ =>
    cases g with
    | mk n2 n3 _ _ _ _ _ _ _ =>
      dsimp only at h2 h3
      subst h2
      have hm3 : @m3 = @n3 := by
        funext a b x
        exact eq_of_heq (h3 x)
      subst hm3
      rfl

private theorem part4a (G : GrayModel) :
    ∃ (LG : Strict3Model) (η : GrayHom G LG.base),
      ∀ (S : Strict3Model) (f : GrayHom G S.base),
        ∃ (f' : GrayHom LG.base S.base),
          (∀ a, f'.map2 (η.map2 a) = f.map2 a) ∧
          (∀ {a b : G.Cell2} (x : G.Cell3 a b), HEq (f'.map3 (η.map3 x)) (f.map3 x)) ∧
          (∀ (g' : GrayHom LG.base S.base),
            (∀ a, g'.map2 (η.map2 a) = f.map2 a) →
            (∀ {a b : G.Cell2} (x : G.Cell3 a b), HEq (g'.map3 (η.map3 x)) (f.map3 x)) →
            g' = f') := by
  refine ⟨strictify G, strictifyUnit G, fun S f => ⟨liftHom f, fun _ => rfl, fun _ => HEq.rfl, ?_⟩⟩
  intro g' h2 h3
  have hm2 : g'.map2 = (liftHom f).map2 := by
    funext a
    induction a using Quot.ind with
    | _ a => exact h2 a
  apply grayHom_ext g' (liftHom f) hm2
  intro a b x
  induction x using Quot.ind with
  | _ e =>
    induction e with
  | of y => exact h3 y
    | id c =>
      have hc : g'.map2 c = (liftHom f).map2 c := congrFun hm2 c
      have hg := g'.map3_id c
      dsimp only [strictify, strictifyBase] at hg ⊢
      change HEq (g'.map3 (q3Mk (Expr3.id c))) ((liftHom f).map3 (q3Mk (Expr3.id c)))
      rw [hg, hc]
      rfl
    | comp ey ex ihy ihx =>
      have hg := g'.map3_comp (q3Mk ey) (q3Mk ex)
      have hf := (liftHom f).map3_comp (q3Mk ey) (q3Mk ex)
      dsimp only [strictify, strictifyBase] at hg hf ⊢
      change HEq (g'.map3 (q3Comp (q3Mk ey) (q3Mk ex))) ((liftHom f).map3 (q3Comp (q3Mk ey) (q3Mk ex)))
      rw [hg, hf]
      exact comp3_heq (congrFun hm2 _) (congrFun hm2 _) (congrFun hm2 _) ihy ihx
    | hcomp ex ey ihx ihy =>
      refine (g'.map3_hcomp (q3Mk ex) (q3Mk ey)).trans ?_
      refine (hcomp3_heq (congrFun hm2 _) (congrFun hm2 _) (congrFun hm2 _) (congrFun hm2 _) ihx ihy).trans ?_
      exact ((liftHom f).map3_hcomp (q3Mk ex) (q3Mk ey)).symm
    | vcomp ex ey ihx ihy =>
      refine (g'.map3_vcomp (q3Mk ex) (q3Mk ey)).trans ?_
      refine (vcomp3_heq (congrFun hm2 _) (congrFun hm2 _) (congrFun hm2 _) (congrFun hm2 _) ihx ihy).trans ?_
      exact ((liftHom f).map3_vcomp (q3Mk ex) (q3Mk ey)).symm

private def nonStrictGray : GrayModel where
  Cell2 := Bool
  Cell3 _ _ := Unit
  id3 _ := ()
  comp3 _ _ := ()
  id3_comp3 _ := rfl
  comp3_id3 _ := rfl
  assoc3 _ _ _ := rfl
  hcomp2 _ _ := false
  vcomp2 _ _ := true
  hcomp3 _ _ := ()
  vcomp3 _ _ := ()
  hcomp3_id _ _ := rfl
  vcomp3_id _ _ := rfl
  hcomp3_comp _ _ _ _ := rfl
  vcomp3_comp _ _ _ _ := rfl
  interchange _ _ _ _ := ()
  interchangeInv _ _ _ _ := ()
  interchange_left _ _ _ _ := rfl
  interchange_right _ _ _ _ := rfl

private theorem part4b :
    ∃ G₀ : GrayModel,
      ¬ ∃ (S : Strict3Model) (f : GrayHom G₀ S.base) (g : GrayHom S.base G₀),
        (∀ a, g.map2 (f.map2 a) = a) ∧
        (∀ {a b : G₀.Cell2} (x : G₀.Cell3 a b), HEq (g.map3 (f.map3 x)) x) := by
  refine ⟨nonStrictGray, ?_⟩
  rintro ⟨S, f, g, hgf, _⟩
  let t : nonStrictGray.Cell2 := true
  let fl : nonStrictGray.Cell2 := false
  have h1 : f.map2 t = f.map2 fl := by
    have h := S.strict_interchange_obj (f.map2 t) (f.map2 t) (f.map2 t) (f.map2 t)
    have hh : S.base.hcomp2 (f.map2 t) (f.map2 t) = f.map2 fl := (f.map2_hcomp t t).symm
    have hv : S.base.vcomp2 (f.map2 t) (f.map2 t) = f.map2 t := (f.map2_vcomp t t).symm
    have hvf : S.base.vcomp2 (f.map2 fl) (f.map2 fl) = f.map2 t := (f.map2_vcomp fl fl).symm
    rw [hh, hv, hvf, hh] at h
    exact h
  have h2 : t = fl := (hgf t).symm.trans ((congrArg g.map2 h1).trans (hgf fl))
  exact Bool.noConfusion h2

end OMA_mo_483338

theorem OMA.solution : type_of% @OMA.S_mo_483338.main :=
  ⟨OMA_mo_483338.part1, OMA_mo_483338.part2, OMA_mo_483338.part3,
   ⟨OMA_mo_483338.part4a, OMA_mo_483338.part4b⟩⟩
