import OMAStatements.S_mo_507285
import Mathlib

open CategoryTheory Opposite in
theorem OMA.aux507285_zero {C : Type} [SmallCategory C] [Preadditive C]
    (F : Cᵒᵖ ⥤ AddCommGrpCat.{0}) [F.Additive] {X Z : C} (a : F.obj (op X)) :
    F.map (0 : Z ⟶ X).op a = 0 := by
  rw [Limits.op_zero, F.map_zero]
  rfl

open CategoryTheory Opposite in
theorem OMA.aux507285_add {C : Type} [SmallCategory C] [Preadditive C]
    (F : Cᵒᵖ ⥤ AddCommGrpCat.{0}) [F.Additive] {X Z : C} (a : F.obj (op X)) (f f' : Z ⟶ X) :
    F.map (f + f').op a = F.map f.op a + F.map f'.op a := by
  rw [op_add, F.map_add]
  rfl

open CategoryTheory Opposite in
theorem OMA.aux507285_comp {C : Type} [SmallCategory C] [Preadditive C]
    (F : Cᵒᵖ ⥤ AddCommGrpCat.{0}) {X Z Z' : C} (a : F.obj (op X)) (φ : Z' ⟶ Z) (f : Z ⟶ X) :
    F.map (φ ≫ f).op a = F.map φ.op (F.map f.op a) := by
  rw [op_comp, F.map_comp]
  rfl

open CategoryTheory Opposite in
theorem OMA.aux507285_nat {C : Type} [SmallCategory C] [Preadditive C]
    (F G : Cᵒᵖ ⥤ AddCommGrpCat.{0}) (e : F ⟶ G) {X Z : C} (a : F.obj (op X)) (f : Z ⟶ X) :
    e.app (op Z) (F.map f.op a) = G.map f.op (e.app (op X) a) := by
  have h1 := congrArg (fun m => m a) (e.naturality f.op)
  simpa only [ConcreteCategory.comp_apply] using h1

open CategoryTheory Opposite in
theorem OMA.aux507285_h {C : Type} [SmallCategory C] [Preadditive C]
    (G : Cᵒᵖ ⥤ AddCommGrpCat.{0}) {X Z : C} (h : preadditiveYoneda.obj X ⟶ G) (f : Z ⟶ X) :
    G.map f.op (h.app (op X) (𝟙 X : X ⟶ X)) = h.app (op Z) f := by
  have h2 := congrArg (fun m => m (𝟙 X : X ⟶ X)) (h.naturality f.op)
  exact (h2.symm.trans (congrArg (h.app (op Z)) (Category.comp_id f) :))

open CategoryTheory Opposite in
theorem OMA.solution : type_of% @OMA.S_mo_507285.main := by
  intro C _ _
  refine ⟨preadditiveYoneda, inferInstance, inferInstance, fun X => inferInstance, ?_⟩
  intro X F G _ _ e he h
  obtain ⟨a, ha⟩ := he (op X) (h.app (op X) (𝟙 X : X ⟶ X))
  refine ⟨{ app := fun Y => AddCommGrpCat.ofHom
              { toFun := fun f => F.map (show Y.unop ⟶ X from f).op a
                map_zero' := OMA.aux507285_zero F a
                map_add' := fun f f' => OMA.aux507285_add F a f f' }
            naturality := ?_ }, ?_⟩
  · intro Y Y' φ
    ext f
    exact OMA.aux507285_comp F a φ.unop f
  · ext Y f
    refine (OMA.aux507285_nat F G e (Z := Y.unop) a f).trans ?_
    rw [ha]
    exact OMA.aux507285_h G (Z := Y.unop) h f
