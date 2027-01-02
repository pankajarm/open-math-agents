import OMAStatements.S_mo_137012_c2
import Mathlib.CategoryTheory.Monad.Kleisli
import Mathlib.CategoryTheory.Localization.Equivalence
import Mathlib.CategoryTheory.MorphismProperty.Composition

open OMA.S_mo_137012_c2 CategoryTheory CategoryTheory.Cokleisli.Adjunction
open CategoryTheory.Localization CategoryTheory.Functor

theorem OMA.solution : type_of% @OMA.S_mo_137012_c2.main := by
  intro C _ Q W _ _ h
  have hco (X Y : Cokleisli Q) (f : X ⟶ Y) :
      weak Q W f ↔ W ((fromCokleisli Q).map f) := by
    have eq : (fromCokleisli Q).map f ≫ Q.ε.app Y.of = f.of := by
      change (Q.δ.app X.of ≫ Q.map f.of) ≫ Q.ε.app Y.of = f.of
      rw [Category.assoc, Q.counit_naturality, ← Category.assoc, Q.left_counit, Category.id_comp]
    change W f.of ↔ _
    exact eq ▸ W.postcomp_iff ((fromCokleisli Q).map f) (Q.ε.app Y.of) (h Y.of)
  have hst (X Y : C) (f : X ⟶ Y) : weak Q W ((toCokleisli Q).map f) ↔ W f :=
    W.precomp_iff _ _ (h X)
  refine ⟨hco, hst, ?_⟩
  let V := weak Q W
  let T := toCokleisli Q
  let F := fromCokleisli Q
  have ht : W.IsInvertedBy (T ⋙ V.Q) :=
    fun X Y f hf => inverts V.Q V _ ((hst X Y f).2 hf)
  have hf : V.IsInvertedBy (F ⋙ W.Q) :=
    fun X Y f hw => inverts W.Q W _ ((hco X Y f).1 hw)
  have cu (X : C) : W ((adj Q).counit.app X) := h X
  have un (X : Cokleisli Q) : V ((adj Q).unit.app X) := W.id_mem (Q.obj X.of)
  have isoC : IsIso (whiskerRight (adj Q).counit W.Q) := by
    haveI : ∀ X, IsIso ((whiskerRight (adj Q).counit W.Q).app X) :=
      fun X => inverts W.Q W _ (cu X)
    exact NatIso.isIso_of_isIso_app _
  have isoU : IsIso (whiskerRight (adj Q).unit V.Q) := by
    haveI : ∀ X, IsIso ((whiskerRight (adj Q).unit V.Q).app X) :=
      fun X => inverts V.Q V _ (un X)
    exact NatIso.isIso_of_isIso_app _
  let A := lift (T ⋙ V.Q) ht W.Q
  let B := lift (F ⋙ W.Q) hf V.Q
  let α : (T ⋙ V.Q) ⋙ B ≅ W.Q :=
    associator _ _ _ ≪≫ isoWhiskerLeft T (fac _ hf _) ≪≫
      (associator _ _ _).symm ≪≫ asIso (whiskerRight (adj Q).counit W.Q) ≪≫ leftUnitor _
  let β : (F ⋙ W.Q) ⋙ A ≅ V.Q :=
    associator _ _ _ ≪≫ isoWhiskerLeft F (fac _ ht _) ≪≫
      (associator _ _ _).symm ≪≫ (asIso (whiskerRight (adj Q).unit V.Q)).symm ≪≫ leftUnitor _
  exact ⟨Localization.equivalence W.Q W V.Q V (T ⋙ V.Q) A (F ⋙ W.Q) B α β,
    ⟨fac _ ht _⟩, ⟨fac _ hf _⟩⟩
