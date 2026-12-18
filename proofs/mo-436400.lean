import OMAStatements.S_mo_436400
import Mathlib
-- Credit: @pankajarm

open CategoryTheory

namespace OMA.X244w2_436

open OMA.S_mo_436400

theorem key {C D : Type} [Groupoid.{0} C] [Groupoid.{0} D] (F : C ⥤ D) {x : D}
    {P Q R : C} (ha : P ⟶ Q) (hb : P ⟶ R) (ra : F.obj Q ⟶ x) (rb : F.obj R ⟶ x) :
    (F.map ha ≫ ra = F.map hb ≫ rb) ↔ ∃! f : Q ⟶ R, ha ≫ f = hb ∧ F.map f ≫ rb = ra := by
  constructor
  · intro hab
    refine ⟨inv ha ≫ hb, ⟨by simp, ?_⟩, ?_⟩
    · have h1 : F.map ha ≫ (F.map (inv ha ≫ hb) ≫ rb) = F.map ha ≫ ra := by
        rw [← Category.assoc, ← F.map_comp, ← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
        exact hab.symm
      exact (cancel_epi _).1 h1
    · intro g hg
      rw [← hg.1]
      simp
  · rintro ⟨f, ⟨h1, h2⟩, -⟩
    rw [← h1, F.map_comp, Category.assoc, h2]

theorem solve : ∀ (C D : Type) [Groupoid.{0} C] [Groupoid.{0} D]
    (F : C ⥤ D) (x : D) (P : C),
    Function.Surjective (frame : Lift F x P → (F.obj P ⟶ x)) ∧
    ∀ a b : Lift F x P, frame a = frame b ↔ ∃! f : a.right.left ⟶ b.right.left,
       a.hom ≫ f = b.hom ∧ F.map f ≫ b.right.hom = a.right.hom := by
  intro C D _ _ F x P
  refine ⟨?_, ?_⟩
  · intro φ
    refine ⟨StructuredArrow.mk (Y := CostructuredArrow.mk φ) (𝟙 P), ?_⟩
    show F.map (𝟙 P) ≫ φ = φ
    simp
  · intro a b
    exact key F a.hom b.hom a.right.hom b.right.hom

end OMA.X244w2_436

theorem OMA.solution : type_of% @OMA.S_mo_436400.main := OMA.X244w2_436.solve
