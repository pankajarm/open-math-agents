import OMAStatements.S_mo_416950
import Mathlib
-- Credit: @pankajarm

open CategoryTheory

theorem x216w7_part1 (C : Type) [Category C] (x : C) (u : Over x) (y : C) (f : y ⟶ u.left) :
    ∃! p : Σ (v : Over x), {φ : v ⟶ u // ∃ h : v.left = y, φ.left = eqToHom h ≫ f}, True := by
  refine ⟨⟨Over.mk (f ≫ u.hom), ⟨Over.homMk f, rfl, by simp⟩⟩, trivial, ?_⟩
  rintro ⟨⟨vl, ⟨⟨⟩⟩, vh⟩, φ, h, hφ0⟩ -
  subst h
  change vl ⟶ u.left at f
  have hφ : φ.left = f := by simpa using hφ0
  have hw : f ≫ u.hom = vh := by rw [← hφ]; exact Over.w φ
  subst hw
  refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
  exact Over.OverMorphism.ext hφ

theorem x216w7_part3 (G : Type) [Groupoid G] :
    ∃ (e : G ≌ Gᵒᵖ) (hobj : ∀ a : G, e.functor.obj a = Opposite.op a),
      ∀ {a b : G} (f : a ⟶ b),
        eqToHom (hobj a).symm ≫ e.functor.map f ≫ eqToHom (hobj b) = (Groupoid.inv f).op := by
  refine ⟨Groupoid.invEquivalence G, fun a => rfl, ?_⟩
  intro a b f
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  simp [Groupoid.inv_eq_inv]

theorem OMA.solution : type_of% @OMA.S_mo_416950.main := by
  refine ⟨x216w7_part1, ?_, x216w7_part3⟩
  intro C _ x
  exact ⟨yoneda.obj x, fun y => Equiv.refl _, fun f g => rfl⟩
