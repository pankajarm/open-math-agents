import OMAStatements.S_mo_335510
import Mathlib
-- Credit: @pankajarm

open CategoryTheory

theorem OMA.sat_two_of_six {C D : Type*} [Category C] [Category D] (L : C ⥤ D)
    {W X Y Z : C} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z)
    (h1 : IsIso (L.map (f ≫ g))) (h2 : IsIso (L.map (g ≫ h))) :
    IsIso (L.map f) ∧ IsIso (L.map g) ∧ IsIso (L.map h) ∧ IsIso (L.map (f ≫ g ≫ h)) := by
  rw [L.map_comp] at h1 h2
  -- L g has a right inverse and a left inverse
  have hg : IsIso (L.map g) := by
    refine ⟨⟨L.map h ≫ inv (L.map g ≫ L.map h), ?_, ?_⟩⟩
    · -- left: right inverse from (g ≫ h) ... we need g ≫ r = 𝟙 and r ≫ g = 𝟙
      -- define left inverse l = inv (f ≫ g) ≫ f
      have hl : (inv (L.map f ≫ L.map g) ≫ L.map f) ≫ L.map g = 𝟙 _ := by
        rw [Category.assoc, IsIso.inv_hom_id]
      have hr : L.map g ≫ (L.map h ≫ inv (L.map g ≫ L.map h)) = 𝟙 _ := by
        rw [← Category.assoc, IsIso.hom_inv_id]
      exact hr
    · have hl : (inv (L.map f ≫ L.map g) ≫ L.map f) ≫ L.map g = 𝟙 _ := by
        rw [Category.assoc, IsIso.inv_hom_id]
      have hr : L.map g ≫ (L.map h ≫ inv (L.map g ≫ L.map h)) = 𝟙 _ := by
        rw [← Category.assoc, IsIso.hom_inv_id]
      have e : inv (L.map f ≫ L.map g) ≫ L.map f = L.map h ≫ inv (L.map g ≫ L.map h) := by
        calc inv (L.map f ≫ L.map g) ≫ L.map f
            = (inv (L.map f ≫ L.map g) ≫ L.map f) ≫ (L.map g ≫ (L.map h ≫ inv (L.map g ≫ L.map h))) := by
              rw [hr, Category.comp_id]
          _ = ((inv (L.map f ≫ L.map g) ≫ L.map f) ≫ L.map g) ≫ (L.map h ≫ inv (L.map g ≫ L.map h)) := by
              simp only [Category.assoc]
          _ = L.map h ≫ inv (L.map g ≫ L.map h) := by rw [hl, Category.id_comp]
      rw [← e]; exact hl
  have hf : IsIso (L.map f) := IsIso.of_isIso_comp_right (L.map f) (L.map g)
  have hh : IsIso (L.map h) := IsIso.of_isIso_comp_left (L.map g) (L.map h)
  refine ⟨hf, hg, hh, ?_⟩
  rw [L.map_comp, L.map_comp]
  infer_instance

theorem OMA.solution : type_of% @OMA.S_mo_335510.main := by
  intro C D _ _ L
  refine ⟨fun f hf => inferInstance, fun f g h1 h2 => ?_, fun f g h1 h2 => ?_,
    fun f g h1 h2 => ?_, fun f g h hfg hgh => OMA.sat_two_of_six L f g h hfg hgh⟩
  · rw [L.map_comp]; infer_instance
  · rw [L.map_comp] at h1; exact IsIso.of_isIso_comp_left (L.map f) (L.map g)
  · rw [L.map_comp] at h1; exact IsIso.of_isIso_comp_right (L.map f) (L.map g)
