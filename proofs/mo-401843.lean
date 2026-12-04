import OMAStatements.S_mo_401843
import Mathlib

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_401843.main := by
  intro C _ _ D _ _ P _ Q _ _ S _
  constructor
  · rintro ⟨r, hr⟩
    obtain ⟨φ, hφ⟩ := Localization.exists_rightFraction Q P.isoModSerre r
    refine ⟨φ.X', φ.s, φ.f, φ.hs, ?_⟩
    rw [← ObjectProperty.SerreClassLocalization.map_eq_zero_iff Q P]
    have h1 : Q.map φ.f = Q.map φ.s ≫ r := by
      rw [hφ, MorphismProperty.RightFraction.map_s_comp_map]
    rw [Functor.map_sub, Functor.map_comp, h1, Category.assoc, hr, Category.comp_id, sub_self]
  · rintro ⟨X', s, f, hs, hP⟩
    have : IsIso (Q.map s) := Localization.inverts Q P.isoModSerre s hs
    refine ⟨inv (Q.map s) ≫ Q.map f, ?_⟩
    have h0 := (ObjectProperty.SerreClassLocalization.map_eq_zero_iff Q P (f ≫ S.g - s)).mpr hP
    rw [Functor.map_sub, sub_eq_zero, Functor.map_comp] at h0
    rw [Category.assoc, h0, IsIso.inv_hom_id]
