import OMAStatements.S_mo_337098
import Mathlib

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_337098.main := by
  intro C D _ _ L W _ hsat X Y
  constructor
  · intro _
    constructor
    · rintro ⟨e⟩
      obtain ⟨φ, hφ⟩ := Localization.exists_leftFraction L W e.hom
      refine ⟨φ.Y', φ.f, φ.s, hsat φ.f ?_, φ.hs⟩
      have h := φ.map_comp_map_s L (Localization.inverts L W)
      rw [← hφ] at h
      rw [← h]
      infer_instance
    · rintro ⟨Z, f, g, hf, hg⟩
      have : IsIso (L.map f) := Localization.inverts L W f hf
      have : IsIso (L.map g) := Localization.inverts L W g hg
      exact ⟨asIso (L.map f) ≪≫ (asIso (L.map g)).symm⟩
  · intro _
    constructor
    · rintro ⟨e⟩
      obtain ⟨φ, hφ⟩ := Localization.exists_rightFraction L W e.hom
      refine ⟨φ.X', φ.s, φ.f, φ.hs, hsat φ.f ?_⟩
      have h := φ.map_s_comp_map L (Localization.inverts L W)
      rw [← hφ] at h
      rw [← h]
      infer_instance
    · rintro ⟨Z, f, g, hf, hg⟩
      have : IsIso (L.map f) := Localization.inverts L W f hf
      have : IsIso (L.map g) := Localization.inverts L W g hg
      exact ⟨(asIso (L.map f)).symm ≪≫ asIso (L.map g)⟩

