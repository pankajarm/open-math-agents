import OMAStatements.S_mo_415040
import Mathlib

open CategoryTheory Limits in
theorem OMA.mono_aux_415040 {C : Type*} [Category C] [Abelian C] {M : C} (S T : Subobject M) :
    Mono (pushout.desc (Subobject.ofLE S (S ⊔ T) le_sup_left)
        (Subobject.ofLE T (S ⊔ T) le_sup_right) (by simp only [Subobject.ofLE_comp_ofLE]) :
        pushout (Subobject.ofLE (S ⊓ T) S inf_le_left) (Subobject.ofLE (S ⊓ T) T inf_le_right) ⟶
          ((S ⊔ T : Subobject M) : C)) := by
  apply Preadditive.mono_of_cancel_zero
  intro P g hg
  obtain ⟨T', π, hπ, x2, x3, hx⟩ :=
    (IsPushout.of_hasPushout (Subobject.ofLE (S ⊓ T) S inf_le_left)
      (Subobject.ofLE (S ⊓ T) T inf_le_right)).hom_eq_add_up_to_refinements g
  have e : π ≫ g ≫ pushout.desc (Subobject.ofLE S (S ⊔ T) le_sup_left)
        (Subobject.ofLE T (S ⊔ T) le_sup_right) (by simp only [Subobject.ofLE_comp_ofLE]) ≫
        (S ⊔ T).arrow = 0 := by
    rw [← Category.assoc g, hg, zero_comp, comp_zero]
  rw [← Category.assoc π, hx] at e
  simp only [Preadditive.add_comp, Category.assoc, pushout.inl_desc_assoc, pushout.inr_desc_assoc,
    Subobject.ofLE_arrow] at e
  have e2 : x2 ≫ S.arrow = (-x3) ≫ T.arrow := by
    rw [Preadditive.neg_comp]; exact eq_neg_of_add_eq_zero_left e
  have hf : (S ⊓ T).Factors (x2 ≫ S.arrow) := by
    rw [Subobject.inf_factors]
    refine ⟨Subobject.factors_comp_arrow x2, ?_⟩
    rw [e2]; exact Subobject.factors_comp_arrow _
  have hy2 : (S ⊓ T).factorThru _ hf ≫ Subobject.ofLE (S ⊓ T) S inf_le_left = x2 := by
    rw [← cancel_mono S.arrow, Category.assoc, Subobject.ofLE_arrow, Subobject.factorThru_arrow]
  have hy3 : (S ⊓ T).factorThru _ hf ≫ Subobject.ofLE (S ⊓ T) T inf_le_right = -x3 := by
    rw [← cancel_mono T.arrow, Category.assoc, Subobject.ofLE_arrow, Subobject.factorThru_arrow, e2]
  have hz : π ≫ g = 0 := by
    rw [hx, ← hy2, ← neg_neg x3, ← hy3, Preadditive.neg_comp, Category.assoc, Category.assoc,
      pushout.condition, add_neg_cancel]
  rw [← cancel_epi π, hz, comp_zero]

open CategoryTheory Limits in
theorem OMA.solution : type_of% @OMA.S_mo_415040.main := by
  intro C _ _ M S T
  have hm := OMA.mono_aux_415040 S T
  refine ⟨hm, ?_⟩
  set φ := (pushout.desc (Subobject.ofLE S (S ⊔ T) le_sup_left)
        (Subobject.ofLE T (S ⊔ T) le_sup_right) (by simp only [Subobject.ofLE_comp_ofLE]) :
        pushout (Subobject.ofLE (S ⊓ T) S inf_le_left) (Subobject.ofLE (S ⊓ T) T inf_le_right) ⟶
          ((S ⊔ T : Subobject M) : C)) with hφ
  have hle : S ⊔ T ≤ Subobject.mk (φ ≫ (S ⊔ T).arrow) := by
    apply sup_le
    · conv_lhs => rw [← Subobject.mk_arrow S]
      apply Subobject.mk_le_mk_of_comm (pushout.inl _ _)
      rw [hφ, pushout.inl_desc_assoc, Subobject.ofLE_arrow]
    · conv_lhs => rw [← Subobject.mk_arrow T]
      apply Subobject.mk_le_mk_of_comm (pushout.inr _ _)
      rw [hφ, pushout.inr_desc_assoc, Subobject.ofLE_arrow]
  have hs : Subobject.ofLEMk (S ⊔ T) (φ ≫ (S ⊔ T).arrow) hle ≫ φ = 𝟙 _ := by
    rw [← cancel_mono (S ⊔ T).arrow, Category.assoc, Subobject.ofLEMk_comp, Category.id_comp]
  have : Epi φ := ⟨fun {Z} u v huv => by
    have := congrArg (fun w => Subobject.ofLEMk (S ⊔ T) (φ ≫ (S ⊔ T).arrow) hle ≫ w) huv
    simpa only [← Category.assoc, hs, Category.id_comp] using this⟩
  have : IsIso φ := isIso_of_mono_of_epi φ
  refine IsPushout.of_iso_pushout ⟨by simp only [Subobject.ofLE_comp_ofLE]⟩ (asIso φ).symm ?_ ?_
  · rw [Iso.symm_hom, asIso_inv, IsIso.comp_inv_eq, hφ, pushout.inl_desc]
  · rw [Iso.symm_hom, asIso_inv, IsIso.comp_inv_eq, hφ, pushout.inr_desc]

