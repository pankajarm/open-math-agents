import OMAStatements.S_mo_168841_c2
open OMA.S_mo_168841_c2

theorem OMA.solution : type_of% @OMA.S_mo_168841_c2.main := by
  intro H X _ m x hlo hhi
  have leSub (c : H) (A B : X → H) : c ≤ subval A B ↔ ∀ y, c ⊓ A y ≤ B y := by
    simp only [subval, le_iInf_iff, le_himp_iff]
  have topSub (A B : X → H) : subval A B = ⊤ ↔ A ≤ B := by
    rw [← top_le_iff, leSub]
    simp only [top_inf_eq]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A B
    rw [same, inf_eq_top_iff, topSub, topSub]
    exact le_antisymm_iff.symm
  · intro A P
    exact ⟨fun y => A y ⊓ P y, fun _ => rfl, fun _ h => funext h⟩
  · intro U A
    apply eq_of_forall_le_iff
    intro c
    simp only [subval, unite, power, le_iInf_iff, le_himp_iff, inf_iSup_eq, iSup_le_iff,
      inf_assoc]
    exact ⟨fun h Y y => h y Y, fun h y Y => h Y y⟩
  · intro A
    funext y
    apply le_antisymm
    · refine iSup_le fun Y => ?_
      exact (leSub (subval Y A) Y A).mp le_rfl y
    · have h : power A A = ⊤ := (topSub A A).mpr le_rfl
      exact le_iSup_of_le A (by rw [h, top_inf_eq])
  · have hn : ￢m = ⊤ := by
      rcases le_total m (￢m) with hm | hm
      · exact (sup_eq_right.mpr hm).symm.trans (sup_hnot_self m)
      · exact (hhi.ne ((sup_eq_left.mpr hm).symm.trans (sup_hnot_self m))).elim
    refine ⟨fun _ => m, fun _ => ⊥, fun _ => ⊤, by simp [hn], hlo.not_ge, ?_, ?_⟩
    · apply le_inf
      · exact (leSub _ _ _).mpr fun _ => le_top
      · exact (leSub _ _ _).mpr fun _ => inf_le_left
    · intro h
      have e := (leSub _ _ _).mp (le_trans h inf_le_left) x
      exact hlo.not_ge (by simpa [negative, hn] using e)
