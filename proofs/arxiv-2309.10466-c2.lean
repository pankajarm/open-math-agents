import OMAStatements.S_arxiv_2309_10466_c2
import Mathlib.GroupTheory.QuotientGroup.Basic

open OMA.S_arxiv_2309_10466_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_10466_c2.main := by
  intro I A _ L _ ι E N he hn
  have word : ∀ a b (e : L b ≃+ L a), Word E a b e →
      ∀ y, ι a (e y) - ι b y ∈ boundaries ι E := by
    intro a b e w
    induction w with
    | @gen a b e h =>
      intro y
      apply AddSubgroup.subset_closure
      exact ⟨a,b,e,h,y,rfl⟩
    | id a =>
      intro y
      simp
    | @rev a b e _ ih =>
      intro y
      have h := (boundaries ι E).neg_mem (ih (e.symm y))
      rwa [e.apply_symm_apply, neg_sub] at h
    | @join a b c e f _ _ ih ik =>
      intro y
      have h := (boundaries ι E).add_mem (ih (f y)) (ik y)
      rw [sub_add_sub_cancel] at h
      exact h
  have same : boundaries ι E = boundaries ι N := by
    apply le_antisymm
    · apply (AddSubgroup.closure_le _).mpr
      rintro _ ⟨a,b,e,h,y,rfl⟩
      apply AddSubgroup.subset_closure
      exact ⟨a,b,e,he a b e h,y,rfl⟩
    · apply (AddSubgroup.closure_le _).mpr
      rintro _ ⟨a,b,e,h,y,rfl⟩
      exact word a b e (hn a b e h) y
  exact ⟨QuotientAddGroup.quotientAddEquivOfEq same, fun _ => rfl⟩
