import OMAStatements.S_mo_61604_c2
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.Logic.ExistsUnique

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_61604_c2.main := by
  intro C _ E F
  refine ⟨fun _ _ => Category.id_comp _,fun _ _ _ _ _ _ => Category.assoc _ _ _,?_⟩
  intro T natural
  let u := T E (𝟙 E)
  have post (X : C) (x : X ⟶ E) : T X x = x ≫ u := by
    simpa only [Category.comp_id] using natural X E x (𝟙 E)
  refine ⟨u,⟨post,?_⟩,?_⟩
  · constructor
    · intro bij
      obtain ⟨v,hv⟩ := (bij F).2 (𝟙 F)
      rw [post] at hv
      refine ⟨v,?_,hv⟩
      apply (bij E).1
      rw [post,post,Category.assoc,hv,Category.comp_id,Category.id_comp]
    · rintro ⟨v,hu,hv⟩ X
      constructor
      · intro x y e
        have t := congrArg (fun z => z ≫ v) e
        simpa only [post,Category.assoc,hu,Category.comp_id] using t
      · intro y
        exact ⟨y ≫ v,by rw [post,Category.assoc,hv,Category.comp_id]⟩
  · intro w hw
    have h := hw.1 E (𝟙 E)
    rw [Category.id_comp] at h
    exact h.symm
