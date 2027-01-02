import OMAStatements.S_mo_244732_c2
import Mathlib.CategoryTheory.Category.Basic

open OMA.S_mo_244732_c2

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_244732_c2.main := by
  intro C _ I A B j W c hp hi E Y p hr f
  obtain ⟨P,l,r,comm,pb⟩ := hp p f
  have lift : ∀ i (a : A i ⟶ P), ∃ u : B i ⟶ P,
      j i ≫ u = a ∧ u ≫ r = c.fill i (a ≫ r) := by
    intro i a
    obtain ⟨t,ht,htp⟩ := hr i (a ≫ l) (c.fill i (a ≫ r) ≫ f) (by
      rw [Category.assoc, comm, ← Category.assoc (j i), c.law, Category.assoc])
    obtain ⟨u,⟨hul,hur⟩,_⟩ := pb (B i) t (c.fill i (a ≫ r)) htp
    refine ⟨u, ?_, hur⟩
    obtain ⟨v,_,hv⟩ := pb (A i) (a ≫ l) (a ≫ r) (by
      rw [Category.assoc, comm, Category.assoc])
    exact (hv (j i ≫ u) ⟨by rw [Category.assoc, hul, ht],
      by rw [Category.assoc, hur, c.law]⟩).trans (hv a ⟨rfl,rfl⟩).symm
  let d : Contraction j P := {
    fill := fun i a => Classical.choose (lift i a)
    law := fun i a => (Classical.choose_spec (lift i a)).1 }
  have hproj : respects d c r := fun i a => (Classical.choose_spec (lift i a)).2
  obtain ⟨g,hg,_⟩ := hi P d
  have pres : respects c c (g ≫ r) := by
    intro i a
    rw [← Category.assoc, hg, hproj, Category.assoc]
  obtain ⟨h,_,hu⟩ := hi W c
  have hsec : g ≫ r = 𝟙 W :=
    (hu _ pres).trans (hu _ (show respects c c (𝟙 W) from by
      intro i a
      rw [Category.comp_id, Category.comp_id])).symm
  exact ⟨g ≫ l, by rw [Category.assoc, comm, ← Category.assoc, hsec, Category.id_comp]⟩
