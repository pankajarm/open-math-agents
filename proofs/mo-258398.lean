import OMAStatements.S_mo_258398
import Mathlib
-- Credit: @pankajarm

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_258398.main) := by
  intro h
  have hp : OMA.S_mo_258398.PrintedCondition Prop := by
    intro x U _ _
    exact ⟨∅, Set.univ, isOpen_empty, isOpen_univ, trivial, by simp, by simp⟩
  have hr : RegularSpace Prop := (h Prop).2 hp
  have hc : IsClosed ({False} : Set Prop) := by
    rw [← isOpen_compl_iff]
    have : ({False} : Set Prop)ᶜ = {True} := by
      ext p
      by_cases hp : p <;> simp [hp]
    rw [this]
    exact isOpen_singleton_true
  have hd := hr.regular hc (a := True) (by simp)
  rw [nhdsSet_singleton, nhds_false] at hd
  have : (nhds True) = ⊥ := by simpa using hd
  exact (nhds_neBot (x := True)).ne this
