import OMAStatements.S_mo_319179
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_319179.main := by
  intro X R hR A hA
  choose f hf using hR
  let step : Set X → Set X := fun S => S ∪ Set.image2 f S S
  let An : ℕ → Set X := fun n => step^[n] A
  have hstep : ∀ S : Set X, S.Countable → (step S).Countable := fun S hS =>
    hS.union (hS.image2 hS f)
  have hc : ∀ n, (An n).Countable := by
    intro n
    induction n with
    | zero => exact hA
    | succ n ih =>
      show (step^[n+1] A).Countable
      rw [Function.iterate_succ_apply']
      exact hstep _ ih
  have hsucc : ∀ n, An (n+1) = step (An n) := fun n => Function.iterate_succ_apply' _ _ _
  have hmono : Monotone An := by
    apply monotone_nat_of_le_succ
    intro n
    rw [hsucc]
    exact Set.subset_union_left
  refine ⟨⋃ n, An n, Set.countable_iUnion hc, fun a ha => Set.mem_iUnion.2 ⟨0, ha⟩, ?_⟩
  intro x hx x' hx'
  obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hx
  obtain ⟨m', hm'⟩ := Set.mem_iUnion.1 hx'
  refine ⟨f x x', Set.mem_iUnion.2 ⟨max m m' + 1, ?_⟩, hf x x'⟩
  rw [hsucc]
  exact Or.inr (Set.mem_image2_of_mem (hmono (le_max_left m m') hm) (hmono (le_max_right m m') hm'))
