import OMAStatements.S_mo_111361
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_111361.main := by
  intro P _ D h p
  choose g hg hD using h
  let f : ℕ → P := fun n => Nat.rec p (fun n x => g n x) n
  refine ⟨f, rfl, antitone_nat_of_succ_le (fun n => ?_), fun n => ?_⟩
  · exact hg n (f n)
  · exact hD n (f n)
