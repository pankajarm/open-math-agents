import OMAStatements.S_mo_424900
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_424900.main := by
  intro α β r
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A B
    constructor
    · intro h a ha b hb
      exact h hb a ha
    · intro h b hb a ha
      exact h ha b hb
  · intro A a ha b hb
    exact hb a ha
  · intro B b hb a ha
    exact ha b hb
  · intro A A' hAA' b hb a ha
    exact hb a (hAA' ha)
  · intro A
    ext b
    constructor
    · intro hb a ha
      exact hb a (fun b' hb' => hb' a ha)
    · intro hb a ha
      exact ha b hb
