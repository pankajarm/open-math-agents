import OMAStatements.S_mo_405211
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_405211.main := by
  refine ⟨?_, ?_⟩
  · intro G A _ _ f t
    simp only [OMA.S_mo_405211.d2, OMA.S_mo_405211.d1, mul_assoc]
    abel
  · intro G A _ _ _ _ _ _
    refine ⟨fun f hf => ?_, fun c hc => ?_⟩
    · unfold OMA.S_mo_405211.d1
      fun_prop
    · unfold OMA.S_mo_405211.d2
      fun_prop
