import OMAStatements.S_mo_373642
import Mathlib
-- Credit: @pankajarm

theorem OMA.S_mo_373642.coeffPart : ∀ u : List Nat,
    OMA.S_mo_373642.coeff u (OMA.S_mo_373642.y7 ++ [OMA.S_mo_373642.a]) =
      OMA.S_mo_373642.coeff u [[7]] ∧
    OMA.S_mo_373642.coeff u (OMA.S_mo_373642.y13 ++ [OMA.S_mo_373642.b]) =
      OMA.S_mo_373642.coeff u [[13]] := by
  intro u
  constructor <;>
  · by_cases h1 : u = OMA.S_mo_373642.a <;> by_cases h2 : u = OMA.S_mo_373642.b <;>
      simp_all [OMA.S_mo_373642.coeff, OMA.S_mo_373642.y7, OMA.S_mo_373642.y13,
        List.filter_cons] <;> split_ifs <;> simp_all

theorem OMA.solution : type_of% @OMA.S_mo_373642.main := by
  refine ⟨OMA.S_mo_373642.coeffPart, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
