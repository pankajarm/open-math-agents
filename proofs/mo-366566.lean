import OMAStatements.S_mo_366566
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_366566.main := by
  intro M zero succ lt h0 hs N P hz hP
  have hnum : ∀ k : Nat, P (OMA.S_mo_366566.numeral zero succ k) := by
    intro k
    induction k with
    | zero => exact hz
    | succ k ih => exact hP _ ih
  induction N with
  | zero => intro x hx; exact absurd hx (h0 x)
  | succ N ih =>
    intro x hx
    rcases (hs x _).1 hx with h | h
    · exact ih x h
    · rw [h]; exact hnum N
