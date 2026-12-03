import OMAStatements.S_mo_108364
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_108364.main := by
  intro steps
  induction steps with
  | nil => simp
  | cons v vs ih =>
    intro h
    have hv := h v (by simp)
    have ih' := ih (fun w hw => h w (by simp [hw]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    generalize (List.map (fun v : ℤ × ℤ => v.1 + v.2) vs).sum = S at ih' ⊢
    generalize ((vs.length : ℕ) : ℤ) = N at ih' ⊢
    rcases hv with rfl | rfl | rfl | rfl <;> simp only <;> omega

