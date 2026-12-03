import OMAStatements.S_mo_335417
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_335417.main := by
  intro n x y next
  simp only
  set D : ℤ := ∑ i, (x i * y (next i) - y i * x (next i))
  refine ⟨⟨|D|, by push_cast; rfl⟩, ?_⟩
  intro h
  have h2 : ((3 * |D| : ℤ) : ℚ) = ((2 : ℤ) : ℚ) := by
    push_cast; linarith
  have h3 : 3 * |D| = 2 := by exact_mod_cast h2
  omega

