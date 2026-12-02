import OMAStatements.S_mo_220669
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_220669.main := by
  intro m n a b h
  obtain ⟨x, hx1, hx2⟩ := Nat.chineseRemainder h a b
  exact ⟨x, hx1, hx2⟩
