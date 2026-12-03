import OMAStatements.S_mo_240464
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_240464.main := by
  intro a b c d e f g h h1 h2
  by_contra hc
  simp only [not_or, not_not] at hc
  obtain ⟨hx, hy⟩ := hc
  have ha : a * (e * h - f * g) = 0 := by linear_combination e * hy - f * hx
  have hc' : c * (e * h - f * g) = 0 := by linear_combination g * hy - h * hx
  have a0 : a = 0 := by simpa [h2] using ha
  have c0 : c = 0 := by simpa [h2] using hc'
  apply h1; rw [a0, c0]; ring

