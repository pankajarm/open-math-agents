import OMAStatements.S_mo_123478
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_123478.main := by
  intro E _ _ s
  have h : IsCompact (convexHull ℝ (s : Set E)) := s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  exact ⟨h, h.isClosed⟩
