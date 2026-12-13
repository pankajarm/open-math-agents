import OMAStatements.S_mo_293715
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_293715.main := by
  intro M _
  constructor
  · rintro ⟨_, hs⟩
    have hr : ∀ x : M, ∃ y : M, x * y = 1 := by
      intro x
      obtain ⟨⟨a, b⟩, h⟩ := hs (x, 1)
      simp only [OMA.S_mo_293715.shear, Prod.mk.injEq] at h
      obtain ⟨rfl, h2⟩ := h
      exact ⟨b, h2⟩
    intro x
    obtain ⟨y, hy⟩ := hr x
    obtain ⟨z, hz⟩ := hr y
    have hxz : x = z := by
      calc x = x * (y * z) := by rw [hz, mul_one]
        _ = z := by rw [← mul_assoc, hy, one_mul]
    exact ⟨y, hy, by rw [hxz]; exact hz⟩
  · intro h
    constructor
    · rintro ⟨a, b⟩ ⟨c, d⟩ e
      simp only [OMA.S_mo_293715.shear, Prod.mk.injEq] at e
      obtain ⟨rfl, e2⟩ := e
      obtain ⟨y, hy1, hy2⟩ := h a
      have : y * (a * b) = y * (a * d) := by rw [e2]
      simp only [← mul_assoc, hy2, one_mul] at this
      rw [this]
    · rintro ⟨a, c⟩
      obtain ⟨y, hy1, hy2⟩ := h a
      refine ⟨(a, y * c), ?_⟩
      simp only [OMA.S_mo_293715.shear, ← mul_assoc, hy1, one_mul]
