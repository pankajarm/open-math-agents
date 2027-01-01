import OMAStatements.S_mo_212050_c2
import Mathlib

namespace W3ePic

open OMA.S_mo_212050_c2

theorem comp (D : QuadricPic) : D ∈ connectedComponent (0 : QuadricPic) ↔ D = 0 := by
  rw [connectedComponent_eq_singleton]
  exact Set.mem_singleton_iff

theorem numtriv (D : QuadricPic) : (∀ E, intersection D E = 0) ↔ D = 0 := by
  constructor
  · intro h
    have h1 := h (1, 0)
    have h2 := h (0, 1)
    simp only [intersection, mul_zero, mul_one, zero_add, add_zero] at h1 h2
    exact Prod.ext h2 h1
  · rintro rfl E
    simp [intersection]

end W3ePic

theorem OMA.solution : type_of% @OMA.S_mo_212050_c2.main := by
  refine ⟨W3ePic.comp, ?_, ?_⟩
  · intro D
    rw [W3ePic.comp, W3ePic.numtriv]
  · refine ⟨by decide, ?_⟩
    rw [W3ePic.comp]
    decide
