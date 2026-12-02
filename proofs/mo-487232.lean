import OMAStatements.S_mo_487232
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_487232.main := by
  intro n u hu
  have : {p : EuclideanSpace ℝ (Fin n) × ℝ | p.2 = u p.1} = Set.range (fun x => (x, u x)) := by
    ext ⟨x, y⟩
    simp only [Set.mem_setOf_eq, Set.mem_range, Prod.mk.injEq]
    constructor
    · rintro rfl; exact ⟨x, rfl, rfl⟩
    · rintro ⟨z, rfl, rfl⟩; rfl
  rw [this]
  exact isPathConnected_range (continuous_id.prodMk hu)
