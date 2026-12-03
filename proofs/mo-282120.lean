import OMAStatements.S_mo_282120
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_282120.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a, b, c⟩ ⟨d, e, f⟩ ⟨g, h, i⟩
    simp only [OMA.S_mo_282120.mul, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  · rintro ⟨a, b, c⟩
    simp only [OMA.S_mo_282120.mul, OMA.S_mo_282120.inv, OMA.S_mo_282120.unit, Prod.mk.injEq]
    revert a b c
    decide
  · rintro ⟨a, b, c⟩ ⟨d, e, f⟩ ⟨g, h, i⟩
    simp only [OMA.S_mo_282120.comm, OMA.S_mo_282120.mul, OMA.S_mo_282120.inv, Prod.mk.injEq]
    revert a b c d e f g h i
    decide
  · rintro ⟨a, b, c⟩
    simp only [OMA.S_mo_282120.mul, OMA.S_mo_282120.unit, Prod.mk.injEq]
    revert a b c
    decide
  · refine ⟨(1, 0, 0), (0, 1, 0), ?_⟩
    simp only [OMA.S_mo_282120.mul, ne_eq, Prod.mk.injEq]
    decide
