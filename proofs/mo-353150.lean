import OMAStatements.S_mo_353150
import Mathlib

namespace OMA.W253SC
open OMA.S_mo_353150

theorem t1 : tableaux [3] row = 1 := by decide +kernel
theorem t2 : tableaux [1,2] row = 1 := by decide +kernel
theorem t3 : tableaux [1,1,1] row = 1 := by decide +kernel
theorem t4 : tableaux [3] hook = 1 := by decide +kernel
theorem t5 : tableaux [1,2] hook = 2 := by decide +kernel
theorem t6 : tableaux [1,1,1] hook = 2 := by decide +kernel
theorem t7 : tableaux [3] column = 1 := by decide +kernel
theorem t8 : tableaux [1,2] column = 1 := by decide +kernel
theorem t9 : tableaux [1,1,1] column = 1 := by decide +kernel

theorem aux : ∀ (x y z : ℤ),
    expand row x y z = 3*schur3 x y z+schur21 x y z+x*y*z ∧
    expand hook x y z = 5*schur3 x y z+3*schur21 x y z+x*y*z ∧
    expand column x y z = 3*schur3 x y z+schur21 x y z+x*y*z := by
  intro x y z
  simp only [expand, schur3, schur21, t1, t2, t3, t4, t5, t6, t7, t8, t9]
  push_cast
  refine ⟨by ring, by ring, by ring⟩

end OMA.W253SC

theorem OMA.solution : type_of% @OMA.S_mo_353150.main := OMA.W253SC.aux
