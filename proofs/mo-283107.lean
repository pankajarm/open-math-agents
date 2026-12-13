import OMAStatements.S_mo_283107
import Mathlib
-- Credit: @pankajarm

open TensorProduct

namespace OMA.S_mo_283107

theorem comul_tmul (A B : Type) [CommRing A] [CommRing B] [Algebra A B] (x y : B) :
    comul A B (x ⊗ₜ[A] y) = x ⊗ₜ[A] ((1 : B) ⊗ₜ[A] y) := by
  simp [comul]

theorem counit_tmul (A B : Type) [CommRing A] [CommRing B] [Algebra A B] (x y : B) :
    counit A B (x ⊗ₜ[A] y) = x * y := by
  simp [counit]

end OMA.S_mo_283107

open OMA.S_mo_283107 in
theorem OMA.solution : type_of% @OMA.S_mo_283107.main := by
  intro A B _ _ _
  refine ⟨fun b => ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    refine TensorProduct.ext' fun x y => ?_ <;>
    simp [comul_tmul, counit_tmul, mul_assoc]
