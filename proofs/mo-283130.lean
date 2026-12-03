import OMAStatements.S_mo_283130
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_283130.main := by
  refine ⟨fun K V W _ _ _ _ _ f n => ⟨fun v v' => TensorProduct.map_tmul f f v v', fun vs => ?_⟩,
    fun K V W _ _ _ _ _ m n b c => ⟨fun A => ?_, fun f => ?_⟩⟩
  · exact exteriorPower.map_apply_ιMulti f vs
  · exact (LinearMap.toMatrix b c).bijective.existsUnique A
  · exact LinearMap.toMatrix_transpose f

