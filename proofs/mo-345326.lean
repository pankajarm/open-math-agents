import OMAStatements.S_mo_345326
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_345326.main := by
  intro k A _ _ _ ε I I2
  refine ⟨?_, ?_⟩
  · exact RingHom.ker_isMaximal_of_surjective ε.toRingHom
      (fun c => ⟨algebraMap k A c, by simp⟩)
  · exact LinearMap.exists_rightInverse_of_surjective (Submodule.mkQ I2) (Submodule.range_mkQ I2)
