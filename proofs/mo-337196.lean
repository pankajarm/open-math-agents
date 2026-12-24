import OMAStatements.S_mo_337196
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_337196.main := by
  intro R X Y _ _ _ _ _ N P _ ⟨a, ha, hX⟩ ⟨b, hb, hK⟩
  refine ⟨b * a, fun h => ?_, fun y => ?_⟩
  · rcases Ideal.IsPrime.mem_or_mem inferInstance h with h | h
    · exact hb h
    · exact ha h
  · rw [mul_smul]
    exact hK _ (by rw [map_smul]; exact hX _)
