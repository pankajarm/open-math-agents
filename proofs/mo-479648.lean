import OMAStatements.S_mo_479648
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_479648.main := by
  refine ⟨fun W _ V hV => ⟨fun h w => ?_, fun h u v huv => ⟨hV u v huv, fun hv => ?_⟩⟩, ?_⟩
  · by_cases hw : V w
    · exact Or.inl hw
    · exact Or.inr fun v hwv hv => hw ((h w v hwv).2 hv)
  · rcases h u with hu | hu
    · exact hu
    · exact absurd hv (hu v huv)
  · refine ⟨Bool, inferInstance, fun b => b = true, fun u v huv hu => ?_, false, ?_⟩
    · subst hu
      exact le_antisymm (le_top) huv |>.symm ▸ rfl
    · rintro (h | h)
      · exact Bool.false_ne_true h
      · exact h true (by decide) rfl
