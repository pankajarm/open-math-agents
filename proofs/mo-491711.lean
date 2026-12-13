import OMAStatements.S_mo_491711
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_491711.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X U
    exact ⟨id, Ultrafilter.map_id U⟩
  · rintro X Y Z U V W ⟨f, hf⟩ ⟨g, hg⟩
    refine ⟨f ∘ g, ?_⟩
    rw [← hf, ← hg, Ultrafilter.map_map]
  · intro X Y x V
    refine ⟨fun _ => x, ?_⟩
    ext s
    rw [Ultrafilter.mem_map, Ultrafilter.mem_pure]
    by_cases hx : x ∈ s
    · simp [hx]; exact Filter.univ_mem
    · simp [hx]
  · rintro X Y U y ⟨f, hf⟩
    exact ⟨f y, by rw [← hf, Ultrafilter.map_pure]⟩
