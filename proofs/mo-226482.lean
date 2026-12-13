import OMAStatements.S_mo_226482
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_226482.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro α F _
    exact ⟨Ultrafilter.of F, Ultrafilter.of_le F⟩
  · intro α U
    refine ⟨⟨fun h => ?_, fun ⟨a, ha⟩ => ?_⟩, ⟨fun h => ?_, fun ⟨s, hs, hsU⟩ => ?_⟩⟩
    · obtain ⟨a, rfl⟩ := h
      exact ⟨a, Ultrafilter.mem_pure.2 rfl⟩
    · obtain ⟨x, _, hx⟩ := Ultrafilter.eq_pure_of_finite_mem (Set.finite_singleton a) ha
      exact ⟨x, hx⟩
    · obtain ⟨a, rfl⟩ := h
      exact ⟨{a}, Set.finite_singleton a, Ultrafilter.mem_pure.2 rfl⟩
    · obtain ⟨x, _, hx⟩ := Ultrafilter.eq_pure_of_finite_mem hs hsU
      exact ⟨x, hx⟩
  · intro α _
    refine ⟨Ultrafilter.of Filter.cofinite, Ultrafilter.of_le _, fun a ha => ?_⟩
    have hc : ({a}ᶜ : Set α) ∈ Filter.cofinite := (Set.finite_singleton a).compl_mem_cofinite
    have hU : ({a}ᶜ : Set α) ∈ Ultrafilter.of (Filter.cofinite : Filter α) := Ultrafilter.of_le _ hc
    rw [ha, Ultrafilter.mem_pure] at hU
    exact hU rfl
