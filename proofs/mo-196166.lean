import OMAStatements.S_mo_196166
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_196166.main := by
  intro X ι _ U hU hcov
  constructor
  · intro h i j
    exact h.preimage continuous_subtype_val
  · intro h
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro p hp
    have h1 : p.1 ∈ ⋃ i, U i := hcov ▸ Set.mem_univ _
    have h2 : p.2 ∈ ⋃ i, U i := hcov ▸ Set.mem_univ _
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h1
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 h2
    have hS : IsOpen (U i ×ˢ U j) := (hU i).prod (hU j)
    have hO : IsOpen ((((↑) : (U i ×ˢ U j) → X × X) ⁻¹' Set.diagonal X)ᶜ) :=
      (h i j).isOpen_compl
    refine ⟨Subtype.val '' ((((↑) : (U i ×ˢ U j) → X × X) ⁻¹' Set.diagonal X)ᶜ), ?_,
      hS.isOpenMap_subtype_val _ hO, ?_⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact hq
    · exact ⟨⟨p, ⟨hi, hj⟩⟩, hp, rfl⟩
