import OMAStatements.S_mo_138237
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_138237.main := by
  intro V E k
  constructor
  · rintro ⟨F, hF⟩
    refine ⟨F, fun i => {e | F i ⊆ e.val}, ?_⟩
    intro x e
    constructor
    · intro hx
      obtain ⟨I, hI⟩ := hF e.val e.property
      rw [hI] at hx
      simp only [Set.mem_iUnion] at hx
      obtain ⟨i, hi, hxi⟩ := hx
      refine ⟨i, hxi, ?_⟩
      show F i ⊆ e.val
      rw [hI]
      exact Set.subset_biUnion_of_mem hi
    · rintro ⟨i, hxi, hei⟩
      exact hei hxi
  · rintro ⟨L, R, h⟩
    refine ⟨L, fun e he => ⟨{i | (⟨e, he⟩ : E) ∈ R i}, ?_⟩⟩
    ext x
    rw [h x ⟨e, he⟩]
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    exact exists_congr fun i => and_comm
