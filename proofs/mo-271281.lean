import OMAStatements.S_mo_271281
import Mathlib

open Set TopologicalSpace Topology in
theorem OMA.solution : type_of% @OMA.S_mo_271281.main := by
  intro A B _ _ _ f hf
  constructor
  · intro h
    exact isCompact_univ
  · intro hc
    choose e he hfe using hf
    have hN : ∀ a : A, NoetherianSpace (e a).source := fun a =>
      (noetherianSpace_iff_of_homeomorph (e a).toHomeomorphSourceTarget).2 inferInstance
    obtain ⟨t, ht⟩ := hc.elim_finite_subcover (fun a => (e a).source)
      (fun a => (e a).open_source) (fun x _ => mem_iUnion.2 ⟨x, he x⟩)
    rw [noetherianSpace_iff_isCompact]
    intro s
    have : s = ⋃ i ∈ t, s ∩ (e i).source := by
      ext x
      simp only [mem_iUnion, mem_inter_iff, exists_prop]
      constructor
      · intro hx
        obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (ht (mem_univ x))
        exact ⟨i, hi, hx, hxi⟩
      · rintro ⟨i, _, hx, _⟩
        exact hx
    rw [this]
    refine t.isCompact_biUnion fun i _ => ?_
    exact (noetherianSpace_set_iff _).1 (hN i) _ inter_subset_right
