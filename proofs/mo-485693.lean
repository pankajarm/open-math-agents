import OMAStatements.S_mo_485693

open Topology Filter

theorem OMA.solution : type_of% @OMA.S_mo_485693.main := by
  intro X Y _ _ _ U hU hD f hf G
  refine ⟨?_, ?_⟩
  · apply hD.mono
    intro x hx
    exact ⟨(x, f x), subset_closure ⟨hx, rfl⟩, rfl⟩
  · intro x hx y
    constructor
    · intro h
      by_contra hne
      obtain ⟨V, W, hV, hW, hyV, hfW, hVW⟩ := t2_separation hne
      have hc : ContinuousAt f x := hf.continuousAt (hU.mem_nhds hx)
      have hN : f ⁻¹' W ∩ U ∈ 𝓝 x :=
        Filter.inter_mem (hc.preimage_mem_nhds (hW.mem_nhds hfW)) (hU.mem_nhds hx)
      have hM : (f ⁻¹' W ∩ U) ×ˢ V ∈ 𝓝 (x, y) := prod_mem_nhds hN (hV.mem_nhds hyV)
      have h' : (x, y) ∈ closure {p : X × Y | p.1 ∈ U ∧ p.2 = f p.1} := h
      obtain ⟨p, hp1, hp2⟩ := mem_closure_iff_nhds.1 h' _ hM
      have hpV : f p.1 ∈ V := by
        have := hp1.2
        rw [hp2.2] at this
        exact this
      exact Set.disjoint_left.1 hVW hpV hp1.1.1
    · rintro rfl
      exact subset_closure ⟨hx, rfl⟩
