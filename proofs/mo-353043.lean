import OMAStatements.S_mo_353043
import Mathlib

open Set Filter Topology in
theorem OMA.W3009.aux.{u, v, w} : type_of% @OMA.S_mo_353043.main.{u, v, w} := by
  intro ι X Y _ _ q hq A overlap
  constructor
  · intro j
    rw [← hq.isClosed_preimage, isClosed_sigma_iff]
    rfl
  · rintro (hopen | ⟨hclosed, hfin⟩) y
    · obtain ⟨⟨i, x⟩, rfl⟩ := hq.surjective y
      refine ⟨{i}, Set.finite_singleton i, ?_, ?_⟩
      · intro j hj
        rw [mem_singleton_iff] at hj
        subst hj
        exact ⟨x, rfl⟩
      · simp only [mem_singleton_iff, iUnion_iUnion_eq_left]
        apply IsOpen.mem_nhds
        · rw [← hq.isOpen_preimage, isOpen_sigma_iff]
          exact fun i' => hopen i' i
        · exact ⟨x, rfl⟩
    · obtain ⟨⟨i, x⟩, rfl⟩ := hq.surjective y
      let J := {j | q ⟨i, x⟩ ∈ A j}
      have hJ : J ⊆ {j | (overlap i j).Nonempty} := fun j hj => ⟨x, hj⟩
      refine ⟨J, (hfin i).subset hJ, fun j hj => hj, ?_⟩
      have hcl : IsClosed (⋃ j ∈ Jᶜ, A j) := by
        rw [← hq.isClosed_preimage, isClosed_sigma_iff]
        intro i'
        have hEq : Sigma.mk i' ⁻¹' (q ⁻¹' ⋃ j ∈ Jᶜ, A j) =
            ⋃ j ∈ Jᶜ ∩ {j | (overlap i' j).Nonempty}, overlap i' j := by
          ext z
          simp only [mem_preimage, mem_iUnion, mem_inter_iff, Set.mem_ofPred_eq, exists_prop]
          constructor
          · rintro ⟨j, hj, hz⟩
            exact ⟨j, ⟨hj, ⟨z, hz⟩⟩, hz⟩
          · rintro ⟨j, ⟨hj, _⟩, hz⟩
            exact ⟨j, hj, hz⟩
        rw [hEq]
        exact ((hfin i').inter_of_right _).isClosed_biUnion (fun j _ => hclosed i' j)
      apply Filter.mem_of_superset (hcl.isOpen_compl.mem_nhds ?_)
      · intro z hz
        obtain ⟨⟨i', x'⟩, rfl⟩ := hq.surjective z
        by_contra h
        apply hz
        simp only [mem_iUnion]
        refine ⟨i', ?_, ⟨x', rfl⟩⟩
        intro hi'
        exact h (mem_biUnion hi' ⟨x', rfl⟩)
      · simp only [mem_compl_iff, mem_iUnion, not_exists]
        intro j hj hmem
        exact hj hmem

theorem OMA.solution : type_of% @OMA.S_mo_353043.main := OMA.W3009.aux
