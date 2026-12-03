import OMAStatements.S_arxiv_2609_23078

open OMA.S_arxiv_2609_23078

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_23078.main := by
  intro B I _ string head head_mem lowest reachable
  have hlowest : ∀ A : Set B, Extremal string head A → lowest ∈ A → A = Set.univ := by
    intro A hA hlow
    have hreach : ∀ x : B, x ∈ A := by
      intro x
      have hr := reachable x
      induction hr with
      | refl => exact hlow
      | @tail u v _ hstep ih =>
        rcases hstep with ⟨i, b, hu_mem, hu_ne, hv_mem⟩
        rcases hA i b with hempty | hfull | hhead
        · have hu : u ∈ string i b ∩ A := ⟨hu_mem, ih⟩
          rw [hempty] at hu
          exact hu.elim
        · have hv : v ∈ string i b ∩ A := hfull.symm ▸ hv_mem
          exact hv.2
        · have hu : u ∈ string i b ∩ A := ⟨hu_mem, ih⟩
          rw [hhead] at hu
          exact absurd hu hu_ne
    exact Set.eq_univ_of_forall hreach
  let F : Set (Set B) := {A : Set B | Extremal string head A ∧ A ≠ Set.univ}
  let M : Set B := ⋃₀ F
  have hM_ext : Extremal string head M := by
    intro i b
    by_cases hfull : ∃ A ∈ F, string i b ∩ A = string i b
    · right; left
      rcases hfull with ⟨A, hAF, hAeq⟩
      refine Set.Subset.antisymm Set.inter_subset_left fun x hx => ⟨hx, ?_⟩
      have hxA : x ∈ string i b ∩ A := hAeq.symm ▸ hx
      exact Set.mem_sUnion.mpr ⟨A, hAF, hxA.2⟩
    · by_cases hhead : ∃ A ∈ F, string i b ∩ A = {head i b}
      · right; right
        rcases hhead with ⟨A₀, hA₀F, hA₀eq⟩
        ext x
        simp only [Set.mem_inter_iff, Set.mem_sUnion, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hxs, A, hAF, hxA⟩
          rcases hAF.1 i b with h1 | h2 | h3
          · have : x ∈ (∅ : Set B) := h1 ▸ ⟨hxs, hxA⟩
            exact this.elim
          · exact absurd ⟨A, hAF, h2⟩ hfull
          · have : x ∈ ({head i b} : Set B) := h3 ▸ ⟨hxs, hxA⟩
            exact this
        · rintro rfl
          have hh : head i b ∈ string i b ∩ A₀ := hA₀eq.symm ▸ rfl
          exact ⟨head_mem i b, A₀, hA₀F, hh.2⟩
      · left
        ext x
        simp only [Set.mem_inter_iff, Set.mem_sUnion, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hxs, A, hAF, hxA⟩
        rcases hAF.1 i b with h1 | h2 | h3
        · have : x ∈ (∅ : Set B) := h1 ▸ ⟨hxs, hxA⟩
          exact this.elim
        · exact hfull ⟨A, hAF, h2⟩
        · exact hhead ⟨A, hAF, h3⟩
  have hM_ne : M ≠ Set.univ := by
    intro huniv
    have hlowM : lowest ∈ M := huniv.symm ▸ Set.mem_univ lowest
    rcases Set.mem_sUnion.mp hlowM with ⟨A, hAF, hlowA⟩
    exact hAF.2 (hlowest A hAF.1 hlowA)
  have hgreatest : IsGreatest F M := by
    refine ⟨⟨hM_ext, hM_ne⟩, fun A hAF => Set.subset_sUnion_of_mem hAF⟩
  exact ⟨M, hgreatest, fun A hA => hA.unique hgreatest⟩
