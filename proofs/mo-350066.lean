import OMAStatements.S_mo_350066

theorem OMA.solution : type_of% @OMA.S_mo_350066.main := by
  intro s t h0s h1s h0t h1t hs ht
  refine ⟨s ∪ t, Finset.subset_union_left, Finset.subset_union_right, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact hs x h
    · exact ht x h
  · intro v hsv htv
    exact Finset.union_subset hsv htv
  · exact Finset.card_union_add_card_inter s t
  · have h2 : 2 ≤ (s ∩ t).card := by
      have hsub : ({0, 1} : Finset ℝ) ⊆ s ∩ t := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨h0s, h0t⟩
        · exact Finset.mem_inter.mpr ⟨h1s, h1t⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_pair (by norm_num)] at this
      exact this
    have := Finset.card_union_add_card_inter s t
    omega
