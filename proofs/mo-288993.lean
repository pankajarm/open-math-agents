import OMAStatements.S_mo_288993
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_288993.main := by
  intro V _ _ G _ s t
  simp only [OMA.S_mo_288993.enumerate, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
    Finset.mem_powerset, Finset.subset_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨s', ⟨hs1, hs2⟩, t', ⟨⟨ht1, ht2, ht3⟩, rfl, rfl⟩⟩
    refine ⟨hs1, ht2, hs2, ht3, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro a ha hat
      have := ht1 hat
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact (this a ha).1 rfl
    · intro v hv w hw
      have := ht1 hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact (this v hv).2
  · rintro ⟨hs1, ht1, hs2, ht2, hd, he⟩
    refine ⟨s, ⟨hs1, hs2⟩, t, ⟨?_, ht1, ht2⟩, rfl, rfl⟩
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro v hv
    refine ⟨?_, he v hv w hw⟩
    rintro rfl
    exact Finset.disjoint_left.mp hd hv hw
