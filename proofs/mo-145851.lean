import OMAStatements.S_mo_145851
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_145851 in
theorem OMA.solution : type_of% @OMA.S_mo_145851.main := by
  intro K _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t z w hzw p
    simp only [M, infinityFrame, scale, finiteFrame, Prod.mk.injEq]
    constructor
    · grind
    · grind
  · intro t ht z w
    refine ⟨fun q => (q.1 / t, q.2 - z * q.1 / t), fun q => (q.2 + w * q.1 / t, -q.1 / t), fun p => ?_⟩
    obtain ⟨p1, p2⟩ := p
    simp only [finiteFrame, infinityFrame, Prod.mk.injEq]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> grind
  · intro u v r
    simp only [segre, Prod.mk.injEq]
    grind
  · intro z p
    simp only [M]
    grind
  · intro a b ha hb hab i hi
    rcases lt_or_gt_of_ne hi with h | h
    · exact ⟨ha i h, (hab i).symm ▸ ha i h⟩
    · exact ⟨hab i ▸ hb i h, hb i h⟩
