import OMAStatements.S_mo_149532
import Mathlib
-- Credit: @pankajarm

open Classical in
noncomputable def OMA.mo149532P (Ω : Type) (X A : Set Ω) : ℝ :=
  if h : A.Nonempty then
    (if (WellOrderingRel.isWellOrder (α := Ω)).wf.min A h ∈ X then 1 else 0)
  else 0

theorem OMA.mo149532_min_eq {Ω : Type} (B C : Set Ω) (hB : B.Nonempty) (hC : C.Nonempty)
    (hBC : B ⊆ C) (hm : (WellOrderingRel.isWellOrder (α := Ω)).wf.min C hC ∈ B) :
    (WellOrderingRel.isWellOrder (α := Ω)).wf.min B hB =
      (WellOrderingRel.isWellOrder (α := Ω)).wf.min C hC := by
  have h1 := (WellOrderingRel.isWellOrder (α := Ω)).wf.not_lt_min B hm
  have h2 := (WellOrderingRel.isWellOrder (α := Ω)).wf.not_lt_min C
    (hBC ((WellOrderingRel.isWellOrder (α := Ω)).wf.min_mem B hB))
  rcases trichotomous_of (WellOrderingRel (α := Ω))
    ((WellOrderingRel.isWellOrder (α := Ω)).wf.min B hB)
    ((WellOrderingRel.isWellOrder (α := Ω)).wf.min C hC) with h | h | h
  · exact absurd h h2
  · exact h
  · exact absurd h h1

theorem OMA.solution : type_of% @OMA.S_mo_149532.main := by
  intro Ω _
  refine ⟨OMA.mo149532P Ω, ?_, ?_⟩
  · intro A hA
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro X
      unfold OMA.mo149532P
      rw [dif_pos hA]
      split_ifs <;> simp
    · unfold OMA.mo149532P
      rw [dif_pos hA]
      simp
    · unfold OMA.mo149532P
      rw [dif_pos hA, if_pos ((WellOrderingRel.isWellOrder (α := Ω)).wf.min_mem A hA)]
    · unfold OMA.mo149532P
      rw [dif_pos hA, if_pos (Set.mem_univ _)]
    · intro X Y hXY
      unfold OMA.mo149532P
      simp only [dif_pos hA]
      by_cases hx : (WellOrderingRel.isWellOrder (α := Ω)).wf.min A hA ∈ X
      · have hy : (WellOrderingRel.isWellOrder (α := Ω)).wf.min A hA ∉ Y :=
          fun hy => Set.disjoint_left.1 hXY hx hy
        rw [if_pos (Set.mem_union_left Y hx), if_pos hx, if_neg hy]
        simp
      · by_cases hy : (WellOrderingRel.isWellOrder (α := Ω)).wf.min A hA ∈ Y
        · rw [if_pos (Set.mem_union_right X hy), if_neg hx, if_pos hy]
          simp
        · rw [if_neg (by rintro (h | h) <;> contradiction : _ ∉ X ∪ Y), if_neg hx, if_neg hy]
          simp
  · intro A B C hAB hBC hB hC
    unfold OMA.mo149532P
    simp only [dif_pos hB, dif_pos hC]
    by_cases hm : (WellOrderingRel.isWellOrder (α := Ω)).wf.min C hC ∈ B
    · rw [if_pos hm, OMA.mo149532_min_eq B C hB hC hBC hm]
      simp
    · have hmA : (WellOrderingRel.isWellOrder (α := Ω)).wf.min C hC ∉ A := fun h => hm (hAB h)
      rw [if_neg hm, if_neg hmA]
      simp
