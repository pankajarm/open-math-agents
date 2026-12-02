import OMAStatements.S_mo_429871
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_429871.main := by
  intro C hC x h
  have h1 : OMA.S_mo_429871.liveNeighbours C x ≤ C.card := Finset.card_filter_le _ _
  rcases h with ⟨hx, h2 | h3⟩ | ⟨_, h3⟩
  · have hsub : C.filter (fun y => y ≠ x ∧ |y.1 - x.1| ≤ 1 ∧ |y.2 - x.2| ≤ 1) ⊆ C.erase x := by
      intro y hy
      simp only [Finset.mem_filter] at hy
      exact Finset.mem_erase.mpr ⟨hy.2.1, hy.1⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hx] at this
    unfold OMA.S_mo_429871.liveNeighbours at h2
    omega
  · omega
  · omega
