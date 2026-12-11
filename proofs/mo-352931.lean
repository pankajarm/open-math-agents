import OMAStatements.S_mo_352931
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_352931.main := by
  intro V _ hV
  refine ⟨?_, ?_⟩
  · have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    exact SimpleGraph.connected_top
  · intro u v huv
    classical
    obtain ⟨w, hwu, hwv⟩ : ∃ w : V, w ≠ u ∧ w ≠ v := by
      by_contra h
      push Not at h
      have : (Finset.univ : Finset V) ⊆ {u, v} := by
        intro w _
        by_cases hw : w = u
        · simp [hw]
        · simp [h w hw]
      have := Finset.card_le_card this
      have := Finset.card_le_two (a := u) (b := v)
      rw [Finset.card_univ] at *
      omega
    exact ⟨w, by simpa [eq_comm] using hwu, by simpa [eq_comm] using hwv⟩

