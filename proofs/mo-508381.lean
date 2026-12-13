import OMAStatements.S_mo_508381
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_508381.main := by
  intro V _ _ _ G _ hreg u v p hp
  classical
  have h := hp.card_odd_degree
  have hall : Fintype.card ↑{v | Odd (G.degree v)} = Fintype.card V :=
    Fintype.card_congr (Equiv.subtypeUnivEquiv (fun w => by
      show Odd (G.degree w)
      rw [hreg.degree_eq w]; decide))
  rw [hall] at h
  obtain ⟨w⟩ := ‹Nonempty V›
  have h3 : G.degree w + 1 ≤ Fintype.card V := by
    have := G.degree_lt_card_verts w
    omega
  rw [hreg.degree_eq w] at h3
  rcases h with h | h <;> omega
