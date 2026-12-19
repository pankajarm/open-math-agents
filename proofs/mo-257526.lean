import OMAStatements.S_mo_257526
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_257526.main := by
  intro K _
  refine ⟨?_, ?_⟩
  · intro z w h v
    rw [Lean.Grind.CommSemiring.mul_comm w z, h]
  · intro S p q hs
    rintro ⟨s, i, hi⟩
    obtain ⟨hp, hq, hpq⟩ := hs s
    have h1 : ∀ i, p s i = 0 := by
      intro i
      rcases lt_or_ge i 0 with h | h
      · exact hp i h
      · rw [hpq i]; exact hq _ (by omega)
    have h2 : ∀ j, q s j = 0 := by
      intro j
      have := hpq (-1 - j)
      rw [show -1 - (-1 - j) = j by omega] at this
      rw [← this]; exact h1 _
    rcases hi with h | h
    · exact h (h1 i)
    · exact h (h2 i)
