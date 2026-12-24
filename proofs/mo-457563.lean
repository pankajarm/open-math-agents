import OMAStatements.S_mo_457563
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_457563.main := by
  intro A B C D _ _ _ _ stab forget u v hcomm hu ⟨c, hc1, hvc, a, ha⟩ hs
  apply hc1
  have h1 : u (stab a) = u 1 := by rw [hcomm, ha, hvc, map_one]
  have h2 : stab a = stab 1 := by rw [hu h1, map_one]
  rw [← ha, hs h2, map_one]
