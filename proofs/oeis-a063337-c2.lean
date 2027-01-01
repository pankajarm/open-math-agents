import OMAStatements.S_oeis_a063337_c2
import Mathlib.Init

open OMA.S_oeis_a063337_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a063337_c2.main := by
  intro k v hk h4 h5 h6
  have extract : oldforms v 6 - 2*oldforms v 5 + oldforms v 4 = v 6 := by
    simp only [oldforms]
    omega
  have full : 12*(oldforms v 6 - 2*oldforms v 5 + oldforms v 4) =
      864*(k-1) - 132 := by
    unfold dimensionLaw at h4 h5 h6
    omega
  rw [extract] at full
  have w : v 6 = 72*k - 83 := by omega
  refine ⟨w, ?_, ?_⟩
  · intro n
    constructor
    · intro h
      omega
    · intro h
      omega
  · intro h2
    omega
