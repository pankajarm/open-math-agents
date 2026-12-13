import OMAStatements.S_mo_431146
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_431146.main := by
  intro X _ _
  have : CompactT2.Projective (StoneCech X) := StoneCech.projective
  exact CompactT2.Projective.extremallyDisconnected this
