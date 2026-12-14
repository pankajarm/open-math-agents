import OMAStatements.S_mo_194087
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_194087.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro δ κ κ' hκ hsc I F hF hcomp
    exact hsc I F hF (fun J hJ => hcomp J (lt_of_lt_of_le hJ hκ))
  · intro δ' δ κ hδ hsc I F hF hcomp
    obtain ⟨U, hU, hUc⟩ := hsc I F hF hcomp
    exact ⟨U, hU, fun J hJ => hUc J (lt_of_lt_of_le hJ hδ)⟩
  · intro κ I F hF _
    refine ⟨Ultrafilter.of F, Ultrafilter.of_le F, ?_⟩
    intro J hJ S hS
    have : Finite J := Cardinal.lt_aleph0_iff_finite.mp hJ
    exact Filter.iInter_mem.mpr hS
