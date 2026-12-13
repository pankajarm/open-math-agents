import OMAStatements.S_mo_163318
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_163318.main := by
  intro G _ hinf hres hs
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  obtain ⟨N, hN, hfin, hgN⟩ := hres g hg
  rcases hs.eq_bot_or_eq_top_of_normal N hN with h | h
  · subst h
    have : Finite G := Finite.of_equiv _ (QuotientGroup.quotientBot (G := G)).toEquiv
    exact not_finite G
  · exact hgN (h ▸ Subgroup.mem_top g)
