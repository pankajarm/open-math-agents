import OMAStatements.S_mo_212540
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_212540.main := by
  intro w c hw hz hpos
  set S := {t : ℝ | 0 < t ∧ c * |w t| < sSup (w '' Set.Icc (0 : ℝ) t)} with hS
  have hmem : ∀ ε > 0, ∃ t ∈ S, t < ε := by
    intro ε hε
    obtain ⟨t, ht0, htε, hwt⟩ := hz ε hε
    refine ⟨t, ⟨ht0, ?_⟩, htε⟩
    obtain ⟨s, hs, hws⟩ := hpos t ht0
    have hb : BddAbove (w '' Set.Icc (0 : ℝ) t) :=
      (isCompact_Icc.image hw).bddAbove
    have : w s ≤ sSup (w '' Set.Icc (0 : ℝ) t) := le_csSup hb (Set.mem_image_of_mem w hs)
    rw [hwt, abs_zero, mul_zero]
    linarith
  have hbdd : BddBelow S := ⟨0, fun x hx => le_of_lt hx.1⟩
  have hnn : 0 ≤ sInf S := Real.sInf_nonneg (fun x hx => le_of_lt hx.1)
  by_contra hne
  have hp : 0 < sInf S := lt_of_le_of_ne hnn (Ne.symm hne)
  obtain ⟨t, ht, htl⟩ := hmem _ hp
  have := csInf_le hbdd ht
  linarith
