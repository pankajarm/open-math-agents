import OMAStatements.S_oeis_a102379
import Mathlib

theorem OMA.W222.fc6 : OMA.S_oeis_a102379.fixedCount 6 = 0 := by decide +kernel

theorem OMA.W222.tc3 : OMA.S_oeis_a102379.treeCount 3 = 2 := by decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a102379.main) := by
  intro h
  have := (h.2 3 (by norm_num)).1
  rw [OMA.W222.fc6, OMA.W222.tc3] at this
  exact absurd this (by norm_num)
