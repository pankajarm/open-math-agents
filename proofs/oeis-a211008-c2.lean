import OMAStatements.S_oeis_a211008_c2
import Mathlib.Init

open OMA.S_oeis_a211008_c2

private theorem third : areaTwo 3 = 2 := by decide +kernel

private theorem fourth : areaTwo 4 = 4 := by decide +kernel

private theorem fifth : areaTwo 5 = 4 := by decide +kernel

private theorem sixth : areaTwo 6 = 4 := by decide +kernel

theorem OMA.solution : type_of% @OMA.S_oeis_a211008_c2.main := by
  constructor
  · decide +kernel
  · intro n hn hu
    have h : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
    rcases h with h|h|h|h|h|h <;> subst n
    · decide +kernel
    · decide +kernel
    · exact third
    · exact fourth
    · exact fifth
    · exact sixth
