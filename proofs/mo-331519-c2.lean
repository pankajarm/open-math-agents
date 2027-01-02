import OMAStatements.S_mo_331519_c2
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.EquivFin

open OMA.S_mo_331519_c2

theorem OMA.solution : type_of% @OMA.S_mo_331519_c2.main := by
  classical
  intro F _
  refine ⟨?_, ?_, ?_⟩
  · intro T n f hs
    constructor
    · constructor
      · intro hr
        unfold rows at hr
        choose S hS using hr
        refine ⟨(Finset.Icc 0 n).biUnion S, ?_⟩
        intro i j out
        by_cases hi : i < 0 ∨ n-i < 0
        · exact hs i j hi
        exact hS i j fun h => out (Finset.mem_biUnion.mpr
          ⟨i, Finset.mem_Icc.mpr (by omega), h⟩)
      · rintro ⟨S,h⟩ i
        exact ⟨S,h i⟩
    · intro hn i j
      exact hs i j (by omega)
  · refine ⟨fun i j => if i = j then (1 : F) else 0, ?_, ?_⟩
    · intro i
      refine ⟨{i}, ?_⟩
      intro j out
      exact if_neg fun h => out (Finset.mem_singleton.mpr h.symm)
    · rintro ⟨S,h⟩
      obtain ⟨i,hi⟩ := Infinite.exists_notMem_finset S
      simpa using h i i hi
  · exact ⟨fun i => if i = 0 then 1 else 0,
      fun i hi => if_neg (by omega), by simp⟩
