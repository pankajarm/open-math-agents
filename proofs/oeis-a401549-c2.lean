import OMAStatements.S_oeis_a401549_c2
import Mathlib.Init

open OMA.S_oeis_a401549_c2


private theorem distTable : ∀ i j : I, sq i j = if i = j then 0 else 8 := by
  decide +kernel

private theorem allTables (q : Code) : q ∈ tables := by
  obtain ⟨a,b,c,d⟩ := q
  simp [tables]

theorem OMA.solution : type_of% @OMA.S_oeis_a401549_c2.main := by
  refine ⟨?_,?_,?_,?_⟩
  · decide +kernel
  · intro q
    rw [symmetries, List.mem_filter, decide_eq_true_eq, and_iff_right (allTables q)]
    constructor
    · intro inj i j
      rw [distTable, distTable]
      by_cases h : i = j
      · subst j
        simp
      · have ne : act q i ≠ act q j := fun e => h (inj i j e)
        rw [if_neg ne, if_neg h]
    · intro iso i j eq
      have h := iso i j
      rw [distTable, distTable, if_pos eq] at h
      split at h
      · assumption
      · contradiction
  · decide +kernel
  · decide +kernel
