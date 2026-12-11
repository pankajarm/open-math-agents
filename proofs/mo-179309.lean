import OMAStatements.S_mo_179309
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_179309.main := by
  refine ⟨?_, ?_⟩
  · intro n ε hε hε1
    have hn : (0 : ℝ) < n + 1 := by positivity
    refine ⟨fun i => if i = 0 then 1 - ε / 2 else ε / (2 * (n + 1)), ?_, ?_, ?_⟩
    · intro i
      dsimp only
      split_ifs
      · linarith
      · positivity
    · rw [Fin.sum_univ_succ]
      simp only [Fin.succ_ne_zero, if_false, if_true]
      simp
      field_simp
      ring
    · rw [Fin.sum_univ_succ]
      simp only [Fin.succ_ne_zero, if_false, if_true]
      simp
      field_simp
      linarith
  · intro n err ε h
    have hn : (0 : ℝ) < n + 1 := by positivity
    rw [div_le_iff₀ hn]
    calc (∑ i, err i) ≤ ∑ _i : Fin (n + 1), ε := Finset.sum_le_sum (fun i _ => h i)
      _ = ε * (n + 1) := by simp; ring
