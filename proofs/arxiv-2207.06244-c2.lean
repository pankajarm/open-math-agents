import OMAStatements.S_arxiv_2207_06244_c2
import Mathlib.Init

open OMA.S_arxiv_2207_06244_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_06244_c2.main := by
  rintro face ⟨adj, maxTwo⟩
  have conflict (i j : Axis) (ij : i ≠ j) : strong face i j := by
    have third : ∀ u v : Fin 3, ∃ k : Fin 3, u ≠ k ∧ v ≠ k := by decide
    obtain ⟨k, hi, hj⟩ := third i j
    refine ⟨ij, k, fun _ _ => ⟨hi, hj⟩, ?_⟩
    intro h
    have h0 := adj k (i,false) (j,false) hi hj ij
    have h1 := adj k (i,false) (j,true) hi hj ij
    rcases maxTwo _ _ _ _ _ h0 h1 h with eq | eq | eq
    · exact Bool.false_ne_true (congrArg Prod.snd eq)
    · exact ij (congrArg Prod.fst eq.symm)
    · exact ij (congrArg Prod.fst eq.symm)
  refine ⟨conflict, ?_⟩
  intro side
  by_cases h : side 0 = side 1
  · exact ⟨0, 1, conflict 0 1 (by decide), h⟩
  by_cases g : side 0 = side 2
  · exact ⟨0, 2, conflict 0 2 (by decide), g⟩
  refine ⟨1, 2, conflict 1 2 (by decide), ?_⟩
  cases a : side 0 <;> cases b : side 1 <;> cases c : side 2 <;>
    simp_all only [Bool.false_eq_true, Bool.true_eq_false, not_true_eq_false]
