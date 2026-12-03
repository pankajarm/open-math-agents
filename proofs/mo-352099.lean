import OMAStatements.S_mo_352099
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_352099.main := by
  intro n r C
  refine ⟨fun i => by positivity, ?_, fun i j => by simp⟩
  intro i j h
  have hi : ((r i, (0:ℝ)) : ℝ × ℝ) ∈ C i := by simp [C]
  rw [h] at hi
  simp only [C, Set.mem_ofPred_eq] at hi
  have h1 : r i = r j := by
    have : (0:ℝ) < r i := by positivity
    have : (0:ℝ) < r j := by positivity
    nlinarith
  simp only [r] at h1
  exact Fin.ext (by exact_mod_cast (by linarith : (i.val:ℝ) = j.val))
