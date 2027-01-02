import OMAStatements.S_arxiv_2003_06676_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

open OMA.S_arxiv_2003_06676_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_06676_c2.main := by
  intro a b norm P W X Y
  have back (t) : analyze a b (synth a b t) = t := by
    funext c
    dsimp [analyze, synth]
    linear_combination t c * norm
  refine ⟨back, ?_, ?_, ?_⟩
  · intro u
    dsimp only [P]
    rw [back]
  · intro z
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [P, W]
      rw [back]
    · funext c
      by_cases h : c = z
      · subst c
        apply Prod.ext
        · simp [P, W, X, posX, synth, analyze]
          linear_combination (a * (z.1 : ℝ)) * norm
        · simp [P, W, X, posX, synth, analyze]
          linear_combination (b * (z.1 : ℝ)) * norm
      · simp [P, W, posX, synth, analyze, h]
    · funext c
      by_cases h : c = z
      · subst c
        apply Prod.ext
        · simp [P, W, Y, posY, synth, analyze]
          linear_combination (a * (z.2 : ℝ)) * norm
        · simp [P, W, Y, posY, synth, analyze]
          linear_combination (b * (z.2 : ℝ)) * norm
      · simp [P, W, posY, synth, analyze, h]
  · intro z w h
    have gap (i j : ℤ) (hne : i ≠ j) : 1 ≤ |(i : ℝ) - j| := by
      rcases lt_or_gt_of_ne hne with hi | hi
      · have hh : (1 : ℝ) ≤ (j : ℝ) - i := by exact_mod_cast (show 1 ≤ j-i by omega)
        linarith only [hh, neg_le_abs ((i : ℝ) - j)]
      · have hh : (1 : ℝ) ≤ (i : ℝ) - j := by exact_mod_cast (show 1 ≤ i-j by omega)
        exact hh.trans (le_abs_self _)
    by_cases hx : z.1 = w.1
    · right
      exact gap _ _ (fun hy => h (Prod.ext hx hy))
    · left
      dsimp [X]
      rw [add_sub_add_right_eq_sub]
      exact gap _ _ hx
