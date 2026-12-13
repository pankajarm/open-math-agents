import OMAStatements.S_mo_93135
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_93135.main := by
  intro V _ _ _ Γ A _ _ d hd hreg _
  have hA := A.sum_degrees_eq_twice_card_edges
  have hG := Γ.sum_degrees_eq_twice_card_edges
  simp only [hreg, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hG
  have hAR : (∑ v : V, (A.degree v : ℝ)) = 2 * (A.edgeFinset.card : ℝ) := by
    exact_mod_cast hA
  have hGR : (Fintype.card V : ℝ) * d = 2 * (Γ.edgeFinset.card : ℝ) := by
    exact_mod_cast hG
  have hV : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hE : (0 : ℝ) < Γ.edgeFinset.card := by nlinarith
  simp only [hreg]
  rw [← Finset.sum_div, hAR]
  field_simp
  nlinarith [hGR]
