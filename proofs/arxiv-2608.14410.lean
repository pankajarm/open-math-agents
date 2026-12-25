import OMAStatements.S_arxiv_2608_14410
import Mathlib
namespace OMA_H_O
open OMA.S_arxiv_2608_14410
lemma succ {n : ℕ} (k : Fin n) (f : Fin n → ℝ) :
    rodSum (k.val + 1) f = rodSum k.val f + 2 * f k := by
  have h : (2 * f k) = ∑ i, if i = k then 2 * f i else 0 := by simp
  unfold rodSum
  rw [h, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h1 : i = k
  · subst h1
    simp
    ring
  · have h2 : i.val ≠ k.val := fun h => h1 (Fin.ext h)
    by_cases h3 : i.val < k.val
    · have h4 : i.val < k.val + 1 := by omega
      rw [if_pos h4, if_pos h3, if_neg h1, add_zero]
    · have h4 : ¬ i.val < k.val + 1 := by omega
      rw [if_neg h4, if_neg h3, if_neg h1, add_zero]
lemma lin {n : ℕ} (k : ℕ) (c : ℝ) (α z : Fin n → ℝ) :
    rodSum k (fun i => α i * (c - z i)) = c * rodSum k α - rodSum k (fun i => α i * z i) := by
  unfold rodSum
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> ring
end OMA_H_O
theorem OMA.solution : type_of% @OMA.S_arxiv_2608_14410.main := by
  intro n α z β k₁ k₂ k v w
  simp only [v, w, OMA.S_arxiv_2608_14410.rodDirection, Matrix.det_fin_two_of,
    OMA_H_O.succ, OMA_H_O.lin]
  ring
