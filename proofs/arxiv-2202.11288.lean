import OMAStatements.S_arxiv_2202_11288
import Mathlib

namespace OMA.S_arxiv_2202_11288

lemma restriction_eq (n : ℕ) (i : Fin n) (p : Fin (2 * n + 1)) :
    restriction n i p =
      (if p = (⟨2 * i.val, by omega⟩ : Fin (2 * n + 1)) then (1 / 4 : ℝ) else 0)
      + (if p = (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n + 1)) then (1 / 2 : ℝ) else 0)
      + (if p = (⟨2 * i.val + 2, by omega⟩ : Fin (2 * n + 1)) then (1 / 4 : ℝ) else 0) := by
  unfold restriction
  simp only [Fin.ext_iff]
  split_ifs <;> first | omega | norm_num

end OMA.S_arxiv_2202_11288

open OMA.S_arxiv_2202_11288 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2202_11288.main := by
  intro n N a M hM i j hi hj
  unfold galerkin prolongation
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul,
    restriction_eq, add_mul, mul_add, Finset.sum_add_distrib, ite_mul, mul_ite, zero_mul,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [hM _ _ (by simp; omega) (by simp; omega), hM _ _ (by simp; omega) (by simp; omega),
    hM _ _ (by simp; omega) (by simp; omega), hM _ _ (by simp; omega) (by simp; omega),
    hM _ _ (by simp; omega) (by simp; omega), hM _ _ (by simp; omega) (by simp; omega),
    hM _ _ (by simp; omega) (by simp; omega), hM _ _ (by simp; omega) (by simp; omega),
    hM _ _ (by simp; omega) (by simp; omega)]
  push_cast
  ring_nf
