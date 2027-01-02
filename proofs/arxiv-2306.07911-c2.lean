import OMAStatements.S_arxiv_2306_07911_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2306_07911_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_07911_c2.main := by
  intro k m w p mk hw hp one total M C B
  have eq (r : Nat) :
      (∑ j ∈ Finset.range (r+1), w j * p^j) = p^r * C r + B r := by
    induction r with
    | zero => simp [C,B]
    | succ r ih =>
      have ca : C (r+1) = C r + w (r+1) := Finset.sum_range_succ _ _
      have ba : B (r+1) = B r + (1-p)*(C r * p^r) := by
        unfold B
        rw [Finset.sum_range_succ,mul_add]
      rw [Finset.sum_range_succ,ih,ca,ba,pow_succ]
      ring
  have mz : M = p^k + B k := by
    have ck : C k = 1 := total
    exact (eq k).trans (by rw [ck,mul_one])
  have diff (i : Nat) : B (i+1) = B i + (1-p)*(C i * p^i) := by
    unfold B
    rw [Finset.sum_range_succ,mul_add]
  have up : ∀ i, m ≤ i → i ≤ k → B m ≤ B i ∧ B i + p^i ≤ B m + p^m := by
    intro i hi
    induction i,hi using Nat.le_induction with
    | base => intro _;exact ⟨le_rfl,le_rfl⟩
    | succ i hi ih =>
      intro ik
      have ci : C i ≤ 1 := by
        rw [← total]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (by omega)) (fun j _ _ => hw j)
      have cz : 0 ≤ C i := Finset.sum_nonneg (fun j _ => hw j)
      have v := ih (by omega)
      have nn := mul_nonneg (sub_nonneg.mpr one) (pow_nonneg hp i)
      rw [diff,pow_succ]
      constructor
      · linarith [v.1,mul_nonneg nn cz]
      · linarith [v.2,mul_le_mul_of_nonneg_left ci nn]
  have t := up k mk le_rfl
  exact ⟨mz,by linarith [t.1,pow_nonneg hp k],by linarith [t.2]⟩
