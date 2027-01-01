import OMAStatements.S_arxiv_2111_02285_c2
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_02285_c2.main := by
  intro N lam a hpos hinj hzero
  set P : ℝ[X] := ∑ n, C (a n * lam n) * ∏ j ∈ Finset.univ.erase n, (X + C (lam j)) with hP
  have hevalP : ∀ s : ℝ, P.eval s = ∑ n, a n * lam n * ∏ j ∈ Finset.univ.erase n, (s + lam j) := by
    intro s; simp [hP, eval_finsetSum, eval_prod]
  have hroot : ∀ s : ℝ, 0 < s → P.eval s = 0 := by
    intro s hs
    rw [hevalP]
    have h := hzero s hs
    have : ∑ n, a n * (lam n / (s + lam n)) * ∏ j, (s + lam j) = 0 := by
      rw [← Finset.sum_mul, h, zero_mul]
    rw [← this]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ n)]
    have : s + lam n ≠ 0 := by linarith [hpos n]
    field_simp
  have hP0 : P = 0 := by
    apply eq_zero_of_infinite_isRoot
    apply Set.Infinite.mono (s := Set.Ioi 0)
    · intro s hs; exact hroot s hs
    · exact Set.Ioi_infinite 0
  intro m
  have hm := congrArg (Polynomial.eval (-lam m)) hP0
  rw [hevalP, eval_zero, Finset.sum_eq_single m] at hm
  · have hprod : ∏ j ∈ Finset.univ.erase m, (-lam m + lam j) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro j hj h
      have : lam j = lam m := by linarith
      exact (Finset.ne_of_mem_erase hj) (hinj this)
    have hl := (hpos m).ne'
    rcases mul_eq_zero.mp hm with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact h
      · exact absurd h hl
    · exact absurd h hprod
  · intro n _ hnm
    apply mul_eq_zero_of_right
    apply Finset.prod_eq_zero (i := m) (Finset.mem_erase.mpr ⟨Ne.symm hnm, Finset.mem_univ m⟩)
    ring
  · intro h; exact absurd (Finset.mem_univ m) h
