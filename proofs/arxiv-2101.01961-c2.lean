import OMAStatements.S_arxiv_2101_01961_c2
import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith

open OMA.S_arxiv_2101_01961_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_01961_c2.main := by
  intro M degree f q a D w higher hd ha hw big eq
  have lower : ∀ n, |a| < q n → q n ≤ D * |degree (f n)| := by
    intro n hn
    have pos : 0 < q n := lt_of_le_of_lt (abs_nonneg _) hn
    have ne : a + q n * higher n ≠ 0 := by
      intro h
      have e : a = -(q n * higher n) := by linarith
      have nz : higher n ≠ 0 := by
        intro ht
        rw [ht, mul_zero, neg_zero] at e
        exact ha e
      have hh : 1 ≤ |higher n| := by
        have t := abs_pos.mpr nz
        omega
      rw [e, abs_neg, abs_mul, abs_of_pos pos] at hn
      nlinarith
    have hp : 1 ≤ |a + q n * higher n| := by
      have t := abs_pos.mpr ne
      omega
    have power : q n ≤ q n ^ w := by
      cases w with
      | zero => omega
      | succ k =>
        rw [pow_succ]
        have t : 0 < q n ^ k := pow_pos pos k
        have t' : 1 ≤ q n ^ k := by omega
        nlinarith
    rw [← abs_of_pos hd, ← abs_mul, eq n, abs_mul, abs_of_pos (pow_pos pos w)]
    exact power.trans (le_mul_of_one_le_right (pow_pos pos w).le hp)
  refine ⟨lower, ?_⟩
  intro B
  obtain ⟨n, hn⟩ := big (max |a| (D*B))
  obtain ⟨x,y⟩ := max_lt_iff.mp hn
  exact ⟨f n, lt_of_mul_lt_mul_left (y.trans_le (lower n x)) hd.le⟩
