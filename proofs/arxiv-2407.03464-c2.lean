import OMAStatements.S_arxiv_2407_03464_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open OMA.S_arxiv_2407_03464_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_03464_c2.main := by
  have coeff : ∀ a : ℕ → ℝ, formal a → ∀ n, mixed a n = 1 := by
    intro a h n
    induction n with
    | zero => exact h.1
    | succ n ih => exact (sub_eq_zero.mp (h.2 n)).trans ih
  have nz : ∀ n : ℕ, ((n:ℝ)+1)^2 ≠ 0 := by
    intro n
    exact pow_ne_zero 2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
  refine ⟨?_, ?_, ?_⟩
  · intros
    unfold cubic
    ring
  · intro a
    constructor
    · intro h n
      apply (eq_div_iff (nz n)).mpr
      rw [mul_comm]
      exact coeff a h n
    · intro h
      have t : ∀ n, mixed a n = 1 := by
        intro n
        unfold mixed
        rw [h, mul_div_cancel₀ _ (nz n)]
      exact ⟨t 0, fun n => by rw [t, t, sub_self]⟩
  · intro a h x y N
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih, coeff a h n, pow_succ]
      ring
