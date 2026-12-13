import OMAStatements.S_mo_135526
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_135526 in
theorem OMA.hermite_step (n : ℕ) (x : ℝ) :
    hermitePoly (n + 2) x =
      2 * x * hermitePoly (n + 1) x - 2 * ((n + 1 : ℕ) : ℝ) * hermitePoly n x := by
  rw [hermitePoly]

theorem OMA.cd_alg (n : ℕ) (x y a b c d e f S : ℝ)
    (hS : (x - y) * S = (c * b - a * d) / ((2 : ℝ) ^ (n + 1) * (n.factorial : ℝ)))
    (he : e = 2 * x * c - 2 * ((n + 1 : ℕ) : ℝ) * a)
    (hf : f = 2 * y * d - 2 * ((n + 1 : ℕ) : ℝ) * b) :
    (x - y) * (S + c * d / ((2 : ℝ) ^ (n + 1) * ((n + 1).factorial : ℝ))) =
      (e * d - c * f) / ((2 : ℝ) ^ (n + 1 + 1) * ((n + 1).factorial : ℝ)) := by
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  rw [mul_add, hS, he, hf, Nat.factorial_succ]
  push_cast
  field_simp
  ring

open OMA.S_mo_135526 in
theorem OMA.solution : type_of% @OMA.S_mo_135526.main := by
  intro n x y
  induction n with
  | zero =>
    simp [hermitePoly]
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact OMA.cd_alg n x y _ _ _ _ _ _ _ ih (OMA.hermite_step n x) (OMA.hermite_step n y)
