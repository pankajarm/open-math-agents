import OMAStatements.S_mo_339089_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open OMA.S_mo_339089_c2

namespace LogRadial

private lemma step (s t u v : ℝ) (hs : 0 < s) (hst : s < t) :
    (u^2 / s - u^2 / t) + (2 * v^2) / t ≤
      (2 * u^2) / s + 4 * ((v-u)^2 / (t-s)) := by
  have ht := hs.trans hst
  have hd := sub_pos.mpr hst
  let M := s * t * (t-s)
  have hs' (z : ℝ) : M * (z/s) = t * (t-s) * z := by
    unfold M
    rw [mul_assoc s t, mul_comm s, mul_assoc, mul_div_cancel₀ _ hs.ne']
  have ht' (z : ℝ) : M * (z/t) = s * (t-s) * z := by
    unfold M
    rw [mul_right_comm s t, mul_assoc, mul_div_cancel₀ _ ht.ne']
  have hd' (z : ℝ) : M * (z/(t-s)) = s * t * z := by
    unfold M
    rw [mul_assoc, mul_div_cancel₀ _ hd.ne']
  have hp : 0 < M := mul_pos (mul_pos hs ht) hd
  apply le_of_mul_le_mul_left _ hp
  rw [mul_add, mul_sub, hs', ht', ht', mul_add M, hs', mul_left_comm M 4, hd']
  have hsq := sq_nonneg ((t-s)*u - 2*s*(v-u))
  have hrem := mul_nonneg (mul_nonneg hs.le hd.le) (sq_nonneg (v-u))
  linarith

private lemma pos {t : ℕ → ℝ} (ht : Grid t) (n : ℕ) : 0 < t n := by
  induction n with
  | zero => rw [ht.1]; exact zero_lt_one
  | succ n ih => exact ih.trans (ht.2 n)

private lemma bound (u : ℝ → ℝ) (t : ℕ → ℝ) (ht : Grid t) (n : ℕ) :
    mass u t n + (2 * (u (t n))^2) / t n ≤
      2 * (u 1)^2 + 4 * energy u t n := by
  induction n with
  | zero => simp [mass, energy, ht.1]
  | succ n ih =>
    rw [mass, energy]
    linarith [step (t n) (t (n+1)) (u (t n)) (u (t (n+1))) (pos ht n) (ht.2 n)]

end LogRadial

open LogRadial

theorem OMA.solution : type_of% @OMA.S_mo_339089_c2.main := by
  intro u
  refine ⟨bound u, ?_⟩
  intro E I hE hI
  by_contra! bad
  obtain ⟨t, n, ht, near⟩ := hI _ (sub_pos.mpr bad)
  have hterm := div_nonneg (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num)
    (sq_nonneg (u (t n)))) (pos ht n).le
  linarith [bound u t ht n, (abs_lt.mp near).1, hE t ht n]
