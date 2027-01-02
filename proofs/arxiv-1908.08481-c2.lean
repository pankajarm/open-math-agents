import OMAStatements.S_arxiv_1908_08481_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_arxiv_1908_08481_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1908_08481_c2.main := by
  intro X Y c hc many stop
  obtain ⟨r, hr, slow⟩ := stop c hc
  obtain ⟨h, hh, small, u, v, s, t, a, b, w, hu, hv, hs, ht,
    hx, hy, _, fast, lower⟩ := many r hr
  have cross (x y p q : ℝ) (hp : |p| ≤ 1) (hq : |q| ≤ 1) :
      |x*p - y*q| ≤ |x| + |y| := by
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_mul]
    exact add_le_add (by simpa using mul_le_mul_of_nonneg_left hp (abs_nonneg x))
      (by simpa using mul_le_mul_of_nonneg_left hq (abs_nonneg y))
  have left : |a| * |u*t - v*s| ≤ |X h| + |Y h| := by
    rw [← abs_mul, show a*(u*t - v*s) = X h*t - Y h*s by rw [hx, hy]; ring]
    exact cross _ _ _ _ ht hs
  have right : |b| * |u*t - v*s| ≤ |X h| + |Y h| := by
    rw [← abs_mul, show b*(u*t - v*s) = Y h*u - X h*v by rw [hx, hy]; ring]
    exact (cross _ _ _ _ hu hv).trans (le_of_eq (add_comm _ _))
  have bound := mul_le_mul_of_nonneg_right fast (abs_nonneg (u*t - v*s))
  have low := mul_le_mul_of_nonneg_right lower hh.le
  linarith [slow h hh small]
