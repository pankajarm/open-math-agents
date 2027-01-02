import OMAStatements.S_arxiv_2011_02192_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2011_02192_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2011_02192_c2.main := by
  intro a b h r s v t F ha hb hh hr hs hv hdet sdet hlim E adj
  have rev : b*v^2 = a := by
    rw [← hlim, mul_assoc, ← mul_pow, sdet, one_pow, mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    unfold adj phi form
    dsimp
    linear_combination -(a*h*x.2*y.1 + b*r*x.1*y.2)*hdet
  · intro x
    unfold E adj phi
    apply Prod.ext <;> simp <;> ring
  · linear_combination a*hlim - b*rev
  · intro eq
    have bound (x y u A B : ℝ) (hx : 0 < x) (hu : 0 < u)
        (det : x*y=1) (lim : A*u^2=B) :
        A^2*u*|x-u| ≤ |A^2*x^2-B^2*y^2| := by
      have fac : A^2*x^2-B^2*y^2 = A^2*((x+u)*(1+(u*y)^2))*(x-u) := by
        rw [← lim]
        linear_combination -A^2*u^2*(x*y+1)*det
      have big : u ≤ (x+u)*(1+(u*y)^2) := by
        nlinarith [mul_nonneg (show 0 ≤ x+u by linarith) (sq_nonneg (u*y))]
      rw [fac, abs_mul]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left big (sq_nonneg A)).trans (le_abs_self _))
        (abs_nonneg _)
    have hf : |F| = t^2 * |E| := by
      rw [show F = -(t^2*E) by linarith, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg t)]
    rw [hf, mul_assoc (t^2) (a^2), mul_assoc (t^2) (b^2),
      mul_assoc (t^2), mul_assoc (t^2) (b^2*v)]
    constructor
    · exact mul_le_mul_of_nonneg_left (bound h r s a b hh hs hdet hlim) (sq_nonneg _)
    · have q := bound r h v b a hr hv (by rw [mul_comm,hdet]) rev
      rw [abs_sub_comm (b^2*r^2) (a^2*h^2)] at q
      exact mul_le_mul_of_nonneg_left q (sq_nonneg _)
