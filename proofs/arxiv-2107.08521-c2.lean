import OMAStatements.S_arxiv_2107_08521_c2
import Mathlib

namespace W01Z

open OMA.S_arxiv_2107_08521_c2

lemma orth (v : ℝ → Fin 3 → ℝ) (t : ℝ) (hv : ∀ s, dot (v s) (v s) = 1)
    (hd : DifferentiableAt ℝ v t) : dot (v t) (deriv v t) = 0 := by
  have hD : HasDerivAt v (deriv v t) t := hd.hasDerivAt
  have hc : ∀ i, HasDerivAt (fun s => v s i) (deriv v t i) t := hasDerivAt_pi.mp hD
  have hsum : HasDerivAt (fun s => ∑ i : Fin 3, v s i * v s i)
      (∑ i : Fin 3, (deriv v t i * v t i + v t i * deriv v t i)) t :=
    HasDerivAt.fun_sum (fun i _ => (hc i).mul (hc i))
  have hconst : (fun s => ∑ i : Fin 3, v s i * v s i) = fun _ => (1 : ℝ) := by
    funext s; have := hv s; simpa [dot, dotProduct] using this
  rw [hconst] at hsum
  have h0 := hsum.unique (hasDerivAt_const t (1 : ℝ))
  simp only [dot, dotProduct, Fin.sum_univ_three] at h0 ⊢
  linarith

end W01Z

open OMA.S_arxiv_2107_08521_c2 W01Z in
theorem OMA.solution : type_of% @OMA.S_arxiv_2107_08521_c2.main := by
  intro u x y hu hy
  have hb := orth (fun s => u x s) y (fun s => hu x s) hy
  have hn := hu x y
  set a := deriv (fun s => u s y) x
  set b := deriv (fun s => u x s) y
  set w := u x y
  simp only [dot, dotProduct, Fin.sum_univ_three, cross_apply, Pi.add_apply, Pi.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at hb hn ⊢
  have e1 : a 0 * a 0 + a 1 * a 1 + a 2 * a 2 + (b 0 * b 0 + b 1 * b 1 + b 2 * b 2) -
      2 * (w 0 * (a 1 * b 2 - a 2 * b 1) + w 1 * (a 2 * b 0 - a 0 * b 2) + w 2 * (a 0 * b 1 - a 1 * b 0)) =
      (a 0 + (w 1 * b 2 - w 2 * b 1)) * (a 0 + (w 1 * b 2 - w 2 * b 1)) +
        (a 1 + (w 2 * b 0 - w 0 * b 2)) * (a 1 + (w 2 * b 0 - w 0 * b 2)) +
        (a 2 + (w 0 * b 1 - w 1 * b 0)) * (a 2 + (w 0 * b 1 - w 1 * b 0)) := by
    linear_combination (w 0 * b 0 + w 1 * b 1 + w 2 * b 2) * hb - (b 0 * b 0 + b 1 * b 1 + b 2 * b 2) * hn
  have e2 : a 0 * a 0 + a 1 * a 1 + a 2 * a 2 + (b 0 * b 0 + b 1 * b 1 + b 2 * b 2) +
      2 * (w 0 * (a 1 * b 2 - a 2 * b 1) + w 1 * (a 2 * b 0 - a 0 * b 2) + w 2 * (a 0 * b 1 - a 1 * b 0)) =
      (a 0 - (w 1 * b 2 - w 2 * b 1)) * (a 0 - (w 1 * b 2 - w 2 * b 1)) +
        (a 1 - (w 2 * b 0 - w 0 * b 2)) * (a 1 - (w 2 * b 0 - w 0 * b 2)) +
        (a 2 - (w 0 * b 1 - w 1 * b 0)) * (a 2 - (w 0 * b 1 - w 1 * b 0)) := by
    linear_combination (w 0 * b 0 + w 1 * b 1 + w 2 * b 2) * hb - (b 0 * b 0 + b 1 * b 1 + b 2 * b 2) * hn
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (w 0 * b 0 + w 1 * b 1 + w 2 * b 2) * hb - (b 0 * b 0 + b 1 * b 1 + b 2 * b 2) * hn
  · linear_combination (w 0 * b 0 + w 1 * b 1 + w 2 * b 2) * hb - (b 0 * b 0 + b 1 * b 1 + b 2 * b 2) * hn
  · have s1 : (0:ℝ) ≤ (a 0 + (w 1 * b 2 - w 2 * b 1)) * (a 0 + (w 1 * b 2 - w 2 * b 1)) +
        (a 1 + (w 2 * b 0 - w 0 * b 2)) * (a 1 + (w 2 * b 0 - w 0 * b 2)) +
        (a 2 + (w 0 * b 1 - w 1 * b 0)) * (a 2 + (w 0 * b 1 - w 1 * b 0)) := by nlinarith [mul_self_nonneg (a 0 + (w 1 * b 2 - w 2 * b 1)), mul_self_nonneg (a 1 + (w 2 * b 0 - w 0 * b 2)), mul_self_nonneg (a 2 + (w 0 * b 1 - w 1 * b 0)), mul_self_nonneg (a 0 - (w 1 * b 2 - w 2 * b 1)), mul_self_nonneg (a 1 - (w 2 * b 0 - w 0 * b 2)), mul_self_nonneg (a 2 - (w 0 * b 1 - w 1 * b 0))]
    have s2 : (0:ℝ) ≤ (a 0 - (w 1 * b 2 - w 2 * b 1)) * (a 0 - (w 1 * b 2 - w 2 * b 1)) +
        (a 1 - (w 2 * b 0 - w 0 * b 2)) * (a 1 - (w 2 * b 0 - w 0 * b 2)) +
        (a 2 - (w 0 * b 1 - w 1 * b 0)) * (a 2 - (w 0 * b 1 - w 1 * b 0)) := by nlinarith [mul_self_nonneg (a 0 + (w 1 * b 2 - w 2 * b 1)), mul_self_nonneg (a 1 + (w 2 * b 0 - w 0 * b 2)), mul_self_nonneg (a 2 + (w 0 * b 1 - w 1 * b 0)), mul_self_nonneg (a 0 - (w 1 * b 2 - w 2 * b 1)), mul_self_nonneg (a 1 - (w 2 * b 0 - w 0 * b 2)), mul_self_nonneg (a 2 - (w 0 * b 1 - w 1 * b 0))]
    rw [← e1] at s1
    rw [← e2] at s2
    have : |w 0 * (a 1 * b 2 - a 2 * b 1) + w 1 * (a 2 * b 0 - a 0 * b 2) + w 2 * (a 0 * b 1 - a 1 * b 0)|
        ≤ (a 0 * a 0 + a 1 * a 1 + a 2 * a 2 + (b 0 * b 0 + b 1 * b 1 + b 2 * b 2)) / 2 := by
      rw [abs_le]; constructor <;> linarith
    linarith
