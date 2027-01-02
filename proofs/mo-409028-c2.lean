import OMAStatements.S_mo_409028_c2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_409028_c2 Real Finset

private lemma crossCircle (a b : ℝ) :
    edge (point a) (point b) = sin (b - a) / 8 := by
  simp only [edge, point, sin_sub]
  ring

private lemma chordCircle (a x : ℝ) :
    sqDist (point a) (point (a + 2*x)) = sin x ^ 2 := by
  have h := cos_sub (a + 2*x) a
  rw [add_sub_cancel_left, cos_two_mul'] at h
  simp only [sqDist, point]
  linarith only [h, sin_sq_add_cos_sq a, sin_sq_add_cos_sq (a + 2*x), sin_sq_add_cos_sq x]

private lemma twoEdges (a x t : ℝ) :
    4 * (edge (point a) (point (a+t)) + edge (point (a+t)) (point (a + 2*x))) =
      sin (2*x) / 2 * cos t + sin x ^ 2 * sin t := by
  rw [crossCircle, crossCircle, add_sub_cancel_left, add_sub_add_left_eq_sub,
    sin_sub, cos_two_mul']
  linarith only [congrArg (fun z : ℝ => z * sin t) (sin_sq_add_cos_sq x)]

theorem OMA.solution : type_of% @OMA.S_mo_409028_c2.main := by
  intro N θ hp hπ
  have key (t : ℝ) : 4 * area θ t = f₃ θ * cos t + f₂ θ * sin t := by
    rw [area, mul_sum, f₃, f₂, sum_mul, sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => twoEdges _ _ _
  refine ⟨?_, by simpa using key 0, key, ?_, ?_⟩
  · exact sum_congr rfl fun i _ => chordCircle _ _
  · have eq : area θ = fun t => (f₃ θ * cos t + f₂ θ * sin t) / 4 := by
      funext t
      linarith only [key t]
    rw [eq]
    have d := (((hasDerivAt_cos 0).const_mul (f₃ θ)).add
      ((hasDerivAt_sin 0).const_mul (f₂ θ))).div_const 4
    simp only [sin_zero, cos_zero, neg_zero, mul_zero, zero_add, mul_one] at d
    exact d.hasDerivWithinAt
  · intro m hm
    rw [← hπ, sum_mul]
    refine sum_le_sum fun i _ => ?_
    have h : |sin (θ i)| ≤ |θ i| := abs_sin_le_abs
    rw [abs_of_pos (hp i)] at h
    rw [← sq_abs, sq]
    exact mul_le_mul h (h.trans (hm i)) (abs_nonneg _) (hp i).le
