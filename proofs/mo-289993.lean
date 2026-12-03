import OMAStatements.S_mo_289993
import Mathlib

theorem OMA.W267.d1 (a x : ℝ) :
    HasDerivAt (fun z : ℝ => z^2-a*z^3) (2*x - 3*a*x^2) x := by
  have h := (hasDerivAt_pow 2 x).sub ((hasDerivAt_pow 3 x).const_mul a)
  have e : (fun z : ℝ => z^2-a*z^3) = ((fun x => x ^ 2) - fun y => a * y ^ 3) := by
    funext z; simp
  rw [e]; refine h.congr_deriv ?_; norm_num; ring

theorem OMA.W267.d2 (a x : ℝ) :
    HasDerivAt (fun z : ℝ => 2*z-3*a*z^2) (2 - 6*a*x) x := by
  have h := ((hasDerivAt_id x).const_mul 2).sub ((hasDerivAt_pow 2 x).const_mul (3*a))
  have e : (fun z : ℝ => 2*z-3*a*z^2) = ((fun y => 2 * id y) - fun y => 3 * a * y ^ 2) := by
    funext z; simp
  rw [e]; refine h.congr_deriv ?_; norm_num; ring

theorem OMA.solution : type_of% @OMA.S_mo_289993.main := by
  intro ε hε
  refine ⟨2 / (3 * (ε / 2)), ε / 2, by linarith, by linarith, ?_, ?_, ?_⟩
  · convert OMA.W267.d1 (2 / (3 * (ε / 2))) 0 using 1; ring
  · convert OMA.W267.d1 (2 / (3 * (ε / 2))) (ε / 2) using 1; field_simp; ring
  · convert OMA.W267.d2 (2 / (3 * (ε / 2))) 0 using 1; ring
