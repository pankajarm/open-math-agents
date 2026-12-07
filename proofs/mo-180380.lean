import OMAStatements.S_mo_180380
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_180380.main := by
  intro a T o
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ε t
    have h1 : HasDerivAt (fun s : ℝ => a*s + ε*(T*s^2/2 - s^3/3)) (a + ε*t*(T-t)) t := by
      have h0 : HasDerivAt (fun s : ℝ => a*s + ε*(T*s^2/2 - s^3/3))
          (a * 1 + ε * (T * ((2:ℕ) * t ^ (2 - 1)) / 2 - (3:ℕ) * t ^ (3 - 1) / 3)) t :=
        ((hasDerivAt_id t).const_mul a).add
          ((((hasDerivAt_pow 2 t).const_mul T).div_const 2).sub
            ((hasDerivAt_pow 3 t).div_const 3) |>.const_mul ε)
      exact h0.congr_deriv (by push_cast; ring)
    exact (h1.exp).congr_deriv (by ring)
  · intro ε; simp
  · constructor <;> ring
  · have h1 : HasDerivAt (fun ε : ℝ => a*T + ε*(T*T^2/2 - T^3/3)) (1 * (T*T^2/2 - T^3/3)) 0 :=
      ((hasDerivAt_id (0:ℝ)).mul_const (T*T^2/2 - T^3/3)).const_add (a*T)
    exact ((h1.exp).const_mul o).congr_deriv (by simp; ring)
