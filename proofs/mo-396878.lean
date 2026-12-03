import OMAStatements.S_mo_396878
import Mathlib

open OMA.S_mo_396878 in
theorem OMA.solution : type_of% @OMA.S_mo_396878.main := by
  refine ⟨fun x y => ?_, fun a b c d => ?_⟩
  · ext <;> simp [qmul] <;> ring
  · constructor
    · intro h
      have h1 := congrArg QuaternionAlgebra.re h
      have h2 := congrArg QuaternionAlgebra.imI h
      have h3 := congrArg QuaternionAlgebra.imJ h
      have h4 := congrArg QuaternionAlgebra.imK h
      simp [examplePoly, qmul, cplx, qi, qj, qk] at h1 h2 h3 h4
      change -c - (c * a + -(d * b)) + -a + 0 = (0:ℝ) at h1
      change d - (c * b + d * a) + -b + 0 = (0:ℝ) at h2
      change (0:ℝ) - 0 + 0 + b = (0:ℝ) at h3
      change (0:ℝ) - 0 + 0 + a = (0:ℝ) at h4
      have hb : b = 0 := by linarith
      have ha : a = 0 := by linarith
      subst ha hb
      refine ⟨rfl, rfl, by linarith, by linarith⟩
    · rintro ⟨rfl, rfl, rfl, rfl⟩
      ext <;> simp [examplePoly, qmul, cplx, qi, qj, qk] <;>
        exact (by norm_num : (0:ℝ) - 0 + 0 + 0 = 0)

