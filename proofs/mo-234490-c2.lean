import OMAStatements.S_mo_234490_c2
import Mathlib

namespace W2e234490

theorem hderiv (H : ℝ → ℝ) (A θ v : ℝ) (hv : 0 < v) (hH : DifferentiableAt ℝ H v) :
    deriv (fun x : ℝ => A * x ^ θ * H x) v
      = A * (θ * v ^ (θ - 1)) * H v + A * v ^ θ * deriv H v := by
  have h1 := ((Real.hasDerivAt_rpow_const (p := θ) (Or.inl hv.ne')).const_mul A).mul hH.hasDerivAt
  exact h1.deriv

end W2e234490

open W2e234490 in
theorem OMA.solution : type_of% @OMA.S_mo_234490_c2.main := by
  refine ⟨?_, ?_⟩
  · intro H θ v I hv hH0 hHd
    have hP : 0 < v ^ θ := Real.rpow_pos_of_pos hv θ
    have hQ : v ^ (θ - 1) * v = v ^ θ := by
      rw [Real.rpow_sub_one hv.ne']; field_simp
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro ⟨A, e1, e2⟩
      rw [hderiv H A θ v hv hHd] at e2
      refine ⟨?_, ?_⟩
      · intro hvI
        have e0 : A * v ^ θ * H v = 0 := by rw [e1, hvI, sub_self]
        have hA : A = 0 := by
          rcases mul_eq_zero.mp e0 with h | h
          · rcases mul_eq_zero.mp h with h | h
            · exact h
            · exact absurd h hP.ne'
          · exact absurd h hH0
        rw [hA] at e2
        simp at e2
      · linear_combination (v * H v) * e2 - (θ * H v + v * deriv H v) * e1 - (A * θ * H v ^ 2) * hQ
    · rintro ⟨hvI, e⟩
      refine ⟨(v - I) / (v ^ θ * H v), ?_, ?_⟩
      · field_simp
      · rw [hderiv H _ θ v hv hHd, Real.rpow_sub_one hv.ne']
        field_simp
        linear_combination e
    · intro A e1
      rw [eq_div_iff (mul_ne_zero hP.ne' hH0), ← e1]
      ring
  · refine ⟨fun _ => 1, 1, 1, 1, 0, one_pos, by simp, ?_, by simp⟩
    simp
