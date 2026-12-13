import OMAStatements.S_mo_452467
import Mathlib

-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_452467.main := by
  intro a b μ hab u u' u'' hu hu' hc'' ha hb hode
  have hu'' : ∀ x, u'' x = x ^ 2 * u x - μ * u x := by intro x; linarith [hode x]
  have hcu : Continuous u := continuous_iff_continuousAt.2 fun x => (hu x).continuousAt
  have hcu' : Continuous u' := continuous_iff_continuousAt.2 fun x => (hu' x).continuousAt
  have ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := a) (b := b)
    (fun x _ => hu x) (fun x _ => hu' x) (hcu'.intervalIntegrable _ _) (hc''.intervalIntegrable _ _)
  rw [ha, hb] at ibp
  have e1 : (∫ x in a..b, u x * u'' x) =
      (∫ x in a..b, x ^ 2 * (u x) ^ 2) - μ * ∫ x in a..b, (u x) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub]
    · refine intervalIntegral.integral_congr fun x _ => ?_
      rw [hu'']; ring
    · exact ((continuous_pow 2).mul (hcu.pow 2)).intervalIntegrable _ _
    · exact (continuous_const.mul (hcu.pow 2)).intervalIntegrable _ _
  have e2 : (∫ x in a..b, u' x * u' x) = ∫ x in a..b, (u' x) ^ 2 := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    ring
  have e3 : (∫ x in a..b, (u' x) ^ 2) + (∫ x in a..b, x ^ 2 * (u x) ^ 2) =
      μ * ∫ x in a..b, (u x) ^ 2 := by
    rw [e1, e2] at ibp
    linarith
  refine ⟨e3, ?_⟩
  have hnn : 0 ≤ ∫ x in a..b, x ^ 2 * (u x) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun x _ => by positivity
  linarith
