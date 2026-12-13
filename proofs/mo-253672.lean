import OMAStatements.S_mo_253672
import Mathlib
-- Credit: @pankajarm

open scoped ArithmeticFunction.Moebius

theorem OMA.solution : type_of% @OMA.S_mo_253672.main := by
  refine ⟨fun n => ?_, fun m n h => ?_, fun f g hfg n hn => ?_⟩
  · have := congrArg (fun F => F n) ArithmeticFunction.moebius_mul_coe_zeta
    simpa only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] using this
  · exact ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h
  · have := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (f := f) (g := g)).1
      (fun n hn => hfg n hn) n hn
    rw [← this]
    simp only [Int.cast_id]
    rw [Nat.sum_divisorsAntidiagonal (fun a b => μ a * g b)]
