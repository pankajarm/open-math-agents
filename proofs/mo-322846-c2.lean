import OMAStatements.S_mo_322846_c2
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Ring.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_322846_c2

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_mo_322846_c2.main := by
  intro Ω _ X Y Z E ux _ _ norm pos factor D
  have quad (f g : Ω → ℝ) (r s : ℝ) :
      0 ≤ r^2 * E (f*f) + s^2 * E (g*g) - (2*r*s) * E (f*g) := by
    have h := pos ((r^2) • (f*f) + (s^2) • (g*g) - (2*r*s) • (f*g)) (by
      intro ω
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
      linarith only [sq_nonneg (r*f ω - s*g ω)])
    simpa only [map_sub, map_add, map_smul, smul_eq_mul] using h
  constructor
  · let A : Ω → ℝ := fun ω => |D ω|
    have sq : A * A = D * D := by
      funext ω
      change |D ω| * |D ω| = D ω * D ω
      rw [← sq, sq_abs, sq]
    have h := quad A 1 1 (E A)
    simp only [sq, one_mul, mul_one, norm] at h
    change (E A)^2 ≤ E (D * D)
    linarith only [h]
  let a := E (X 0 * X 0)
  let b := E (X 1 * X 1)
  let c := E (X 2 * X 2)
  let d := E (X 0 * X 1)
  let e := E (X 0 * X 2)
  let f := E (X 1 * X 2)
  have moment : E (D * D) =
      6 * (a*b*c + 2*d*e*f - a*f^2 - b*e^2 - c*d^2) := by
    dsimp only [D, volume, a, b, c, d, e, f]
    simp only [add_mul, sub_mul, mul_add, mul_sub, map_add, map_sub, factor,
      mul_comm (X 1) (X 0), mul_comm (X 2) (X 0), mul_comm (X 2) (X 1)]
    ring
  have nn (i : Fin 3) : 0 ≤ E (X i * X i) :=
    pos _ (fun ω => mul_self_nonneg (X i ω))
  have ha : 0 ≤ a := nn 0
  have hb : 0 ≤ b := nn 1
  have hc : 0 ≤ c := nn 2
  have trace : a + b + c = 1 := by
    have u : X 0 * X 0 + X 1 * X 1 + X 2 * X 2 = 1 := by
      funext ω
      simpa only [sq, Pi.add_apply, Pi.mul_apply, Pi.one_apply] using ux ω
    simpa only [a, b, c, map_add, norm] using congrArg E u
  have cov : 0 ≤ f^2 * a + e^2 * b - 2*f*e*d := quad (X 0) (X 1) f e
  have hdet : E (D * D) ≤ 6*a*b*c := by
    linarith only [moment, cov, mul_nonneg hc (sq_nonneg d)]
  have ab : 4*a*b*c ≤ (1-c)^2*c := by
    rw [show 1-c = a+b by linarith only [trace]]
    linarith only [mul_nonneg (sq_nonneg (a-b)) hc]
  have tail : 0 ≤ (4/3-c)*(c-1/3)^2 := by
    exact mul_nonneg (by linarith only [ha, hb, trace]) (sq_nonneg _)
  linarith only [hdet, ab, tail]
