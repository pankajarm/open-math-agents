import OMAStatements.S_mo_154163
import Mathlib
-- Credit: @pankajarm

open scoped RealInnerProductSpace
open MeasureTheory

namespace OMA.X154163

theorem energy {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      (A : H →L[ℝ] H) (v f : ℝ → H) (T : ℝ)
      (hsym : ∀ x y : H, ⟪A x, y⟫ = ⟪x, A y⟫)
      (hv : Differentiable ℝ v) (hdv : Continuous (deriv v)) (h0 : v 0 = 0)
      (heq : ∀ t : ℝ, deriv v t = A (v t) + f t) :
      (∫ t in (0 : ℝ)..T, ‖deriv v t‖ ^ 2) +
        (∫ t in (0 : ℝ)..T, ‖A (v t)‖ ^ 2) +
        ⟪-A (v T), v T⟫ =
        ∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2 := by
  have hvc : Continuous v := hv.continuous
  have hAv : Continuous (fun t => A (v t)) := A.continuous.comp hvc
  have hf : ∀ t, f t = deriv v t - A (v t) := fun t => by rw [heq t]; abel
  have hpt : ∀ t, ‖f t‖ ^ 2 = ‖deriv v t‖ ^ 2 + ‖A (v t)‖ ^ 2 - 2 * ⟪deriv v t, A (v t)⟫ := by
    intro t; rw [hf t, norm_sub_sq_real]; ring
  have hderiv : ∀ t, HasDerivAt (fun s => ⟪A (v s), v s⟫) (2 * ⟪deriv v t, A (v t)⟫) t := by
    intro t
    have h1 : HasDerivAt v (deriv v t) t := (hv t).hasDerivAt
    have h2 : HasDerivAt (fun s => A (v s)) (A (deriv v t)) t := by
      exact A.hasFDerivAt.comp_hasDerivAt t h1
    have h3 := h2.inner ℝ h1
    refine h3.congr_deriv ?_
    have q1 : ⟪A (deriv v t), v t⟫ = ⟪deriv v t, A (v t)⟫ := hsym _ _
    have q2 : ⟪A (v t), deriv v t⟫ = ⟪deriv v t, A (v t)⟫ := real_inner_comm _ _
    rw [q1, q2]; ring
  have hc1 : Continuous (fun t => ‖deriv v t‖ ^ 2) := by fun_prop
  have hc2 : Continuous (fun t => ‖A (v t)‖ ^ 2) := by fun_prop
  have hc3 : Continuous (fun t => 2 * ⟪deriv v t, A (v t)⟫) := by fun_prop
  have hftc : ∫ t in (0 : ℝ)..T, 2 * ⟪deriv v t, A (v t)⟫ = ⟪A (v T), v T⟫ - ⟪A (v 0), v 0⟫ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
      (hc3.intervalIntegrable _ _)
  rw [h0] at hftc
  simp only [map_zero, inner_zero_left, sub_zero] at hftc
  simp_rw [hpt]
  rw [intervalIntegral.integral_sub ((by fun_prop : Continuous fun t => ‖deriv v t‖ ^ 2 + ‖A (v t)‖ ^ 2).intervalIntegrable _ _)
    (hc3.intervalIntegrable _ _), intervalIntegral.integral_add (hc1.intervalIntegrable _ _)
    (hc2.intervalIntegrable _ _), hftc, inner_neg_left]
  ring

theorem bound (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Real.sqrt a + Real.sqrt b ≤ Real.sqrt 2 * Real.sqrt (a + b + c) := by
  rw [← Real.sqrt_mul (by norm_num)]
  apply Real.le_sqrt_of_sq_le
  have sa := Real.sq_sqrt ha
  have sb := Real.sq_sqrt hb
  nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b)]

theorem both {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      (A : H →L[ℝ] H) (v f : ℝ → H) (T : ℝ) (hT : 0 ≤ T)
      (hsym : ∀ x y : H, ⟪A x, y⟫ = ⟪x, A y⟫) (hneg : ∀ x : H, ⟪A x, x⟫ ≤ 0)
      (hv : Differentiable ℝ v) (hdv : Continuous (deriv v)) (h0 : v 0 = 0)
      (heq : ∀ t : ℝ, deriv v t = A (v t) + f t) :
      ((∫ t in (0 : ℝ)..T, ‖deriv v t‖ ^ 2) +
        (∫ t in (0 : ℝ)..T, ‖A (v t)‖ ^ 2) +
        ⟪-A (v T), v T⟫ =
        ∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2) ∧
      (Real.sqrt (∫ t in (0 : ℝ)..T, ‖deriv v t‖ ^ 2) +
        Real.sqrt (∫ t in (0 : ℝ)..T, ‖A (v t)‖ ^ 2) ≤
        Real.sqrt 2 * Real.sqrt (∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2)) := by
  have E := energy A v f T hsym hv hdv h0 heq
  refine ⟨E, ?_⟩
  rw [← E]
  apply bound
  · exact intervalIntegral.integral_nonneg hT (fun _ _ => sq_nonneg _)
  · exact intervalIntegral.integral_nonneg hT (fun _ _ => sq_nonneg _)
  · rw [inner_neg_left]; linarith [hneg (v T)]

end OMA.X154163

theorem OMA.solution : type_of% @OMA.S_mo_154163.main :=
  fun A v f T hT hsym hneg hv hdv h0 heq => OMA.X154163.both A v f T hT hsym hneg hv hdv h0 heq
