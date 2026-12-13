import OMAStatements.S_mo_392803
import Mathlib
-- Credit: @pankajarm

namespace OMA.X213e

theorem c2 {g : ℝ → ℝ} (h : ContDiff ℝ 2 g) :
    Differentiable ℝ g ∧ Differentiable ℝ (deriv g) ∧ Continuous (deriv (deriv g)) ∧
      Continuous (deriv g) ∧ Continuous g := by
  obtain ⟨hd, -, h1⟩ := contDiff_succ_iff_deriv.1 (show ContDiff ℝ (1 + 1) g from h)
  obtain ⟨hd1, -, h0⟩ := contDiff_succ_iff_deriv.1 (show ContDiff ℝ (0 + 1) (deriv g) from h1)
  exact ⟨hd, hd1, h0.continuous, hd1.continuous, hd.continuous⟩

end OMA.X213e

theorem OMA.solution : type_of% @OMA.S_mo_392803.main := by
  intro a b μ D p φ hμ hD hp hφ ha hb hda hdb
  set f : ℝ → ℝ := fun y => μ y * p y with hf
  set h : ℝ → ℝ := fun y => D y * p y with hh
  obtain ⟨fd, fd1, fc2, fc1, fc0⟩ := OMA.X213e.c2 (hμ.mul hp)
  obtain ⟨hd, hd1, hc2, hc1, hc0⟩ := OMA.X213e.c2 (hD.mul hp)
  obtain ⟨φd, φd1, φc2, φc1, φc0⟩ := OMA.X213e.c2 hφ
  have hμc := hμ.continuous
  have hDc := hD.continuous
  have hpc := hp.continuous
  have I1 : ∫ x in a..b, f x * deriv φ x = -∫ x in a..b, deriv f x * φ x := by
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x _ => (fd x).hasDerivAt)
      (fun x _ => (φd x).hasDerivAt) (fc1.intervalIntegrable _ _) (φc1.intervalIntegrable _ _)]
    rw [ha, hb]; ring
  have I2 : ∫ x in a..b, h x * deriv (deriv φ) x = -∫ x in a..b, deriv h x * deriv φ x := by
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x _ => (hd x).hasDerivAt)
      (fun x _ => (φd1 x).hasDerivAt) (hc1.intervalIntegrable _ _) (φc2.intervalIntegrable _ _)]
    rw [hda, hdb]; ring
  have I3 : ∫ x in a..b, deriv h x * deriv φ x = -∫ x in a..b, deriv (deriv h) x * φ x := by
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x _ => (hd1 x).hasDerivAt)
      (fun x _ => (φd x).hasDerivAt) (hc2.intervalIntegrable _ _) (φc1.intervalIntegrable _ _)]
    rw [ha, hb]; ring
  have key : (∫ x in a..b, (μ x * deriv φ x + D x * deriv (deriv φ) x) * p x) =
      ∫ x in a..b, φ x * (-deriv f x + deriv (deriv h) x) := by
    have e1 : (fun x => (μ x * deriv φ x + D x * deriv (deriv φ) x) * p x) =
        fun x => f x * deriv φ x + h x * deriv (deriv φ) x := by
      funext x; simp only [hf, hh]; ring
    have e2 : (fun x => φ x * (-deriv f x + deriv (deriv h) x)) =
        fun x => -(deriv f x * φ x) + deriv (deriv h) x * φ x := by
      funext x; ring
    rw [e1, e2, intervalIntegral.integral_add, intervalIntegral.integral_add,
      intervalIntegral.integral_neg, I1, I2, I3]
    · ring
    all_goals apply Continuous.intervalIntegrable; fun_prop
  refine ⟨key, ?_⟩
  intro pt hpt hint
  rw [key] at hint
  have e3 : (fun x => φ x * (pt x + deriv f x - deriv (deriv h) x)) =
      fun x => φ x * pt x - φ x * (-deriv f x + deriv (deriv h) x) := by
    funext x; ring
  rw [e3, intervalIntegral.integral_sub, hint, sub_self]
  all_goals apply Continuous.intervalIntegrable; fun_prop
