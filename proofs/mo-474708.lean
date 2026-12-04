import OMAStatements.S_mo_474708
import Mathlib

namespace OMA.P474708

open OMA.S_mo_474708

theorem part1 (a b x z : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∫ y : ℝ, heatKernel a (x - y) * heatKernel b (y - z) =
      heatKernel (a + b) (x - z) := by
  set c : ℝ := (a + b) / (4 * a * b) with hc
  set m : ℝ := (b * x + a * z) / (a + b) with hm
  have hcpos : 0 < c := by positivity
  have key : ∀ y : ℝ, heatKernel a (x - y) * heatKernel b (y - z) =
      ((1 / Real.sqrt (4 * Real.pi * a)) * (1 / Real.sqrt (4 * Real.pi * b)) *
        Real.exp (-((x - z) ^ 2) / (4 * (a + b)))) * Real.exp (-c * (y - m) ^ 2) := by
    intro y
    unfold heatKernel
    have h : -((x - y) ^ 2) / (4 * a) + -((y - z) ^ 2) / (4 * b) =
        -((x - z) ^ 2) / (4 * (a + b)) + -c * (y - m) ^ 2 := by
      rw [hc, hm]
      field_simp
      ring
    calc (1 / Real.sqrt (4 * Real.pi * a)) * Real.exp (-((x - y) ^ 2) / (4 * a)) *
          ((1 / Real.sqrt (4 * Real.pi * b)) * Real.exp (-((y - z) ^ 2) / (4 * b)))
        = (1 / Real.sqrt (4 * Real.pi * a)) * (1 / Real.sqrt (4 * Real.pi * b)) *
          Real.exp (-((x - y) ^ 2) / (4 * a) + -((y - z) ^ 2) / (4 * b)) := by
          rw [Real.exp_add]; ring
      _ = _ := by rw [h, Real.exp_add]; ring
  simp_rw [key]
  rw [MeasureTheory.integral_const_mul]
  rw [MeasureTheory.integral_sub_right_eq_self (fun y => Real.exp (-c * y ^ 2)) m]
  rw [integral_gaussian]
  unfold heatKernel
  have hpi : 0 < Real.pi := Real.pi_pos
  have e1 : (1 / Real.sqrt (4 * Real.pi * a)) * (1 / Real.sqrt (4 * Real.pi * b)) *
      Real.sqrt (Real.pi / c) = 1 / Real.sqrt (4 * Real.pi * (a + b)) := by
    rw [one_div, one_div, one_div, ← Real.sqrt_inv, ← Real.sqrt_inv, ← Real.sqrt_inv,
      ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1
    rw [hc]
    field_simp
  calc (1 / Real.sqrt (4 * Real.pi * a)) * (1 / Real.sqrt (4 * Real.pi * b)) *
        Real.exp (-((x - z) ^ 2) / (4 * (a + b))) * Real.sqrt (Real.pi / c)
      = ((1 / Real.sqrt (4 * Real.pi * a)) * (1 / Real.sqrt (4 * Real.pi * b)) *
        Real.sqrt (Real.pi / c)) * Real.exp (-((x - z) ^ 2) / (4 * (a + b))) := by ring
    _ = _ := by rw [e1]

end OMA.P474708

open OMA.S_mo_474708 in
theorem OMA.solution : type_of% @OMA.S_mo_474708.main := by
  refine ⟨fun a b x z ha hb => OMA.P474708.part1 a b x z ha hb, ?_⟩
  intro a b x z ha hb
  have h : ∀ y : ℝ, heatKernel b (z - y) = heatKernel b (y - z) := by
    intro y
    unfold heatKernel
    congr 3
    ring
  simp_rw [h]
  exact OMA.P474708.part1 a b x z ha hb

