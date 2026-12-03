import OMAStatements.S_mo_354645
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_354645.main := by
  intro a b c d f x _ _
  have h1 : ∀ z : ℝ, (∫ y : ℝ, (c z * d y) * f y) = c z * ∫ y : ℝ, d y * f y := by
    intro z
    rw [← MeasureTheory.integral_const_mul]
    congr 1
    funext y
    ring
  have h2 : ∀ y : ℝ, (∫ z : ℝ, (a x * b z) * (c z * d y)) = (a x * d y) * ∫ z : ℝ, b z * c z := by
    intro y
    rw [← MeasureTheory.integral_const_mul]
    congr 1
    funext z
    ring
  simp_rw [h1, h2]
  have h3 : (fun z : ℝ => (a x * b z) * (c z * ∫ y : ℝ, d y * f y)) =
      fun z => (a x * (∫ y : ℝ, d y * f y)) * (b z * c z) := by
    funext z; ring
  have h4 : (fun y : ℝ => (a x * d y) * (∫ z : ℝ, b z * c z) * f y) =
      fun y => (a x * (∫ z : ℝ, b z * c z)) * (d y * f y) := by
    funext y; ring
  rw [h3, h4, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  ring
