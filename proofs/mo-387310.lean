import OMAStatements.S_mo_387310
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_387310.main := by
  intro d s c _ _ u x g μ K h1 h2
  unfold OMA.S_mo_387310.fractionalLaplacian
  have e1 : ∀ y, ((∑ i, (g x i) ^ 2) - ∑ i, (g y i) ^ 2) * (c / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) =
      ∑ i, (2 * g x i * ((g x i - g y i) * K y) - (g x i - g y i) ^ 2 * K y) := by
    intro y
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [K]
    ring
  have e2 : ∀ y, (∑ i, (g x i - g y i) ^ 2) * K y = ∑ i, (g x i - g y i) ^ 2 * K y := by
    intro y
    rw [Finset.sum_mul]
  have hA : ∀ i, (∫ y in {x}ᶜ, (g x i - g y i) * (c / ‖x - y‖ ^ ((d : ℝ) + 2 * s))) =
      ∫ y, (g x i - g y i) * K y ∂μ := fun i => rfl
  simp_rw [e1, hA]
  change -(∫ y, ∑ i, (2 * g x i * ((g x i - g y i) * K y) - (g x i - g y i) ^ 2 * K y) ∂μ) / 2 =
    -(∑ i, g x i * ∫ y, (g x i - g y i) * K y ∂μ) + (∫ y, (∑ i, (g x i - g y i) ^ 2) * K y ∂μ) / 2
  simp_rw [e2]
  rw [MeasureTheory.integral_finsetSum (f := fun i y => 2 * g x i * ((g x i - g y i) * K y) - (g x i - g y i) ^ 2 * K y) _
      (fun i _ => ((h1 i).const_mul (2 * g x i)).sub (h2 i)),
    MeasureTheory.integral_finsetSum (f := fun i y => (g x i - g y i) ^ 2 * K y) _ (fun i _ => h2 i)]
  have e3 : ∀ i, (∫ y, (2 * g x i * ((g x i - g y i) * K y) - (g x i - g y i) ^ 2 * K y) ∂μ) =
      2 * g x i * (∫ y, (g x i - g y i) * K y ∂μ) - ∫ y, (g x i - g y i) ^ 2 * K y ∂μ := by
    intro i
    rw [MeasureTheory.integral_sub ((h1 i).const_mul (2 * g x i)) (h2 i),
      MeasureTheory.integral_const_mul]
  simp_rw [e3]
  rw [Finset.sum_sub_distrib]
  have e4 : (∑ i, 2 * g x i * (∫ y, (g x i - g y i) * K y ∂μ)) =
      2 * ∑ i, g x i * (∫ y, (g x i - g y i) * K y ∂μ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  rw [e4]
  ring
