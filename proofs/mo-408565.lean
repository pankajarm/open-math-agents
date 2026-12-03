import OMAStatements.S_mo_408565
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_408565.main := by
  have hV : ∀ r, OMA.S_mo_408565.V r = max (min r 1) 0 := by
    intro r
    unfold OMA.S_mo_408565.V
    have : {x : ℝ | x ∈ Set.Ioo 0 1 ∧ x < r} = Set.Ioo 0 (min r 1) := by
      ext x; simp [Set.mem_Ioo]; tauto
    rw [this, Real.volume_Ioo, ENNReal.toReal_ofReal', sub_zero]
  refine ⟨hV, fun hd => ?_⟩
  apply not_differentiableAt_abs_zero
  have h2 : DifferentiableAt ℝ (fun r => 2 * OMA.S_mo_408565.V r - r) 0 :=
    (hd.const_mul 2).sub differentiableAt_id
  refine h2.congr_of_eventuallyEq ?_
  have : Set.Iio (1 : ℝ) ∈ nhds (0 : ℝ) := Iio_mem_nhds (by norm_num)
  filter_upwards [this] with r hr
  simp only [Set.mem_Iio] at hr
  rw [hV, min_eq_left hr.le]
  rcases le_total r 0 with h | h
  · rw [max_eq_right h, abs_of_nonpos h]; ring
  · rw [max_eq_left h, abs_of_nonneg h]; ring
