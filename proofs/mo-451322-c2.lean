import OMAStatements.S_mo_451322_c2
import Mathlib

open Finset MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_451322_c2.main := by
  have hinv : ¬ IntervalIntegrable (fun x : ℝ => x⁻¹) volume 0 1 := by
    rw [intervalIntegrable_inv_iff]
    push Not
    refine ⟨by norm_num, ?_⟩
    simp
  refine ⟨fun h x₀ N hf => ?_, intervalIntegral.intervalIntegrable_log', ?_, hinv, ?_⟩
  · have h1 := hf.integral_le_sum
    have h2 := hf.sum_le_integral
    have h3 : ∑ i ∈ range N, h (x₀ + ↑(i + 1)) = ∑ i ∈ range N, h (x₀ + i) + h (x₀ + N) - h x₀ := by
      have := Finset.sum_range_succ (fun i : ℕ => h (x₀ + i)) N
      have h4 := Finset.sum_range_succ' (fun i : ℕ => h (x₀ + i)) N
      simp only [Nat.cast_zero, add_zero] at h4
      linarith
    refine ⟨by linarith, by linarith⟩
  · rw [integral_log_from_zero]; simp
  · intro hsq
    apply hinv
    refine hsq.mono_fun ?_ ?_
    · exact (measurable_inv.aestronglyMeasurable)
    · rw [Set.uIoc_of_le zero_le_one]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      obtain ⟨hx0, hx1⟩ := hx
      simp only [Real.norm_eq_abs]
      rw [abs_of_pos (inv_pos.2 hx0), abs_of_pos (inv_pos.2 (by positivity))]
      rw [inv_le_inv₀ hx0 (by positivity)]
      nlinarith
