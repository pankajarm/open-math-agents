import OMAStatements.S_mo_376888
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_376888.main := by
  refine ⟨fun x => |x|, ⟨1, LipschitzWith.of_dist_le_mul fun x y => by
    simp only [Real.dist_eq, NNReal.coe_one, one_mul]; exact abs_abs_sub_abs_le_abs_sub x y⟩, ?_, ?_, 1, zero_le_one, ?_⟩
  · rw [MeasureTheory.ae_iff]
    apply MeasureTheory.measure_mono_null (t := {0})
    · intro x hx
      simp only [Set.mem_ofPred_eq, not_lt] at hx
      by_contra h
      have h0 : x ≠ 0 := h
      rw [(hasDerivAt_abs h0).deriv] at hx
      rcases lt_or_gt_of_ne h0 with h1 | h1
      · simp [h1] at hx; norm_num at hx
      · simp [h1] at hx; norm_num at hx
    · simp
  · have : ((fun x : ℝ => |x|) ⁻¹' {0}) = {0} := by
      ext x; simp
    rw [this]; exact isCompact_singleton
  · rintro ⟨f, g, hf, hg, -, -, h1, h2⟩
    have a1 : f (g 1) = 1 := h2 (by simp)
    have a2 : f (g (-1)) = -1 := h2 (by simp)
    have b1 : g 1 = 0 := by simpa using hg (show (1:ℝ) ∈ (fun x : ℝ => |x|) ⁻¹' {1} by simp)
    have b2 : g (-1) = 0 := by simpa using hg (show (-1:ℝ) ∈ (fun x : ℝ => |x|) ⁻¹' {1} by simp)
    rw [b1] at a1; rw [b2] at a2
    linarith
