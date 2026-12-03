import OMAStatements.S_mo_338752
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_338752.main := by
  intro a b t u ha hb
  refine ⟨⟨fun h => ?_, fun h z => ?_⟩, fun ha1 h => ?_, fun z w => ?_⟩
  · have := h 0
    linear_combination this
  · linear_combination (1 : ℂ) * h
  · have hne : (1 : ℂ) - a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha1)
    refine ⟨t / (1 - a), ?_, ?_⟩
    · field_simp
      ring
    · field_simp
      linear_combination (-1 : ℂ) * h
  · constructor
    · rw [dist_eq_norm, dist_eq_norm]
      rw [show a * z + t - (a * w + t) = a * (z - w) by ring, norm_mul, ha, one_mul]
    · rw [dist_eq_norm, dist_eq_norm]
      rw [show b * z + u - (b * w + u) = b * (z - w) by ring, norm_mul, hb, one_mul]

