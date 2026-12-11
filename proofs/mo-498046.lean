import OMAStatements.S_mo_498046
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_498046.main := by
  intro t r s hr hs
  have hr0 : r ≠ 0 := by
    rintro rfl; norm_num at hr
  have hr1 : r + 1 ≠ 0 := by
    intro h
    have : r = -1 := by linear_combination h
    subst this; norm_num at hr; ring_nf at hr; norm_num at hr
  have key : (s - r) * (s + 1 / (r + 1)) * (s + (r + 1) / r) = 0 := by
    field_simp
    linear_combination (r + 1) * r * hs - (s + 1) * s * hr
  have hmem : r ∈ IntermediateField.adjoin ℚ ({r} : Set ℂ) :=
    IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton r)
  rcases mul_eq_zero.mp key with h | h
  · rcases mul_eq_zero.mp h with h | h
    · have : s = r := by linear_combination h
      rw [this]; exact hmem
    · have : s = -(1 / (r + 1)) := by linear_combination h
      rw [this]
      exact neg_mem (div_mem (one_mem _) (add_mem hmem (one_mem _)))
  · have : s = -((r + 1) / r) := by linear_combination h
    rw [this]
    exact neg_mem (div_mem (add_mem hmem (one_mem _)) hmem)

