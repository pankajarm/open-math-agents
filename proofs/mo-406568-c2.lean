import OMAStatements.S_mo_406568_c2
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.Real.Basic

open OMA.S_mo_406568_c2

theorem OMA.solution : type_of% @OMA.S_mo_406568_c2.main := by
  intro V J K E instJ instK instE ι hinj exactSeq A cl adcl f
    lift repr agree tr add integral v q hq hv
  obtain ⟨T, hT⟩ := lift tr add
  have missed : ∀ j, f j ≠ cl v := by
    intro j hj
    obtain ⟨x, y, rfl⟩ := repr j
    obtain ⟨a, ha⟩ := integral x.val x.property
    obtain ⟨b, hb⟩ := integral y.val y.property
    have ht := congrArg T hj
    rw [map_sub, agree, agree, map_sub, hT, hT, hT, ha, hb, ← map_sub] at ht
    have hz : q * (a-b) = 1 := by
      apply hinj
      rw [map_mul, ht, hv, map_one]
    by_cases h : a-b ≤ 0
    · have hneg := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ q by omega) h
      omega
    · have hpos := mul_le_mul_of_nonneg_left (show 1 ≤ a-b by omega) (show 0 ≤ q by omega)
      rw [mul_one] at hpos
      omega
  refine ⟨missed, ?_⟩
  intro hsurj
  obtain ⟨j, hj⟩ := hsurj (cl v)
  exact missed j hj
