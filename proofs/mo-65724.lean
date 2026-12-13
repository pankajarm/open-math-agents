import OMAStatements.S_mo_65724
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_65724.main := by
  intro G _ H hH
  classical
  refine ⟨Subgroup.normal_of_index_eq_two hH, ?_⟩
  let χ : G →* ℤˣ :=
    { toFun := fun g => if g ∈ H then 1 else -1
      map_one' := by simp [H.one_mem]
      map_mul' := by
        intro a b
        have := Subgroup.mul_mem_iff_of_index_two hH (a := a) (b := b)
        by_cases ha : a ∈ H <;> by_cases hb : b ∈ H <;> simp_all }
  refine ⟨χ, fun g => ⟨fun hg => ?_, fun hg => ?_⟩⟩
  · show (if g ∈ H then 1 else -1) = 1
    simp [hg]
  · show (if g ∈ H then 1 else -1) = -1
    simp [hg]
