import OMAStatements.S_mo_422073
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_422073.main := by
  intro X G _ _ _ _ K hK hcov hnc
  by_contra h
  rw [not_infinite_iff_finite] at h
  apply hnc
  have e : (Set.univ : Set X) = ⋃ g : G, (fun x => g • x) '' K := by
    ext x
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_image, true_iff]
    exact hcov x
  rw [e]
  exact isCompact_iUnion fun g => hK.image (continuous_const_smul g)
