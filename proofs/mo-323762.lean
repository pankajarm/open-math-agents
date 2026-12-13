import OMAStatements.S_mo_323762
import Mathlib
-- Credit: @pankajarm

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_323762.main) := by
  rintro ⟨W, iR, iN, x, d, A, iG, w, h, hx, hd, hw⟩
  have h1 : d * x ∈ A (w + 0) := SetLike.GradedMul.mul_mem hd hx
  have h2 : x * d ∈ A (0 + w) := SetLike.GradedMul.mul_mem hx hd
  rw [add_zero] at h1
  rw [zero_add] at h2
  have h3 : (1 : W) ∈ A w := by rw [← h]; exact sub_mem h1 h2
  have h4 : (1 : W) ∈ A 0 := SetLike.GradedOne.one_mem
  have e1 := DirectSum.decompose_of_mem_same A h3
  have e2 := DirectSum.decompose_of_mem_ne A h4 (Ne.symm hw)
  rw [e1] at e2
  exact one_ne_zero e2
