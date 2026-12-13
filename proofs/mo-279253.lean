import OMAStatements.S_mo_279253
import Mathlib
-- Credit: @pankajarm

open Finset in
theorem OMA.solution : type_of% @OMA.S_mo_279253.main := by
  intro k R G _ _ _ _ _ _ _ hG
  set c : k := (Fintype.card G : k)⁻¹
  refine ⟨fun x => c • ∑ g : G, g • x, ?_, ?_, ?_, ?_⟩
  · intro x h
    simp only
    rw [smul_comm h c, Finset.smul_sum]
    congr 1
    simp only [smul_smul]
    exact Fintype.sum_bijective (fun g => h * g) (Group.mulLeft_bijective h) _ _ (fun _ => rfl)
  · intro a ha
    simp only [ha, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul k, smul_smul, inv_mul_cancel₀ hG, one_smul]
  · intro x y
    simp only [smul_add, Finset.sum_add_distrib]
  · intro a x ha
    simp only
    have : ∀ g : G, g • (a * x) = a * (g • x) := by
      intro g; rw [smul_mul', ha]
    simp only [this, ← Finset.mul_sum]
    rw [mul_smul_comm]
