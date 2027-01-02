import OMAStatements.S_mo_61466_c2
import Mathlib.Analysis.Complex.Basic
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.MulChar.Duality

open OMA.S_mo_61466_c2

theorem OMA.solution : type_of% @OMA.S_mo_61466_c2.main := by
  classical
  intro q hq roots ft L E A hL a b M err
  let N : ℂ := Fintype.card (DirichletCharacter ℂ q)
  have orth (x : ZMod q) :
      ∑ χ : DirichletCharacter ℂ q, χ x = if x = 1 then N else 0 := by
    by_cases hx : x = 1
    · simp [hx, N]
    rw [if_neg hx]
    obtain ⟨u, hu⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity (ZMod q) ℂ hx
    let v : DirichletCharacter ℂ q := u
    have perm := Equiv.sum_comp (Equiv.mulLeft v) (fun χ : DirichletCharacter ℂ q => χ x)
    apply eq_zero_of_mul_eq_self_left (show v x ≠ 1 from hu)
    rw [Finset.mul_sum]
    exact perm
  let D (χ : DirichletCharacter ℂ q) := ∑ t, χ t * A t
  have recov (c : (ZMod q)ˣ) :
      ∑ χ : DirichletCharacter ℂ q, χ ↑(c⁻¹) * D χ = N * A c := by
    unfold D
    simp_rw [Finset.mul_sum, ← mul_assoc, ← map_mul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, orth, ← ZMod.inv_coe_unit,
      ZMod.inv_mul_eq_one_of_isUnit c.isUnit]
    simp
  have wone : weight a b 1 = 0 := by
    unfold weight
    rw [MulChar.one_apply_coe, MulChar.one_apply_coe, sub_self]
  have moment : (∑ χ, weight a b χ * L χ) = M + err := by
    have h (χ : DirichletCharacter ℂ q) :
        weight a b χ * L χ = weight a b χ * D χ + weight a b χ * E χ := by
      by_cases ht : χ = 1
      · simp [ht,wone]
      rw [hL χ ht, mul_add]
    simp_rw [h]
    rw [Finset.sum_add_distrib]
    congr 1
    unfold weight
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, recov a, recov b, ← mul_sub]
  refine ⟨moment, ?_⟩
  intro B _ hm
  by_contra! hn
  have bound : ‖∑ χ, weight a b χ * L χ‖ ≤ (∑ χ, ‖weight a b χ‖) * B := by
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro χ _
    by_cases ht : χ = 1
    · simp [ht,wone]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hn χ ht) (norm_nonneg _)
  have he : M = (∑ χ, weight a b χ * L χ) - err := by rw [moment,add_sub_cancel_right]
  apply hm.not_ge
  rw [he]
  exact (norm_sub_le _ _).trans (add_le_add bound le_rfl)
