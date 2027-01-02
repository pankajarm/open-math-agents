import OMAStatements.S_mo_182674_c2
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.NormNum

open OMA.S_mo_182674_c2
open Finset

theorem OMA.solution : type_of% @OMA.S_mo_182674_c2.main := by
  intro F R _ _ _ _ A B χ hc ha ht hi hadd hsum P Q
  constructor
  · simpa [P,Q] using hsum 1 one_ne_zero
  let S : F → R := fun t => ∑ a ∈ A, χ (a*(1+t))
  have prod : P*Q = ∑ t ∈ B, S t := by
    dsimp only [P,Q,S]
    rw [sum_mul_sum]
    symm
    rw [sum_comm]
    symm
    apply sum_congr rfl
    intro a h
    have e := (ha a h).2
    calc
      _ = ∑ b ∈ B.image (fun t => a*t), χ a * χ b := by rw [e]
      _ = _ := by
        rw [sum_image (fun _ _ _ _ h' => mul_left_cancel₀ (ha a h).1 h')]
        simp [mul_add, hadd]
  have pair : ∀ t ∈ B, S t + S t⁻¹ = -1 := by
    intro t h
    obtain ⟨hn,_,he⟩ := ht t h
    have eq : S t = ∑ b ∈ B, χ (b*(1+t⁻¹)) := by
      rw [← he,sum_image (fun _ _ _ _ h' => mul_right_cancel₀ hn h')]
      apply sum_congr rfl
      intro a _
      congr 1
      rw [mul_assoc, mul_add t, mul_one, mul_inv_cancel₀ hn, add_comm t]
    have hi' : t⁻¹ ∈ B := hi ▸ mem_image_of_mem Inv.inv h
    rw [eq,add_comm]
    exact hsum _ (ht _ hi').2.1
  have q : (∑ t ∈ B, S t⁻¹) = ∑ t ∈ B, S t := by
    calc
      _ = ∑ t ∈ B.image Inv.inv, S t := (sum_image inv_injective.injOn).symm
      _ = _ := by rw [hi]
  apply mul_left_cancel₀ (show (2:R) ≠ 0 by norm_num)
  rw [two_mul,prod]
  have eq : (∑ t ∈ B, S t) + (∑ t ∈ B, S t⁻¹) = ∑ _ ∈ B, (-1 : R) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl pair
  rw [q] at eq
  rw [eq,sum_const,hc,nsmul_eq_mul]
  norm_num
