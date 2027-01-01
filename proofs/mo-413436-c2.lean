import OMAStatements.S_mo_413436_c2
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Tactic.Linarith

open OMA.S_mo_413436_c2

theorem OMA.solution : type_of% @OMA.S_mo_413436_c2.main := by
  intro I fi decI p m v d u a hp hm ne vu du va da norm orth
  let R := (Finset.univ.erase a).erase u
  have hu : u ∈ Finset.univ.erase a := by simp [ne]
  have splitSum (f : I → ℤ) : (∑ i, f i) = (∑ i ∈ R, f i) + f u + f a := by
    unfold R
    rw [Finset.sum_erase_add _ _ hu, Finset.sum_erase_add _ _ (Finset.mem_univ a)]
  rw [splitSum, vu, va] at norm
  rw [splitSum, vu, va, du, da] at orth
  have claim (big : 1 < m) : (∃ j, j ≠ a ∧ j ≠ u ∧ v j ≠ 0) ∧ m*m+2 ≤ p := by
    have ex : ∃ j ∈ R, v j ≠ 0 := by
      by_contra h
      have hz : (∑ i ∈ R, v i * d i) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have he : v i = 0 := by
          by_contra he
          exact h ⟨i,hi,he⟩
        rw [he, zero_mul]
      have hd : 2 ≤ m*(p-1) := by nlinarith
      nlinarith
    obtain ⟨j,hj,hne⟩ := ex
    have hj' := Finset.mem_erase.mp hj
    have hj'' := Finset.mem_erase.mp hj'.2
    refine ⟨⟨j,hj''.1,hj'.1,hne⟩, ?_⟩
    have hle : v j * v j ≤ ∑ i ∈ R, v i * v i :=
      Finset.single_le_sum (f := fun i => v i * v i) (fun i _ => mul_self_nonneg _) hj
    have hpos : 0 < v j * v j := mul_self_pos.mpr hne
    nlinarith
  refine ⟨claim, ?_⟩
  intro hsmall
  by_contra h
  have hbig : 1 < m := by omega
  have hh := (claim hbig).2
  nlinarith
