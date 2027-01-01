import OMAStatements.S_mo_180433_c2
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith

open OMA.S_mo_180433_c2

private theorem slide {R : Type} (m : R → ℤ) (r : R) (p : Track R)
    (legs : Fin 3 → Track R) :
    spider m r (fun i => p ++ legs i) = spider m (finish r p) legs := by
  induction p generalizing r with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨j, t⟩ := a
    rw [finish, ← ih t]
    simp only [spider, List.cons_append, hits, Finset.sum_add_distrib]
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
    linarith

private theorem sheet {R : Type} [Fintype R] (χ : R → ℤ)
    {c : R → ℕ} (P : Gluing c) :
    fourE χ P = ∑ r, (P.copies r : ℤ) * (4 * χ r - c r) := by
  have he : (∑ r, (P.copies r : ℤ) * (4 * χ r)) =
      4 * ∑ r, (P.copies r : ℤ) * χ r := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => mul_left_comm _ _ _
  unfold fourE
  simp_rw [mul_sub, Finset.sum_sub_distrib, he]
  linarith [P.sides, P.sectors]

theorem OMA.solution : type_of% @OMA.S_mo_180433_c2.main := by
  constructor
  · intro R m g r paths legs
    exact Finset.sum_congr rfl fun a _ => slide m (r a) (paths a) (legs a)
  · intro R _ χ c P N
    rw [sheet, sheet, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ => (sub_mul _ _ _).symm
