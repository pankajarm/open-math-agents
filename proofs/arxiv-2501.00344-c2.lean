import OMAStatements.S_arxiv_2501_00344_c2
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2501_00344_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_00344_c2.main := by
  intro V _ s η φ p q u J
  let F := fun x => (p-q)/4 * φ x - (p+q)/2 * u x * (φ x - φ (s.symm x))
  have eq (x : V) : J x * (φ (s x) - φ x) =
      (p+q)/2 * (u x * (φ (s x)+φ (s.symm x)-2*φ x)) -
      (p-q) * (u x * u (s x) * (φ (s x) - φ x)) + (F (s x) - F x) := by
    dsimp [F,u,J]
    rw [s.symm_apply_apply]
    ring
  have telescopes : ∑ x, (F (s x) - F x) = 0 := by
    rw [Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (Fintype.sum_equiv s _ F (fun _ => rfl))
  simp_rw [eq]
  rw [Finset.sum_add_distrib,telescopes,add_zero,Finset.sum_sub_distrib,
    Finset.mul_sum,Finset.mul_sum]
