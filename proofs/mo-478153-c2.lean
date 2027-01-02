import OMAStatements.S_mo_478153_c2
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open OMA.S_mo_478153_c2
open scoped ComplexConjugate

theorem OMA.solution : type_of% @OMA.S_mo_478153_c2.main := by
  intro n u v w
  have scale (a : ℂ) (x y : V n) : h x (a • y) = a * h x y := by
    simp only [h, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have block (x y z : V n) (a : ℂ) :
      curv x y (a,z) = (a * h y x, -(h y z • x)) := by
    simp [curv, adj, theta, scale]
  have formula (x y z : V n) : R x y z = -(h y z • x) - h y x • z := by
    rw [R, block, block]
    simp
  refine ⟨fun z => by simp [theta], block u v w, formula u v w, ?_, ?_⟩
  · rw [formula]
    have sub (x y : V n) : h u (-x - y) = -h u x - h u y := by
      simp only [h, Pi.sub_apply, Pi.neg_apply, mul_sub, mul_neg,
        Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    rw [sub, scale]
    ring
  · have elem (i : Fin n) : h v (Pi.single i 1) = conj (v i) := by
      simp [h, Pi.single_apply]
    simp only [formula, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_eq_same, elem, mul_one, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold h
    ring
