import OMAStatements.S_arxiv_2311_01144_c2
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset

open OMA.S_arxiv_2311_01144_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_01144_c2.main := by
  intro m n P Q A b nz contains
  have dual (x : Vec m) (u : Normal n) :
      value (affine A b x) u =
        value x (pull A u) + ∑ i, (u i : ℝ) * (b i : ℝ) := by
    unfold value affine pull
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Int.cast_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Int.cast_mul, mul_assoc]
  have transport (x) (hx : fine P x) : fine Q (affine A b x) := by
    intro u hu
    obtain ⟨y, hy, bound⟩ := hx _ (nz u hu)
    refine ⟨affine A b y, contains _ hy, ?_⟩
    rw [dual, dual, add_right_comm]
    exact add_le_add_left bound _
  refine ⟨transport, ?_⟩
  rintro ⟨x, hx⟩
  exact ⟨_, transport x hx⟩
