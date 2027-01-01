import OMAStatements.S_mo_373696_c2
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

open OMA.S_mo_373696_c2 Matrix Polynomial

private lemma samePoly {K n : Type} [Field K] [Fintype n] [DecidableEq n]
    {A B : Matrix n n K} (h : Similar A B) : A.charpoly = B.charpoly := by
  obtain ⟨u, rfl⟩ := h
  exact (charpoly_units_conj u A).symm

theorem OMA.solution : type_of% @OMA.S_mo_373696_c2.main := by
  intro K _ _ q r s Z T A B A' B' M M' he ho hx hy
  have even := samePoly he
  have odd := samePoly ho
  have cx := samePoly hx
  have cy := samePoly hy
  simp only [block, Matrix.charpoly_fromBlocks_zero₁₂] at even odd
  have middle : M.charpoly = M'.charpoly :=
    mul_right_cancel₀ T.charpoly_monic.ne_zero
      (mul_left_cancel₀ Z.charpoly_monic.ne_zero even)
  rw [← cx, ← cy, ← sq, ← sq] at odd
  have first : A.charpoly = A'.charpoly := by
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ odd with h | h
    · exact h
    · have hneg := congrArg Polynomial.leadingCoeff h
      rw [A.charpoly_monic.leadingCoeff, leadingCoeff_neg,
        A'.charpoly_monic.leadingCoeff] at hneg
      have htwo : (2 : K) = 0 := by
        rw [← one_add_one_eq_two]
        exact eq_neg_iff_add_eq_zero.mp hneg
      exact (two_ne_zero htwo).elim
  simp only [euler, ← Matrix.reverse_charpoly, ← cx, ← cy, first, middle]
