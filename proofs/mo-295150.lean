import OMAStatements.S_mo_295150
import Mathlib

open MvPolynomial in
theorem OMA.W267.p2 (i : Fin 7) : pderiv i (2 : MvPolynomial (Fin 7) ℝ) = 0 := by
  rw [← map_ofNat C 2]; exact pderiv_C

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_295150.main := by
  intro i j
  simp only [OMA.S_mo_295150.act, Fin.sum_univ_seven]
  fin_cases i <;> fin_cases j <;>
    simp only [OMA.S_mo_295150.fields, OMA.S_mo_295150.invariants, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, pderiv_X, OMA.W267.p2,
      Pi.single_apply, smul_eq_mul] <;> simp only [Fin.reduceEq, if_false, if_true, nsmul_eq_mul] <;> ring
