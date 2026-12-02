import OMAStatements.S_mo_105002
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_105002.main := fun k _ _ _ I =>
  MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := k) I
