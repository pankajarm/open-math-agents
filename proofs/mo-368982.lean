import OMAStatements.S_mo_368982
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_368982.main := by
  intro p q r
  constructor
  · intro h m
    have := congrArg (MvPolynomial.coeff m) h
    simpa only [MvPolynomial.coeff_add, MvPolynomial.coeff_pderiv, MvPolynomial.coeff_zero]
      using this
  · intro h
    ext m
    simpa only [MvPolynomial.coeff_add, MvPolynomial.coeff_pderiv, MvPolynomial.coeff_zero]
      using h m

