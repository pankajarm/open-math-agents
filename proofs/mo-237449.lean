import OMAStatements.S_mo_237449
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_237449.main := by
  rintro ⟨e⟩
  have hu : IsUnit (e.symm (LaurentPolynomial.T 1)) :=
    (LaurentPolynomial.isUnit_T 1).map e.symm
  obtain ⟨r, -, hr⟩ := Polynomial.isUnit_iff.mp hu
  have h2 : e (Polynomial.C r) = LaurentPolynomial.C r := by
    have := e.commutes r
    simpa [Polynomial.algebraMap_eq] using this
  rw [hr, AlgEquiv.apply_symm_apply] at h2
  have h3 := congrArg LaurentPolynomial.degree h2
  rw [LaurentPolynomial.degree_T] at h3
  have h4 := LaurentPolynomial.degree_C_le (R := ℂ) r
  rw [← h3] at h4
  exact absurd (WithBot.coe_le_coe.mp h4) (by norm_num)

