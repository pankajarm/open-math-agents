import OMAStatements.S_mo_445428
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_445428.main := by
  intro s h0 h1
  have h1' : (1 - s) ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have hs2 : s / 2 ≠ 0 := div_ne_zero h0 two_ne_zero
  have hs2' : (1 - s) / 2 ≠ 0 := div_ne_zero h1' two_ne_zero
  simp only [OMA.S_mo_445428.V, OMA.S_mo_445428.Bplus]
  rw [sub_sub_cancel, riemannZeta_def_of_ne_zero h0, riemannZeta_def_of_ne_zero h1',
    completedRiemannZeta_one_sub, Complex.Gamma_add_one _ hs2, Complex.Gamma_add_one _ hs2',
    Complex.Gammaℝ_def, Complex.Gammaℝ_def]
  have e1 : -(1 - s) / 2 = -((1 - s) / 2) := by ring
  have e2 : -s / 2 = -(s / 2) := by ring
  rw [e1, e2, Complex.cpow_neg, Complex.cpow_neg]
  field_simp
