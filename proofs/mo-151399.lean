import OMAStatements.S_mo_151399
import Mathlib

open OMA.S_mo_151399 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_151399.main := by
  intro n r
  classical
  rw [Finset.prod_add (fun e => (monomial (incidence e) 1 : MvPolynomial (Fin n) ℕ))
    (fun _ => (1 : MvPolynomial (Fin n) ℕ))]
  simp only [Finset.prod_const_one, mul_one, ← monomial_sum_one, coeff_sum, coeff_monomial]
  rw [Finset.sum_boole, Nat.cast_id]
  congr 1
  apply Finset.filter_congr
  intro H _
  rw [eq_comm, Finsupp.ext_iff]
  refine forall_congr' (fun v => ?_)
  rw [Finsupp.finsetSum_apply]
  simp only [incidence, Finsupp.coe_equivFunOnFinite_symm, Finset.sum_boole, Nat.cast_id]
  exact eq_comm
