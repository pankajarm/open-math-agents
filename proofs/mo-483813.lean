import OMAStatements.S_mo_483813
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_483813.main := by
  intro p
  refine ⟨{ carrier := {g | p ∣ g.1 2 0 ∧ p ∣ g.1 2 1},
             mul_mem' := ?_, one_mem' := ?_, inv_mem' := ?_ }, fun g => Iff.rfl⟩
  · rintro a b ⟨ha0, ha1⟩ ⟨hb0, hb1⟩
    simp only [Set.mem_setOf_eq, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_three]
    constructor
    · exact dvd_add (dvd_add (dvd_mul_of_dvd_left ha0 _) (dvd_mul_of_dvd_left ha1 _))
        (dvd_mul_of_dvd_right hb0 _)
    · exact dvd_add (dvd_add (dvd_mul_of_dvd_left ha0 _) (dvd_mul_of_dvd_left ha1 _))
        (dvd_mul_of_dvd_right hb1 _)
  · simp
  · rintro a ⟨ha0, ha1⟩
    simp only [Set.mem_setOf_eq, Matrix.coe_units_inv, Matrix.inv_def, Matrix.smul_apply,
      Matrix.adjugate_fin_three, smul_eq_mul]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons,
      Matrix.tail_cons, Matrix.head_fin_const]
    constructor
    · exact dvd_mul_of_dvd_right (dvd_sub (dvd_mul_of_dvd_right ha1 _) (dvd_mul_of_dvd_right ha0 _)) _
    · exact dvd_mul_of_dvd_right (dvd_add (dvd_neg.mpr (dvd_mul_of_dvd_right ha1 _)) (dvd_mul_of_dvd_right ha0 _)) _
