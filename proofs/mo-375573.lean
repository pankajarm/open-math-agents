import OMAStatements.S_mo_375573
import Mathlib
-- Credit: @pankajarm

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_375573.main := by
  intro N hN
  let Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 3) ℤ) :=
    { carrier := {M | (N : ℤ) ∣ M.1 2 0 ∧ (N : ℤ) ∣ M.1 2 1}
      one_mem' := by simp
      mul_mem' := by
        rintro A B ⟨a0, a1⟩ ⟨b0, b1⟩
        simp only [Set.mem_ofPred_eq, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
          Fin.sum_univ_three]
        constructor
        · exact dvd_add (dvd_add (dvd_mul_of_dvd_left a0 _) (dvd_mul_of_dvd_left a1 _))
            (dvd_mul_of_dvd_right b0 _)
        · exact dvd_add (dvd_add (dvd_mul_of_dvd_left a0 _) (dvd_mul_of_dvd_left a1 _))
            (dvd_mul_of_dvd_right b1 _)
      inv_mem' := by
        rintro A ⟨a0, a1⟩
        simp only [Set.mem_ofPred_eq, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_three]
        simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.empty_val',
          Matrix.cons_val_fin_one]
        constructor
        · exact dvd_sub (dvd_mul_of_dvd_right a1 _) (dvd_mul_of_dvd_right a0 _)
        · exact dvd_add (dvd_neg.2 (dvd_mul_of_dvd_right a1 _)) (dvd_mul_of_dvd_right a0 _) }
  refine ⟨Γ, fun M => Iff.rfl, ?_⟩
  have : NeZero N := ⟨by omega⟩
  let φ := Matrix.SpecialLinearGroup.map (n := Fin 3) (Int.castRingHom (ZMod N))
  have hle : φ.ker ≤ Γ := by
    intro M hM
    rw [MonoidHom.mem_ker] at hM
    have h := congrArg (fun X : Matrix.SpecialLinearGroup (Fin 3) (ZMod N) => (X : Matrix (Fin 3) (Fin 3) (ZMod N))) hM
    have h0 := congrFun (congrFun h 2) 0
    have h1 := congrFun (congrFun h 2) 1
    simp [φ] at h0 h1
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h0, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h1⟩
  exact Subgroup.finiteIndex_of_le hle
