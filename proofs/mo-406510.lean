import OMAStatements.S_mo_406510
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_406510.main := by
  intro _ μ hμ
  have key : ∀ U : Matrix.unitaryGroup (Fin 1) ℂ,
      ‖Matrix.trace (U : Matrix (Fin 1) (Fin 1) ℂ)‖ = 1 := by
    intro U
    have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp U.2) 0) 0
    simp [Matrix.mul_apply, Matrix.star_apply] at h
    rw [Matrix.trace_fin_one]
    have h2 : ‖(U : Matrix (Fin 1) (Fin 1) ℂ) 0 0‖ ^ 2 = 1 := by
      rw [Complex.conj_mul'] at h
      exact_mod_cast h
    have h3 := norm_nonneg ((U : Matrix (Fin 1) (Fin 1) ℂ) 0 0)
    nlinarith
  simp_rw [key]
  simp
