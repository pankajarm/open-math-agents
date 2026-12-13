import OMAStatements.S_mo_467791
import Mathlib

-- Credit: @pankajarm

noncomputable def x213w8_tau : algebraicClosure ℚ ℂ ≃ₐ[ℚ] algebraicClosure ℚ ℂ :=
  (Complex.conjAe.restrictScalars ℚ).algebraicClosure

theorem x213w8_tau_coe (y : algebraicClosure ℚ ℂ) :
    ((x213w8_tau y : algebraicClosure ℚ ℂ) : ℂ) = (starRingEnd ℂ) (y : ℂ) := rfl

theorem x213w8_tau_tau (y : algebraicClosure ℚ ℂ) : x213w8_tau (x213w8_tau y) = y := by
  apply Subtype.ext
  rw [x213w8_tau_coe, x213w8_tau_coe]
  simp

theorem x213w8_I_mem : Complex.I ∈ algebraicClosure ℚ ℂ := by
  rw [mem_algebraicClosure_iff]
  refine ⟨Polynomial.X ^ 2 + 1, ?_, ?_⟩
  · intro h
    have := congrArg (Polynomial.eval 0) h
    simp at this
  · simp

noncomputable def x213w8_e : AlgebraicClosure ℚ ≃ₐ[ℚ] algebraicClosure ℚ ℂ :=
  haveI : IsAlgClosure ℚ (algebraicClosure ℚ ℂ) := algebraicClosure.isAlgClosure ℚ ℂ
  haveI : IsAlgClosure ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.instIsAlgClosure ℚ
  IsAlgClosure.equiv ℚ (AlgebraicClosure ℚ) (algebraicClosure ℚ ℂ)

theorem OMA.solution : type_of% @OMA.S_mo_467791.main := by
  refine ⟨x213w8_e.trans (x213w8_tau.trans x213w8_e.symm), ?_, ?_⟩
  · intro h
    have h2 := congrArg (fun s : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ =>
      x213w8_e (s (x213w8_e.symm ⟨Complex.I, x213w8_I_mem⟩))) h
    change x213w8_e (x213w8_e.symm (x213w8_tau (x213w8_e (x213w8_e.symm ⟨Complex.I, x213w8_I_mem⟩)))) =
      x213w8_e (x213w8_e.symm ⟨Complex.I, x213w8_I_mem⟩) at h2
    rw [AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply] at h2
    have h3 := congrArg Subtype.val h2
    rw [x213w8_tau_coe] at h3
    have h4 := congrArg Complex.im h3
    simp at h4
    norm_num at h4
  · apply AlgEquiv.ext
    intro x
    change x213w8_e.symm (x213w8_tau (x213w8_e (x213w8_e.symm (x213w8_tau (x213w8_e x))))) = x
    rw [AlgEquiv.apply_symm_apply, x213w8_tau_tau, AlgEquiv.symm_apply_apply]
