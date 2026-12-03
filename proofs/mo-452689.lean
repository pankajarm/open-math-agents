import OMAStatements.S_mo_452689
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_452689.main := by
  intro H E _ _ _ _ _ _ J hJ
  refine ⟨(ContinuousLinearMap.adjoint J).comp J, -(ContinuousLinearMap.adjoint J), ?_, ?_, ?_, ?_⟩
  · exact hJ.continuous_comp (ContinuousLinearMap.adjoint J).continuous
  · intro φ ψ
    simp [ContinuousLinearMap.adjoint_inner_left]
  · intro e ψ
    simp [ContinuousLinearMap.adjoint_inner_left]
  · intro h φ hφ
    have : φ = (ContinuousLinearMap.adjoint J) (J φ - h) := by
      apply ext_inner_right ℝ
      intro ψ
      rw [hφ ψ, ContinuousLinearMap.adjoint_inner_left]
    conv_lhs => rw [this]
    simp [sub_eq_add_neg]
