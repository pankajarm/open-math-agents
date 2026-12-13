import OMAStatements.S_mo_401373
import Mathlib.RingTheory.Coalgebra.Convolution

open WithConv in
theorem OMA.solution : type_of% @OMA.S_mo_401373.main := by
  intro R _ H _ _ S₁ S₂ h1 h2
  have e1 : toConv S₁ * toConv (LinearMap.id : H →ₗ[R] H) = (1 : WithConv (H →ₗ[R] H)) := by
    rw [LinearMap.convMul_def, LinearMap.convOne_def]
    exact congrArg toConv h1
  have e2 : toConv (LinearMap.id : H →ₗ[R] H) * toConv S₂ = (1 : WithConv (H →ₗ[R] H)) := by
    rw [LinearMap.convMul_def, LinearMap.convOne_def]
    exact congrArg toConv h2
  have key : toConv S₁ = toConv S₂ := by
    calc toConv S₁ = toConv S₁ * 1 := (mul_one _).symm
      _ = toConv S₁ * (toConv LinearMap.id * toConv S₂) := by rw [e2]
      _ = (toConv S₁ * toConv LinearMap.id) * toConv S₂ := (mul_assoc _ _ _).symm
      _ = toConv S₂ := by rw [e1, one_mul]
  exact congrArg ofConv key
