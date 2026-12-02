import OMAStatements.S_mo_462702
import Mathlib

open Matrix MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_462702.main := by
  refine ⟨!![X (Sum.inl 0, Sum.inl 0) * X (Sum.inl 1, Sum.inl 1) - X (Sum.inl 0, Sum.inl 1) * X (Sum.inl 1, Sum.inl 0), 0;
    0, X (Sum.inr 0, Sum.inr 0) * X (Sum.inr 1, Sum.inr 1) - X (Sum.inr 0, Sum.inr 1) * X (Sum.inr 1, Sum.inr 0)], ?_, ?_⟩
  · have h1 : ∀ a b c d : OMA.S_mo_462702.Four × OMA.S_mo_462702.Four,
        IsHomogeneous (X a * X b - X c * X d : MvPolynomial _ ℚ) 2 := by
      intro a b c d
      exact ((isHomogeneous_X ℚ a).mul (isHomogeneous_X ℚ b)).sub
        ((isHomogeneous_X ℚ c).mul (isHomogeneous_X ℚ d))
    intro i j
    fin_cases i <;> fin_cases j <;> simp [h1, isHomogeneous_zero]
  · intro A B D
    simp only
    rw [det_fromBlocks_zero₂₁, det_fin_two, det_fin_two, det_fin_two]
    simp [fromBlocks]
