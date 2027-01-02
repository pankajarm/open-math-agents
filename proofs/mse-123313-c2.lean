import OMAStatements.S_mse_123313_c2
import Mathlib

namespace V3mse123313
open OMA.S_mse_123313_c2

theorem simple_part :
    (∀ i, (horizontal i ∧ vertical (i+1)) ∨ (vertical i ∧ horizontal (i+1))) ∧
      (∀ i j, i ≠ j → i+1 ≠ j → j+1 ≠ i → separated i j) := by
  unfold horizontal vertical separated vertex
  decide

theorem out_of_order : ∃ p₁ p₂ p₃ p₄, OnCurve p₁ ∧ OnCurve p₂ ∧ OnCurve p₃ ∧ OnCurve p₄ ∧
      Before p₁ p₂ ∧ Before p₂ p₃ ∧ Before p₃ p₄ ∧ SquareOf (pt p₁) (pt p₃) (pt p₂) (pt p₄) ∧
      pt p₁ = (0, 0) ∧ pt p₂ = (2, 2) ∧ pt p₃ = (2, 0) ∧ pt p₄ = (0, 2) := by
  refine ⟨(0, 0), (5, 0), (6, 0), (9, 0), ?_⟩
  simp [OnCurve, Before, SquareOf, pt, vertex]

theorem in_order : ∃ p₁ p₂ p₃ p₄, OnCurve p₁ ∧ OnCurve p₂ ∧ OnCurve p₃ ∧ OnCurve p₄ ∧
      Before p₁ p₂ ∧ Before p₂ p₃ ∧ Before p₃ p₄ ∧ SquareOf (pt p₁) (pt p₂) (pt p₃) (pt p₄) ∧
      pt p₁ = (0, 0) ∧ pt p₂ = (1, 0) ∧ pt p₃ = (1, 1) ∧ pt p₄ = (0, 1) := by
  refine ⟨(0, 0), (7, 0), (7, 1/2), (9, 1/2), ?_⟩
  simp [OnCurve, Before, SquareOf, pt, vertex]
  norm_num

end V3mse123313

theorem OMA.solution : type_of% @OMA.S_mse_123313_c2.main :=
  ⟨V3mse123313.simple_part, V3mse123313.out_of_order, V3mse123313.in_order⟩
