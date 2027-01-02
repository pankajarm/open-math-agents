import OMAStatements.S_arxiv_2101_06276_c2
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Group

open OMA.S_arxiv_2101_06276_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_06276_c2.main := by
  intro G K _ _ _
  refine ⟨?_, ?_, ?_⟩
  · intro M
    constructor
    · intro inv
      refine ⟨fun x => M x 1, ?_, ?_⟩
      · funext x y
        simpa only [kernel, mul_inv_cancel] using inv x y y⁻¹
      · intro a h
        funext x
        have eq := congrFun (congrFun h x) 1
        simpa [kernel] using eq
    · rintro ⟨a, rfl, _⟩ x y h
      unfold kernel
      congr 1
      group
  · intro a b x y
    rfl
  · intro a b x y
    unfold kernel convolution
    symm
    apply Fintype.sum_equiv (Equiv.mulRight y⁻¹)
    intro z
    change a (x*z⁻¹) * b (z*y⁻¹) = a (x*y⁻¹ * (z*y⁻¹)⁻¹) * b (z*y⁻¹)
    rw [show x*y⁻¹ * (z*y⁻¹)⁻¹ = x*z⁻¹ by group]
