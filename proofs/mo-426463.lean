import OMAStatements.S_mo_426463
import Mathlib


theorem OMA.solution : type_of% @OMA.S_mo_426463.main := by
  refine ⟨fun R _ h => ?_, fun R _ h => ?_⟩
  · have key : ∀ x y z : R, x * y * z + x * y * z = 0 := by
      intro x y z
      have e1 : x * y * z = -(y * z * x) := by rw [mul_assoc]; exact h x (y * z)
      have e2 : y * z * x = -(y * x * z) := by
        rw [mul_assoc, mul_assoc, h z x, mul_neg]
      have e3 : y * x * z = -(x * y * z) := by rw [h y x, neg_mul]
      have : x * y * z = -(x * y * z) := by
        calc x * y * z = -(-(-(x * y * z))) := by rw [← e3, ← e2, ← e1]
          _ = -(x * y * z) := by rw [neg_neg]
      calc x * y * z + x * y * z = x * y * z + -(x * y * z) := by rw [← this]
        _ = 0 := add_neg_cancel _
    refine ⟨key, fun ht x y z l => ?_⟩
    have h0 : x * y * z = 0 := ht _ (key x y z)
    rw [h0]
    clear h0
    induction l with
    | nil => rfl
    | cons a l ih => simp [List.foldl, ih]
  · have h1 : (1 : R) = -1 := by simpa using h 1 1
    have two : (2 : R) = 0 := by
      calc (2 : R) = 1 + 1 := one_add_one_eq_two.symm
        _ = 1 + -1 := by rw [← h1]
        _ = 0 := add_neg_cancel _
    refine ⟨two, fun x y => ?_⟩
    have hneg : ∀ a : R, -a = a := by
      intro a
      calc -a = -1 * a := by rw [neg_one_mul]
        _ = 1 * a := by rw [← h1]
        _ = a := one_mul a
    rw [h x y, hneg]

