import OMAStatements.S_mo_402483
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_402483.main := by
  intro f g x b hf0 hf hg
  have hne : f x ≠ 0 := ne_of_gt hf0
  refine ⟨hf.inv hne, ?_, ?_⟩
  · have h := (hg.fun_neg).fun_div (hf.fun_pow 2) (pow_ne_zero 2 hne)
    refine h.congr_deriv ?_
    rw [div_eq_div_iff (pow_ne_zero _ (pow_ne_zero _ hne)) (pow_ne_zero _ hne)]
    push_cast
    ring
  · rw [le_div_iff₀ (by positivity)]
    constructor <;> intro h <;> linarith
