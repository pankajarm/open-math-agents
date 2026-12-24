import OMAStatements.S_mo_308394
import Mathlib

open TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_308394.main := by
  refine ⟨?_, ?_⟩
  · intro A _ _ x
    have hn : (Nat.card A : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    induction x using TensorProduct.induction_on with
    | zero => rfl
    | tmul a q =>
      have h : q = (Nat.card A : ℤ) • (q / (Nat.card A : ℚ)) := by
        rw [zsmul_eq_mul, Int.cast_natCast, mul_div_cancel₀ _ hn]
      rw [h, ← TensorProduct.smul_tmul, natCast_zsmul, card_nsmul_eq_zero', TensorProduct.zero_tmul]
    | add x y hx hy => rw [hx, hy, add_zero]
  · refine ⟨(1 : ℤ) ⊗ₜ[ℤ] (1 : ℚ), fun h => ?_⟩
    have := congrArg (TensorProduct.lid ℤ ℚ) h
    simp at this
