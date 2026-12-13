import OMAStatements.S_mo_132221
import Mathlib
-- Credit: @pankajarm

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_132221.main := by
  intro G X _ P _ act
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c x
    simp [OMA.S_mo_132221.transferOp]
  · intro f hf x
    exact integral_nonneg (fun g => hf _)
  · intro f C hC hf x
    have := norm_integral_le_of_norm_le_const (μ := P) (f := fun g => f (act g x)) (C := C)
      (Filter.Eventually.of_forall (fun g => by rw [Real.norm_eq_abs]; exact hf _))
    simp only [probReal_univ, mul_one, Real.norm_eq_abs] at this
    exact this
  · intro f₁ f₂ a b x h1 h2
    unfold OMA.S_mo_132221.transferOp
    rw [integral_add (h1.const_mul a) (h2.const_mul b), integral_const_mul, integral_const_mul]
