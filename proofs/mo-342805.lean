import OMAStatements.S_mo_342805
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_342805.main := by
  unfold OMA.S_mo_342805.actSL OMA.S_mo_342805.actHeis OMA.S_mo_342805.rescale
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r a b c d p hr
    refine Prod.ext rfl (Prod.ext rfl ?_)
    dsimp only
    rw [mul_sub, one_mul, ← mul_div_assoc, mul_div_mul_left _ _ hr]
  · intro r l m p hr
    refine Prod.ext rfl (Prod.ext rfl ?_)
    dsimp only
    rw [mul_add, mul_div_cancel₀ _ hr, div_one]
  · intro r a1 b1 c1 d1 a2 b2 c2 d2 p hr h1 h2 hD hE
    have key : c1 * ((a2 * p.1 + b2) / (c2 * p.1 + d2)) + d1 =
        ((c1 * a2 + d1 * c2) * p.1 + (c1 * b2 + d1 * d2)) / (c2 * p.1 + d2) := by
      rw [eq_div_iff hD, add_mul, mul_assoc, div_mul_cancel₀ _ hD]; ring
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> rw [key]
    · rw [div_eq_iff (div_ne_zero hE hD), div_mul_div_comm, eq_div_iff (mul_ne_zero hE hD),
        mul_div_assoc', add_mul, div_mul_eq_mul_div, eq_comm]
      field_simp
      ring
    · field_simp
    · generalize hEE : (c1 * a2 + d1 * c2) * p.1 + (c1 * b2 + d1 * d2) = E at *
      field_simp
      have hC : (c1 * a2 + d1 * c2) * (c2 * p.1 + d2) = c2 * E + c1 := by
        rw [← hEE]; linear_combination c1 * h2
      linear_combination (p.2.1 ^ 2) * hC
  · intro r k m hr
    refine ⟨k * m, ?_⟩
    have : (r:ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr
    push_cast
    field_simp
  · intro r a b c d p hr hr1 hc hz hD h
    have h3 := congrArg (fun q => q.2.2) h
    simp only [one_mul] at h3
    have h4 := sub_right_injective h3
    rw [div_eq_div_iff (mul_ne_zero hr hD) hD] at h4
    have h5 : c * p.2.1 ^ 2 * (c * p.1 + d) * (1 - r) = 0 := by linear_combination h4
    have : (1:ℂ) - r ≠ 0 := sub_ne_zero.2 (Ne.symm hr1)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hc (pow_ne_zero 2 hz)) hD) this h5
