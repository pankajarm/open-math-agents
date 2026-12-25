import OMAStatements.S_mo_72209
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_72209.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ q r α β T h
    intro lam
    simp only [lam]
    linear_combination (T^2 - (q+r)*T^3 + q*r*T^4) * h
  · intro K _ q r α β T h hqr hT P
    simp only [P]
    have hq : q ≠ 0 := left_ne_zero_of_mul hqr
    have hr : r ≠ 0 := right_ne_zero_of_mul hqr
    have hα : α ≠ 0 := by
      intro h0; rw [h0, zero_mul] at h; exact hqr h.symm
    have hβ : β = q * r / α := by
      rw [eq_div_iff hα, mul_comm]; exact h
    subst hβ
    field_simp
    ring
  · intro a b c d n r m n' r' m'
    have key : 4 * n' * m' - r' ^ 2 = (a * d - b * c) ^ 2 * (4 * n * m - r ^ 2) := by
      simp only [n', r', m']; ring
    refine ⟨key, fun h => ?_⟩
    rw [key]
    rcases h with h | h <;> rw [h] <;> ring
  · intro k c n r m h
    rw [h]
    simp
  · intro n r m hn h
    by_contra hm
    push Not at hm
    nlinarith [sq_nonneg r, mul_nonpos_of_nonneg_of_nonpos hn.le hm]
