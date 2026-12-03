import OMAStatements.S_mo_324387
import Mathlib

namespace OMA.W253EC
open OMA.S_mo_324387

theorem mul5 : ∀ x : F, x ≠ 0 → x * x ^ 5 = 1 := by decide +kernel

theorem inv5 (x : F) : x⁻¹ = x ^ 5 := by
  by_cases h : x = 0
  · subst h; decide +kernel
  · exact inv_eq_of_mul_eq_one_right (mul5 x h)

end OMA.W253EC

open OMA.S_mo_324387 in
theorem OMA.solution : type_of% @OMA.S_mo_324387.main := by
  simp only [Xcoord, Ycoord, Ucoord, Vcoord, div_eq_mul_inv, OMA.W253EC.inv5]
  refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩
