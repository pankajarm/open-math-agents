import OMAStatements.S_mo_379382
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_379382.main := by
  intro a b c ha
  constructor
  · rintro ⟨r, h1, h2⟩
    have hb : b = -2*a*r := by linear_combination h2
    have hc : c = a*r^2 := by subst hb; linear_combination h1
    subst hb hc; ring
  · intro h
    have h2a : (2:ℂ)*a ≠ 0 := mul_ne_zero two_ne_zero ha
    have hr : 2*a*(-b/(2*a)) = -b := by
      rw [mul_div_assoc', mul_div_cancel_left₀ _ h2a]
    refine ⟨-b/(2*a), ?_, ?_⟩
    · have h4 : (4*a) * (a*(-b/(2*a))^2+b*(-b/(2*a))+c) = 0 := by
        linear_combination (2*a*(-b/(2*a)) + 2*b - b) * hr - h
      have h4a : (4:ℂ)*a ≠ 0 := mul_ne_zero (by norm_num) ha
      exact (mul_eq_zero.mp h4).resolve_left h4a
    · linear_combination hr
