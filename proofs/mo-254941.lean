import OMAStatements.S_mo_254941
import Mathlib

namespace OMA.W204c

lemma lag_one (n a : ℕ) :
    OMA.S_mo_254941.laguerre n a 1 =
      (OMA.S_mo_254941.laguerreNumerator n a : ℝ) / (n.factorial : ℝ) := by
  unfold OMA.S_mo_254941.laguerre OMA.S_mo_254941.laguerreNumerator
  have hfun : (fun t : ℝ => Real.exp ((-1) * t) * t ^ (n + a)) =
      (fun t : ℝ => Real.exp ((-1) * t)) * (fun t : ℝ => t ^ (n + a)) := rfl
  rw [hfun, iteratedDeriv_mul (by fun_prop) (by fun_prop)]
  simp only [iteratedDeriv_exp_const_mul, iteratedDeriv_pow, one_pow, mul_one]
  push_cast
  rw [Finset.mul_sum, Finset.sum_div, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  have he : Real.exp 1 * Real.exp (-1) = 1 := by
    rw [← Real.exp_add]; norm_num
  have : Real.exp 1 * ((n.choose j : ℝ) * ((-1) ^ j * Real.exp (-1)) *
      ((n + a).descFactorial (n - j) : ℝ)) =
      (Real.exp 1 * Real.exp (-1)) * ((n.choose j : ℝ) * (-1) ^ j *
        ((n + a).descFactorial (n - j) : ℝ)) := by ring
  rw [this, he, one_mul]

end OMA.W204c

theorem OMA.solution : type_of% @OMA.S_mo_254941.main := by
  intro n a _
  have hf : ((n.factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  refine ⟨?_, ?_⟩
  · rw [OMA.W204c.lag_one, div_eq_zero_iff]
    constructor
    · rintro (h | h)
      · exact_mod_cast h
      · exact absurd h hf
    · intro h; left; exact_mod_cast h
  · intro hne
    have hne' : (OMA.S_mo_254941.laguerreNumerator n a : ℝ) ≠ 0 := by exact_mod_cast hne
    rw [OMA.W204c.lag_one, OMA.W204c.lag_one, Nat.factorial_succ]
    push_cast
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
