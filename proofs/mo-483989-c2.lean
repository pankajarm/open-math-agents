import OMAStatements.S_mo_483989_c2
import Mathlib

namespace P483989
open OMA.S_mo_483989_c2

private lemma mode (ratio : ℝ) (hr : 0 < ratio) (n : ℕ) (j : ℤ) :
    ((centeredStep ratio)^[n] (fun k : ℤ => (-Complex.I) ^ k)) j =
      ((1 + 1 / ratio : ℝ) : ℂ) ^ n * (-Complex.I) ^ j := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    rw [centeredStep, ih, ih, ih]
    have hI : (-Complex.I) ≠ 0 := by simp
    rw [zpow_add₀ hI, zpow_sub₀ hI, zpow_one, div_eq_mul_inv ((-Complex.I) ^ j), show (-Complex.I)⁻¹ = Complex.I by simp, pow_succ]
    have hc : ((1 + 1 / ratio : ℝ) : ℂ) = 1 + 1 / (ratio : ℂ) := by push_cast; ring
    rw [hc]
    linear_combination (-(1 + 1 / (ratio : ℂ)) ^ n * (-Complex.I) ^ j / ratio) * Complex.I_sq

private lemma affine (ratio : ℝ) (hr : 0 < ratio) (α β : ℂ) (x y : ℝ) (n k : ℕ) (j : ℤ) :
    ((centeredStep ratio)^[k] (fun j : ℤ => α * ((x + (j : ℝ) * (ratio * (y / (n + 1 : ℕ))) : ℝ) : ℂ) + β)) j =
      α * ((x : ℂ) + (j : ℂ) * ((ratio : ℂ) * ((y : ℂ) / ((n : ℂ) + 1))) +
        (k : ℂ) * Complex.I * ((y : ℂ) / ((n : ℂ) + 1))) + β := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rw [centeredStep, ih, ih, ih]
    have hr' : (ratio : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    push_cast
    field_simp
    ring

end P483989

open P483989 OMA.S_mo_483989_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_483989_c2.main := by
  intro ratio hr
  refine ⟨mode ratio hr, ?_, ?_⟩
  · rintro ⟨C, hC⟩
    have h0 : 0 < 1 / ratio := by positivity
    have h1 : (1 : ℝ) < 1 + 1 / ratio := by linarith
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C h1
    have := hC n (fun k => (-Complex.I) ^ k) (fun j => by simp)
    rw [mode ratio hr n 0] at this
    have hpos : (0 : ℝ) ≤ 1 + 1 / ratio := by linarith
    rw [zpow_zero, mul_one, norm_pow, Complex.norm_real, Real.norm_of_nonneg hpos] at this
    linarith
  · intro α β x y n
    unfold march
    have := affine ratio hr α β x y n (n + 1) 0
    rw [this]
    have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    push_cast
    field_simp
    ring
