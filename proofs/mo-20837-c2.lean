import OMAStatements.S_mo_20837_c2
import Mathlib

namespace RotC2

open Real OMA.S_mo_20837_c2

lemma g_eq (a : ℕ → ℝ) (s : Finset ℕ) (fB fo t : ℝ) : g a s fB fo t = (W a s fB fo t).im := by
  unfold g W
  rw [Complex.im_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

lemma W_shift (a : ℕ → ℝ) (s : Finset ℕ) (fB fo t : ℝ) (k : ℤ) (hf : fB ≠ 0) :
    W a s fB fo (t + k / fB) =
      Complex.exp (((2 * π * fo * k / fB : ℝ) : ℂ) * Complex.I) * W a s fB fo t := by
  unfold W
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have harg : (((2 * π * (n * fB + fo) * (t + k / fB) : ℝ) : ℂ) * Complex.I) =
      ((n * k : ℤ) : ℂ) * (2 * π * Complex.I) +
        ((((2 * π * fo * k / fB : ℝ) : ℂ) * Complex.I) +
          (((2 * π * (n * fB + fo) * t : ℝ) : ℂ) * Complex.I)) := by
    have hc : (fB : ℂ) ≠ 0 := by exact_mod_cast hf
    push_cast
    field_simp
    ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, Complex.exp_add]
  ring

end RotC2

theorem OMA.solution : type_of% @OMA.S_mo_20837_c2.main := by
  intro a s fB fo t k hf
  have h2 := RotC2.W_shift a s fB fo t k hf
  refine ⟨RotC2.g_eq a s fB fo t, h2, ?_, ?_⟩
  · rw [RotC2.g_eq, h2]
  · rw [h2, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
