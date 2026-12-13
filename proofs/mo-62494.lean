import OMAStatements.S_mo_62494
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_62494

theorem diag_eq {X : Type} {N : ℕ} (s : Fin N → X → ℂ) (z : X) :
    bergmanKernel s z z = ((∑ i, ‖s i z‖ ^ 2 : ℝ) : ℂ) := by
  unfold bergmanKernel
  push_cast
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast; ring

theorem bk_aux (X : Type) (N : ℕ) (s : Fin N → X → ℂ) (z w : X) :
      bergmanKernel s w z = star (bergmanKernel s z w) ∧
      0 ≤ (bergmanKernel s z z).re ∧
      (bergmanKernel s z z).im = 0 ∧
      ‖bergmanKernel s z w‖ ^ 2 ≤
        (bergmanKernel s z z).re * (bergmanKernel s w w).re ∧
      ∀ m : ℕ, ‖bergmanKernel s z w ^ m‖ ^ 2 ≤
        (bergmanKernel s z z).re ^ m * (bergmanKernel s w w).re ^ m := by
  have hzz := diag_eq s z
  have hww := diag_eq s w
  have rz : (bergmanKernel s z z).re = ∑ i, ‖s i z‖ ^ 2 := by rw [hzz, Complex.ofReal_re]
  have rw' : (bergmanKernel s w w).re = ∑ i, ‖s i w‖ ^ 2 := by rw [hww, Complex.ofReal_re]
  have cs : ‖bergmanKernel s z w‖ ^ 2 ≤
      (bergmanKernel s z z).re * (bergmanKernel s w w).re := by
    rw [rz, rw']
    have h1 : ‖bergmanKernel s z w‖ ≤ ∑ i, ‖s i z‖ * ‖s i w‖ := by
      unfold bergmanKernel
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl (fun i _ => ?_)))
      rw [norm_mul, norm_star]
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖s i z‖) (fun i => ‖s i w‖)
    have h0 : 0 ≤ ‖bergmanKernel s z w‖ := norm_nonneg _
    calc ‖bergmanKernel s z w‖ ^ 2 ≤ (∑ i, ‖s i z‖ * ‖s i w‖) ^ 2 :=
          pow_le_pow_left₀ h0 h1 2
      _ ≤ _ := h2
  refine ⟨?_, ?_, ?_, cs, ?_⟩
  · unfold bergmanKernel
    rw [star_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [star_mul, star_star, mul_comm]
  · rw [rz]; positivity
  · rw [hzz, Complex.ofReal_im]
  · intro m
    rw [norm_pow, ← pow_mul, mul_comm m 2, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) cs m

end OMA.S_mo_62494

theorem OMA.solution : type_of% @OMA.S_mo_62494.main := OMA.S_mo_62494.bk_aux
