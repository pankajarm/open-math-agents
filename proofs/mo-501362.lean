import OMAStatements.S_mo_501362
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_501362.main := by
  intro lam hlam L S
  have hs : ∀ k, Real.sqrt (lam k) * Real.sqrt (lam k) = lam k := fun k => Real.mul_self_sqrt (hlam k)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u
    funext k
    show Real.sqrt (lam k) * (Real.sqrt (lam k) * u k) = lam k * u k
    rw [← mul_assoc, hs]
  · intro u v
    apply tsum_congr
    intro k
    show Real.sqrt (lam k) * u k * v k = u k * (Real.sqrt (lam k) * v k)
    ring
  · intro u
    apply tsum_nonneg
    intro k
    show 0 ≤ Real.sqrt (lam k) * u k * u k
    rw [mul_assoc]
    exact mul_nonneg (Real.sqrt_nonneg _) (mul_self_nonneg _)
  · intro u
    apply tsum_congr
    intro k
    show (Real.sqrt (lam k) * u k) ^ 2 = lam k * u k * u k
    rw [mul_pow, Real.sq_sqrt (hlam k)]
    ring
  · intro μ hμ h k
    have := congrFun (h (fun _ => 1)) k
    have h2 : μ k * μ k = lam k := by simpa [L] using this
    rw [← h2, Real.sqrt_mul_self (hμ k)]
