import OMAStatements.S_mo_171442_c2
import Mathlib

namespace W9_171442
open OMA.S_mo_171442_c2

theorem bound (b : ℝ → ℝ) (hc : Continuous b) (hm : Monotone b) (s r : ℝ) :
    b s * r - Psi b r ≤ b s * s - Psi b s := by
  have hsub : Psi b s - Psi b r = ∫ u in r..s, b u := by
    unfold Psi
    rw [intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
  rcases le_total r s with h | h
  · have : ∫ u in r..s, b u ≤ ∫ u in r..s, b s := by
      apply intervalIntegral.integral_mono_on h (hc.intervalIntegrable _ _) intervalIntegrable_const
      intro u hu; exact hm hu.2
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    nlinarith
  · have : ∫ u in s..r, b s ≤ ∫ u in s..r, b u := by
      apply intervalIntegral.integral_mono_on h intervalIntegrable_const (hc.intervalIntegrable _ _)
      intro u hu; exact hm hu.1
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    rw [intervalIntegral.integral_symm] at hsub
    nlinarith

theorem star_eq (b : ℝ → ℝ) (hc : Continuous b) (hm : Monotone b) (s : ℝ) :
    PsiStar b (b s) = s * b s - Psi b s := by
  unfold PsiStar
  apply le_antisymm
  · apply ciSup_le; intro r; have := bound b hc hm s r; linarith
  · have hb : BddAbove (Set.range fun r => b s * r - Psi b r) :=
      ⟨b s * s - Psi b s, by rintro _ ⟨r, rfl⟩; exact bound b hc hm s r⟩
    have := le_ciSup hb s
    linarith [mul_comm s (b s)]

theorem psi_deriv (b : ℝ → ℝ) (hc : Continuous b) (y : ℝ) : HasDerivAt (Psi b) (b y) y := by
  unfold Psi
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem one (b : ℝ → ℝ) (hc : Continuous b) (hm : Monotone b) (f : ℝ → ℝ) (t : ℝ)
    (hf : DifferentiableAt ℝ f t) (hbf : DifferentiableAt ℝ (fun s => b (f s)) t) :
    HasDerivAt (fun s => PsiStar b (b (f s))) (deriv (fun s => b (f s)) t * f t) t := by
  have e : (fun s => PsiStar b (b (f s))) = fun s => f s * b (f s) - Psi b (f s) := by
    funext s; exact star_eq b hc hm (f s)
  rw [e]
  have h1 := hf.hasDerivAt.mul hbf.hasDerivAt
  have h2 := (psi_deriv b hc (f t)).comp t hf.hasDerivAt
  exact (h1.sub h2).congr_deriv (by ring)

end W9_171442

theorem OMA.solution : type_of% @OMA.S_mo_171442_c2.main := by
  intro b hc hm Ω _ w v t hv hbv
  exact HasDerivAt.fun_sum (fun x _ => (W9_171442.one b hc hm (v x) t (hv x) (hbv x)).const_mul (w x))
