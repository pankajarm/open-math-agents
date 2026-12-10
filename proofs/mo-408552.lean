import OMAStatements.S_mo_408552
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_408552.main := by
  intro γ T N κ r r' hγ hN hr hrk hTN F
  have hpt : ∀ s t, OMA.S_mo_408552.cross (deriv (fun u => F u t) s) (deriv (F s) t)
      = (1 - t) * r s := by
    intro s t
    have h1 : HasDerivAt (fun u => F u t)
        (T s + ((t * r s) • ((-κ s) • T s) + (t * r' s) • N s)) s := by
      have := (((hr s).const_mul t).smul (hN s))
      exact (hγ s).add this
    have h2 : HasDerivAt (F s) ((1 * r s) • N s) t := by
      have := ((hasDerivAt_id t).mul_const (r s)).smul_const (N s)
      exact (this.const_add (γ s))
    rw [h1.deriv, h2.deriv]
    have hc := hTN s
    have hk := hrk s
    simp only [OMA.S_mo_408552.cross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at hc ⊢
    linear_combination (r s * (1 - t * r s * κ s)) * hc - t * r s * hk
  refine ⟨hpt, ?_⟩
  intro a b
  have hin : ∀ s, (∫ t in (0:ℝ)..1, OMA.S_mo_408552.cross (deriv (fun u => F u t) s)
      (deriv (F s) t)) = (1 / 2) * r s := by
    intro s
    simp only [hpt]
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub]
    · simp only [intervalIntegral.integral_const, integral_id, sub_zero, smul_eq_mul]
      ring
    · exact intervalIntegrable_const
    · exact intervalIntegral.intervalIntegrable_id
  simp only [hin]
  rw [intervalIntegral.integral_const_mul]
