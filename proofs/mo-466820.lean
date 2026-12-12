import OMAStatements.S_mo_466820
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_466820.main := by
  intro X
  constructor
  · intro h
    have hg : ∀ t ∈ Set.Ioi (0:ℝ), HasDerivAt (fun s => s * X s) 0 t := by
      intro t ht
      have ht' : (0:ℝ) < t := ht
      have h1 := (hasDerivAt_id' t).mul (h t ht')
      have e : 1 * X t + t * (-X t / t) = 0 := by
        have : t ≠ 0 := ht'.ne'
        field_simp
        ring
      rw [e] at h1
      exact h1
    obtain ⟨a, ha⟩ := (isOpen_Ioi (a := (0:ℝ))).exists_is_const_of_deriv_eq_zero
      (convex_Ioi 0).isPreconnected
      (fun t ht => (hg t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hg t ht).deriv)
    refine ⟨a, fun t ht => ?_⟩
    have := ha t ht
    field_simp
    linarith
  · rintro ⟨c, hc⟩ t ht
    have hev : (fun s => c / s) =ᶠ[nhds t] X := by
      filter_upwards [lt_mem_nhds ht] with s hs
      exact (hc s hs).symm
    have hd : HasDerivAt (fun s => c / s) (-(c / t) / t) t := by
      have h1 := (hasDerivAt_inv (ne_of_gt ht)).const_mul c
      have e1 : (fun y => c * y⁻¹) = fun s => c / s := by funext s; ring
      have e2 : c * -(t^2)⁻¹ = -(c/t)/t := by ring
      rw [e1, e2] at h1
      exact h1
    rw [hc t ht]
    exact hd.congr_of_eventuallyEq hev.symm
