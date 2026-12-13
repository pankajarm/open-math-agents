import OMAStatements.S_mo_359527
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_359527 in
theorem OMA.sol_aux_359527_one (φ χ h : ℝ → ℝ) (b x : ℝ)
    (hφ : Differentiable ℝ φ) (hχ : Differentiable ℝ χ) (hh : Continuous h) :
    HasDerivAt (greenIntegral φ χ h b) (greenDerivIntegral φ χ h b x) x := by
  have c1 : Continuous (fun y => φ y * h y) := hφ.continuous.mul hh
  have c2 : Continuous (fun y => χ y * h y) := hχ.continuous.mul hh
  have d1 : HasDerivAt (fun u => ∫ y in (0:ℝ)..u, φ y * h y) (φ x * h x) x :=
    (c1.integral_hasStrictDerivAt 0 x).hasDerivAt
  have d2' : HasDerivAt (fun u => ∫ y in b..u, χ y * h y) (χ x * h x) x :=
    (c2.integral_hasStrictDerivAt b x).hasDerivAt
  have d2 : HasDerivAt (fun u => ∫ y in u..b, χ y * h y) (-(χ x * h x)) x := by
    have : (fun u => ∫ y in u..b, χ y * h y) = fun u => -∫ y in b..u, χ y * h y := by
      funext u; exact intervalIntegral.integral_symm _ _
    rw [this]; exact d2'.neg
  have := ((hχ x).hasDerivAt.mul d1).add ((hφ x).hasDerivAt.mul d2)
  have key : greenDerivIntegral φ χ h b x =
      (deriv χ x * ∫ y in (0:ℝ)..x, φ y * h y) + χ x * (φ x * h x) +
      ((deriv φ x * ∫ y in x..b, χ y * h y) + φ x * -(χ x * h x)) := by
    unfold greenDerivIntegral; ring
  rw [key]
  exact this

open OMA.S_mo_359527 in
theorem OMA.solution : type_of% @OMA.S_mo_359527.main := by
  refine ⟨OMA.sol_aux_359527_one, ?_⟩
  intro φ χ h u b z lam hφ hχ hh hu hG x
  have h1 := OMA.sol_aux_359527_one φ χ h b x hφ hχ hh
  have hfun : greenIntegral φ χ h b = fun x => u x / (z - lam) := funext hG
  rw [hfun] at h1
  have h2 : HasDerivAt (fun x => u x / (z - lam)) (deriv u x / (z - lam)) x :=
    (hu x).hasDerivAt.div_const _
  exact h1.unique h2
