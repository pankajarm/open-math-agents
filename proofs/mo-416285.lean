import OMAStatements.S_mo_416285
import Mathlib


namespace OMA.W210

open OMA.S_mo_416285 in
theorem notUnit (f : S) (hf : MvPowerSeries.constantCoeff f = 0) : ¬ IsUnit f := by
  intro h
  have := h.map MvPowerSeries.constantCoeff
  rw [hf] at this
  exact not_isUnit_zero this

end OMA.W210

open OMA.S_mo_416285 in
theorem OMA.solution : type_of% @OMA.S_mo_416285.main := by
  have hXd : MvPowerSeries.pderiv ℚ false X = 1 := MvPowerSeries.pderiv_X_self
  have hXd' : MvPowerSeries.pderiv ℚ true X = 0 := MvPowerSeries.pderiv_X_of_ne (by decide)
  have hYd : MvPowerSeries.pderiv ℚ true Y = 1 := MvPowerSeries.pderiv_X_self
  have hYd' : MvPowerSeries.pderiv ℚ false Y = 0 := MvPowerSeries.pderiv_X_of_ne (by decide)
  have hX0 : X ≠ 0 := fun h => one_ne_zero (by rw [← hXd, h, map_zero] : (1:S) = 0)
  have hY0 : Y ≠ 0 := fun h => one_ne_zero (by rw [← hYd, h, map_zero] : (1:S) = 0)
  have cX : MvPowerSeries.constantCoeff X = 0 := MvPowerSeries.constantCoeff_X _
  have cY : MvPowerSeries.constantCoeff Y = 0 := MvPowerSeries.constantCoeff_X _
  refine ⟨⟨hX0, OMA.W210.notUnit _ cX, ?_⟩, ⟨hY0, OMA.W210.notUnit _ cY, ?_⟩,
    ⟨mul_ne_zero hX0 hY0, OMA.W210.notUnit _ (by simp [cX]), ?_⟩⟩
  · refine ⟨Y + X^2, ?_⟩
    simp only [D, hXd, hXd']
    ring
  · refine ⟨Y*(1+Y), ?_⟩
    simp only [D, hYd, hYd']
    ring
  · refine ⟨(Y+X^2) + Y*(1+Y), ?_⟩
    simp only [D, Derivation.leibniz, hXd, hXd', hYd, hYd', smul_eq_mul]
    ring

