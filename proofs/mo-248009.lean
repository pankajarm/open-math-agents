import OMAStatements.S_mo_248009
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_248009.main := by
  intro T R S H B plusR plusS zeroR zeroS a ξ η left right cl pull eps alb
    ha hR hS hcomm hchart hcl he hal hinj
  apply hinj
  rw [he, hal]
  apply hcl
  intro t x
  have h := congrArg Prod.snd (hchart t (x, zeroR))
  simp only [OMA.S_mo_248009.changeChart, OMA.S_mo_248009.liftMap, ha, hR, hS] at h
  rw [hcomm] at h
  exact h
