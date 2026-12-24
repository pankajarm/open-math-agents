import OMAStatements.S_mo_291637
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_291637.main := by
  intro A B C _ _ _ _ _ _ _ _ _ r m h
  by_contra hc
  push Not at hc
  have h1 : LinearMap.ker r ≤ LinearMap.range m := fun x hx => hc x hx
  have h2 := Submodule.finrank_mono h1
  have h3 := LinearMap.finrank_range_add_finrank_ker r
  have h4 := LinearMap.finrank_range_le m
  have h5 := Submodule.finrank_le (LinearMap.range r)
  omega
