import OMAStatements.S_mo_432526
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_432526.main := by
  intro E F _ _ _ _ _ _ n D J hJ T
  have h1 := LinearMap.finrank_range_add_finrank_ker T
  have h2 := LinearMap.finrank_range_add_finrank_ker D
  have h3 := LinearMap.finrank_range_add_finrank_ker J
  rw [LinearMap.range_eq_top.2 hJ, finrank_top, Module.finrank_fin_fun] at h3
  omega
