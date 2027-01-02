import OMAStatements.S_mo_207984_c2
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

open OMA.S_mo_207984_c2

theorem OMA.solution : type_of% @OMA.S_mo_207984_c2.main := by
  intro K V _ _ _ T F E M L d r ψ factor center norm eigen simple
  have comm : T (F ψ) = F (T ψ) := by
    rw [factor, factor, map_smul]
  have h : T (F ψ) = r • F ψ := by
    rw [comm, eigen, map_smul]
  obtain ⟨a, ha⟩ := simple _ h
  have hm : M ψ = a * E ψ := by
    rw [center, ha, map_smul, smul_eq_mul]
  have ht : T ψ = (d * a^2) • ψ := by
    calc
      T ψ = d • F (F ψ) := factor ψ
      _ = d • F (a • ψ) := by rw [ha]
      _ = d • (a • (a • ψ)) := by rw [map_smul, ha]
      _ = (d * a^2) • ψ := by rw [smul_smul a, smul_smul, pow_two]
  have hr : r = d * a^2 := by
    have he := congrArg L (eigen.symm.trans ht)
    simpa only [map_smul, smul_eq_mul, norm, mul_one] using he
  refine ⟨⟨a, ha, hr, hm⟩, ?_⟩
  rw [hr, hm]
  ring
