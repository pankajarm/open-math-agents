import OMAStatements.S_mo_298302_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Module.Equiv.Basic

open OMA.S_mo_298302_c2

theorem OMA.solution : type_of% @OMA.S_mo_298302_c2.main := by
  intro H T _ _ _ _ N L e l ev i he hl hi hbound hr
  have lip (U V : T →ₗ[ℂ] T) (r : ℝ) (h : ∀ t, L (U t - V t) ≤ r * L t) (x : H) :
      N (compression ev i e U x - compression ev i e V x) ≤ r * N x := by
    have h' := (hbound (U (i x) - V (i x))).trans (h (i x))
    rw [hi,map_sub,LinearMap.sub_apply] at h'
    exact h'
  refine ⟨lip,?_⟩
  intro A U hU
  have compA (x : H) : compression ev i e U x = l (A.symm e) • A x := by
    rw [compression,hU,hr,map_smul]
  refine ⟨compA,?_⟩
  intro r hlt hclose
  have estimate (x : H) : N (x - l (A.symm e) • A x) ≤ r * N x := by
    have hu := lip LinearMap.id U r hclose x
    rw [compA,compression,LinearMap.id_apply,hr,hl,one_smul] at hu
    exact hu
  refine ⟨?_,estimate⟩
  intro hzero
  have h := estimate e
  rw [hzero,zero_smul,sub_zero,he,mul_one] at h
  exact (not_le.mpr hlt) h
