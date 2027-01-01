import OMAStatements.S_mo_481073_c2
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.LinearAlgebra.TensorProduct.Associator

open OMA.S_mo_481073_c2

theorem OMA.solution : type_of% @OMA.S_mo_481073_c2.main := by
  intro A _ _ _ _ I p rot hp hs onP offP
  have formula (i : I) (z : unitary ℂ) : clutch (p i) z = z.val • p i + (1-p i) := by
    simp [clutch]
  have comp (i : I) (u v : ℂ) (h : u*v = 1) :
      (u • p i + (1-p i)) * (v • p i + (1-p i)) = 1 := by
    have ortho : p i * (1-p i) = 0 := by rw [mul_sub, mul_one, hp, sub_self]
    have ortho' : (1-p i) * p i = 0 := by rw [sub_mul, one_mul, hp, sub_self]
    have idemp : (1-p i) * (1-p i) = 1-p i := by rw [mul_sub, mul_one, ortho', sub_zero]
    rw [add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, hp, smul_smul, h,
      one_smul, smul_mul_assoc, ortho, smul_zero, mul_smul_comm, ortho', smul_zero, idemp]
    simp
  have eq (i : I) : rot i = clutch (p i) := by
    funext z
    rw [formula, ← onP, ← offP i z, ← mul_add]
    simp
  constructor
  · intro i
    refine ⟨?_, ?_, ?_, eq i⟩
    · rw [show clutch (p i) = fun z : unitary ℂ => z.val • p i + (1-p i) from funext (formula i)]
      exact (continuous_subtype_val.smul continuous_const).add continuous_const
    · rw [formula]
      simp
    · intro z
      rw [formula]
      change star _ * _ = 1 ∧ _ * star _ = 1
      rw [star_add, star_smul, hs, star_sub, star_one, hs]
      exact ⟨comp i _ _ z.property.1, comp i _ _ z.property.2⟩
  · intro K L _ _ gen cls H B genAll hH hB
    apply AddMonoidHom.ext
    intro x
    obtain ⟨i,j,rfl⟩ := genAll x
    rw [map_sub, map_sub, hH, hH, hB, hB, eq, eq, sub_sub_sub_cancel_right]
