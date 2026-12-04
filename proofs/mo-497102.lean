import OMAStatements.S_mo_497102
import Mathlib


open CategoryTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_497102.main) := by
  intro h
  have key := ((h.1 (ULift.{u_1} ℚ) (ULift.{u_1} ℚ)).2.2.1) (ModuleCat.of (ULift.{u_1} ℚ) PUnit.{u_1+1})
  apply key
  have hz : Limits.IsZero (ModuleCat.of (ULift.{u_1} ℚ) PUnit.{u_1+1}) := by
    rw [Limits.IsZero.iff_id_eq_zero]
    ext x
  unfold OMA.S_mo_497102.grade
  rw [sInf_eq_top]
  rintro _ ⟨i, rfl, hi⟩
  apply absurd hi
  rw [not_not]
  refine subsingleton_of_forall_eq 0 (fun e => ?_)
  rw [← Abelian.Ext.mk₀_id_comp e, hz.eq_of_src (𝟙 _) 0, Abelian.Ext.mk₀_zero, Abelian.Ext.zero_comp]

