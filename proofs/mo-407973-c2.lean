import OMAStatements.S_mo_407973_c2
import Mathlib.CategoryTheory.Triangulated.Pretriangulated

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Preadditive CategoryTheory.Category

theorem OMA.solution : type_of% @OMA.S_mo_407973_c2.main := by
  intro C _ _ _ _ _ _ T hT X Y u v hu hv
  obtain ⟨a, ha⟩ := T.coyoneda_exact₁ hT u hu
  obtain ⟨b, hb⟩ := T.yoneda_exact₂ hT v hv
  refine ⟨a,b,ha.symm,hb.symm,?_⟩
  intro w
  constructor
  · rintro ⟨a',b',ha',hb',rfl⟩
    obtain ⟨d, hd⟩ := T.coyoneda_exact₃ hT (a'-a) (by rw [sub_comp, ha', ha, sub_self])
    obtain ⟨e, he⟩ := T.yoneda_exact₃ hT (b'-b) (by rw [comp_sub, hb', hb, sub_self])
    refine ⟨d,e,?_⟩
    have hd' : d ≫ v = a' ≫ b' - a ≫ b' := by
      rw [← hb', ← assoc, ← hd, sub_comp]
    have he' : u ≫ e = a ≫ b' - a ≫ b := by
      rw [ha, assoc, ← he, comp_sub]
    rw [hd', he']
    abel
  · rintro ⟨d,e,rfl⟩
    have zero := comp_distTriang_mor_zero₂₃ T hT
    refine ⟨a + d ≫ T.mor₂, b + T.mor₃ ≫ e, ?_, ?_, ?_⟩
    · rw [add_comp, assoc, zero, comp_zero, add_zero, ha]
    · rw [comp_add, ← assoc, zero, zero_comp, add_zero, hb]
    · rw [comp_add, add_comp, add_comp, assoc d, ← hb, ← assoc a, ← ha,
        ← assoc (d ≫ T.mor₂), assoc d T.mor₂ T.mor₃, zero, comp_zero, zero_comp, add_zero]
