import OMAStatements.S_mo_310447
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_310447 in
theorem OMA.solution : type_of% @OMA.S_mo_310447.main := by
  intro k G V _ _ _ _ _ _
  refine ⟨
    { toFun := fun f => ⟨f.1 1, fun g => f.2 g 1⟩
      map_add' := fun f g => rfl
      map_smul' := fun c f => rfl
      invFun := fun v => ⟨LinearMap.toSpanSingleton k V v.1, fun g c => by
        simp only [LinearMap.toSpanSingleton_apply]
        rw [smul_comm g c v.1, v.2 g]⟩
      left_inv := fun f => by
        apply Subtype.ext
        apply LinearMap.ext_ring
        simp
      right_inv := fun v => by
        apply Subtype.ext
        simp }, fun f => rfl⟩
