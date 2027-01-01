import OMAStatements.S_mo_370914_c2
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.Logic.ExistsUnique

open OMA.S_mo_370914_c2 FreeAbelianGroup

theorem OMA.solution : type_of% @OMA.S_mo_370914_c2.main := by
  refine ⟨?_, fun _ _ => rfl, ?_⟩
  · let b : Nat → Core := fun i => ⟨[i+2], by simp⟩
    refine ⟨b,?_⟩
    intro i j h
    have he : b i = b j := of_injective h
    have hl : [i+2] = [j+2] := congrArg Subtype.val he
    simpa using hl
  intro A _ F compat
  let val (p : Core) := F p.val.sum (of ⟨p, le_rfl⟩)
  have agree (p : Core) (n : Nat) (h : p.val.sum ≤ n) :
      val p = F n (of ⟨p,h⟩) := by
    induction h with
    | refl => rfl
    | @step n h ih =>
      have c := DFunLike.congr_fun (compat n) (of ⟨p,h⟩)
      rw [AddMonoidHom.comp_apply, FreeAbelianGroup.map_of_apply] at c
      exact ih.trans c.symm
  refine ⟨lift val,?_,?_⟩
  · intro n
    apply lift_ext
    intro x
    rw [AddMonoidHom.comp_apply, FreeAbelianGroup.map_of_apply,lift_apply_of]
    exact agree x.val n x.property
  · intro G hg
    apply lift_ext
    intro x
    have h := DFunLike.congr_fun (hg x.val.sum) (of ⟨x,le_rfl⟩)
    rw [AddMonoidHom.comp_apply, FreeAbelianGroup.map_of_apply] at h
    rw [lift_apply_of]
    exact h
