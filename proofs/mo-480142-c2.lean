import OMAStatements.S_mo_480142_c2
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Logic.ExistsUnique

open OMA.S_mo_480142_c2

theorem OMA.solution : type_of% @OMA.S_mo_480142_c2.main := by
  intro R A B X Y _ _ _ _ _ _ _ _ _ e f i r I S hi hI he hf hfull
  intro Z _ _ b
  let g : B →ₗ[R] B →ₗ[R] Z := {
    toFun := fun u => (b (r u)).comp r
    map_add' := by
      intro u v
      apply LinearMap.ext
      intro w
      simp
    map_smul' := by
      intro t u
      apply LinearMap.ext
      intro w
      simp }
  obtain ⟨L,hL,unique⟩ := hfull Z g
  refine ⟨L.comp I,?_,?_⟩
  · intro u v
    rw [LinearMap.comp_apply, he, hL]
    change b (r (i u)) (r (i v)) = b u v
    rw [hi,hi]
  · intro M hM
    have h : M.comp S = L := by
      apply unique
      intro u v
      rw [LinearMap.comp_apply, hf, hM]
      rfl
    apply LinearMap.ext
    intro x
    rw [LinearMap.comp_apply, ← h, LinearMap.comp_apply, hI]
