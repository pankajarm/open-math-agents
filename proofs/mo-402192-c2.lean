import OMAStatements.S_mo_402192_c2
import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Logic.ExistsUnique

open OMA.S_mo_402192_c2

private theorem desc {P : Type} [AddCommGroup P] (F : ℤ → ℤ → P) :
    bil F ↔ ∃! f : ℤ →+ P, pull f = F := by
  constructor
  · rintro ⟨h,k⟩
    let f : ℤ →+ P := {
      toFun := fun i => F i 1
      map_zero' := by simpa using h 0 0 1
      map_add' := fun x y => h x y 1 }
    refine ⟨f,?_,?_⟩
    · funext x y
      let g : ℤ →+ P := {
        toFun := F x
        map_zero' := by simpa using k x 0 0
        map_add' := k x }
      have e : f (y • x) = g (y • (1 : ℤ)) := by
        rw [map_zsmul, map_zsmul]
        rfl
      change f (x*y) = g y
      simpa [mul_comm y x] using e
    · intro t ht
      apply AddMonoidHom.ext
      intro x
      change t x = F x 1
      simpa [pull] using congrFun (congrFun ht x) 1
  · rintro ⟨f,rfl,_⟩
    unfold bil pull
    exact ⟨fun _ _ _ => by rw [add_mul, map_add],
      fun _ _ _ => by rw [mul_add, map_add]⟩

theorem OMA.solution : type_of% @OMA.S_mo_402192_c2.main := by
  intro P A _ _
  refine ⟨desc,?_,fun _ _ _ _ => rfl⟩
  intro f g α
  rw [desc]
  constructor
  · rintro ⟨h,t⟩
    exact ⟨AddMonoidHom.ext (fun x => by simpa [pull] using h x 1), t⟩
  · rintro ⟨rfl,t⟩
    exact ⟨fun _ _ => rfl,t⟩
