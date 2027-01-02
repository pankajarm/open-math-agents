import OMAStatements.S_mo_344821_c2
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.LinearMap.Basic

open OMA.S_mo_344821_c2

theorem OMA.solution : type_of% @OMA.S_mo_344821_c2.main := by
  intro N a b c ha hab hbc hc K X _ V _ _ ρ S T
  have cut : ∀ d, S d ↔ T d ∧ d.2.1 ≠ b := by
    intro d
    dsimp [S,T,pieri]
    omega
  let g : sections V T →ₗ[K] sections V S :=
    { toFun := fun w i => w ⟨i.val,((cut _).mp i.property).1⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let f : sections V S →ₗ[K] sections V T :=
    { toFun := fun v j => if h : j.val.2.1 = b then 0 else
        v ⟨j.val,(cut _).mpr ⟨j.property,h⟩⟩
      map_add' := by
        intro v w
        funext j
        by_cases h : j.val.2.1 = b <;> simp [h]
      map_smul' := by
        intro k v
        funext j
        by_cases h : j.val.2.1 = b <;> simp [h] }
  have left : Function.LeftInverse g f := by
    intro v
    funext i
    have h := ((cut _).mp i.property).2
    simp [f,g,h]
  refine ⟨f,g,left,left.injective,?_,?_⟩
  · intro x v
    funext j
    by_cases h : j.val.2.1 = b <;> simp [f,h]
  intro w
  constructor
  · rintro ⟨v,rfl⟩ j h
    simp [f,h]
  · intro z
    refine ⟨g w, ?_⟩
    funext j
    by_cases h : j.val.2.1 = b
    · simp [f,h,z j h]
    · simp [f,g,h]
