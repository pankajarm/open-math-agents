import OMAStatements.S_mo_311149_c2
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Logic.ExistsUnique

open OMA.S_mo_311149_c2

theorem OMA.solution : type_of% @OMA.S_mo_311149_c2.main := by
  intro K _ m n hm hn
  have ht (z : V K (min m n)) : high m (tail m n z) = z := by
    funext i
    unfold high tail
    rw [dif_pos (by dsimp only; omega)]
    exact congrArg z (Fin.ext (by simp))
  refine ⟨?_,?_,?_,?_,?_,by simp,by omega⟩
  · intro a x y
    refine ⟨?_,rfl,rfl⟩
    funext i
    by_cases e : m ≤ i.val <;> simp [shift,e]
  · intro v
    let x : V K n := fun i => if h : i.val < m then v ⟨i.val,by omega⟩ else 0
    refine ⟨x,?_⟩
    funext i
    unfold low x
    rw [dif_pos (by dsimp only; omega)]
  · intro x y
    constructor
    · intro h
      let z : V K n := fun i => if e : i.val+m < n then (x-y) ⟨i.val+m,e⟩ else 0
      refine ⟨z,?_⟩
      funext i
      by_cases hi : m ≤ i.val
      · unfold shift z
        rw [dif_pos hi,dif_pos (by dsimp only; omega)]
        exact congrArg (x-y) (Fin.ext (by simp; omega))
      rw [shift,dif_neg hi,Pi.sub_apply,eq_comm,sub_eq_zero]
      exact congrFun h ⟨i.val,by omega⟩
    rintro ⟨z,hz⟩
    funext j
    let i : Fin n := ⟨j.val,by omega⟩
    have e := congrFun hz i
    rw [shift,dif_neg (by unfold i; simp; omega),Pi.sub_apply] at e
    exact sub_eq_zero.mp e.symm
  · intro z
    refine ⟨ht z,?_⟩
    funext i
    unfold shift
    split
    · unfold tail
      rw [dif_neg (by dsimp only; omega)]
      rfl
    rfl
  · intro x hx
    refine ⟨high m x,?_,?_⟩
    · funext i
      unfold tail
      split
      · unfold high
        exact congrArg x (Fin.ext (by simp; omega))
      · have e := congrFun hx ⟨i.val+m,by omega⟩
        simp [shift] at e
        exact e.symm
    intro z hz
    rw [← hz,ht]
