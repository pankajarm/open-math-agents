import OMAStatements.S_mo_186470_c2
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

open OMA.S_mo_186470_c2

theorem OMA.solution : type_of% @OMA.S_mo_186470_c2.main := by
  intro C J P _ _ m F aj n i hm size free sep embed p x y eq
  have eq' := congrArg i eq
  change i (n (aj x - aj p)) = i (n (aj y - aj p)) at eq'
  rw [embed,embed] at eq'
  have h := sub_left_inj.mp eq'
  let D := fun a b => List.replicate m a ++ F b
  have len (a b : C) : (D a b).length = 2*m := by
    simp only [D,List.length_append,List.length_replicate,size]
    omega
  have equal : divisor aj (D x y) = divisor aj (D y x) := by
    unfold proj at h
    have cross := sub_eq_sub_iff_add_eq_add.mp h
    simpa only [D,divisor,List.map_append,List.sum_append] using cross
  have perm := sep _ _ (len x y) (len y x) equal
  have hx : x ∈ D x y :=
    List.mem_append.mpr (.inl (List.mem_replicate.mpr ⟨Nat.ne_of_gt hm,rfl⟩))
  have hy : x ∈ D y x := perm.mem_iff.mp hx
  rcases List.mem_append.mp hy with hy | hy
  · exact List.eq_of_mem_replicate hy
  · exact (free x hy).elim
