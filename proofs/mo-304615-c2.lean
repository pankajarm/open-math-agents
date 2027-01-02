import OMAStatements.S_mo_304615_c2
import Mathlib.Algebra.Field.Basic

open OMA.S_mo_304615_c2

theorem OMA.solution : type_of% @OMA.S_mo_304615_c2.main := by
  intro R inst m n f A B u
  refine ⟨?_,?_,?_⟩
  · intro h
    refine ⟨?_,fun x => h (f x)⟩
    intro i v w e
    funext j
    obtain ⟨y,t⟩ := j
    have p := h y i (fun k => v ⟨y,k⟩) (fun k => w ⟨y,k⟩)
      (funext fun k => congrFun e ⟨y,k⟩)
    exact congrFun p t
  · intro h
    refine ⟨?_,fun x => h (f x)⟩
    intro i
    constructor
    · rintro v hv ⟨z,hz⟩
      have ex (y : Fin n) := (h y i).1 (fun k => v ⟨y,k⟩)
        (funext fun k => congrFun hv ⟨y,k⟩)
        ⟨fun k => z ⟨y,k⟩,funext fun k => congrFun hz ⟨y,k⟩⟩
      exact ⟨fun j => Classical.choose (ex j.1) j.2,
        funext fun j => congrFun (Classical.choose_spec (ex j.1)) j.2⟩
    · intro w hw
      have ex (y : Fin n) := (h y i).2 (fun k => w ⟨y,k⟩)
        (funext fun k => congrFun hw ⟨y,k⟩)
      have ex' (y : Fin n) := Classical.choose_spec (ex y)
      have res (y : Fin n) := Classical.choose_spec (ex' y)
      exact ⟨fun j => Classical.choose (ex j.1) j.2,
        fun j => Classical.choose (ex' j.1) j.2,
        funext fun j => congrFun (res j.1).1 j.2,
        fun j => (res j.1).2 j.2⟩
  · intro onto
    constructor
    · refine ⟨?_, fun h x => h (f x)⟩
      intro h y
      obtain ⟨x,rfl⟩ := onto y
      exact h x
    · refine ⟨?_, fun h x => h (f x)⟩
      intro h y
      obtain ⟨x,rfl⟩ := onto y
      exact h x
