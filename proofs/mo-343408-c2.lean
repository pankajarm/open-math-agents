import OMAStatements.S_mo_343408_c2
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Group.Prod

open OMA.S_mo_343408_c2

theorem OMA.solution : type_of% @OMA.S_mo_343408_c2.main := by
  intro R M W k _ _ _ _ d b
  let unpack := fun x : DualPoint R M k =>
    (((fun t => (x.1 t).1),x.2), fun t => (x.1 t).2)
  refine ⟨⟨?_,fun x => ⟨unpack x,rfl⟩⟩,?_,?_⟩
  · intro x y h
    exact congrArg unpack h
  · intro x f
    constructor
    · rintro ⟨one,add,mul,bd,h⟩
      refine ⟨⟨congrArg Prod.fst one,fun u v => congrArg Prod.fst (add u v),
        fun u v => congrArg Prod.fst (mul u v), fun m => congrArg Prod.fst (bd m),h⟩,
        rfl,⟨fun u v => congrArg Prod.snd (add u v),
        fun u v => congrArg Prod.snd (mul u v)⟩,?_⟩
      intro m
      have hz : f (d m) = 0 := congrArg Prod.snd (bd m)
      rw [hz,add_zero]
    · rintro ⟨⟨one,add,mul,bd,h⟩,_,⟨af,mf⟩,kill⟩
      have h1 : f 1 = 0 := by
        have h0 := mf 1 1
        rw [one,one_mul] at h0
        exact (add_left_cancel (by simpa only [add_zero,one_mul] using h0.symm :
          f 1 + f 1 = f 1 + 0))
      refine ⟨Prod.ext one h1,fun u v => Prod.ext (add u v) (af u v),
        fun u v => Prod.ext (mul u v) (mf u v),?_,h⟩
      intro m
      apply Prod.ext (bd m)
      exact add_left_cancel ((kill m).symm.trans (add_zero _).symm)
  · intro x y f g h
    constructor
    · rintro ⟨eq,hd,hv⟩
      refine ⟨⟨funext fun t => congrArg Prod.fst (congrFun eq t), hd, hv⟩,?_⟩
      intro t
      have ht : f t = g t := congrArg Prod.snd (congrFun eq t)
      rw [ht,add_comm]
    · rintro ⟨⟨eq,hd,hv⟩,comm⟩
      refine ⟨?_,hd,hv⟩
      funext t
      exact Prod.ext (congrFun eq t) (add_left_cancel ((comm t).trans (add_comm _ _)))
