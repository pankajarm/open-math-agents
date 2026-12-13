import OMAStatements.S_mo_198037
import Mathlib
-- Credit: @pankajarm

open CategoryTheory CategoryTheory.Limits OMA.S_mo_198037

theorem OMA.x202_noobj (s : Fork f0 f1) (x : s.pt) : False := by
  have h := congrArg (fun F : s.pt ⟶ TwoCat => F.toFunctor.obj x) s.condition
  change (f0.toFunctor.obj (s.ι.toFunctor.obj x)) = f1.toFunctor.obj (s.ι.toFunctor.obj x) at h
  cases h

theorem OMA.solution : type_of% @OMA.S_mo_198037.main := by
  refine ⟨Fork.IsLimit.mk _ (fun s => ?_) (fun s => ?_) (fun s m hm => ?_)⟩
  · exact Functor.toCatHom
      { obj := fun x => (OMA.x202_noobj s x).elim
        map := fun {x _} _ => (OMA.x202_noobj s x).elim
        map_id := fun x => (OMA.x202_noobj s x).elim
        map_comp := fun {x _ _} _ _ => (OMA.x202_noobj s x).elim }
  · apply Cat.ext
    apply CategoryTheory.Functor.ext
    · intro x; exact (OMA.x202_noobj s x).elim
    · intro x; exact (OMA.x202_noobj s x).elim
  · apply Cat.ext
    apply CategoryTheory.Functor.ext
    · intro x; exact (OMA.x202_noobj s x).elim
    · intro x; exact (OMA.x202_noobj s x).elim
