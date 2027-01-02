import OMAStatements.S_mo_342050_c2
import Mathlib

open CategoryTheory Limits

universe u v

namespace CoEM

private lemma free_reflects {C : Type u} [Category.{v} C] (T : Monad C)
    [(T : C ⥤ C).ReflectsIsomorphisms] : T.free.ReflectsIsomorphisms where
  reflects {X Y} f hf := by
    have : IsIso (T.forget.map (T.free.map f)) := Functor.map_isIso _ _
    have : IsIso ((T : C ⥤ C).map f) := this
    exact isIso_of_reflects_iso f (T : C ⥤ C)

end CoEM

open CoEM in
theorem OMA.solution : type_of% @OMA.S_mo_342050_c2.main := by
  intro C _ T
  refine ⟨fun hL => ⟨fun {X Y} f hf => ?_⟩, fun hE hP hR => ?_⟩
  · have h0 : IsIso (T.forget.map (T.free.map f)) := hf
    have h1 : IsIso (T.free.map f) := isIso_of_reflects_iso _ T.forget
    have h2 : IsIso ((Comonad.comparison T.adj).map f) := by
      have : IsIso ((Comonad.forget T.adj.toComonad).map ((Comonad.comparison T.adj).map f)) := h1
      exact isIso_of_reflects_iso _ (Comonad.forget T.adj.toComonad)
    exact isIso_of_reflects_iso f (Comonad.comparison T.adj)
  · have := free_reflects T
    have hPF : Comonad.PreservesLimitOfIsCoreflexivePair T.free := ⟨fun A B f g hfg => by
      have : PreservesLimit (parallelPair f g) (T.free ⋙ T.forget) := hP A B f g hfg
      exact preservesLimit_of_reflects_of_preserves T.free T.forget⟩
    exact (Comonad.comonadicOfHasPreservesCoreflexiveEqualizersOfReflectsIsomorphisms T.adj).eqv
