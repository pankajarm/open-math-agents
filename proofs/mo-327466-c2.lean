import OMAStatements.S_mo_327466_c2
import Mathlib.Init

open OMA.S_mo_327466_c2

open Ty Expr

theorem OMA.solution : type_of% @OMA.S_mo_327466_c2.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G a
    constructor
    · intro h
      induction h with
      | hyp h => exact ⟨_, .v (⟨_, h⟩ : Subtype G)⟩
      | k x y => exact ⟨_, .k x y⟩
      | s x y z => exact ⟨_, .s x y z⟩
      | mp _ _ h i =>
        obtain ⟨_,h⟩ := h
        obtain ⟨_,i⟩ := i
        exact ⟨_,.ap h i⟩
    · rintro ⟨t,h⟩
      induction h with
      | v x => exact .hyp x.property
      | k x y => exact .k x y
      | s x y z => exact .s x y z
      | ap _ _ h i => exact .mp h i
  · intro G a b
    constructor
    · intro h
      induction h with
      | @hyp t h =>
        rcases h with rfl | hg
        · exact .mp (.mp (.s t (arr t t) t) (.k t _)) (.k t t)
        · exact .mp (.k _ _) (.hyp hg)
      | k x y => exact .mp (.k _ _) (.k x y)
      | s x y z => exact .mp (.k _ _) (.s x y z)
      | mp _ _ h i => exact .mp (.mp (.s _ _ _) h) i
    · intro h
      have wk : ∀ t, Pr G t → Pr (fun c => c = a ∨ G c) t := by
        intro t d
        induction d with
        | hyp ht => exact .hyp (.inr ht)
        | k x y => exact .k x y
        | s x y z => exact .s x y z
        | mp _ _ e f => exact .mp e f
      exact .mp (wk _ h) (.hyp (.inl rfl))
  · intro X g a b e h
    induction h with
    | v x =>
      cases x with
      | none => exact .ap (.ap (.s a (arr a a) a) (.k a _)) (.k a a)
      | some y => exact .ap (.k _ _) (.v y)
    | k x y => exact .ap (.k _ _) (.k x y)
    | s x y z => exact .ap (.k _ _) (.s x y z)
    | ap _ _ h i => exact .ap (.ap (.s _ _ _) h) i
  · intro X t e
    induction e with
    | v x =>
      cases x with
      | none => exact .join (.s k k t) (.k t (ap k t))
      | some x => exact .k (v x) t
    | k => exact .k k t
    | s => exact .k s t
    | ap f u h i => exact .join (.s _ _ _) (.app h i)
