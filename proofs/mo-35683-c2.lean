import OMAStatements.S_mo_35683_c2
import Mathlib.Order.Monotone.Basic
import Mathlib.Logic.ExistsUnique

open OMA.S_mo_35683_c2

theorem OMA.solution : type_of% @OMA.S_mo_35683_c2.main := by
  intro D B _ _ p mp
  constructor
  · constructor
    · intro h
      have moves (a b : B) (e : a ≤ b) (x : fiber p a) :
          ∃! y, x.val ≤ y ∧ p y = b :=
        h _ _ (by rw [x.property]; exact e)
      let F : maps p := fun a b e x =>
        ⟨(moves a b e x).exists.choose,(moves a b e x).exists.choose_spec.2⟩
      have above (a b : B) (e : a ≤ b) (x : fiber p a) :
          x.val ≤ (F a b e x).val := (moves a b e x).exists.choose_spec.1
      have eq (a b : B) (e : a ≤ b) (x : fiber p a) (y : fiber p b)
          (le : x.val ≤ y.val) : F a b e x = y := by
        apply Subtype.ext
        exact (moves a b e x).unique ⟨above a b e x,(F a b e x).property⟩ ⟨le,y.property⟩
      refine ⟨F,fun _ _ => eq _ _ le_rfl _ _ le_rfl,?_,?_⟩
      · intro a b c e k x
        exact (eq a c (le_trans e k) x _ (le_trans (above a b e x) (above b c k (F a b e x)))).symm
      intro a b x y
      constructor
      · intro le
        have cmp := mp le
        rw [x.property,y.property] at cmp
        exact ⟨cmp,eq _ _ cmp _ _ le⟩
      rintro ⟨k,rfl⟩
      exact above _ _ k x
    rintro ⟨F,_,_,rel⟩ x b h
    let X : fiber p (p x) := ⟨x,rfl⟩
    let y := F (p x) b h X
    refine ⟨y.val,⟨(rel _ _ X y).mpr ⟨h,rfl⟩,y.property⟩,?_⟩
    rintro z ⟨hz,pz⟩
    obtain ⟨k,e⟩ := (rel (p x) b X ⟨z,pz⟩).mp hz
    exact congrArg Subtype.val e.symm
  intro h onto C _ q mq
  constructor
  · intro same
    let f : B → C := fun b => q (onto b).choose
    have comp (x : D) : f (p x) = q x := same _ _ (onto _).choose_spec
    refine ⟨f,⟨?_,comp⟩,?_⟩
    · intro a b hab
      obtain ⟨x,rfl⟩ := onto a
      obtain ⟨y,⟨le,e⟩,_⟩ := h x b hab
      rw [← e,comp,comp]
      exact mq le
    intro g hg
    funext b
    obtain ⟨x,rfl⟩ := onto b
    exact (hg.2 x).trans (comp x).symm
  rintro ⟨f,⟨_,hf⟩,_⟩ x y e
  rw [← hf,← hf,e]
