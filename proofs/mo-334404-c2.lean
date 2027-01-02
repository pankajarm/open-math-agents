import OMAStatements.S_mo_334404_c2
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Group.Defs

open OMA.S_mo_334404_c2

private theorem cover (w : List Letter) (p : Dart) : p ∈ turns (tailWord w) := by
  have t : ∀ d : Dart, d ∈ turns (tailWord []) := by decide
  have h := t p
  simp only [tailWord, turns, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  grind

private theorem reduced {G : Type} [Group G] (g : Letter → G) (a : ∀ i, g i = 1)
    (w : List Letter) : value g w = 1 := by
  induction w with
  | nil => rfl
  | cons i w ih => simp [value, a, ih]

theorem OMA.solution : type_of% @OMA.S_mo_334404_c2.main := by
  intro w
  refine ⟨?_, cover w, ?_⟩
  · intro G _ g d
    constructor
    · rintro ⟨a,b⟩
      exact ⟨a, by simpa [reduced g a] using b⟩
    · rintro ⟨a,b⟩
      exact ⟨a, by simp [b, reduced g a]⟩
  · intro test
    obtain ⟨face, next, onto, step⟩ := test (cover w)
    let d : Fin 5 → Dart := fun i => Classical.choose (onto i)
    have rep (i : Fin 5) : face (d i) = i := Classical.choose_spec (onto i)
    let f := fun p : Fin 5 × Bool => if p.2 then next (d p.1) else d p.1
    have index (i : Fin 5) (b : Bool) : face (f (i,b)) = i := by
      cases b <;> simp [f, (step (d i)).2.2, rep]
    have inj : Function.Injective f := by
      rintro ⟨i,b⟩ ⟨j,c⟩ h
      have e := (index i b).symm.trans ((congrArg face h).trans (index j c))
      subst j
      cases b <;> cases c
      · rfl
      · exact False.elim ((step (d i)).1 (congrArg Prod.fst h.symm))
      · exact False.elim ((step (d i)).1 (congrArg Prod.fst h))
      · rfl
    have bad := Fintype.card_le_of_injective f inj
    simp [Dart, Letter, Fintype.card_prod] at bad
