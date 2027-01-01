import OMAStatements.S_mo_454344_c2
import Mathlib.Logic.ExistsUnique

open OMA.S_mo_454344_c2

theorem OMA.solution : type_of% @OMA.S_mo_454344_c2.main := by
  intro k Y
  constructor
  · intro p
    constructor
    · intro h
      have hex (i : Fin k) : ∃ y, p i = some y := by
        cases e : p i with
        | none => exact (h ⟨i,e⟩).elim
        | some y => exact ⟨y,rfl⟩
      let t := fun i => Classical.choose (hex i)
      have ht : ∀ i, p i = some (t i) := fun i => Classical.choose_spec (hex i)
      refine ⟨t,funext ht,?_⟩
      intro s hs
      funext i
      exact Option.some.inj ((congrFun hs i).symm.trans (ht i))
    · rintro ⟨t,rfl,_⟩ ⟨i,hi⟩
      cases hi
  intro Z f compat
  let support (p : Fin k → Option Y) := fun i => p i ≠ none
  have ok (p : Fin k → Option Y) (m : mixed p) : proper (support p) := by
    obtain ⟨i,h⟩ := m
    exact ⟨i,fun hn => hn h⟩
  have incl (p : Fin k → Option Y) : fits p (support p) := fun _ h => h
  refine ⟨fun p m => f (support p) (ok p m) p (incl p),?_,?_⟩
  · intro S hs p h m
    exact compat _ S _ hs h p _ h
  · intro g hg
    funext p m
    exact hg _ (ok p m) p (incl p) m
