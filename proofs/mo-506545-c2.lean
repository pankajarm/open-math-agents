import OMAStatements.S_mo_506545_c2
import Mathlib.MeasureTheory.MeasurableSpace.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic

open OMA.S_mo_506545_c2

theorem OMA.solution : type_of% @OMA.S_mo_506545_c2.main := by
  intro inst block digit D W C hw hc hd
  have ev (E : ℕ → Set Joint) (h : ∀ n, MeasurableSet (E n)) :
      MeasurableSet (eventuallyAll E) :=
    MeasurableSet.iUnion fun k => MeasurableSet.iInter fun n => h (n+k)
  have hn : MeasurableSet (normal W C) := by
    apply MeasurableSet.iInter
    intro b
    apply MeasurableSet.union
    · apply MeasurableSet.compl
      apply MeasurableSet.iInter
      intro m
      exact ev _ (fun n => hw b n m)
    · apply MeasurableSet.iInter
      intro m
      exact ev _ (fun n => hc b n m)
  have hu : MeasurableSet (uniform D) := by
    apply MeasurableSet.iInter
    intro j
    apply MeasurableSet.iInter
    intro m
    exact ev _ (fun n => hd j n m)
  refine ⟨hn, hu, (normal W C ∩ (uniform D)ᶜ) ∪ (uniform D ∩ (normal W C)ᶜ),
    (hn.inter hu.compl).union (hu.inter hn.compl), ?_⟩
  ext q
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.ext_iff, Set.mem_image,
    Set.mem_union, Set.mem_inter_iff, Prod.exists]
  constructor
  · intro ne
    by_contra h
    apply ne
    intro x
    exact ⟨fun a => Classical.byContradiction fun b => h ⟨q,x, Or.inl ⟨a,b⟩, rfl⟩,
      fun b => Classical.byContradiction fun a => h ⟨q,x, Or.inr ⟨b,a⟩, rfl⟩⟩
  · rintro ⟨q',x,h,rfl⟩ he
    exact h.elim (fun a => a.2 ((he x).mp a.1)) (fun a => a.2 ((he x).mpr a.1))
