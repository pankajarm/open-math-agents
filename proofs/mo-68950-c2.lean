import OMAStatements.S_mo_68950_c2
import Mathlib.Data.Finset.Max
import Mathlib.Logic.ExistsUnique

open OMA.S_mo_68950_c2

private theorem bigger {B : Type} [LinearOrder B] (s t : Finset B) (h : s ≠ t) :
    above s t ∨ above t s := by
  let D := (s \ t) ∪ (t \ s)
  have ne : D.Nonempty := by
    by_contra hn
    apply h
    ext a
    constructor
    · intro ha
      by_contra ht
      exact hn ⟨a,Finset.mem_union.mpr (.inl (Finset.mem_sdiff.mpr ⟨ha,ht⟩))⟩
    · intro ha
      by_contra hs
      exact hn ⟨a,Finset.mem_union.mpr (.inr (Finset.mem_sdiff.mpr ⟨ha,hs⟩))⟩
  let m := D.max' ne
  rcases Finset.mem_union.mp (D.max'_mem ne) with sm|tm
  · obtain ⟨a,b⟩ := Finset.mem_sdiff.mp sm
    left
    refine ⟨m,a,b,fun y hy hn => lt_of_le_of_ne (D.le_max' y ?_) ?_⟩
    · exact Finset.mem_union.mpr (.inr (Finset.mem_sdiff.mpr ⟨hy,hn⟩))
    · exact fun e => b (by rw [e] at hy; exact hy)
  · obtain ⟨a,b⟩ := Finset.mem_sdiff.mp tm
    right
    refine ⟨m,a,b,fun y hy hn => lt_of_le_of_ne (D.le_max' y ?_) ?_⟩
    · exact Finset.mem_union.mpr (.inl (Finset.mem_sdiff.mpr ⟨hy,hn⟩))
    · exact fun e => b (by rw [e] at hy; exact hy)

theorem OMA.solution : type_of% @OMA.S_mo_68950_c2.main := by
  intro B X I _ c inj P pairs
  have point (i : I) : ∃ x, P i x ∧ ∀ y, P i y → x ≠ y → above (c x) (c y) := by
    obtain ⟨x,y,ne,H⟩ := pairs i
    rcases bigger (c x) (c y) (fun e => ne (inj e)) with a|a
    · refine ⟨x,(H x).mpr (.inl rfl),?_⟩
      intro z hz nz
      rw [((H z).mp hz).resolve_left (Ne.symm nz)]
      exact a
    · refine ⟨y,(H y).mpr (.inr rfl),?_⟩
      intro z hz nz
      rw [((H z).mp hz).resolve_right (Ne.symm nz)]
      exact a
  let f := fun i => Classical.choose (point i)
  have hf := fun i => Classical.choose_spec (point i)
  refine ⟨f,hf,?_⟩
  intro g hg
  funext i
  by_contra ne
  obtain ⟨a,ha,na,la⟩ := (hg i).2 _ (hf i).1 ne
  obtain ⟨b,hb,nb,lb⟩ := (hf i).2 _ (hg i).1 (Ne.symm ne)
  exact (lt_asymm (la b hb nb)) (lb a ha na)
