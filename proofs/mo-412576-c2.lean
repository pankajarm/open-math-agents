import OMAStatements.S_mo_412576_c2
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Count

open OMA.S_mo_412576_c2

private lemma adjacent (b : Bool) (t : List Bool) :
    b :: t = List.replicate (t.length + 1) b ∨
    ∃ u v : List Bool, ∃ c : Bool, b :: t = u ++ c :: (!c) :: v := by
  induction t generalizing b with
  | nil => exact Or.inl rfl
  | cons a t ih =>
    by_cases h : a = b
    · subst a
      rcases ih b with flat | ⟨u,v,c,e⟩
      · left
        exact congrArg (List.cons b) flat
      · exact Or.inr ⟨b::u,v,c,congrArg (List.cons b) e⟩
    · have ha : a = !b := by cases a <;> cases b <;> simp_all
      subst a
      exact Or.inr ⟨[],t,b,rfl⟩

private lemma reduceWord (w : List Bool) (h : 2 * w.count true = w.length) :
    Cancels w := by
  cases w with
  | nil => exact .empty
  | cons b t =>
    rcases adjacent b t with flat | ⟨u,v,c,e⟩
    · rw [flat] at h
      cases b <;> simp [List.count_replicate] at h <;> omega
    · rw [e] at h ⊢
      refine Cancels.pair u v c (reduceWord (u ++ v) ?_)
      cases c <;> simp at h ⊢ <;> omega
termination_by w.length
decreasing_by
  subst w
  rw [e]
  simp
  omega

theorem OMA.solution : type_of% @OMA.S_mo_412576_c2.main := by
  have criterion (w : List Bool) : Cancels w ↔ 2 * w.count true = w.length := by
    refine ⟨?_, reduceWord w⟩
    intro h
    induction h with
    | empty => rfl
    | pair u v b _ ih =>
      cases b <;> simp at ih ⊢ <;> omega
  refine ⟨criterion, ?_, ?_⟩
  · intro n k hk x
    rw [criterion]
    simp [braid, List.count_replicate]
    omega
  · rintro ⟨u,h⟩
    have a := (criterion _).mp ((h false false).mpr rfl)
    have b := (criterion _).mp ((h true false).mpr rfl)
    simp at a b
    omega
