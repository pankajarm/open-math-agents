import OMAStatements.S_mo_496152_c2
import Mathlib.Data.List.Chain

open OMA.S_mo_496152_c2

theorem OMA.solution : type_of% @OMA.S_mo_496152_c2.main := by
  intro A inv a b c ii fixed ab ac bc R w h
  have choose : ∀ p q : A, ∃ x, (x = a ∨ x = b ∨ x = c) ∧ x ≠ p ∧ x ≠ q := by
    intro p q
    by_cases ap : a = p
    · subst p
      by_cases bq : b = q
      · subst q
        exact ⟨c,Or.inr (Or.inr rfl),Ne.symm ac,Ne.symm bc⟩
      exact ⟨b,Or.inr (Or.inl rfl),Ne.symm ab,bq⟩
    by_cases aq : a = q
    · subst q
      by_cases bp : b = p
      · subst p
        exact ⟨c,Or.inr (Or.inr rfl),Ne.symm bc,Ne.symm ac⟩
      exact ⟨b,Or.inr (Or.inl rfl),bp,Ne.symm ab⟩
    exact ⟨a,Or.inl rfl,ap,aq⟩
  obtain ⟨x,hx,front,back⟩ := choose (inv (w.head?.getD a)) (inv (w.getLast?.getD a))
  have good : List.IsChain R (x::w) := by
    apply List.isChain_cons.mpr
    refine ⟨?_,h⟩
    intro y e hy
    change w.head? = some y at e
    apply front
    rw [e]
    change x = inv y
    rw [← hy,ii]
  have ends : ∀ z ∈ (x::w).getLast?, inv z ≠ x := by
    intro z hz
    by_cases emp : w = []
    · subst w
      simp at hz
      subst z
      exact fixed x
    change ([x] ++ w).getLast? = some z at hz
    rw [List.getLast?_append_of_ne_nil _ emp] at hz
    apply Ne.symm
    rw [hz] at back
    exact back
  refine ⟨x,hx,ends,?_⟩
  intro n
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    rw [copies,List.length_append,ih.2,List.length_cons,Nat.succ_mul]
    refine ⟨List.isChain_append.mpr ⟨ih.1,good,?_⟩,rfl⟩
    intro z hz y hy
    simp at hy
    subst y
    cases n with
    | zero => simp [copies] at hz
    | succ m =>
      rw [copies,List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hz
      exact ends z hz
