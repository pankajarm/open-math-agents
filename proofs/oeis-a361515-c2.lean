import OMAStatements.S_oeis_a361515_c2
import Mathlib.Data.Nat.Find

open OMA.S_oeis_a361515_c2


private theorem spec (f : Nat → Nat) (n k : Nat) (hk : 1 ≤ k) :
    first f n = (k : Int) ↔ f k = n ∧ ∀ j, 1 ≤ j → j < k → f j ≠ n := by
  classical
  unfold first
  split
  next h =>
    constructor
    · intro e
      have eq : Nat.find h = k := by omega
      subst k
      refine ⟨(Nat.find_spec h).2,?_⟩
      intro j hj lt hjn
      exact Nat.find_min h lt ⟨hj,hjn⟩
    · rintro ⟨e,least⟩
      have le := Nat.find_min' h ⟨hk,e⟩
      obtain ⟨lo,val⟩ := Nat.find_spec h
      have lower : ¬Nat.find h < k := fun lt => least _ lo lt val
      omega
  next h =>
    constructor
    · intro e
      omega
    · rintro ⟨e,_⟩
      exact False.elim (h ⟨k,hk,e⟩)

theorem OMA.solution : type_of% @OMA.S_oeis_a361515_c2.main := by
  have missing (n : Nat) : first source n ≠ 2 := by
    intro eq
    obtain ⟨e,h⟩ := (spec source n 2 (by decide)).mp eq
    have same : source 1 = source 2 := by decide
    exact h 1 (by decide) (by decide) (same.trans e)
  refine ⟨spec, missing, ?_⟩
  intro onto
  obtain ⟨n,_,hn⟩ := onto 2 (by decide)
  exact missing n hn
