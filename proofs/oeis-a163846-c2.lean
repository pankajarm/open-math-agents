import OMAStatements.S_oeis_a163846_c2
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Prime.Defs

open OMA.S_oeis_a163846_c2

private lemma forward {p q : Nat} (e : edge p q) (le : p ≤ q) : step p q := by
  rcases e with h | h
  · exact h
  · have := h.2.2.1.1
    omega

private lemma avoids {p : Nat} (hp : p.Prime) (h : 3 < p) : p%3 ≠ 0 := by
  intro eq
  have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero eq)
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a163846_c2.main := by
  classical
  constructor
  · intro v walk
    have ex : ∃ x : Nat, ∃ i, v i = x := ⟨v 0,0,rfl⟩
    obtain ⟨i,hi⟩ := Nat.find_spec ex
    have low (j : Int) : v i ≤ v j := by
      rw [hi]
      exact Nat.find_min' ex ⟨j,rfl⟩
    have prev := walk (i-1)
    rw [show i-1+1=i by omega] at prev
    have a := forward (Or.symm prev : edge (v i) (v (i-1))) (low _)
    have b := forward (walk i) (low _)
    exact ⟨i,Nat.le_antisymm (a.2.2.2 _ b.2.2.1) (b.2.2.2 _ a.2.2.1)⟩
  · rintro p q ⟨gt,hp,⟨lt,top,hq,hr⟩,_⟩
    have ap := avoids hp gt
    have aq := avoids hq (by omega)
    by_cases same : p%3 = q%3
    · exact Or.inl same
    have dvd : 3 ∣ 2*p-q := by
      by_cases h : p%3 = 1
      · have q2 : q%3 = 2 := by omega
        exact ⟨2*(p/3)-q/3, by omega⟩
      · have p2 : p%3 = 2 := by omega
        have q1 : q%3 = 1 := by omega
        exact ⟨2*(p/3)+1-q/3, by omega⟩
    have := hr.eq_one_or_self_of_dvd 3 dvd
    omega
