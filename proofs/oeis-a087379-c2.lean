import OMAStatements.S_oeis_a087379_c2
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Find

open OMA.S_oeis_a087379_c2

private lemma maximumBound (l : List Nat) :
    ∃ b, ∀ x : Nat, x ∈ l → x ≤ b := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons y l ih =>
    obtain ⟨b,hb⟩ := ih
    refine ⟨b+y, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · omega
    · have := hb x h
      omega

private lemma evenGap {x y : Nat} (hx : 2 < x) (px : x.Prime) (xy : x < y) (py : y.Prime) :
    2 ∣ y - x := by
  have h := px.eq_two_or_odd
  have g := py.eq_two_or_odd
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a087379_c2.main := by
  classical
  constructor
  · refine ⟨?_,?_⟩
    · unfold admissible
      decide
    · intro z hz
      have small : ∀ i : Fin 11, i.val ≤ 2 ∨ ¬i.val.Prime ∨
          i.val - 2 ≤ 1 ∨ (i.val-2).Prime := by decide
      by_cases h : z < 11
      · have t := small ⟨z,h⟩
        change z ≤ 2 ∨ ¬z.Prime ∨ z-2 ≤ 1 ∨ (z-2).Prime at t
        obtain ⟨a,b,c,d,_⟩ := hz
        rcases t with t|t|t|t
        · omega
        · exact (t b).elim
        · omega
        · exact (d t).elim
      · omega
  · intro x hx px used
    obtain ⟨b,hb⟩ := maximumBound used
    obtain ⟨q,le,pq⟩ := Nat.exists_infinite_primes (x+b+3)
    have ex : ∃ y, admissible x used y := by
      refine ⟨q, by omega, pq, by omega, ?_, ?_⟩
      · exact Nat.not_prime_of_dvd_of_ne (evenGap hx px (by omega : x < q) pq)
          (by decide) (by omega)
      · intro e
        have := hb _ e
        omega
    have ok := Nat.find_spec ex
    exact ⟨Nat.find ex, ⟨ok,fun _ e => Nat.find_min' ex e⟩,evenGap hx px ok.1 ok.2.1⟩
