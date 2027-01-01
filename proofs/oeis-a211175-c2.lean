import OMAStatements.S_oeis_a211175_c2
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.Ring

open OMA.S_oeis_a211175_c2

private theorem previousPrime (m k : Nat) (hm : primeAt m) (hk : m ≤ k) :
    ∃ j, m ≤ j ∧ j ≤ k ∧ primeAt j ∧
      ∀ i, j < i → i ≤ k → ¬primeAt i := by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨m,by omega,by omega,hm,by intros; omega⟩
  | succ k _ ih =>
    by_cases h : primeAt (k+1)
    · exact ⟨k+1,by omega,by omega,h,by intros; omega⟩
    · obtain ⟨j,hj,hk,hp,ht⟩ := ih
      refine ⟨j,hj,by omega,hp,?_⟩
      intro i hi hi'
      by_cases e : i = k+1
      · rw [e]
        exact h
      · exact ht i hi (by omega)

private theorem noThree (k : Nat) : ¬3 ∣ k*k+1 := by
  intro h
  have he := Nat.mod_eq_zero_of_dvd h
  rw [Nat.add_mod, Nat.mul_mod] at he
  have hs : k%3 = 0 ∨ k%3 = 1 ∨ k%3 = 2 := by omega
  rcases hs with t | t | t <;> rw [t] at he <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a211175_c2.main := by
  constructor
  · intro h n
    obtain ⟨m,hn,hm⟩ := h n
    let k := 10*m+3
    have h2 : 2 ∣ k*k+1 := by
      refine ⟨50*m*m + 30*m + 5,?_⟩
      unfold k
      ring
    have h5 : 5 ∣ k*k+1 := by
      refine ⟨20*m*m + 12*m + 2,?_⟩
      unfold k
      ring
    have hnp : ¬primeAt k := by
      intro hp
      have low := Nat.mul_le_mul (show 3 ≤ k by omega) (show 3 ≤ k by omega)
      exact (Nat.prime_def_lt'.mp hp).2 2 (by decide) (by omega) h2
    obtain ⟨j,hj,hjk,hp,ht⟩ := previousPrime m k hm (by omega)
    have hj' : j < k := by
      apply Nat.lt_of_le_of_ne hjk
      intro e
      exact hnp (e ▸ hp)
    refine ⟨j,by omega,⟨hp,by decide,k,hj',h2,ht⟩,⟨hp,by decide,k,hj',h5,ht⟩,?_⟩
    rintro p ⟨_,hpp,i,_,hd,_⟩ lt
    have hp2 := hpp.two_le
    have hne : p ≠ 3 := by
      intro e
      subst p
      exact noThree i hd
    have hne4 : p ≠ 4 := by
      intro e
      subst p
      exact (by decide : ¬Nat.Prime 4) hpp
    omega
  · intro h n
    obtain ⟨m,hm,h2,_⟩ := h n
    exact ⟨m,hm,h2.1⟩
