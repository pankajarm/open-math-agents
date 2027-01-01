import OMAStatements.S_oeis_a034387_c2
import Mathlib.Data.Nat.Prime.Defs

open OMA.S_oeis_a034387_c2

private theorem sparse (n : Nat) : 2*count n ≤ n+1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [count]
    split
    · next hp =>
      by_cases h : n+1 = 2
      · have : n = 1 := by omega
        subst n
        decide
      have h2 : ¬2 ∣ n+1 := by
        intro hd
        have := hp.eq_one_or_self_of_dvd 2 hd
        omega
      omega
    · omega

private theorem advance (n : Nat) (h : 2 ≤ n) :
    count (n+1) * count (n+1) + primeSum n ≤
    count n * count n + primeSum (n+1) := by
  rw [count,primeSum]
  split
  · next hp =>
    have h2 : ¬2 ∣ n+1 := by
      intro hd
      have := hp.eq_one_or_self_of_dvd 2 hd
      omega
    have hs := sparse n
    rw [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
    omega
  · simp

theorem OMA.solution : type_of% @OMA.S_oeis_a034387_c2.main := by
  constructor
  · intro n
    induction n with
    | zero => decide
    | succ n ih =>
      rw [cumulative,primeSum,count,Nat.succ_mul (n+1),Nat.mul_add]
      split <;> simp <;> omega
  · intro n hn
    by_cases h : n < 11
    · have small : ∀ i : Fin 11, 2 ≤ i.val →
          primeSum i.val = count i.val * count i.val + 1 := by decide +kernel
      have he : primeSum n = count n * count n + 1 := small ⟨n,h⟩ hn
      omega
    · have late (m : Nat) (hm : 11 ≤ m) : count m * count m + 1 < primeSum m := by
        induction m, hm using Nat.le_induction with
        | base => decide +kernel
        | succ m _ ih =>
          have ha := advance m (by omega)
          omega
      have := late n (by omega)
      omega
