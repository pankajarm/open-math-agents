import OMAStatements.S_oeis_a064337_c2
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Ring

open OMA.S_oeis_a064337_c2

private lemma cert (n : Nat) : n ≤ leastPrime n ∧ (leastPrime n).Prime :=
  Nat.find_spec (Nat.exists_infinite_primes n)

private lemma primeBound (i : Nat) : 2 ≤ prime i ∧ (prime i).Prime ∧ 2*i+1 ≤ prime i := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [prime]
    obtain ⟨le,pr⟩ := cert (prime i+1)
    have := pr.eq_two_or_odd
    exact ⟨by omega,pr,by omega⟩

private lemma termBound (i : Nat) : 2 ≤ term i ∧ (term i).Prime ∧ (0 < i → 2 < term i) := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [term]
    have hp := primeBound i
    obtain ⟨le,pr⟩ := cert (term i+prime i)
    exact ⟨by omega,pr,by omega⟩

private lemma strict (i : Nat) : term i + prime i < term (i+1) := by
  rw [term]
  obtain ⟨le,pr⟩ := cert (term i + prime i)
  have next := pr.eq_two_or_odd
  obtain ⟨q,hq,hqt⟩ := termBound i
  obtain ⟨p,hp,b⟩ := primeBound i
  by_cases e : i = 0
  · subst i
    have h : term 0 = 2 := rfl
    have h' : prime 0 = 2 := rfl
    omega
  · have t := hq.eq_two_or_odd
    have u := hp.eq_two_or_odd
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a064337_c2.main := by
  intro n
  refine ⟨strict n,?_⟩
  induction n with
  | zero => decide
  | succ n ih =>
    have inc := strict n
    have lo := (primeBound n).2.2
    rw [total, show (n+1)^2 = n^2 + (2*n+1) by ring]
    omega
