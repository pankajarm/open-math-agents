import OMAStatements.S_oeis_a175498_c2
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.ByContra
import Mathlib.Logic.ExistsUnique

open OMA.S_oeis_a175498_c2

private lemma upper (a : Nat → Nat) (n : Nat) : ∃ t, ∀ i, i ≤ n → a i ≤ t := by
  induction n with
  | zero =>
    refine ⟨a 0, ?_⟩
    intro i hi
    have e : i = 0 := by omega
    rw [e]
  | succ n ih =>
    obtain ⟨b,hb⟩ := ih
    refine ⟨b+a (n+1), ?_⟩
    intro i hi
    by_cases he : i = n+1
    · rw [he]
      omega
    · have := hb i (by omega)
      omega

private lemma inj {a : Nat → Nat} (h : greedy a) : Function.Injective a := by
  have ne : ∀ i j, i < j → a i ≠ a j := by
    intro i j lt
    cases j with
    | zero => omega
    | succ n => exact (h.2 n).1.2.1 i (by omega)
  intro i j eq
  rcases Nat.lt_trichotomy i j with hij|hij|hij
  · exact (ne _ _ hij eq).elim
  · exact hij
  · exact (ne _ _ hij eq.symm).elim

private lemma high {a : Nat → Nat} (h : greedy a) (b : Nat) :
    ∃ N, ∀ i, N ≤ i → b < a i := by
  induction b with
  | zero =>
    refine ⟨0, ?_⟩
    intro i _
    cases i with
    | zero => rw [h.1]; decide
    | succ j => exact (h.2 j).1.1
  | succ b ih =>
    obtain ⟨N,hN⟩ := ih
    by_cases ex : ∃ j, a j = b+1
    · obtain ⟨j,hj⟩ := ex
      refine ⟨N+j+1, ?_⟩
      intro i hi
      have := hN i (by omega)
      have neq : a i ≠ b+1 := by
        intro e
        have he := inj h (e.trans hj.symm)
        omega
      omega
    · refine ⟨N, ?_⟩
      intro i hi
      have := hN i hi
      have ne : a i ≠ b+1 := fun e => ex ⟨i,e⟩
      omega

theorem OMA.solution : type_of% @OMA.S_oeis_a175498_c2.main := by
  classical
  constructor
  · intro a n
    obtain ⟨t,ht⟩ := upper a n
    have ex : ∃ m, admissible a n m := by
      refine ⟨2*t+1, by omega, ?_, ?_⟩
      · intro i le
        have := ht i le
        omega
      · intro j lt
        have hn := ht n (by omega)
        have hj := ht (j+1) (by omega)
        omega
    exact ⟨Nat.find ex, Nat.find_spec ex, fun _ hm => Nat.find_min' ex hm⟩
  · intro a h
    refine ⟨?_, ?_⟩
    · intro i
      cases i with
      | zero => rw [h.1]; decide
      | succ j => exact (h.2 j).1.1
    intro m hm
    have occurs : ∃ i, a i = m := by
      by_contra miss
      obtain ⟨N,hN⟩ := high h m
      obtain ⟨t,ht⟩ := upper a N
      obtain ⟨M,hM⟩ := high h (t+m)
      have ex : ∃ i, t+m < a i := ⟨M,hM _ (by omega)⟩
      let k := Nat.find ex
      have hk : t+m < a k := Nat.find_spec ex
      have lk : N < k := by
        by_contra! le
        have := ht k le
        omega
      have am : admissible a k m := by
        refine ⟨hm, fun i _ e => miss ⟨i,e⟩, ?_⟩
        intro j hj
        have prev : ¬ t+m < a j := Nat.find_min ex hj
        by_cases le : j ≤ N
        · have := ht j le
          omega
        · have := hN (j+1) (by omega)
          omega
      have small := (h.2 k).2 m am
      have large := hN (k+1) (by omega)
      omega
    obtain ⟨i,hi⟩ := occurs
    exact ⟨i,hi, fun _ e => inj h (e.trans hi.symm)⟩
