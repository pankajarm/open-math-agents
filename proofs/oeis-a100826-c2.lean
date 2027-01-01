import OMAStatements.S_oeis_a100826_c2
import Mathlib.Data.Nat.Find
import Mathlib.Logic.ExistsUnique
import Mathlib.Tactic.ByContra

open OMA.S_oeis_a100826_c2

private lemma earliest {a : Nat → Nat} (h : follows a) {n : Nat} (hn : 0 < n) :
    Nat.gcd n (a n) = 1 ↔ ∀ x, unused a n x → a (n+1) ≤ x := by
  obtain ⟨l,_,hl,e⟩ := (h.2 n hn).2
  constructor
  · intro g x hx
    have z : l = [] := List.length_eq_zero_iff.mp (by omega)
    by_contra! hlt
    have hm := (hl x).mpr ⟨hx,hlt⟩
    simp [z] at hm
  · intro least
    cases l with
    | nil => exact e.symm
    | cons x xs =>
      obtain ⟨hu,lt⟩ := (hl x).mp (by simp)
      have := least x hu
      omega

private lemma prior {a : Nat → Nat} {i j x : Nat} (h : i ≤ j)
    (hu : unused a j x) : unused a i x :=
  ⟨hu.1, fun k hk le => hu.2 k hk (Nat.le_trans le h)⟩

private lemma missing (a : Nat → Nat) (n : Nat) : ∃ x, unused a n x := by
  have b : ∃ k, ∀ i, i ≤ n → a i < k := by
    induction n with
    | zero =>
      refine ⟨a 0 + 1, ?_⟩
      intro i hi
      have e : i = 0 := by omega
      rw [e]
      omega
    | succ n ih =>
      obtain ⟨k,hk⟩ := ih
      refine ⟨k+a (n+1)+1, ?_⟩
      intro i hi
      by_cases e : i = n+1
      · rw [e]
        omega
      · have := hk i (by omega)
        omega
  obtain ⟨k,hk⟩ := b
  exact ⟨k, by have := hk 0 (by omega); omega, fun i _ hi => Nat.ne_of_lt (hk i hi)⟩

private lemma unique {a : Nat → Nat} (h : follows a) {i j : Nat}
    (hi : 0 < i) (lt : i < j) : a i ≠ a j := by
  cases j with
  | zero => omega
  | succ n => exact (h.2 n (by omega)).1.2 i hi (by omega)

theorem OMA.solution : type_of% @OMA.S_oeis_a100826_c2.main := by
  classical
  intro a h
  constructor
  · intro all N
    have miss := missing a (N+1)
    have small := Nat.find_spec miss
    obtain ⟨i, ⟨hi,he⟩, _⟩ := all _ small.1
    have li : N+1 < i := by
      by_contra! hf
      exact small.2 _ hi hf he
    cases i with
    | zero => omega
    | succ n =>
      refine ⟨n, by omega, (earliest h (by omega : 0 < n)).mpr ?_⟩
      intro x hx
      rw [he]
      exact Nat.find_min' miss (prior (by omega) hx)
  · intro often
    have covered (b : Nat) : ∃ n, ∀ x, unused a n x → b < x := by
      induction b with
      | zero => exact ⟨0, fun _ hx => hx.1⟩
      | succ b ih =>
        obtain ⟨n,hn⟩ := ih
        obtain ⟨m,ml,g⟩ := often n
        refine ⟨m+1, ?_⟩
        intro x hx
        have hnew := hn _ (prior (by omega) (h.2 m (by omega)).1)
        have le := (earliest h (by omega : 0 < m)).mp g x (prior (by omega) hx)
        have ne := hx.2 (m+1) (by omega) (by omega)
        omega
    intro x hx
    obtain ⟨n,hn⟩ := covered x
    have ex : ∃ i, 0 < i ∧ a i = x := by
      by_contra hm
      exact (Nat.lt_irrefl x) (hn x ⟨hx, fun i hi _ e => hm ⟨i,hi,e⟩⟩)
    obtain ⟨i,hi,e⟩ := ex
    refine ⟨i, ⟨hi,e⟩, ?_⟩
    rintro j ⟨hj,f⟩
    rcases Nat.lt_trichotomy j i with l|l|l
    · exact (unique h hj l (f.trans e.symm)).elim
    · exact l
    · exact (unique h hi l (e.trans f.symm)).elim
