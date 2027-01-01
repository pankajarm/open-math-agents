import OMAStatements.S_oeis_a066886_c2
import Mathlib.Data.Nat.Prime.Defs

open OMA.S_oeis_a066886_c2

private theorem necessary (n : Nat) (hn : 2 ≤ n) (f : Nat → Nat) (h : transversal n f) :
    Nat.Prime n ∧ f 0 = n-1 := by
  obtain ⟨i,hi,he⟩ := h.2.1 (n-1) (by omega)
  have hp := (h.1 i hi).2
  rw [he, Nat.add_assoc,show n-1+1 = n by omega] at hp
  have hd : n ∣ n*i+n := Nat.dvd_add (Nat.dvd_mul_right _ _) (Nat.dvd_refl _)
  have hz : i = 0 := by
    by_cases h0 : i = 0
    · exact h0
    · have hm : 0 < n*i := Nat.mul_pos (by omega) (by omega)
      exact False.elim ((Nat.prime_def_lt'.mp hp).2 n hn (by omega) hd)
  subst i
  rw [Nat.mul_zero,Nat.zero_add] at hp
  exact ⟨hp,he⟩

private abbrev test (x : Nat) :=
  2 ≤ x ∧ x < 400 ∧ ∀ d : Fin 20, 2 ≤ d.val → d.val < x → ¬d.val ∣ x

private abbrev certificate (n : Nat) (l : List Nat) :=
  (∀ i : Fin n, l.getD i.val 0 < n ∧ test (n*i.val + l.getD i.val 0 + 1)) ∧
  (∀ j : Fin n, ∃ i : Fin n, l.getD i.val 0 = j.val) ∧
  (∀ i j : Fin n, l.getD i.val 0 = l.getD j.val 0 → i.val = j.val)

private theorem builds (n : Nat) (l : List Nat) (h : certificate n l) :
    ∃ f, transversal n f := by
  refine ⟨fun i => l.getD i 0,?_,?_,?_⟩
  · intro i hi
    obtain ⟨h₀,h₁,h₂,h₃⟩ := h.1 ⟨i,hi⟩
    refine ⟨h₀,Nat.prime_def_le_sqrt.mpr ⟨h₁,?_⟩⟩
    intro d hd hs
    have hu : Nat.sqrt (n*i+l.getD i 0+1) < 20 := Nat.sqrt_lt.mpr h₂
    exact h₃ ⟨d,Nat.lt_of_le_of_lt hs hu⟩ hd (Nat.lt_of_le_of_lt hs (Nat.sqrt_lt_self h₁))
  · intro j hj
    obtain ⟨i,hi⟩ := h.2.1 ⟨j,hj⟩
    exact ⟨i.val,i.isLt,hi⟩
  · intro i j hi hj he
    exact h.2.2 ⟨i,hi⟩ ⟨j,hj⟩ he

theorem OMA.solution : type_of% @OMA.S_oeis_a066886_c2.main := by
  intro n hn
  refine ⟨necessary n hn,?_⟩
  intro hb hp
  have small : ∀ i : Fin 20, Nat.Prime i.val →
      i.val=2 ∨ i.val=3 ∨ i.val=5 ∨ i.val=7 ∨ i.val=11 ∨ i.val=13 ∨ i.val=17 ∨ i.val=19 := by
    decide +kernel
  have h := small ⟨n,by omega⟩ hp
  change n=2 ∨ n=3 ∨ n=5 ∨ n=7 ∨ n=11 ∨ n=13 ∨ n=17 ∨ n=19 at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact builds 2 [1,0] (by decide +kernel)
  · exact builds 3 [2,1,0] (by decide +kernel)
  · exact builds 5 [4,1,0,3,2] (by decide +kernel)
  · exact builds 7 [6,3,4,1,2,5,0] (by decide +kernel)
  · exact builds 11 [10,7,6,9,8,3,4,5,0,1,2] (by decide +kernel)
  · exact builds 13 [12,3,10,1,8,7,4,11,2,9,6,5,0] (by decide +kernel)
  · exact builds 17 [16,13,8,15,2,11,0,7,14,9,10,3,6,5,12,1,4] (by decide +kernel)
  · exact builds 19 [18,17,8,15,12,11,16,5,14,9,2,1,0,3,10,7,6,13,4] (by decide +kernel)
