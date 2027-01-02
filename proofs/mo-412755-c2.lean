import OMAStatements.S_mo_412755_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring

open OMA.S_mo_412755_c2

theorem OMA.solution : type_of% @OMA.S_mo_412755_c2.main := by
  intro k
  have first : stable k (fun i => 0 ≤ i) := by
    intro i hi
    constructor <;> intro h <;> omega
  have second : stable k (fun i => 0 ≤ k-i) := by
    intro i hi
    constructor <;> intro h <;> omega
  refine ⟨?_,first,second,fun i => by omega,?_⟩
  · intro x
    refine ⟨?_,?_,?_⟩ <;> funext i <;>
      simp [H,E,F] <;> ring
  intro i j
  constructor
  · intro h
    constructor
    · exact h _ first
    intro hik
    have p : 0 ≤ k-j := h _ second (by omega)
    omega
  rintro ⟨l,u⟩ P h hi
  by_cases cmp : i ≤ j
  · have a (n : ℕ) (hn : i+n ≤ j) : P (i+n) := by
      induction n with
      | zero => simpa using hi
      | succ n ih =>
        have p := (h _ (ih (by omega))).2 (by omega)
        rwa [show i + ((n+1 : ℕ) : ℤ) = i+n+1 by omega]
    have e := a (j-i).toNat (by omega)
    rwa [show i + ((j-i).toNat : ℤ) = j by omega] at e
  have a (n : ℕ) (hn : j ≤ i-n) : P (i-n) := by
    induction n with
    | zero => simpa using hi
    | succ n ih =>
      have p := (h _ (ih (by omega))).1 (by omega)
      rwa [show i - ((n+1 : ℕ) : ℤ) = i-n-1 by omega]
  have e := a (i-j).toNat (by omega)
  rwa [show i - ((i-j).toNat : ℤ) = j by omega] at e
