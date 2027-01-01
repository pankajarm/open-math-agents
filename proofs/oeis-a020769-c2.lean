import OMAStatements.S_oeis_a020769_c2
import Mathlib.Data.Nat.Sqrt

open OMA.S_oeis_a020769_c2

private theorem search (v t j : Nat) (h : 12*(10*v)^2 ≤ t) :
    chooseDigit v t j ≤ j ∧ 12*(10*v + chooseDigit v t j)^2 ≤ t ∧
    (chooseDigit v t j = j ∨ t < 12*(10*v + chooseDigit v t j + 1)^2) := by
  induction j with
  | zero => exact ⟨Nat.le_refl 0,h,.inl rfl⟩
  | succ j ih =>
    rw [chooseDigit]
    split
    · next he => exact ⟨by omega,he,.inl rfl⟩
    · next he =>
      refine ⟨by omega,ih.2.1,.inr ?_⟩
      rcases ih.2.2 with hx|hx
      · rw [hx,Nat.add_assoc]
        exact Nat.lt_of_not_ge he
      · exact hx

private theorem bounds (n : Nat) :
    12*(truncation n)^2 < 100^n ∧ 100^n < 12*(truncation n+1)^2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have low : 12*(10*truncation n)^2 ≤ 100^(n+1) := by
      rw [Nat.mul_pow,Nat.pow_succ]
      omega
    have high : 100^(n+1) < 12*(10*truncation n+9+1)^2 := by
      rw [show 10*truncation n+9+1 = 10*(truncation n+1) by omega,
        Nat.mul_pow,Nat.pow_succ]
      omega
    obtain ⟨_,hl,hr⟩ := search _ _ 9 low
    have hmod (k : Nat) : 100^k % 3 = 1 := by
      induction k with
      | zero => decide
      | succ k ih' => rw [Nat.pow_succ,Nat.mul_mod,ih']
    rw [truncation]
    constructor
    · have := hmod (n+1)
      omega
    · rcases hr with he|he
      · rw [he]
        exact high
      · exact he

theorem OMA.solution : type_of% @OMA.S_oeis_a020769_c2.main := by
  constructor
  · intro n
    have hb := bounds n
    exact ⟨hb.1,hb.2,Nat.eq_sqrt'.mpr (by omega)⟩
  · intro n k
    induction k with
    | zero => simp
    | succ k ih =>
      have low : 12*(10*truncation (n+k))^2 ≤ 100^(n+k+1) := by
        have := bounds (n+k)
        rw [Nat.mul_pow,Nat.pow_succ]
        omega
      have hd := (search _ _ 9 low).1
      rw [show 10^(k+1) = 10*10^k by rw [Nat.pow_succ,Nat.mul_comm],
        ← Nat.div_div_eq_div_mul,show n+(k+1) = n+k+1 by omega,truncation]
      rw [show (10*truncation (n+k) + chooseDigit (truncation (n+k)) (100^(n+k+1)) 9) / 10 =
        truncation (n+k) by omega]
      exact ih
