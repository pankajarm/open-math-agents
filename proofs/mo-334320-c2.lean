import OMAStatements.S_mo_334320_c2
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

open OMA.S_mo_334320_c2

theorem OMA.solution : type_of% @OMA.S_mo_334320_c2.main := by
  intro r n hlo hhi
  have central : (2*n).choose n * n.factorial^2 = (2*n).factorial := by
    rw [pow_two, ← mul_assoc, ← Nat.choose_mul_factorial_mul_factorial
      (show n ≤ 2*n by omega), show 2*n-n = n by omega]
  have rr : r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases rr with rfl|rfl|rfl
  · have h : (2*n).factorial^2 = numer 2 n * 4^n * n.factorial^2 := by
      clear central
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [show 2*(n+1) = 2*n+1+1 by omega,
          Nat.factorial_succ, Nat.factorial_succ (2*n), Nat.factorial_succ n,
          mul_pow, mul_pow, ih, numer, pow_succ 4]
        ring
    change (2*n).choose n * (2*n).choose (1*n) * _ * _ = numer 2 n * 16^n
    rw [one_mul, show 16 = 4*2^2 by decide, mul_pow]
    apply Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (Nat.factorial_pos n))
    rw [show (2*n).choose n * (2*n).choose n * n.factorial^2 * (2^2)^n *
        n.factorial^2 = ((2*n).choose n * n.factorial^2)^2 * (2^2)^n by ring,
      central, h]
    ring
  · have h : (3*n).factorial = numer 3 n * 3^n * n.factorial := by
      clear central
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [show 3*(n+1) = 3*n+1+1+1 by omega, Nat.factorial_succ,
          Nat.factorial_succ (3*n+1), Nat.factorial_succ (3*n), ih,
          Nat.factorial_succ n, numer, pow_succ]
        ring
    have q := Nat.choose_mul_factorial_mul_factorial (show n ≤ 3*n by omega)
    rw [show 3*n-n = 2*n by omega] at q
    change (2*n).choose n * (3*n).choose (1*n) * _ * _ = numer 3 n * 27^n
    rw [one_mul, mul_right_comm _ _ (n.factorial^2), central,
      show 27 = 3*3^2 by decide, mul_pow]
    apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos n)
    rw [show (2*n).factorial * (3*n).choose n * (3^2)^n * n.factorial =
      (3*n).choose n * n.factorial * (2*n).factorial * (3^2)^n by ring, q, h]
    ring
  · have h : (4*n).factorial = numer 4 n * 4^n * (2*n).factorial := by
      clear central
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [show 4*(n+1) = 4*n+1+1+1+1 by omega,
          show 2*(n+1) = 2*n+1+1 by omega,
          Nat.factorial_succ, Nat.factorial_succ (4*n+1+1),
          Nat.factorial_succ (4*n+1), Nat.factorial_succ (4*n), ih,
          Nat.factorial_succ (2*n+1), Nat.factorial_succ (2*n), numer, pow_succ]
        ring
    have q := Nat.choose_mul_factorial_mul_factorial (show 2*n ≤ 4*n by omega)
    rw [show 4*n-2*n = 2*n by omega] at q
    change (2*n).choose n * (4*n).choose (2*n) * _ * _ = numer 4 n * 64^n
    rw [mul_right_comm _ _ (n.factorial^2), central,
      show 64 = 4*4^2 by decide, mul_pow]
    apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (2*n))
    rw [show (2*n).factorial * (4*n).choose (2*n) * (4^2)^n * (2*n).factorial =
      (4*n).choose (2*n) * (2*n).factorial * (2*n).factorial * (4^2)^n by ring, q, h]
    ring
