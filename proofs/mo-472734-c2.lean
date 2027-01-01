import OMAStatements.S_mo_472734_c2
import Mathlib.Init

open OMA.S_mo_472734_c2

private theorem scaled (m k : Nat) : (m+k)*m^k ≤ m*(m+1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    have h := Nat.mul_le_mul_right (m+1) ih
    have he : (m+(k+1))*(m^k*m) + k*m^k = (m+k)*m^k*(m+1) := by grind
    rw [← Nat.mul_assoc]
    rw [Nat.mul_assoc]
    have ht := Nat.le_trans (Nat.le_add_right _ (k*m^k)) (Nat.le_of_eq he)
    exact Nat.le_trans ht (by simpa only [Nat.mul_assoc] using h)

private theorem factBound (n : Nat) : 2^n * fac n ≤ 2 * n^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      decide
    have hp : 2 * n^n ≤ (n+1)^n := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < n by omega)
      have he : n * (2 * n^n) = (n+n)*n^n := by grind
      rw [he]
      exact scaled n n
    have h := Nat.mul_le_mul_left (2 * (n+1)) (Nat.le_trans ih hp)
    rw [fac, Nat.pow_succ 2, Nat.pow_succ (n+1)]
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h (Nat.le_of_eq (by ac_rfl)))

theorem OMA.solution : type_of% @OMA.S_mo_472734_c2.main := by
  intro F h n hn
  have hf (k : Nat) : 0 < fac k := by
    induction k with
    | zero => exact Nat.zero_lt_one
    | succ k ih => exact Nat.mul_pos (Nat.succ_pos _) ih
  have ht : 3^n ≤ 2 * F n * 2^n := by
    have hh := Nat.le_trans (Nat.mul_le_mul_right (3^n) (factBound n))
      (show 2 * n^n * 3^n ≤ 2 * (F n * fac n * 4^n) by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left 2 (h n hn))
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2) (n := n)) (hf n))
    rw [show 4^n = 2^n * 2^n by rw [← Nat.mul_pow]] at hh
    exact Nat.le_trans hh (Nat.le_of_eq (by ac_rfl))
  refine ⟨ht, ?_⟩
  intro M hM
  have hw := Nat.le_trans (scaled 2 n) (Nat.mul_le_mul_left 2 ht)
  rw [← Nat.mul_assoc 2 (2 * F n) (2^n)] at hw
  have := Nat.le_of_mul_le_mul_right hw (Nat.pow_pos (by decide : 0 < 2))
  omega
