import OMAStatements.S_oeis_a068073_c2
import Mathlib

namespace OMA.P_oeis_a068073_c2
open OMA.S_oeis_a068073_c2

lemma pc_zero : a000120 0 = 0 := by simp [a000120]

lemma pc_even (m : ℕ) : a000120 (2 * m) = a000120 m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rfl
  · unfold a000120
    rw [Nat.digits_def' (by norm_num) (by omega), Nat.mul_mod_right,
      Nat.mul_div_cancel_left _ (by norm_num)]
    simp

lemma pc_odd (m : ℕ) : a000120 (2 * m + 1) = a000120 m + 1 := by
  unfold a000120
  rw [Nat.digits_def' (by norm_num) (by omega), show (2 * m + 1) % 2 = 1 by omega,
    show (2 * m + 1) / 2 = m by omega]
  simp

lemma pc_pos : ∀ k : ℕ, 0 < k → 0 < a000120 k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · rw [pc_even]; exact ih m (by omega) (by omega)
    · rw [pc_odd]; omega

lemma J_pair : ∀ m : ℕ, a001045 (2 * m + 1) = 2 * a001045 (2 * m) + 1 ∧
    a001045 (2 * m + 2) = 4 * a001045 (2 * m) + 1 := by
  intro m
  induction m with
  | zero => simp [a001045]
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih
    have e1 : a001045 (2 * (m + 1) + 1) = 2 * a001045 (2 * (m + 1)) + 1 := by
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring, a001045,
        show 2 * m + 1 + 1 = 2 * m + 2 by ring, show 2 * (m + 1) = 2 * m + 2 by ring, h2, h1]
      ring
    refine ⟨e1, ?_⟩
    rw [show 2 * (m + 1) + 2 = (2 * (m + 1)) + 2 by ring, a001045, e1]
    ring

lemma pcJ : ∀ m : ℕ, a000120 (a001045 (2 * m)) = m ∧ a000120 (a001045 (2 * m + 1)) = m + 1 := by
  intro m
  induction m with
  | zero => simp [a001045, a000120]
  | succ m ih =>
    obtain ⟨h1, _⟩ := ih
    obtain ⟨_, j2⟩ := J_pair m
    obtain ⟨j3, _⟩ := J_pair (m + 1)
    have e : a000120 (a001045 (2 * (m + 1))) = m + 1 := by
      rw [show 2 * (m + 1) = 2 * m + 2 by ring, j2,
        show 4 * a001045 (2 * m) + 1 = 2 * (2 * a001045 (2 * m)) + 1 by ring, pc_odd, pc_even, h1]
    refine ⟨e, ?_⟩
    rw [j3, pc_odd, e]

lemma J_odd : ∀ m : ℕ, a001045 (m + 1) % 2 = 1 := by
  intro m
  induction m with
  | zero => simp [a001045]
  | succ m ih => rw [a001045]; omega

lemma expsign (x y : ℕ) :
    Complex.exp (Complex.I * Real.pi * ((x : ℂ) - (y : ℂ))) = (-1) ^ x * (-1) ^ y := by
  rw [show Complex.I * (Real.pi : ℂ) * ((x : ℂ) - (y : ℂ))
      = (x : ℂ) * ((Real.pi : ℂ) * Complex.I) - (y : ℂ) * ((Real.pi : ℂ) * Complex.I) by ring,
    Complex.exp_sub, Complex.exp_nat_mul, Complex.exp_nat_mul, Complex.exp_pi_mul_I,
    div_eq_iff (pow_ne_zero _ (by norm_num)), mul_assoc, ← pow_add, ← two_mul, pow_mul]
  simp

/-- The k-th summand. -/
noncomputable def t (k : ℕ) : ℂ :=
  Complex.exp (Complex.I * Real.pi *
      ((a000120 (a001045 k) : ℂ) - (a001045 (a000120 k) : ℂ)))

lemma t_zero : t 0 = 1 := by
  unfold t; rw [expsign]; simp [a001045, a000120]

lemma t_pos (k : ℕ) (hk : 0 < k) : t k = -(-1) ^ a000120 (a001045 k) := by
  unfold t
  rw [expsign]
  obtain ⟨j, hj⟩ : ∃ j, a000120 k = j + 1 := ⟨a000120 k - 1, by have := pc_pos k hk; omega⟩
  have hodd : Odd (a001045 (a000120 k)) := by rw [hj]; exact Nat.odd_iff.mpr (J_odd j)
  rw [hodd.neg_one_pow]; ring

lemma t_val (k : ℕ) (hk : 0 < k) : t k = if k % 4 = 1 ∨ k % 4 = 2 then 1 else -1 := by
  rw [t_pos k hk]
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ k = 4 * q + r := ⟨k / 4, k % 4, Nat.mod_lt _ (by norm_num), by omega⟩
  interval_cases r
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    rw [show 4 * (p + 1) + 0 = 2 * (2 * p + 2) by ring, (pcJ _).1, if_neg (by omega)]
    rw [show 2 * p + 2 = 2 * (p + 1) by ring, pow_mul]; simp
  · rw [show 4 * q + 1 = 2 * (2 * q) + 1 by ring, (pcJ _).2, if_pos (by omega), pow_succ, pow_mul]; simp
  · rw [show 4 * q + 2 = 2 * (2 * q + 1) by ring, (pcJ _).1, if_pos (by omega), pow_succ, pow_mul]; simp
  · rw [show 4 * q + 3 = 2 * (2 * q + 1) + 1 by ring, (pcJ _).2, if_neg (by omega),
      show 2 * q + 1 + 1 = 2 * (q + 1) by ring, pow_mul]; simp

theorem main' : ∀ n : ℕ, (a n : ℂ) = ∑ k ∈ Finset.range (n + 1),
    Complex.exp (Complex.I * Real.pi *
      ((a000120 (a001045 k) : ℂ) - (a001045 (a000120 k) : ℂ))) := by
  intro n
  show (a n : ℂ) = ∑ k ∈ Finset.range (n + 1), t k
  induction n with
  | zero => simp [a, t_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, t_val (n + 1) (by omega)]
    unfold a
    have h : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases h with h | h | h | h
    · have h' : (n + 1) % 4 = 1 := by omega
      simp [h, h']; norm_num
    · have h' : (n + 1) % 4 = 2 := by omega
      simp [h, h']; norm_num
    · have h' : (n + 1) % 4 = 3 := by omega
      simp [h, h']; norm_num
    · have h' : (n + 1) % 4 = 0 := by omega
      simp [h, h']; norm_num

end OMA.P_oeis_a068073_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a068073_c2.main :=
  OMA.P_oeis_a068073_c2.main'
