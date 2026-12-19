import OMAStatements.S_mo_280144
import Mathlib
-- Credit: @pankajarm

namespace OMA.X283w1P280144

theorem sq_zero_add_pow {C : Type} [CommRing C] (X B : C) (hX : X ^ 2 = 0) (k : ℕ) :
    (X + B) ^ (k + 1) = B ^ (k + 1) + ((k : C) + 1) * X * B ^ k := by
  induction k with
  | zero => simp; ring
  | succ k ih =>
    push_cast
    linear_combination (X + B) * ih + ((k : C) + 1) * B ^ k * hX

theorem solve : ∀ (n m : ℕ), 1 ≤ n → 2*m = 3*n →
    ∀ (C R V : Type) [CommRing C] [CommRing R] [AddCommGroup V]
      (target : C →+ ℚ) (source : R →+ ℚ) (f : C →+* R)
      (ι : V →+ R) (q : V → ℚ) (c degree : ℚ) (A B : C) (a b : V),
    A^2 = 0 → B^(3*n) = 0 → target ((A+B)^(3*n)) ≠ 0 →
    degree ≠ 0 → (∀ x, source (f x) = degree * target x) →
    f A = ι a → f B = ι b →
    c ≠ 0 → (∀ x, source ((ι x)^(2*m)) = c * q x ^ m) →
    (∀ x y, q (x+y) + q (x-y) = 2*q x + 2*q y) → False := by
  intro n m hn hm C R V _ _ _ target source f ι q c degree A B a b hA hB hT hdeg hsrc hfA hfB hc hF hpar
  obtain ⟨k, hk⟩ : ∃ k, 3 * n = k + 1 := ⟨3 * n - 1, by omega⟩
  have hm2 : 2 ≤ m := by omega
  have hmpos : m ≠ 0 := by omega
  have e1 := sq_zero_add_pow A B hA k
  have e2 := sq_zero_add_pow (2 * A) B (by rw [mul_pow, hA, mul_zero]) k
  rw [← hk] at e1 e2
  have hBk : B ^ (k + 1) = 0 := by rw [← hk]; exact hB
  rw [← hk] at hBk
  have key : (2 * A + B) ^ (3 * n) = 2 * (A + B) ^ (3 * n) := by
    rw [e1, e2, hBk]; ring
  -- q b = 0
  have hqb : q b = 0 := by
    have := hF b
    rw [← hfB, hm, ← map_pow, hB, map_zero, map_zero] at this
    have h2 : q b ^ m = 0 := by
      rcases mul_eq_zero.mp this.symm with h | h
      · exact absurd h hc
      · exact h
    exact pow_eq_zero_iff hmpos |>.mp h2
  have hAN : A ^ (3 * n) = 0 := by
    have : 3 * n = 2 + (3 * n - 2) := by omega
    rw [this, pow_add, hA, zero_mul]
  have hqa : q a = 0 := by
    have := hF a
    rw [← hfA, hm, ← map_pow, hAN, map_zero, map_zero] at this
    have h2 : q a ^ m = 0 := by
      rcases mul_eq_zero.mp this.symm with h | h
      · exact absurd h hc
      · exact h
    exact pow_eq_zero_iff hmpos |>.mp h2
  have hpq : q (2 • a + b) = 2 * q (a + b) := by
    have := hpar (a + b) a
    have e : a + b + a = 2 • a + b := by rw [two_nsmul]; abel
    have e' : a + b - a = b := by abel
    rw [e, e', hqb, hqa] at this
    linarith
  have hι1 : ι (a + b) = f (A + B) := by rw [map_add, map_add, hfA, hfB]
  have hι2 : ι (2 • a + b) = f (2 * A + B) := by
    rw [map_add, map_add, map_nsmul, map_mul, hfA, hfB, two_nsmul, map_ofNat, two_mul]
  have E1 := hF (a + b)
  have E2 := hF (2 • a + b)
  rw [hι1, hm, ← map_pow, hsrc] at E1
  rw [hι2, hm, ← map_pow, hsrc, key, hpq, mul_pow] at E2
  have h2 : target (2 * (A + B) ^ (3 * n)) = 2 * target ((A + B) ^ (3 * n)) := by
    rw [two_mul, map_add, two_mul]
  rw [h2] at E2
  have hne : degree * target ((A + B) ^ (3 * n)) ≠ 0 := mul_ne_zero hdeg hT
  have : (2 : ℚ) ^ m = 2 := by
    have : degree * target ((A + B) ^ (3 * n)) * 2 ^ m = degree * target ((A + B) ^ (3 * n)) * 2 := by
      linear_combination 2 ^ m * E1 - E2
    exact mul_left_cancel₀ hne this
  have h4 : (2 : ℚ) ^ 2 ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hm2
  rw [this] at h4
  norm_num at h4

end OMA.X283w1P280144

theorem OMA.solution : type_of% @OMA.S_mo_280144.main := OMA.X283w1P280144.solve
