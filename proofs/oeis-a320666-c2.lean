import OMAStatements.S_oeis_a320666_c2
import Mathlib

namespace OMA.P_oeis_a320666_c2

open PowerSeries OMA.S_oeis_a320666_c2

lemma f0 (m : ℕ) (h : m ≠ 1) : f (3 * m) = 6 * (m : ℤ) ^ 2 - (m : ℤ) := by
  have h1 : 3 * m ≠ 1 := by omega
  have h3 : 3 * m ≠ 3 := by omega
  have hm : (3 * m) % 3 = 0 := by omega
  have hd : (3 * m) / 3 = m := by omega
  simp [f, h1, h3, hm, hd]

lemma f1 (m : ℕ) (h : m ≠ 0) : f (3 * m + 1) = 6 * (m : ℤ) ^ 2 + 2 * (m : ℤ) + 1 := by
  have h1 : 3 * m + 1 ≠ 1 := by omega
  have h3 : 3 * m + 1 ≠ 3 := by omega
  have hm : (3 * m + 1) % 3 = 1 := by omega
  have hm0 : (3 * m + 1) % 3 ≠ 0 := by omega
  have hd : (3 * m + 1) / 3 = m := by omega
  simp [f, h, h1, h3, hm, hm0, hd]

lemma f2 (m : ℕ) : f (3 * m + 2) = 6 * (m : ℤ) ^ 2 + 6 * (m : ℤ) + 2 := by
  have h1 : 3 * m + 2 ≠ 1 := by omega
  have h3 : 3 * m + 2 ≠ 3 := by omega
  have hm0 : (3 * m + 2) % 3 ≠ 0 := by omega
  have hm1 : (3 * m + 2) % 3 ≠ 1 := by omega
  have hd : (3 * m + 2) / 3 = m := by omega
  simp [f, h1, h3, hm0, hm1, hd]

/-- Barker's order-seven recurrence, at every index `k + 11`. -/
lemma recStep (k : ℕ) :
    f (k + 11) = f (k + 10) + 2 * f (k + 8) - 2 * f (k + 7) - f (k + 5) + f (k + 4) := by
  obtain ⟨j, hj⟩ : ∃ j, k = 3 * j ∨ k = 3 * j + 1 ∨ k = 3 * j + 2 := ⟨k / 3, by omega⟩
  rcases hj with h | h | h <;> subst h
  · have e1 : 3 * j + 11 = 3 * (j + 3) + 2 := by omega
    have e2 : 3 * j + 10 = 3 * (j + 3) + 1 := by omega
    have e3 : 3 * j + 8 = 3 * (j + 2) + 2 := by omega
    have e4 : 3 * j + 7 = 3 * (j + 2) + 1 := by omega
    have e5 : 3 * j + 5 = 3 * (j + 1) + 2 := by omega
    have e6 : 3 * j + 4 = 3 * (j + 1) + 1 := by omega
    rw [e1, e2, e3, e4, e5, e6, f2, f1 _ (by omega), f2, f1 _ (by omega), f2, f1 _ (by omega)]
    push_cast
    ring
  · have e1 : 3 * j + 1 + 11 = 3 * (j + 4) := by omega
    have e2 : 3 * j + 1 + 10 = 3 * (j + 3) + 2 := by omega
    have e3 : 3 * j + 1 + 8 = 3 * (j + 3) := by omega
    have e4 : 3 * j + 1 + 7 = 3 * (j + 2) + 2 := by omega
    have e5 : 3 * j + 1 + 5 = 3 * (j + 2) := by omega
    have e6 : 3 * j + 1 + 4 = 3 * (j + 1) + 2 := by omega
    rw [e1, e2, e3, e4, e5, e6, f0 _ (by omega), f2, f0 _ (by omega), f2, f0 _ (by omega), f2]
    push_cast
    ring
  · have e1 : 3 * j + 2 + 11 = 3 * (j + 4) + 1 := by omega
    have e2 : 3 * j + 2 + 10 = 3 * (j + 4) := by omega
    have e3 : 3 * j + 2 + 8 = 3 * (j + 3) + 1 := by omega
    have e4 : 3 * j + 2 + 7 = 3 * (j + 3) := by omega
    have e5 : 3 * j + 2 + 5 = 3 * (j + 2) + 1 := by omega
    have e6 : 3 * j + 2 + 4 = 3 * (j + 2) := by omega
    rw [e1, e2, e3, e4, e5, e6, f1 _ (by omega), f0 _ (by omega), f1 _ (by omega),
      f0 _ (by omega), f1 _ (by omega), f0 _ (by omega)]
    push_cast
    ring

lemma recRange (n : ℕ) (hn : 11 ≤ n) :
    f n = f (n - 1) + 2 * f (n - 3) - 2 * f (n - 4) - f (n - 6) + f (n - 7) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 11 := ⟨n - 11, by omega⟩
  have c1 : k + 11 - 1 = k + 10 := by omega
  have c3 : k + 11 - 3 = k + 8 := by omega
  have c4 : k + 11 - 4 = k + 7 := by omega
  have c6 : k + 11 - 6 = k + 5 := by omega
  have c7 : k + 11 - 7 = k + 4 := by omega
  rw [c1, c3, c4, c6, c7]
  exact recStep k

lemma gfEq : mk f * ((1 - X) ^ 3 * (1 + X + X ^ 2) ^ 2) =
    (X ^ 2 * (2 + 4 * X + 3 * X ^ 2 + X ^ 3 + X ^ 5 + X ^ 6 + X ^ 7 - X ^ 8) : PowerSeries ℤ) := by
  have hD : ((1 - X) ^ 3 * (1 + X + X ^ 2) ^ 2 : PowerSeries ℤ)
      = 1 - X - 2 * X ^ 3 + 2 * X ^ 4 + X ^ 6 - X ^ 7 := by ring
  rw [hD]
  ext k
  rcases Nat.lt_or_ge k 11 with hk | hk
  · interval_cases k <;>
      simp [← map_ofNat C, -eq_intCast, mul_add, mul_sub, ← mul_assoc, coeff_mul_X_pow',
        f] <;> norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 11 := ⟨k - 11, by omega⟩
    have h := recStep m
    simp [← map_ofNat C, -eq_intCast, mul_add, mul_sub, ← mul_assoc, coeff_mul_X_pow']
    linarith

end OMA.P_oeis_a320666_c2

open OMA.P_oeis_a320666_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a320666_c2.main := by
  refine ⟨?_, gfEq, fun n hn => recRange n hn, ?_⟩
  · decide
  · norm_num [OMA.S_oeis_a320666_c2.f]
