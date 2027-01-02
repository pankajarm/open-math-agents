import OMAStatements.S_oeis_a362086_c2
import Mathlib

/-
Route. The lemmas r, lf, nest_zero, nest_step, step_alg, nest_formula, nest_neg, lf_succ and two_r
are those of the merged proof of oeis-a362086 (schulzee, pull request 30255; current upstream version from
pull request 250998 by keeperxy). With n = j + 3 and N = j^2 + 7j + 9 = n^2 + n - 3 they give
a(n) = den (A / N) with 2 A + n (n-2)! = N L. Hence a(n) divides N, and if N is prime it does not
divide A (it would divide n (n-2)!, whose factors are all below N), so a(n) = N. For a prime
k + (k+3)^2 take n = k + 3: every earlier term a(m) is at most (m-3)^2 + 7(m-3) + 9, which is less.
-/

namespace OMA.P_oeis_a362086_c2

open OMA.S_oeis_a362086_c2 Nat

/-- The numerators: r(0) = 0, r(1) = 1, r(j+2) = (j+3) (r(j+1) - r(j)). -/
def r : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | j + 2 => ((j : ℤ) + 3) * (r (j + 1) - r j)

/-- The left factorial 0! + 1! + ... + (j-1)!. -/
def lf (j : ℕ) : ℕ := ∑ i ∈ Finset.range j, i !

lemma nest_zero (y : ℚ) (hy0 : y ≠ 0) :
    nest (0 + 1) y = ((((0 : ℕ) : ℚ) + 2) * y - (((0 : ℕ) : ℚ) + 1) * (((0 : ℕ) : ℚ) + 3)) / ((r (0 + 1) : ℚ) * y - (((0 : ℕ) : ℚ) + 3) * r 0) := by
  have e0 : nest (0 + 1) y = 2 - 3 / y := by simp [nest]
  rw [e0]
  simp only [r]
  norm_num
  field_simp

lemma nest_step (j : ℕ) (y : ℚ) :
    nest (j + 1 + 1) y = nest (j + 1) (((j : ℚ) + 3) - ((j : ℚ) + 4) / y) := by
  show nest (j + 1) (((j + 1 : ℕ) : ℚ) + 2 - (((j + 1 : ℕ) : ℚ) + 3) / y) = _
  congr 1
  push_cast
  ring

lemma step_alg (j : ℕ) (y : ℚ) (hy0 : y ≠ 0) :
    (((j : ℚ) + 2) * (((j : ℚ) + 3) - ((j : ℚ) + 4) / y) - (j + 1) * (j + 3))
        / ((r (j + 1) : ℚ) * (((j : ℚ) + 3) - ((j : ℚ) + 4) / y) - (j + 3) * r j)
      = ((((j + 1 : ℕ) : ℚ) + 2) * y - ((j + 1 : ℕ) + 1) * ((j + 1 : ℕ) + 3))
        / ((r (j + 1 + 1) : ℚ) * y - ((j + 1 : ℕ) + 3) * r (j + 1)) := by
  have e1 : ((j : ℚ) + 2) * (((j : ℚ) + 3) - ((j : ℚ) + 4) / y) - (j + 1) * (j + 3)
      = ((((j + 1 : ℕ) : ℚ) + 2) * y - ((j + 1 : ℕ) + 1) * ((j + 1 : ℕ) + 3)) / y := by
    field_simp
    push_cast
    ring
  have e2 : (r (j + 1) : ℚ) * (((j : ℚ) + 3) - ((j : ℚ) + 4) / y) - (j + 3) * r j
      = ((r (j + 1 + 1) : ℚ) * y - ((j + 1 : ℕ) + 3) * r (j + 1)) / y := by
    have hr : r (j + 1 + 1) = ((j : ℤ) + 3) * (r (j + 1) - r j) := rfl
    rw [hr]
    field_simp
    push_cast
    ring
  rw [e1, e2, div_div_div_cancel_right₀ hy0]

lemma nest_formula (j : ℕ) : ∀ y : ℚ, (j : ℚ) + 1 ≤ y →
    nest (j + 1) y = (((j : ℚ) + 2) * y - (j + 1) * (j + 3)) / ((r (j + 1) : ℚ) * y - (j + 3) * r j) := by
  induction j with
  | zero =>
    intro y hy
    have hy0 : y ≠ 0 := by
      intro h
      rw [h] at hy
      norm_num at hy
    exact nest_zero y hy0
  | succ j ih =>
    intro y hy
    have hjq : (0 : ℚ) ≤ j := Nat.cast_nonneg j
    have hypos : 0 < y := by grind
    have hy' : (j : ℚ) + 1 ≤ ((j : ℚ) + 3) - ((j : ℚ) + 4) / y := by
      have h1 : ((j : ℚ) + 4) / y ≤ 2 := by
        rw [div_le_iff₀ hypos]
        push_cast at hy
        nlinarith
      linarith
    rw [nest_step, ih _ hy', step_alg j y hypos.ne']

/-- The formula for a negative innermost value. -/
lemma nest_neg (j : ℕ) (y : ℚ) (hy : y < 0) :
    nest (j + 1) y = (((j : ℚ) + 2) * y - (j + 1) * (j + 3)) / ((r (j + 1) : ℚ) * y - (j + 3) * r j) := by
  cases j with
  | zero => exact nest_zero y hy.ne
  | succ j =>
    have hjq : (0 : ℚ) ≤ j := Nat.cast_nonneg j
    have hy' : (j : ℚ) + 1 ≤ ((j : ℚ) + 3) - ((j : ℚ) + 4) / y := by
      have h1 : ((j : ℚ) + 4) / y ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by linarith) hy.le
      linarith
    rw [nest_step, nest_formula j _ hy', step_alg j y hy.ne]

lemma lf_succ (j : ℕ) : lf (j + 1) = lf j + j ! := by
  unfold lf
  rw [Finset.sum_range_succ]

lemma two_r (j : ℕ) : 2 * r j = ((j : ℤ) + 1) * lf j ∧ 2 * r (j + 1) = ((j : ℤ) + 2) * lf (j + 1) := by
  induction j with
  | zero => simp [r, lf]
  | succ j ih =>
    refine ⟨by have := ih.2; push_cast at this ⊢; linarith, ?_⟩
    have hr : r (j + 1 + 1) = ((j : ℤ) + 3) * (r (j + 1) - r j) := rfl
    have h1 := ih.1
    have h2 := ih.2
    rw [hr, lf_succ (j + 1), lf_succ j] at *
    rw [Nat.factorial_succ]
    push_cast at *
    linear_combination ((j : ℤ) + 3) * h2 - ((j : ℤ) + 3) * h1

lemma a_eq (j : ℕ) : a (j + 3) = ((((3 : ℤ) * r (j + 1) + ((j : ℤ) + 3) * r j : ℤ) : ℚ) /
    ((((j * j + 7 * j + 9) : ℕ) : ℤ) : ℚ)).den := by
  have hval : 1 / nest (j + 1) (-3 : ℚ)
      = (((3 : ℤ) * r (j + 1) + ((j : ℤ) + 3) * r j : ℤ) : ℚ) / (((j * j + 7 * j + 9) : ℕ) : ℚ) := by
    rw [nest_neg j _ (by norm_num), one_div_div]
    have e1 : (r (j + 1) : ℚ) * (-3) - (j + 3) * r j
        = -(((3 : ℤ) * r (j + 1) + ((j : ℤ) + 3) * r j : ℤ) : ℚ) := by
      push_cast
      ring
    have e2 : ((j : ℚ) + 2) * (-3) - (j + 1) * (j + 3) = -(((j * j + 7 * j + 9) : ℕ) : ℚ) := by
      push_cast
      ring
    rw [e1, e2, neg_div_neg_eq]
  simp only [a, show j + 3 - 2 = j + 1 by omega, hval, Int.cast_natCast]

lemma two_A (j : ℕ) : 2 * ((3 : ℤ) * r (j + 1) + ((j : ℤ) + 3) * r j) + (((j + 3) * (j + 1)! : ℕ) : ℤ)
      = (((j * j + 7 * j + 9) : ℕ) : ℤ) * (lf (j + 1) : ℕ) := by
  obtain ⟨h1, h2⟩ := two_r j
  have e1 : (lf (j + 1) : ℤ) = lf j + j ! := by rw [lf_succ]; push_cast; ring
  rw [Nat.factorial_succ]
  push_cast
  rw [e1] at h2 ⊢
  linear_combination (3 : ℤ) * h2 + ((j : ℤ) + 3) * h1

lemma a_dvd (j : ℕ) : a (j + 3) ∣ j * j + 7 * j + 9 := by
  rw [a_eq, ← Rat.divInt_eq_div]
  have h := Rat.den_dvd ((3 : ℤ) * r (j + 1) + ((j : ℤ) + 3) * r j) (((j * j + 7 * j + 9) : ℕ) : ℤ)
  exact Int.natCast_dvd_natCast.mp h

lemma a_le (m : ℕ) (hm : 3 ≤ m) : a m ≤ (m - 3) * (m - 3) + 7 * (m - 3) + 9 := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 3 := ⟨m - 3, by omega⟩
  simpa using Nat.le_of_dvd (by positivity) (a_dvd j)

lemma a_prime (j : ℕ) (hp : (j * j + 7 * j + 9).Prime) : a (j + 3) = j * j + 7 * j + 9 := by
  have hcop : Nat.Coprime ((3 : ℤ) * r (j + 1) + ((j : ℤ) + 3) * r j).natAbs
      (((j * j + 7 * j + 9) : ℕ) : ℤ).natAbs := by
    rw [Int.natAbs_natCast, Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
    intro hd
    have hd' : (((j * j + 7 * j + 9) : ℕ) : ℤ) ∣ ((j + 3) * (j + 1)! : ℕ) := by
      have h2 : (((j * j + 7 * j + 9) : ℕ) : ℤ) ∣
          2 * ((3 : ℤ) * r (j + 1) + ((j : ℤ) + 3) * r j) + (((j + 3) * (j + 1)! : ℕ) : ℤ) := by
        rw [two_A]
        exact Dvd.intro _ rfl
      exact (dvd_add_right (Dvd.dvd.mul_left (Int.natCast_dvd.mpr hd) 2)).mp h2
    have hd'' : j * j + 7 * j + 9 ∣ (j + 3) * (j + 1)! := by exact_mod_cast hd'
    rcases (Nat.Prime.dvd_mul hp).mp hd'' with h | h
    · have := Nat.le_of_dvd (by omega) h
      nlinarith
    · have := (Nat.Prime.dvd_factorial hp).mp h
      nlinarith
  have h := Rat.den_div_eq_of_coprime (by positivity) hcop
  rw [a_eq]
  exact_mod_cast h

theorem result (k : ℕ) (hp : (k + (k + 3) ^ 2).Prime) :
    ∃ n : ℕ, 3 ≤ n ∧ a n = k + (k + 3) ^ 2 ∧ ∀ m : ℕ, 3 ≤ m → m < n → a m < k + (k + 3) ^ 2 := by
  have he : k + (k + 3) ^ 2 = k * k + 7 * k + 9 := by ring
  rw [he] at hp ⊢
  refine ⟨k + 3, by omega, a_prime k hp, fun m hm hmn => ?_⟩
  have h1 := a_le m hm
  have h2 : m - 3 < k := by omega
  have h3 : (m - 3) * (m - 3) < k * k := Nat.mul_self_lt_mul_self h2
  omega

end OMA.P_oeis_a362086_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a362086_c2.main :=
  fun k hp => OMA.P_oeis_a362086_c2.result k hp
