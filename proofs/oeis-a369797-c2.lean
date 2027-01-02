import OMAStatements.S_oeis_a369797_c2
import Mathlib

/-
Route. The lemmas r, lf, nest_formula, lf_succ and two_r are those of the merged proof of
oeis-a369797 (ceejcake, pull request 47911; shorter version by MasonEAX1337, pull request 69318).
With n = j + 3 they give a(n) = den (A / (3n - 2)) with 2 A = (3n - 2) L + n (n-2)!. Hence a(n)
divides 3n - 2, and if p = 3n - 2 is prime then p does not divide A (it would divide n (n-2)!, whose
factors are all below p), so a(n) = p. For a prime p with p % 6 = 1 take n = (p + 2)/3: every
earlier term a(m) is at most 3m - 2 < p.
-/

namespace OMA.P_oeis_a369797_c2

open OMA.S_oeis_a369797_c2 Nat

/-- The numerators: r(0) = 0, r(1) = 1, r(j+2) = (j+3) (r(j+1) - r(j)). -/
def r : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | j + 2 => ((j : ℤ) + 3) * (r (j + 1) - r j)

/-- The left factorial 0! + 1! + ... + (j-1)!. -/
def lf (j : ℕ) : ℕ := ∑ i ∈ Finset.range j, i !

lemma nest_formula (j : ℕ) : ∀ y : ℚ, (j : ℚ) + 1 ≤ y →
    nest (j + 1) y = (((j : ℚ) + 2) * y - (j + 1) * (j + 3)) / ((r (j + 1) : ℚ) * y - (j + 3) * r j) := by
  induction j with
  | zero =>
    intro y hy
    have hy0 : y ≠ 0 := by
      intro h
      rw [h] at hy
      norm_num at hy
    have e0 : nest (0 + 1) y = 2 - 3 / y := by simp [nest]
    rw [e0]
    simp only [r]
    norm_num
    field_simp
  | succ j ih =>
    intro y hy
    have hjq : (0 : ℚ) ≤ j := Nat.cast_nonneg j
    have hypos : 0 < y := by push_cast at hy; linarith
    have hy0 : y ≠ 0 := hypos.ne'
    have hstep : nest (j + 1 + 1) y = nest (j + 1) (((j : ℚ) + 3) - ((j : ℚ) + 4) / y) := by
      show nest (j + 1) (((j + 1 : ℕ) : ℚ) + 2 - (((j + 1 : ℕ) : ℚ) + 3) / y) = _
      congr 1
      push_cast
      ring
    have hy' : (j : ℚ) + 1 ≤ ((j : ℚ) + 3) - ((j : ℚ) + 4) / y := by
      have h1 : ((j : ℚ) + 4) / y ≤ 2 := by
        rw [div_le_iff₀ hypos]
        push_cast at hy
        nlinarith
      linarith
    rw [hstep, ih _ hy']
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

lemma a_eq (j : ℕ) : a (j + 3) = ((((((j : ℤ) + 5) * r (j + 1) - ((j : ℤ) + 3) * r j : ℤ) : ℚ)) /
    (((3 * j + 7 : ℕ) : ℤ) : ℚ)).den := by
  have hjq : (0 : ℚ) ≤ j := Nat.cast_nonneg j
  have hval : 1 / nest (j + 1) (((j + 3 : ℕ) : ℚ) + 2)
      = ((((j : ℤ) + 5) * r (j + 1) - ((j : ℤ) + 3) * r j : ℤ) : ℚ) / ((3 * j + 7 : ℕ) : ℚ) := by
    rw [nest_formula j _ (by push_cast; linarith), one_div_div]
    congr 1
    · push_cast
      ring
    · push_cast
      ring
  simp only [a, show j + 3 - 2 = j + 1 by omega, hval, Int.cast_natCast]

lemma two_A (j : ℕ) : 2 * (((j : ℤ) + 5) * r (j + 1) - ((j : ℤ) + 3) * r j)
      = ((3 * j + 7 : ℕ) : ℤ) * (lf (j + 1) : ℕ) + (((j + 3) * (j + 1)! : ℕ) : ℤ) := by
  obtain ⟨h1, h2⟩ := two_r j
  have e1 : (lf (j + 1) : ℤ) = lf j + j ! := by rw [lf_succ]; push_cast; ring
  rw [Nat.factorial_succ]
  push_cast
  rw [e1] at h2 ⊢
  linear_combination ((j : ℤ) + 5) * h2 - ((j : ℤ) + 3) * h1

lemma a_dvd (j : ℕ) : a (j + 3) ∣ 3 * j + 7 := by
  rw [a_eq, ← Rat.divInt_eq_div]
  have h := Rat.den_dvd (((j : ℤ) + 5) * r (j + 1) - ((j : ℤ) + 3) * r j) ((3 * j + 7 : ℕ) : ℤ)
  exact Int.natCast_dvd_natCast.mp h

lemma a_le (m : ℕ) (hm : 3 ≤ m) : a m ≤ 3 * m - 2 := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 3 := ⟨m - 3, by omega⟩
  have := Nat.le_of_dvd (by omega) (a_dvd j)
  omega

lemma a_prime (j : ℕ) (hp : (3 * j + 7).Prime) : a (j + 3) = 3 * j + 7 := by
  have hcop : Nat.Coprime (((j : ℤ) + 5) * r (j + 1) - ((j : ℤ) + 3) * r j).natAbs
      ((3 * j + 7 : ℕ) : ℤ).natAbs := by
    rw [Int.natAbs_natCast, Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
    intro hd
    have hd' : ((3 * j + 7 : ℕ) : ℤ) ∣ ((j + 3) * (j + 1)! : ℕ) := by
      have h2 : ((3 * j + 7 : ℕ) : ℤ) ∣ 2 * (((j : ℤ) + 5) * r (j + 1) - ((j : ℤ) + 3) * r j) :=
        Dvd.dvd.mul_left (Int.natCast_dvd.mpr hd) 2
      rw [two_A] at h2
      exact (dvd_add_right (Dvd.intro _ rfl)).mp h2
    have hd'' : 3 * j + 7 ∣ (j + 3) * (j + 1)! := by exact_mod_cast hd'
    rcases (Nat.Prime.dvd_mul hp).mp hd'' with h | h
    · have := Nat.le_of_dvd (by omega) h
      omega
    · have := (Nat.Prime.dvd_factorial hp).mp h
      omega
  have h := Rat.den_div_eq_of_coprime (by positivity) hcop
  rw [a_eq]
  exact_mod_cast h

theorem result (p : ℕ) (hp : p.Prime) (h6 : p % 6 = 1) :
    ∃ n : ℕ, 3 ≤ n ∧ a n = p ∧ ∀ m : ℕ, 3 ≤ m → m < n → a m < p := by
  have h7 : 7 ≤ p := by
    have := hp.two_le
    rcases Nat.lt_or_ge p 7 with h | h
    · interval_cases p <;> simp_all
    · exact h
  obtain ⟨j, hj⟩ : ∃ j, p = 3 * j + 7 := ⟨(p - 7) / 3, by omega⟩
  subst hj
  refine ⟨j + 3, by omega, a_prime j hp, fun m hm hmn => ?_⟩
  have := a_le m hm
  omega

end OMA.P_oeis_a369797_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a369797_c2.main :=
  fun p hp h6 => OMA.P_oeis_a369797_c2.result p hp h6
