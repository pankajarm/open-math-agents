import OMAStatements.S_mo_173520
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_173520.main := by
  intro a b hab ha hb
  have hge : a + b < a * b + 1 := by nlinarith
  constructor
  · rintro ⟨i, j, h⟩
    have e : a * b = (i + 1) * a + (j + 1) * b := by
      generalize a * b = P at *
      have : i * a + j * b + a + b = (i + 1) * a + (j + 1) * b := by ring
      omega
    have h1 : a ∣ (j + 1) * b := by
      have : a ∣ (i + 1) * a + (j + 1) * b := e ▸ dvd_mul_right a b
      exact (Nat.dvd_add_right (dvd_mul_left a (i + 1))).mp this
    have h2 : b ∣ (i + 1) * a := by
      have : b ∣ (i + 1) * a + (j + 1) * b := e ▸ dvd_mul_left b a
      exact (Nat.dvd_add_left (dvd_mul_left b (j + 1))).mp this
    have h1' := Nat.le_of_dvd (by omega) (hab.dvd_of_dvd_mul_right h1)
    have h2' := Nat.le_of_dvd (by omega) (hab.symm.dvd_of_dvd_mul_right h2)
    nlinarith
  · intro k hk
    have hk' : (a : ℤ) * b < k + a + b := by
      have : a * b < k + a + b := by
        generalize a * b = P at *
        omega
      exact_mod_cast this
    obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hab
    have ha0 : (0 : ℤ) < a := by exact_mod_cast (by omega : 0 < a)
    set j : ℤ := ((k : ℤ) * v) % a with hj
    have hj0 : 0 ≤ j := Int.emod_nonneg _ ha0.ne'
    have hj1 : j < a := Int.emod_lt_of_pos _ ha0
    have hjd := Int.emod_def ((k : ℤ) * v) a
    set q : ℤ := ((k : ℤ) * v) / a
    have hdiv : (k : ℤ) - j * b = a * (k * u + q * b) := by
      rw [← hj] at hjd
      rw [hjd]
      linear_combination (-(k : ℤ)) * huv
    set m : ℤ := k * u + q * b
    have hm : 0 ≤ m := by
      by_contra hneg
      push Not at hneg
      have : m ≤ -1 := by omega
      have hb0 : (0 : ℤ) ≤ b := by positivity
      have : (a : ℤ) * m ≤ -a := by nlinarith
      nlinarith
    refine ⟨m.toNat, j.toNat, ?_⟩
    have : (k : ℤ) = (m.toNat : ℕ) * a + (j.toNat : ℕ) * b := by
      rw [Int.toNat_of_nonneg hm, Int.toNat_of_nonneg hj0]
      linarith
    exact_mod_cast this
