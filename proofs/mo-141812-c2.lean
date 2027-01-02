import OMAStatements.S_mo_141812_c2
import Mathlib
-- No part of the parent's merged proof (PR #182871) is reused.

namespace M4Fusion141812

open OMA.S_mo_141812_c2

/-- Coprime divisibility step: if `b ∣ β * a` and `gcd a b = 1` then `b ∣ β`. -/
lemma dvd_of_coprime_mul {a b β : ℕ} (h : Nat.gcd a b = 1) (hd : b ∣ β * a) : b ∣ β :=
  (Nat.Coprime.dvd_of_dvd_mul_right (Nat.coprime_comm.mp h) hd)

lemma zero_of_dvd_lt {β b : ℕ} (hd : b ∣ β) (hlt : β < b) : β = 0 :=
  Nat.eq_zero_of_dvd_of_lt hd hlt

end M4Fusion141812

open OMA.S_mo_141812_c2 M4Fusion141812 in
theorem OMA.solution : type_of% @OMA.S_mo_141812_c2.main := by
  intro R ha hab hg
  set a := R.d 1 with ha_def
  set b := R.d 2 with hb_def
  have h11 := R.d_mul 1 1
  have h12 := R.d_mul 1 2
  have h22 := R.d_mul 2 2
  simp only [Fin.sum_univ_three, R.d_zero] at h11 h12 h22
  rw [← ha_def, ← hb_def] at h11 h12 h22
  have hd0 : R.dual 0 = 0 := R.dual_zero
  have hdd1 := R.dual_dual 1
  have hdd2 := R.dual_dual 2
  have hb_pos : 0 < b := by omega
  -- the dual of 1
  have hcases : (R.dual 1 = 1 ∧ R.dual 2 = 2) ∨ (R.dual 1 = 2 ∧ R.dual 2 = 1) := by
    have h1 : R.dual 1 ≠ 0 := by
      intro h; rw [h, hd0] at hdd1; exact absurd hdd1 (by decide)
    have h2 : R.dual 2 ≠ 0 := by
      intro h; rw [h, hd0] at hdd2; exact absurd hdd2 (by decide)
    have : ∀ x : Fin 3, x ≠ 0 → x = 1 ∨ x = 2 := by decide
    rcases this _ h1 with e1 | e1 <;> rcases this _ h2 with e2 | e2
    · rw [e2] at hdd2; rw [e1] at hdd2; exact absurd hdd2 (by decide)
    · exact Or.inl ⟨e1, e2⟩
    · exact Or.inr ⟨e1, e2⟩
    · rw [e1, e2] at hdd1; exact absurd hdd1 (by decide)
  rcases hcases with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · -- self-dual case
    have n110 : R.N 1 1 0 = 1 := by rw [R.to_unit, e1]; simp
    have n120 : R.N 1 2 0 = 0 := by rw [R.to_unit, e1]; simp
    have n121 : R.N 1 2 1 = R.N 1 1 2 := by rw [R.frobenius, e1]
    rw [n110] at h11
    rw [n120, n121] at h12
    set β := R.N 1 1 2
    have hdiv : b ∣ β * a := by
      refine ⟨a - R.N 1 2 2, ?_⟩
      have : a * b = β * a + R.N 1 2 2 * b := by linarith
      have hle : R.N 1 2 2 * b ≤ a * b := by rw [this]; omega
      have hle' : R.N 1 2 2 ≤ a := Nat.le_of_mul_le_mul_right hle hb_pos
      rw [Nat.mul_sub, mul_comm b a, this]; rw [mul_comm b]; omega
    have hβb : b ∣ β := dvd_of_coprime_mul hg hdiv
    have hβ0 : β = 0 := by
      rcases Nat.eq_zero_or_pos β with h | h
      · exact h
      · exfalso
        have hbβ : b ≤ β := Nat.le_of_dvd h hβb
        have : b * b ≤ β * b := Nat.mul_le_mul_right b hbβ
        have : a * a < b * b := Nat.mul_lt_mul'' hab hab
        nlinarith
    rw [hβ0] at h11
    have : a ∣ 1 := ⟨a - R.N 1 1 1, by
      have hle : R.N 1 1 1 * a ≤ a * a := by nlinarith
      have hle' : R.N 1 1 1 ≤ a := Nat.le_of_mul_le_mul_right hle (by omega)
      rw [Nat.mul_sub]
      have : a * a = 1 + a * R.N 1 1 1 := by linarith
      omega⟩
    have := Nat.le_of_dvd one_pos this
    omega
  · -- 1 and 2 dual to each other
    have n110 : R.N 1 1 0 = 0 := by rw [R.to_unit, e1]; simp
    have n220 : R.N 2 2 0 = 0 := by rw [R.to_unit, e2]; simp
    have n221 : R.N 2 2 1 = R.N 1 1 2 := by rw [R.frobenius, e2]
    have n222 : R.N 2 2 2 = R.N 1 2 2 := by rw [R.frobenius, e2]
    rw [n110] at h11
    rw [n220, n221, n222] at h22
    set β := R.N 1 1 2
    have hdiv : a ∣ β * b := by
      refine ⟨a - R.N 1 1 1, ?_⟩
      have : a * a = R.N 1 1 1 * a + β * b := by linarith
      have hle : R.N 1 1 1 * a ≤ a * a := by rw [this]; omega
      have hle' : R.N 1 1 1 ≤ a := Nat.le_of_mul_le_mul_right hle (by omega)
      rw [Nat.mul_sub, this]; rw [mul_comm a (R.N 1 1 1)]; omega
    have hβa : a ∣ β := Nat.Coprime.dvd_of_dvd_mul_right hg hdiv
    have hβ0 : β = 0 := by
      rcases Nat.eq_zero_or_pos β with h | h
      · exact h
      · exfalso
        have haβ : a ≤ β := Nat.le_of_dvd h hβa
        have : a * b ≤ β * b := Nat.mul_le_mul_right b haβ
        have : a * a < a * b := Nat.mul_lt_mul_of_pos_left hab (by omega)
        nlinarith
    rw [hβ0] at h22
    have hN : R.N 1 2 2 = b := by
      have : b * b = R.N 1 2 2 * b := by linarith
      exact (Nat.eq_of_mul_eq_mul_right hb_pos this).symm
    rw [hN] at h12
    have : a * b < b * b := Nat.mul_lt_mul_of_pos_right hab hb_pos
    nlinarith
