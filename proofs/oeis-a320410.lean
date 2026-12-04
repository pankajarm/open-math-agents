import OMAStatements.S_oeis_a320410
import Mathlib

namespace OMA.W205.CF

open OMA.S_oeis_a320410

lemma small (n : ℕ) (hn : n ≤ 3) :
    ¬ ∃ k : ℕ, 0 < k ∧ n % 2 ^ (k + 3) = 2 ^ (k + 2) := by
  rintro ⟨k, hk, he⟩
  have h1 : n % 2 ^ (k + 3) ≤ n := Nat.mod_le _ _
  have h2 : 2 ^ 3 ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

lemma step (x : ℝ) (n : ℕ) : complete x (n + 1) = (complete x n - (⌊complete x n⌋ : ℤ))⁻¹ := rfl

lemma inv_facts (a y : ℝ) (hy : y = a⁻¹) (h1 : 1 ≤ y) : 0 < a ∧ a * y = 1 := by
  have ha : 0 < a := by
    by_contra h
    push Not at h
    have : a⁻¹ ≤ 0 := inv_nonpos.2 h
    linarith
  exact ⟨ha, by rw [hy]; exact mul_inv_cancel₀ ha.ne'⟩

theorem disp : ¬ (∃ t : ℝ,
    (∀ n, quotientAt (4 * t) n = 6 * quotientAt t n) ∧
    (∀ k n : ℕ, 0 < k → n % 2 ^ (k + 3) = 2 ^ (k + 2) →
      quotientAt t n = 5 * 24 ^ k) ∧
    (∀ n : ℕ, (¬ ∃ k : ℕ, 0 < k ∧ n % 2 ^ (k + 3) = 2 ^ (k + 2)) →
      quotientAt t n = 1)) := by
  rintro ⟨t, h1, -, h3⟩
  have q0 := h3 0 (small 0 (by norm_num))
  have q1 := h3 1 (small 1 (by norm_num))
  have q2 := h3 2 (small 2 (by norm_num))
  have q3 := h3 3 (small 3 (by norm_num))
  have p0 := h1 0
  have p1 := h1 1
  rw [q0] at p0
  rw [q1] at p1
  simp only [quotientAt] at q0 q1 q2 q3 p0 p1
  rw [step, step, step] at q3
  rw [step, step] at q2
  rw [step] at q1 p1
  rw [q2] at q3
  rw [q1] at q2 q3
  rw [q0] at q1 q2 q3
  rw [p0] at p1
  have e0 : complete t 0 = t := rfl
  have e4 : complete (4 * t) 0 = 4 * t := rfl
  rw [e0] at q0 q1 q2 q3
  rw [e4] at p0 p1
  norm_num at q0 q1 q2 q3 p0 p1
  rw [Int.floor_eq_iff] at q0 q1 q2 q3 p0 p1
  norm_num at q0 q1 q2 q3 p0 p1
  obtain ⟨ha, hax⟩ := inv_facts (t - 1) _ rfl q1.1
  obtain ⟨hb, hbx⟩ := inv_facts ((t - 1)⁻¹ - 1) _ rfl q2.1
  obtain ⟨hc, hcx⟩ := inv_facts (((t - 1)⁻¹ - 1)⁻¹ - 1) _ rfl q3.1
  obtain ⟨hd, hdx⟩ := inv_facts (4 * t - 6) _ rfl (by linarith [p1.1])
  set x1 := (t - 1)⁻¹
  set x2 := (x1 - 1)⁻¹
  set x3 := (x2 - 1)⁻¹
  set y1 := (4 * t - 6)⁻¹
  have s1 : 4 * t - 6 ≤ 1 / 6 := by nlinarith
  have s2 : 24 / 13 ≤ x1 := by nlinarith
  have s3 : x2 ≤ 13 / 11 := by nlinarith
  have s4 : 11 / 2 ≤ x3 := by nlinarith
  linarith [q3.2]

end OMA.W205.CF

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a320410.main) := OMA.W205.CF.disp
