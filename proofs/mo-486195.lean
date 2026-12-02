import OMAStatements.S_mo_486195
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_486195.main := by
  intro R _ h x y
  have h3 : ∀ a : R, a * (a * a) = a := fun a => by
    have := h a; rw [pow_succ, pow_two, mul_assoc] at this; exact this
  have red : ∀ a : R, a * a = 0 → a = 0 := fun a ha => by
    rw [← h3 a, ha, mul_zero]
  have idem : ∀ e : R, e * e = e → ∀ z, e * z = z * e := by
    intro e he z
    have he' : ∀ w : R, e * (e * w) = e * w := fun w => by rw [← mul_assoc, he]
    have h1 : e * z = e * z * e := by
      have := red (e * z - e * z * e) (by
        simp only [sub_mul, mul_sub, mul_assoc, he']; abel)
      exact sub_eq_zero.mp this
    have h2 : z * e = e * z * e := by
      have := red (z * e - e * z * e) (by
        simp only [sub_mul, mul_sub, mul_assoc, he']; abel)
      exact sub_eq_zero.mp this
    rw [h1, h2]
  have cen : ∀ a z : R, a * a * z = z * (a * a) := fun a z => idem (a * a) (by
    rw [mul_assoc, h3]) z
  have two : (x + x) * y = y * (x + x) := by
    have e1 := cen (x + 1) y
    have e2 := cen x y
    rw [add_mul, mul_add]
    have : x * x * y + x * y + (x * y + y) = y * (x * x) + y * x + (y * x + y) := by
      simpa [add_mul, mul_add, add_assoc] using e1
    rw [e2, add_assoc, add_assoc] at this
    have := add_left_cancel this
    rw [← add_assoc, ← add_assoc] at this
    exact add_right_cancel this
  have three : (x + x + x) = -(x * x + x * x + x * x) := by
    have key := h3 (x + x * x)
    simp only [add_mul, mul_add, mul_assoc, h3] at key
    rw [eq_neg_iff_add_eq_zero]
    have : (x + x + x + (x * x + x * x + x * x)) + (x + x * x) = x + x * x := by
      rw [show (x + x + x + (x * x + x * x + x * x)) + (x + x * x) =
        x + x * x + (x * x + x) + (x * x + x + (x + x * x)) by abel]
      exact key
    exact add_eq_right.mp this
  have t3 : (x + x + x) * y = y * (x + x + x) := by
    rw [three, neg_mul, mul_neg, add_mul, add_mul, mul_add, mul_add, cen x y]
  have : x = (x + x + x) - (x + x) := by abel
  rw [this, sub_mul, mul_sub, t3, two]
