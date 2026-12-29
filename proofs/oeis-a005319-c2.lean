import OMAStatements.S_oeis_a005319_c2
import Mathlib

namespace OMA.P_oeis_a005319_c2
open OMA.S_oeis_a005319_c2

/-- The combination on the right-hand side. -/
def f (n : ℕ) : ℤ := a090390 (n + 1) + a001542 (n + 1) + a046729 n - a (n + 1)

lemma a_rec (n : ℕ) : a (n + 2) = 6 * a (n + 1) - a n := by rw [a]
lemma c_rec (n : ℕ) : a001542 (n + 2) = 6 * a001542 (n + 1) - a001542 n := by rw [a001542]
lemma b_rec (n : ℕ) : a090390 (n + 3) = 5 * a090390 (n + 2) + 5 * a090390 (n + 1) - a090390 n := by
  rw [a090390]
lemma d_rec (n : ℕ) : a046729 (n + 3) = 5 * a046729 (n + 2) + 5 * a046729 (n + 1) - a046729 n := by
  rw [a046729]

/-- `f` satisfies the order-3 recurrence with characteristic polynomial `(x+1)(x^2-6x+1)`. -/
lemma f_rec (n : ℕ) : f (n + 3) = 5 * f (n + 2) + 5 * f (n + 1) - f n := by
  have h1 := a_rec (n + 2)
  have h2 := a_rec (n + 1)
  have h3 := c_rec (n + 2)
  have h4 := c_rec (n + 1)
  have h5 := b_rec (n + 1)
  have h6 := d_rec n
  simp only [f]
  rw [show n + 3 + 1 = n + 2 + 2 from rfl, show n + 2 + 1 = n + 1 + 2 from rfl] at *
  rw [show n + 1 + 2 + 1 = n + 2 + 2 from rfl]
  rw [show n + 1 + 3 = n + 2 + 2 from rfl] at h5
  rw [show n + 1 + 1 + 1 = n + 1 + 2 from rfl, show n + 1 + 1 = n + 2 from rfl] at h5
  rw [show n + 2 + 1 = n + 1 + 2 from rfl] at h1 h3
  rw [show n + 1 + 1 = n + 2 from rfl] at h2 h4
  rw [show n + 1 + 1 = n + 2 from rfl]
  rw [show n + 3 = n + 1 + 2 from rfl] at h6 ⊢
  linarith

lemma key : ∀ n : ℕ, f n = (-1 : ℤ) ^ (n + 1) ∧ f (n + 1) = (-1 : ℤ) ^ (n + 2) ∧
    f (n + 2) = (-1 : ℤ) ^ (n + 3) := by
  intro n
  induction n with
  | zero => refine ⟨by decide, by decide, by decide⟩
  | succ k ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    refine ⟨h1, h2, ?_⟩
    rw [f_rec, h0, h1, h2]
    ring

end OMA.P_oeis_a005319_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a005319_c2.main := by
  intro n
  exact ((OMA.P_oeis_a005319_c2.key n).1).symm
