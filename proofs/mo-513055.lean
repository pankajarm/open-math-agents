import OMAStatements.S_mo_513055
import Mathlib
-- Credit: @pankajarm

theorem OMA.aux513055 (A : Type) [Ring A] (u v a ε : A)
    (huv : u * v = 1) (hvu : v * u = 1) (hεε : ε * ε = 0)
    (hu : u * ε = ε * u) (hv : v * ε = ε * v) (ha : a * ε = ε * a) :
    (u + a * ε) * (v - v * a * v * ε) = 1 ∧ (v - v * a * v * ε) * (u + a * ε) = 1 := by
  constructor
  · have e1 : u * (v * a * v * ε) = a * v * ε := by
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc, huv, one_mul]
    have e2 : a * ε * v = a * v * ε := by rw [mul_assoc, ← hv, ← mul_assoc]
    have e3 : a * ε * (v * a * v * ε) = 0 := by
      have : a * ε * (v * a * v * ε) = a * v * a * v * (ε * ε) := by
        have h1 : ε * (v * a * v) = v * a * v * ε := by
          rw [mul_assoc v a v, mul_assoc v (a * v) ε, mul_assoc a v ε, hv, ← mul_assoc a ε v, ha,
            mul_assoc ε a v, ← mul_assoc v ε, hv, mul_assoc, ← mul_assoc ε]
        rw [mul_assoc a ε, ← mul_assoc ε, h1]; simp only [mul_assoc]
      rw [this, hεε, mul_zero]
    rw [mul_sub, add_mul, add_mul, huv, e1, e2, e3]; abel
  · have e1 : v * a * v * ε * u = v * a * ε := by
      rw [mul_assoc _ ε u, ← hu, ← mul_assoc, mul_assoc (v * a) v u, hvu, mul_one]
    have e3 : v * a * v * ε * (a * ε) = 0 := by
      have h1 : ε * (a * ε) = a * (ε * ε) := by rw [← mul_assoc, ← ha, mul_assoc]
      rw [mul_assoc _ ε, h1, hεε]; simp
    rw [sub_mul, mul_add, mul_add, hvu, e1, e3, ← mul_assoc]; abel

theorem OMA.solution : type_of% @OMA.S_mo_513055.main := by
  intro A _ u a ε hεε hu hv ha
  obtain ⟨h1, h2⟩ := OMA.aux513055 A u (u⁻¹ : Aˣ).val a ε u.mul_inv u.inv_mul hεε hu hv ha
  obtain ⟨h3, h4⟩ := OMA.aux513055 A 1 1 a ε (one_mul 1) (one_mul 1) hεε (by simp) (by simp) ha
  simp only [one_mul, mul_one] at h3 h4
  exact ⟨⟨h1, h2, ⟨⟨_, _, h1, h2⟩, rfl⟩⟩, ⟨h3, h4, ⟨⟨_, _, h3, h4⟩, rfl⟩⟩⟩
