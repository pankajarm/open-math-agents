import OMAStatements.S_mo_436174
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_436174.main := by
  intro R _ a c u h1 h2 h3 h4
  refine ⟨u * a, ?_, fun x => ⟨?_, ?_⟩⟩
  · calc u * a * (u * a) = u * (a * u) * a := by simp only [mul_assoc]
      _ = u * u * (a * a) := by rw [h3]; simp only [mul_assoc]
      _ = u * (u * c) * a := by rw [h4]; simp only [mul_assoc]
      _ = u * a := by rw [h2, mul_one]
  · rintro ⟨y, rfl⟩
    exact ⟨u * y, by rw [← mul_assoc, h3]⟩
  · rintro ⟨y, rfl⟩
    refine ⟨c * y, ?_⟩
    rw [← h3, mul_assoc, ← mul_assoc u, h2, one_mul]
