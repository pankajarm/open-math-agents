import OMAStatements.S_arxiv_2509_02365
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_02365.main := by
  intro U Q A cross act invAct φ
  constructor
  · rintro ⟨-, h2, h3⟩
    refine ⟨fun m => ?_, fun m => ?_⟩
    · have h := h2 m
      revert h
      generalize OMA.S_arxiv_2509_02365.weight φ m.leftFirst = a
      generalize OMA.S_arxiv_2509_02365.weight φ m.leftSecond = b
      generalize OMA.S_arxiv_2509_02365.weight φ m.common = c
      generalize OMA.S_arxiv_2509_02365.weight φ m.rightSecond = d
      generalize OMA.S_arxiv_2509_02365.weight φ m.rightThird = e
      intro h
      rw [mul_inv_eq_one] at h
      calc a * b = a * b * c * c⁻¹ := by group
        _ = c * d * e * c⁻¹ := by rw [h]
        _ = d * e := by rw [mul_comm c d, mul_right_comm (d * c) e c⁻¹, mul_inv_cancel_right]
    · exact mul_inv_eq_one.mp (h3 m)
  · rintro ⟨h2, h3⟩
    refine ⟨fun p => ⟨mul_inv_cancel _, inv_mul_cancel _⟩, fun m => ?_, fun m => ?_⟩
    · have h := h2 m
      revert h
      generalize OMA.S_arxiv_2509_02365.weight φ m.leftFirst = a
      generalize OMA.S_arxiv_2509_02365.weight φ m.leftSecond = b
      generalize OMA.S_arxiv_2509_02365.weight φ m.common = c
      generalize OMA.S_arxiv_2509_02365.weight φ m.rightSecond = d
      generalize OMA.S_arxiv_2509_02365.weight φ m.rightThird = e
      intro h
      rw [mul_inv_eq_one, h, mul_comm (d * e) c, mul_assoc]
    · rw [h3 m, mul_inv_cancel]

