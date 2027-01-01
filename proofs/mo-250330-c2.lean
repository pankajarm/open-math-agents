import OMAStatements.S_mo_250330_c2
import Mathlib

open OMA.S_mo_250330_c2

theorem OMA.solution : type_of% @OMA.S_mo_250330_c2.main := by
  refine ⟨fun z => ⟨fun ⟨h1, h2, h3⟩ => ?_, fun ⟨a, b, hz⟩ => ?_⟩, fun a b c h => ?_⟩
  · simp only [Q₁, Q₂, Q₃, sub_eq_zero] at h1 h2 h3
    by_cases h0 : z 0 = 0
    · have e1 : z 1 = 0 := by
        have : z 1 ^ 2 = 0 := by rw [← h1, h0, zero_mul]
        exact pow_eq_zero_iff (by norm_num) |>.mp this
      have e2 : z 2 = 0 := by
        have : z 2 ^ 2 = 0 := by rw [← h3, e1, zero_mul]
        exact pow_eq_zero_iff (by norm_num) |>.mp this
      obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (z 3) (by norm_num : 0 < 3)
      refine ⟨0, b, ?_⟩
      funext i
      fin_cases i <;> simp [h0, e1, e2, hb]
    · obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (z 0) (by norm_num : 0 < 3)
      have ha0 : a ≠ 0 := by rintro rfl; apply h0; rw [← ha]; ring
      refine ⟨a, z 1 / a ^ 2, ?_⟩
      have e2 : z 2 = z 1 ^ 2 / z 0 := by field_simp; rw [← h1]; ring
      have e3 : z 3 = z 1 ^ 3 / z 0 ^ 2 := by
        field_simp
        have : z 0 * z 3 * z 0 = z 1 * (z 0 * z 2) := by rw [h2]; ring
        rw [h1] at this
        linear_combination this
      funext i
      fin_cases i
      · simp [ha]
      · simp; field_simp
      · simp [e2, ← ha]; field_simp
      · simp [e3, ← ha]; field_simp
  · subst hz
    simp [Q₁, Q₂, Q₃]; refine ⟨?_, ?_, ?_⟩ <;> ring
  · have e2 := h ![0, 0, 1, 1]
    have e3 := h ![0, 1, 0, 0]
    have e4 := h ![1, 0, 0, 1]
    simp [Q₁, Q₂, Q₃] at e2 e3 e4
    exact ⟨e3, e4, e2⟩
