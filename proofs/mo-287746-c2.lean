import OMAStatements.S_mo_287746_c2
import Mathlib.Algebra.Group.Basic

open OMA.S_mo_287746_c2

theorem OMA.solution : type_of% @OMA.S_mo_287746_c2.main := by
  intro S _ a
  constructor
  · rintro ⟨b, hab, hba, hbb⟩
    refine ⟨⟨b, hab⟩, a * b, b * a, ?_, ?_, ?_⟩
    · rw [← mul_assoc, hab]
    · rw [← mul_assoc, hba]
    · rw [← mul_assoc, mul_assoc a b b, hbb, hab]
  · rintro ⟨⟨c, hac⟩, e, f, he, hf, rfl⟩
    let a := e * f
    let b := f * c * e
    have hab : a * b * a = a := by
      calc
        _ = e * (f * f) * c * (e * e) * f := by
          simp only [a, b, mul_assoc]
        _ = a := by rw [hf, he, mul_assoc (e * f * c), hac]
    have hbb : b * b = b * a * b := by
      calc
        _ = f * c * e * f * c * e := by simp only [b, mul_assoc]
        _ = f * c * (e * e) * (f * f) * c * e := by rw [he, hf]
        _ = _ := by simp only [a, b, mul_assoc]
    refine ⟨b * a * b, ?_, ?_, ?_⟩
    · change a * (b * a * b) * a = a
      rw [← mul_assoc a (b * a) b, ← mul_assoc a b a, hab, hab]
    · change b * a * b * a * (b * a * b) = b * a * b
      rw [mul_assoc b a b, mul_assoc b (a * b) a, hab,
        ← mul_assoc, ← mul_assoc, mul_assoc b a b, mul_assoc b (a * b) a, hab, mul_assoc]
    · calc
        _ = b * a * (b * b) * a * b := by simp only [mul_assoc]
        _ = b * (a * b * a) * b * a * b := by
          rw [hbb]
          simp only [mul_assoc]
        _ = b * a * b := by
          rw [hab, mul_assoc b a b, mul_assoc b (a * b) a, hab, mul_assoc]
