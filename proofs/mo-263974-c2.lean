import OMAStatements.S_mo_263974_c2
import Mathlib

open Matrix

namespace X3_263974

theorem cent (k : Type) [Field k] (A : Matrix (Fin 2) (Fin 2) k) (hA : ∀ c : k, A ≠ c • 1)
    (B : Matrix (Fin 2) (Fin 2) k) : A * B = B * A ↔ ∃ a b : k, B = a • 1 + b • A := by
  constructor
  · intro h
    have e00 := congrFun (congrFun h 0) 0
    have e01 := congrFun (congrFun h 0) 1
    have e10 := congrFun (congrFun h 1) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e10
    have hns : A 0 1 ≠ 0 ∨ A 1 0 ≠ 0 ∨ A 0 0 ≠ A 1 1 := by
      by_contra hc
      push Not at hc
      apply hA (A 0 0)
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hc.1, hc.2.1, hc.2.2]
    rcases hns with hq | hr | hps
    · refine ⟨B 0 0 - B 0 1 / A 0 1 * A 0 0, B 0 1 / A 0 1, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp
      · field_simp
      · field_simp
        linear_combination e00
      · field_simp
        linear_combination e01
    · refine ⟨B 0 0 - B 1 0 / A 1 0 * A 0 0, B 1 0 / A 1 0, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp
      · field_simp
        linear_combination -e00
      · field_simp
      · field_simp
        linear_combination -e10
    · have hd : A 0 0 - A 1 1 ≠ 0 := sub_ne_zero.mpr hps
      refine ⟨B 0 0 - (B 0 0 - B 1 1) / (A 0 0 - A 1 1) * A 0 0,
        (B 0 0 - B 1 1) / (A 0 0 - A 1 1), ?_⟩
      have hx : B 0 1 * (A 0 0 - A 1 1) = A 0 1 * (B 0 0 - B 1 1) := by linear_combination e01
      have hy : B 1 0 * (A 0 0 - A 1 1) = A 1 0 * (B 0 0 - B 1 1) := by linear_combination -e10
      ext i j
      fin_cases i <;> fin_cases j <;> simp
      · field_simp
        linear_combination hx
      · field_simp
        linear_combination hy
      · field_simp
        ring
  · rintro ⟨a, b, rfl⟩
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul]

end X3_263974

theorem OMA.solution : type_of% @OMA.S_mo_263974_c2.main := by
  intro k _ A hA
  refine ⟨X3_263974.cent k A hA, ?_⟩
  intro G hG g hg hgA h hh
  apply (X3_263974.cent k A hA _).mp
  have := hG g hg h hh
  rw [← hgA]
  exact congrArg Subtype.val this
