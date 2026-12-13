import OMAStatements.S_mo_431694
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_431694 hiding comm

theorem OMA.x212w4_e0 : J₁.transpose = -J₁ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [OMA.S_mo_431694.comm, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply, Matrix.neg_apply, Matrix.one_apply, Matrix.zero_apply] <;>
    simp [J₁, J₂, J₃, Jbar₁, Jbar₂, Jbar₃]

theorem OMA.x212w4_e1 : J₂.transpose = -J₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [OMA.S_mo_431694.comm, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply, Matrix.neg_apply, Matrix.one_apply, Matrix.zero_apply] <;>
    simp [J₁, J₂, J₃, Jbar₁, Jbar₂, Jbar₃]

theorem OMA.x212w4_e2 : J₃.transpose = -J₃ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [OMA.S_mo_431694.comm, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply, Matrix.neg_apply, Matrix.one_apply, Matrix.zero_apply] <;>
    simp [J₁, J₂, J₃, Jbar₁, Jbar₂, Jbar₃]

theorem OMA.x212w4_e3 : Jbar₁.transpose = -Jbar₁ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [OMA.S_mo_431694.comm, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply, Matrix.neg_apply, Matrix.one_apply, Matrix.zero_apply] <;>
    simp [J₁, J₂, J₃, Jbar₁, Jbar₂, Jbar₃]

theorem OMA.x212w4_e4 : Jbar₂.transpose = -Jbar₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [OMA.S_mo_431694.comm, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply, Matrix.neg_apply, Matrix.one_apply, Matrix.zero_apply] <;>
    simp [J₁, J₂, J₃, Jbar₁, Jbar₂, Jbar₃]

theorem OMA.x212w4_e5 : Jbar₃.transpose = -Jbar₃ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [OMA.S_mo_431694.comm, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply, Matrix.neg_apply, Matrix.one_apply, Matrix.zero_apply] <;>
    simp [J₁, J₂, J₃, Jbar₁, Jbar₂, Jbar₃]

theorem OMA.x212w4_e6 : J₁ * J₁ = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [OMA.S_mo_431694.comm, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply, Matrix.neg_apply, Matrix.one_apply, Matrix.zero_apply] <;>
    simp [J₁, J₂, J₃, Jbar₁, Jbar₂, Jbar₃]

theorem OMA.x212w4_e7 : J₂ * J₂ = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [OMA.S_mo_431694.comm, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply, Matrix.neg_apply, Matrix.one_apply, Matrix.zero_apply] <;>
    simp [J₁, J₂, J₃, Jbar₁, Jbar₂, Jbar₃]

theorem OMA.x212w4_e8 : J₃ * J₃ = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [OMA.S_mo_431694.comm, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply, Matrix.neg_apply, Matrix.one_apply, Matrix.zero_apply] <;>
    simp [J₁, J₂, J₃, Jbar₁, Jbar₂, Jbar₃]

theorem OMA.x212w4_e9 : J₁ * J₂ = J₃ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [OMA.S_mo_431694.comm, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply, Matrix.neg_apply, Matrix.one_apply, Matrix.zero_apply] <;>
    simp [J₁, J₂, J₃, Jbar₁, Jbar₂, Jbar₃]

theorem OMA.x212w4_e10 : J₂ * J₃ = J₁ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [OMA.S_mo_431694.comm, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply, Matrix.neg_apply, Matrix.one_apply, Matrix.zero_apply] <;>
    simp [J₁, J₂, J₃, Jbar₁, Jbar₂, Jbar₃]

theorem OMA.x212w4_e11 : J₃ * J₁ = J₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [OMA.S_mo_431694.comm, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply, Matrix.neg_apply, Matrix.one_apply, Matrix.zero_apply] <;>
    simp [J₁, J₂, J₃, Jbar₁, Jbar₂, Jbar₃]

theorem OMA.x212w4_e12 : Jbar₁ * Jbar₁ = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [OMA.S_mo_431694.comm, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply, Matrix.neg_apply, Matrix.one_apply, Matrix.zero_apply] <;>
    simp [J₁, J₂, J₃, Jbar₁, Jbar₂, Jbar₃]

theorem OMA.x212w4_e13 : Jbar₂ * Jbar₂ = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [OMA.S_mo_431694.comm, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply, Matrix.neg_apply, Matrix.one_apply, Matrix.zero_apply] <;>
    simp [J₁, J₂, J₃, Jbar₁, Jbar₂, Jbar₃]

theorem OMA.x212w4_e14 : Jbar₃ * Jbar₃ = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [OMA.S_mo_431694.comm, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply, Matrix.neg_apply, Matrix.one_apply, Matrix.zero_apply] <;>
    simp [J₁, J₂, J₃, Jbar₁, Jbar₂, Jbar₃]

theorem OMA.x212w4_e15 : Jbar₁ * Jbar₂ = Jbar₃ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [OMA.S_mo_431694.comm, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply, Matrix.neg_apply, Matrix.one_apply, Matrix.zero_apply] <;>
    simp [J₁, J₂, J₃, Jbar₁, Jbar₂, Jbar₃]

theorem OMA.x212w4_e16 : Jbar₂ * Jbar₃ = Jbar₁ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [OMA.S_mo_431694.comm, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply, Matrix.neg_apply, Matrix.one_apply, Matrix.zero_apply] <;>
    simp [J₁, J₂, J₃, Jbar₁, Jbar₂, Jbar₃]

theorem OMA.x212w4_e17 : Jbar₃ * Jbar₁ = Jbar₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [OMA.S_mo_431694.comm, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply, Matrix.neg_apply, Matrix.one_apply, Matrix.zero_apply] <;>
    simp [J₁, J₂, J₃, Jbar₁, Jbar₂, Jbar₃]

theorem OMA.x212w4_e18 : OMA.S_mo_431694.comm J₁ Jbar₁ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [OMA.S_mo_431694.comm, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply, Matrix.neg_apply, Matrix.one_apply, Matrix.zero_apply] <;>
    simp [J₁, J₂, J₃, Jbar₁, Jbar₂, Jbar₃]

theorem OMA.x212w4_e19 : OMA.S_mo_431694.comm J₁ Jbar₂ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [OMA.S_mo_431694.comm, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply, Matrix.neg_apply, Matrix.one_apply, Matrix.zero_apply] <;>
    simp [J₁, J₂, J₃, Jbar₁, Jbar₂, Jbar₃]

theorem OMA.x212w4_e20 : OMA.S_mo_431694.comm J₁ Jbar₃ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [OMA.S_mo_431694.comm, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply, Matrix.neg_apply, Matrix.one_apply, Matrix.zero_apply] <;>
    simp [J₁, J₂, J₃, Jbar₁, Jbar₂, Jbar₃]

theorem OMA.x212w4_e21 : OMA.S_mo_431694.comm J₂ Jbar₁ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [OMA.S_mo_431694.comm, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply, Matrix.neg_apply, Matrix.one_apply, Matrix.zero_apply] <;>
    simp [J₁, J₂, J₃, Jbar₁, Jbar₂, Jbar₃]

theorem OMA.x212w4_e22 : OMA.S_mo_431694.comm J₂ Jbar₂ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [OMA.S_mo_431694.comm, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply, Matrix.neg_apply, Matrix.one_apply, Matrix.zero_apply] <;>
    simp [J₁, J₂, J₃, Jbar₁, Jbar₂, Jbar₃]

theorem OMA.x212w4_e23 : OMA.S_mo_431694.comm J₂ Jbar₃ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [OMA.S_mo_431694.comm, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply, Matrix.neg_apply, Matrix.one_apply, Matrix.zero_apply] <;>
    simp [J₁, J₂, J₃, Jbar₁, Jbar₂, Jbar₃]

theorem OMA.x212w4_e24 : OMA.S_mo_431694.comm J₃ Jbar₁ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [OMA.S_mo_431694.comm, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply, Matrix.neg_apply, Matrix.one_apply, Matrix.zero_apply] <;>
    simp [J₁, J₂, J₃, Jbar₁, Jbar₂, Jbar₃]

theorem OMA.x212w4_e25 : OMA.S_mo_431694.comm J₃ Jbar₂ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [OMA.S_mo_431694.comm, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply, Matrix.neg_apply, Matrix.one_apply, Matrix.zero_apply] <;>
    simp [J₁, J₂, J₃, Jbar₁, Jbar₂, Jbar₃]

theorem OMA.x212w4_e26 : OMA.S_mo_431694.comm J₃ Jbar₃ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [OMA.S_mo_431694.comm, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply, Matrix.neg_apply, Matrix.one_apply, Matrix.zero_apply] <;>
    simp [J₁, J₂, J₃, Jbar₁, Jbar₂, Jbar₃]

theorem OMA.x212w4_c2 (ω : Matrix (Fin 4) (Fin 4) ℝ) (hω : ω.transpose = -ω) :
    (OMA.S_mo_431694.comm ω J₁ = 0 ↔
        ∃ p a₁ a₂ a₃ : ℝ,
          ω = (p / 2) • J₁ - (a₁ / 2) • Jbar₁ - (a₂ / 2) • Jbar₂ - (a₃ / 2) • Jbar₃) := by
  have hs : ∀ i j, ω j i = -ω i j := fun i j => by
    have := congrFun (congrFun hω i) j
    simpa using this
  have h00 := hs 0 0
  have h11 := hs 1 1
  have h22 := hs 2 2
  have h33 := hs 3 3
  have h01 := hs 0 1
  have h02 := hs 0 2
  have h03 := hs 0 3
  have h12 := hs 1 2
  have h13 := hs 1 3
  have h23 := hs 2 3
  constructor
  · intro hc
    have hc' : ∀ i j, (OMA.S_mo_431694.comm ω J₁) i j = 0 := fun i j => by rw [hc]; rfl
    have e1 := hc' 0 2
    have e2 := hc' 0 3
    simp only [OMA.S_mo_431694.comm, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four] at e1 e2
    simp [J₁] at e1 e2
    refine ⟨-(ω 0 1 + ω 2 3), ω 2 3 - ω 0 1, -2 * ω 0 2, -2 * ω 0 3, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [J₁, Jbar₁, Jbar₂, Jbar₃] <;> linarith
  · rintro ⟨p, a₁, a₂, a₃, rfl⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [OMA.S_mo_431694.comm, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four, Matrix.smul_apply, Matrix.zero_apply] <;>
      simp [J₁, Jbar₁, Jbar₂, Jbar₃] <;> ring

set_option maxHeartbeats 2000000 in
theorem OMA.x212w4_c3 (p a₁ a₂ a₃ : ℝ) :
      let ω := (p / 2) • J₁ - (a₁ / 2) • Jbar₁ - (a₂ / 2) • Jbar₂ - (a₃ / 2) • Jbar₃
      ω.transpose = -ω ∧
      OMA.S_mo_431694.comm ω J₁ = 0 ∧
      OMA.S_mo_431694.comm ω J₂ = p • J₃ ∧
      OMA.S_mo_431694.comm ω J₃ = (-p) • J₂ ∧
      OMA.S_mo_431694.comm ω Jbar₁ = a₂ • Jbar₃ - a₃ • Jbar₂ ∧
      OMA.S_mo_431694.comm ω Jbar₂ = a₃ • Jbar₁ - a₁ • Jbar₃ ∧
      OMA.S_mo_431694.comm ω Jbar₃ = a₁ • Jbar₂ - a₂ • Jbar₁ ∧
      ∀ p' a₁' a₂' a₃' : ℝ,
        (p' / 2) • J₁ - (a₁' / 2) • Jbar₁ - (a₂' / 2) • Jbar₂ - (a₃' / 2) • Jbar₃ = ω →
        p' = p ∧ a₁' = a₁ ∧ a₂' = a₂ ∧ a₃' = a₃ := by
  intro ω
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [ω, OMA.S_mo_431694.comm, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four,
        Matrix.smul_apply, Matrix.zero_apply, Matrix.transpose_apply, Matrix.neg_apply] <;>
      simp [J₁, J₂, J₃, Jbar₁, Jbar₂, Jbar₃] <;> ring
  intro p' a₁' a₂' a₃' h
  have e1 := congrFun (congrFun h 0) 1
  have e2 := congrFun (congrFun h 2) 3
  have e3 := congrFun (congrFun h 0) 2
  have e4 := congrFun (congrFun h 0) 3
  simp only [ω, Matrix.sub_apply, Matrix.smul_apply] at e1 e2 e3 e4
  simp [J₁, Jbar₁, Jbar₂, Jbar₃] at e1 e2 e3 e4
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem OMA.solution : type_of% @OMA.S_mo_431694.main := by
  exact ⟨⟨OMA.x212w4_e0, OMA.x212w4_e1, OMA.x212w4_e2, OMA.x212w4_e3, OMA.x212w4_e4, OMA.x212w4_e5⟩,
    ⟨OMA.x212w4_e6, OMA.x212w4_e7, OMA.x212w4_e8, OMA.x212w4_e9, OMA.x212w4_e10, OMA.x212w4_e11⟩,
    ⟨OMA.x212w4_e12, OMA.x212w4_e13, OMA.x212w4_e14, OMA.x212w4_e15, OMA.x212w4_e16,
      OMA.x212w4_e17⟩,
    ⟨OMA.x212w4_e18, OMA.x212w4_e19, OMA.x212w4_e20, OMA.x212w4_e21, OMA.x212w4_e22,
      OMA.x212w4_e23, OMA.x212w4_e24, OMA.x212w4_e25, OMA.x212w4_e26⟩,
    OMA.x212w4_c2, OMA.x212w4_c3⟩
