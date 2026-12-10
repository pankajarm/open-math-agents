import OMAStatements.S_mo_407425
import Mathlib

theorem OMA.pw_eq_407425 {n : ℕ} (P : Matrix (OMA.S_mo_407425.Letter n) (OMA.S_mo_407425.Letter n) ℝ) :
    ∀ t i j, OMA.S_mo_407425.pathWeight P t i j = (P ^ t) i j := by
  intro t
  induction t with
  | zero => intro i j; simp [OMA.S_mo_407425.pathWeight, Matrix.one_apply]
  | succ t ih =>
    intro i j
    simp only [OMA.S_mo_407425.pathWeight, ih, pow_succ', Matrix.mul_apply]

theorem OMA.ao_eq_407425 {n : ℕ} (P : Matrix (OMA.S_mo_407425.Letter n) (OMA.S_mo_407425.Letter n) ℝ)
    (last : OMA.S_mo_407425.Letter n → ℝ) :
    ∀ rest i, OMA.S_mo_407425.afterObservation P last i rest =
      OMA.S_mo_407425.matrixObservations P last i rest := by
  intro rest
  induction rest with
  | nil => intro i; simp [OMA.S_mo_407425.afterObservation, OMA.S_mo_407425.matrixObservations]
  | cons hd tl ih =>
    intro i
    obtain ⟨t, j⟩ := hd
    simp only [OMA.S_mo_407425.afterObservation, OMA.S_mo_407425.matrixObservations, ih,
      OMA.pw_eq_407425]

theorem OMA.solution : type_of% @OMA.S_mo_407425.main := by
  intro n P μ τ s k r i j rest
  simp only [OMA.pw_eq_407425, OMA.ao_eq_407425]
  refine ⟨trivial, ?_⟩
  intro _ hB
  rw [mul_div_mul_right _ _ hB.ne']

