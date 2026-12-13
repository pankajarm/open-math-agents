import OMAStatements.S_mo_264483
import Mathlib
-- Credit: @pankajarm

theorem OMA.sol_part1 {R : Type} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) (v w : Fin 2 → R) :
    OMA.S_mo_264483.areaForm (A.mulVec v) (A.mulVec w) = A.det * OMA.S_mo_264483.areaForm v w := by
  simp only [OMA.S_mo_264483.areaForm, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.det_fin_two]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_264483.main := by
  intro R _
  have h2 : ∀ (A : Matrix (Fin 2) (Fin 2) R),
      (∀ v w : Fin 2 → R, OMA.S_mo_264483.areaForm (A.mulVec v) (A.mulVec w) =
        OMA.S_mo_264483.areaForm v w) ↔ A.det = 1 := by
    intro A
    constructor
    · intro h
      have := h (Pi.single 0 1) (Pi.single 1 1)
      rw [OMA.sol_part1] at this
      simpa [OMA.S_mo_264483.areaForm] using this
    · intro h v w
      rw [OMA.sol_part1, h, one_mul]
  refine ⟨fun A v w => OMA.sol_part1 A v w, h2, ?_⟩
  intro A
  exact (h2 A.1).2 A.2
