import OMAStatements.S_mo_105711
import Mathlib

open Matrix in
theorem OMA.S_mo_105711.key {K : Type*} [Field K] {n : ℕ}
    (F : Matrix (Fin n) (Fin n) K → K)
    (hF : ∀ (t : TransvectionStruct (Fin n) K) (A : Matrix (Fin n) (Fin n) K),
      F (t.toMatrix * A) = F A ∧ F (A * t.toMatrix) = F A)
    (L L' : List (TransvectionStruct (Fin n) K)) (E : Matrix (Fin n) (Fin n) K) :
    F ((L.map TransvectionStruct.toMatrix).prod * E * (L'.map TransvectionStruct.toMatrix).prod)
      = F E := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.prod_nil, Matrix.one_mul]
    induction L' generalizing E with
    | nil => simp
    | cons t L' IH =>
      simp only [List.map_cons, List.prod_cons]
      rw [← Matrix.mul_assoc, IH, (hF t E).2]
  | cons t L IH =>
    simp only [List.map_cons, List.prod_cons]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, (hF t _).1, ← Matrix.mul_assoc, IH]

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_105711.main := by
  intro K _ n
  refine ⟨Matrix.det, ⟨fun d => Matrix.det_diagonal, fun t A => ?_⟩, ?_⟩
  · simp [Matrix.det_mul, TransvectionStruct.det]
  · rintro F ⟨hd, hF⟩
    funext M
    obtain ⟨L, L', D, h⟩ := Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec M
    rw [h, OMA.S_mo_105711.key F hF, hd, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    have e1 : ∀ L : List (TransvectionStruct (Fin n) K),
        (L.map TransvectionStruct.toMatrix).prod.det = 1 := by
      intro L
      induction L with
      | nil => simp
      | cons t L IH => simp [Matrix.det_mul, IH, TransvectionStruct.det]
    rw [e1, e1]; ring
