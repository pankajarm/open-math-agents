import OMAStatements.S_mo_270281_c2
import Mathlib

namespace T1P270281

open OMA.S_mo_270281_c2 Matrix

lemma sub_mul {p q r : Type} [Fintype q] {s : Type} (B : Matrix p q ℝ) (S : Matrix q r ℝ) (f : s → r) :
    (B * S).submatrix id f = B * S.submatrix id f := by
  ext i j
  simp [Matrix.mul_apply]

lemma stack_eq {k n : ℕ} (C : Matrix (Fin k) (Fin n) ℝ) (D : Matrix (Fin 2) (Fin n) ℝ)
    (g : Matrix (Fin k) (Fin k) ℝ) (h : Matrix (Fin 2) (Fin 2) ℝ) (M : Matrix (Fin 2) (Fin k) ℝ) :
    Matrix.fromRows (g * C) (h * D + M * C) = Matrix.fromBlocks g 0 M h * Matrix.fromRows C D := by
  ext i j
  rcases i with i | i <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromRows_apply_inl,
      Matrix.fromRows_apply_inr, Matrix.add_apply, Fin.sum_univ_two]
  ring

lemma minor_mul {k n : ℕ} (B : Matrix (Fin k ⊕ Fin 2) (Fin k ⊕ Fin 2) ℝ)
    (S : Matrix (Fin k ⊕ Fin 2) (Fin n) ℝ) (I : Fin (k + 2) ↪o Fin n) :
    minor (B * S) I = B.det * minor S I := by
  unfold minor
  rw [sub_mul, Matrix.det_mul]

lemma pos_iff {k n : ℕ} (C : Matrix (Fin k) (Fin n) ℝ) (D : Matrix (Fin 2) (Fin n) ℝ)
    (g : Matrix (Fin k) (Fin k) ℝ) (h : Matrix (Fin 2) (Fin 2) ℝ) (M : Matrix (Fin 2) (Fin k) ℝ)
    (hg : 0 < g.det) (hh : 0 < h.det) :
    OneLoopPos C D ↔ OneLoopPos (g * C) (h * D + M * C) := by
  have hB : 0 < (Matrix.fromBlocks g 0 M h).det := by
    rw [Matrix.det_fromBlocks_zero₁₂]; exact mul_pos hg hh
  unfold OneLoopPos
  rw [stack_eq]
  simp only [minor_mul, sub_mul, Matrix.det_mul]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun I => mul_pos hg (h1 I), fun I => mul_pos hB (h2 I)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun I => pos_of_mul_pos_right (h1 I) hg.le, fun I => pos_of_mul_pos_right (h2 I) hB.le⟩

end T1P270281

theorem OMA.solution : type_of% @OMA.S_mo_270281_c2.main := by
  intro k n C D g h M Z hg hh
  refine ⟨T1P270281.pos_iff C D g h M hg hh, ?_⟩
  rintro ⟨C', D', hpos, he⟩
  simp only [Prod.mk.injEq] at he
  obtain ⟨e1, e2⟩ := he
  refine ⟨g * C', h * D' + M * C', (T1P270281.pos_iff C' D' g h M hg hh).1 hpos, ?_⟩
  rw [e1, e2]
  simp only [Prod.mk.injEq, Matrix.add_mul]
  exact ⟨(Matrix.mul_assoc g C' Z.transpose).symm, by rw [Matrix.mul_assoc, Matrix.mul_assoc]; rfl⟩
