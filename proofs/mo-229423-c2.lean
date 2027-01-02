import OMAStatements.S_mo_229423_c2
open Matrix Real OMA.S_mo_229423_c2

namespace SwarmRotation

variable {n : Type} [Fintype n] [DecidableEq n]

private noncomputable def rot (n : Type) [DecidableEq n] (t : ℝ) : M (n ⊕ n) :=
  fromBlocks (cos t • (1 : M n)) (-(sin t • (1 : M n)))
    (sin t • (1 : M n)) (cos t • (1 : M n))

private lemma ortho_rot (t : ℝ) : rot n t ∈ orthogonalGroup (n ⊕ n) ℝ := by
  have diag : cos t * cos t + sin t * sin t = 1 := by
    rw [add_comm, ← sq, ← sq, sin_sq_add_cos_sq]
  have diag' : sin t * sin t + cos t * cos t = 1 := by rw [add_comm, diag]
  rw [mem_orthogonalGroup_iff, rot, fromBlocks_transpose, fromBlocks_multiply]
  simp only [transpose_smul, transpose_one, transpose_neg, neg_mul, mul_neg, neg_neg,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
  simp [← add_smul, diag, diag', mul_comm (sin t) (cos t), fromBlocks_one]

private lemma ortho_incl {A : M n} (ha : A ∈ orthogonalGroup n ℝ) :
    incl A ∈ orthogonalGroup (n ⊕ n) ℝ := by
  rw [mem_orthogonalGroup_iff] at ha ⊢
  simp [incl, fromBlocks_transpose, fromBlocks_multiply, ha, fromBlocks_one]

private lemma ortho_tr {A : M n} (ha : A ∈ orthogonalGroup n ℝ) :
    Aᵀ ∈ orthogonalGroup n ℝ := by
  rw [mem_orthogonalGroup_iff']
  rw [transpose_transpose, ← mem_orthogonalGroup_iff]
  exact ha

private lemma right_inverse {A : M n} (h : A ∈ orthogonalGroup n ℝ) : A * Aᵀ = 1 := by
  rwa [mem_orthogonalGroup_iff] at h

private lemma comm_so {A B : M n} (ha : A ∈ orthogonalGroup n ℝ)
    (hb : B ∈ orthogonalGroup n ℝ) :
    A * B * Aᵀ * Bᵀ ∈ specialOrthogonalGroup n ℝ := by
  refine mem_specialOrthogonalGroup_iff.mpr ⟨?_, ?_⟩
  · exact mul_mem (mul_mem (mul_mem ha hb) (ortho_tr ha)) (ortho_tr hb)
  · have h : det (A * B * Aᵀ * Bᵀ) = det (A * Aᵀ) * det (B * Bᵀ) := by
      simp only [det_mul]
      ac_rfl
    rw [h, right_inverse ha, right_inverse hb, det_one, one_mul]

private noncomputable def move (t : ℝ) (B : M n) : M (n ⊕ n) :=
  rot n t * incl B * (rot n t)ᵀ

private lemma move_cont : Continuous fun p : ℝ × M n × M n => move p.1 p.2.2 := by
  have h : Continuous fun p : ℝ × M n × M n => rot n p.1 := by
    unfold rot
    apply Continuous.matrix_fromBlocks <;> fun_prop
  have k : Continuous fun p : ℝ × M n × M n => incl p.2.2 := by
    unfold incl
    apply Continuous.matrix_fromBlocks <;> fun_prop
  exact (h.mul k).mul h.matrix_transpose

end SwarmRotation

open SwarmRotation

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_229423_c2.main := by
  intro n _ _
  refine ⟨fun p => incl p.2.1 * move p.1 p.2.2 * (incl p.2.1)ᵀ * (move p.1 p.2.2)ᵀ, ?_, ?_⟩
  · have h : Continuous fun p : ℝ × M n × M n => incl p.2.1 := by
      unfold incl
      apply Continuous.matrix_fromBlocks <;> fun_prop
    exact ((h.mul move_cont).mul h.matrix_transpose).mul move_cont.matrix_transpose
  intro A B ha hb
  dsimp only
  have a := (mem_specialOrthogonalGroup_iff.mp ha).1
  have b := (mem_specialOrthogonalGroup_iff.mp hb).1
  have h (t : ℝ) : move t B ∈ orthogonalGroup (n ⊕ n) ℝ :=
    mul_mem (mul_mem (ortho_rot t) (ortho_incl b)) (ortho_tr (ortho_rot t))
  refine ⟨fun t => comm_so (ortho_incl a) (h t), ?_, ?_, ?_⟩
  · have hz : move 0 B = incl B := by simp [move, rot, fromBlocks_one]
    rw [hz]
    simp [incl, fromBlocks_multiply, fromBlocks_transpose]
  · have hz : move (π / 2) B = fromBlocks (1 : M n) 0 0 B := by
      simp [move, rot, incl, fromBlocks_multiply, fromBlocks_transpose]
    rw [hz]
    simp [incl, fromBlocks_multiply, fromBlocks_transpose, right_inverse a,
      right_inverse b, fromBlocks_one]
  · rintro (rfl | rfl) t
    · have hu : incl (1 : M n) = 1 := fromBlocks_one
      rw [hu, one_mul, transpose_one, mul_one]
      exact right_inverse (h t)
    · have hu : move t (1 : M n) = 1 := by
        rw [move, incl, fromBlocks_one, mul_one]
        exact right_inverse (ortho_rot t)
      rw [hu, mul_one, transpose_one, mul_one]
      exact right_inverse (ortho_incl a)
