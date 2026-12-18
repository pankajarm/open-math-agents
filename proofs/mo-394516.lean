import OMAStatements.S_mo_394516

namespace OMA.S_mo_394516_Proof

open OMA.S_mo_394516

private def testMat {R : Type} [CommRing R] (a b : Fin 4) : Mat4 R :=
  fun i j => if (i = a ∧ j = 0) ∨ (i = b ∧ j = 1) then 1 else 0

theorem main_proof : type_of% @OMA.S_mo_394516.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ A U hU i₁ i₂
    simp only [flagMinor2, minor2, matMul,
      hU.1 0, hU.1 1,
      hU.2 1 0 (by decide), hU.2 2 0 (by decide), hU.2 3 0 (by decide),
      hU.2 2 1 (by decide), hU.2 3 1 (by decide)]
    ring
  · intro R _ A t i₁ i₂
    simp [flagMinor2, minor2, matMul, diagMat]
    ring
  · intro R _ A B i₁ i₂
    simp only [flagMinor2, minor2, matMul]
    ring
  · intro R _ A
    simp only [flagMinor2, minor2]
    ring
  · intro R _ c01 c02 c03 c12 c13 c23 h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := h (testMat 0 1); simp [testMat, flagMinor2, minor2] at this; exact this
    · have := h (testMat 0 2); simp [testMat, flagMinor2, minor2] at this; exact this
    · have := h (testMat 0 3); simp [testMat, flagMinor2, minor2] at this; exact this
    · have := h (testMat 1 2); simp [testMat, flagMinor2, minor2] at this; exact this
    · have := h (testMat 1 3); simp [testMat, flagMinor2, minor2] at this; exact this
    · have := h (testMat 2 3); simp [testMat, flagMinor2, minor2] at this; exact this

end OMA.S_mo_394516_Proof

theorem OMA.solution : type_of% @OMA.S_mo_394516.main :=
  OMA.S_mo_394516_Proof.main_proof
