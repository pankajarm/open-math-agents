import OMAStatements.S_mo_231684
import Mathlib

namespace OMA_H_S
open OMA.S_mo_231684

theorem ext6 (a b : Fin 6 → ℝ) (h0 : a 0 = b 0) (h1 : a 1 = b 1) (h2 : a 2 = b 2) (h3 : a 3 = b 3)
    (h4 : a 4 = b 4) (h5 : a 5 = b 5) : a = b := by
  funext i
  fin_cases i <;> assumption

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_231684.main := by
  open OMA.S_mo_231684 in
  refine ⟨?_, ?_, ?_⟩
  · intro α β
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [wedge2, hodgeR, Fin.sum_univ_six]
    · apply OMA_H_S.ext6 <;> simp [hodgeR]
    · simp [wedge2, hodgeS, sympG]
      ring
    · apply OMA_H_S.ext6 <;> simp [hodgeS]
    · apply OMA_H_S.ext6 <;> simp [hodgeS, hodgeR]
  · intro α c p
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · funext i
      simp [p]
    · simp [lamOp, p, c, sympW]
      ring
    · simp [wedge2, p, c, sympW, lamOp]
      ring
    · apply OMA_H_S.ext6 <;> simp [hodgeS, p, c, sympW, lamOp] <;> ring
    · apply OMA_H_S.ext6 <;> simp [hodgeS, sympW]
    · apply OMA_H_S.ext6 <;> simp [hodgeR, sympW]
    · simp [lamOp, sympW]
      ring
  · intro α
    have h1 : hodgeS α = hodgeR (jStar2 α) := by
      apply OMA_H_S.ext6 <;> simp [hodgeS, hodgeR, jStar2]
    have h2 : jStar2 (jStar2 α) = α := by
      apply OMA_H_S.ext6 <;> simp [jStar2]
    refine ⟨h1, h2, fun h => by rw [h1, h], fun h => ?_⟩
    rw [h1, h]
    apply OMA_H_S.ext6 <;> simp [hodgeR]
