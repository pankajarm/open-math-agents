import OMAStatements.S_mo_310901
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_310901.main := by
  intro k
  refine ⟨?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (fun x y h => by simpa using h)]
    simp only [Int.card_Icc]
    omega
  · intro z
    simp only [Finset.mem_Icc, abs_le]
    omega
