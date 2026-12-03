import OMAStatements.S_mo_66226
import Mathlib

namespace OMA.W249

lemma z2 (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

end OMA.W249

theorem OMA.solution : type_of% @OMA.S_mo_66226.main := by
  intro c
  unfold OMA.S_mo_66226.evalQuad
  rcases OMA.W249.z2 (c 0) with h0 | h0
  · refine ⟨![1,0,0], fun h => by simpa using congrFun h 0, by simp [h0]⟩
  rcases OMA.W249.z2 (c 1) with h1 | h1
  · refine ⟨![0,1,0], fun h => by simpa using congrFun h 1, by simp [h1]⟩
  rcases OMA.W249.z2 (c 2) with h2 | h2
  · refine ⟨![0,0,1], fun h => by simpa using congrFun h 2, by simp [h2]⟩
  rcases OMA.W249.z2 (c 3) with h3 | h3
  · refine ⟨![1,1,0], fun h => by simpa using congrFun h 0, ?_⟩
    simp [h0, h1, h3]; decide
  rcases OMA.W249.z2 (c 4) with h4 | h4
  · refine ⟨![1,0,1], fun h => by simpa using congrFun h 0, ?_⟩
    simp [h0, h2, h4]; decide
  rcases OMA.W249.z2 (c 5) with h5 | h5
  · refine ⟨![0,1,1], fun h => by simpa using congrFun h 1, ?_⟩
    simp [h1, h2, h5]; decide
  · refine ⟨![1,1,1], fun h => by simpa using congrFun h 0, ?_⟩
    simp [h0, h1, h2, h3, h4, h5]; decide
