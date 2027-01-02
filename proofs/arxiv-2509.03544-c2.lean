import OMAStatements.S_arxiv_2509_03544_c2
import Mathlib.Init

open OMA.S_arxiv_2509_03544_c2

set_option maxHeartbeats 600000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2509_03544_c2.main := by
  have fixed (x y : Fin 5) (h : x = op x y) : x = y := by
    have hh := congrArg Fin.val h
    dsimp [op] at hh
    apply Fin.ext
    omega
  constructor
  · intro a b c d hb _ ha hd
    have h1 := fixed a c ha
    have h2 := fixed d c hd
    subst a
    subst d
    have h3 : b = c := by
      rw [hb]
      apply Fin.ext
      dsimp [op]
      omega
    exact ⟨h3.symm, h3, rfl⟩
  · let labels : List (Fin 5) :=
      [0, 4,1,0,3,2, 1,4,3,0,1, 2,4,0,1,4, 3,3,4,3,4, 2,1,1,2,4,
       0,3,3,4,0, 1,2,3,4,0, 3,2,0,1,2, 3,2,3,0,1]
    let u := fun i => labels.getD i 0
    refine ⟨u, ?_, ?_⟩
    · dsimp only [u, labels]
      decide
    · intro x
      have h : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
      rcases h with rfl | rfl | rfl | rfl | rfl
      · exact ⟨3, by decide, by decide, rfl⟩
      · exact ⟨2, by decide, by decide, rfl⟩
      · exact ⟨5, by decide, by decide, rfl⟩
      · exact ⟨4, by decide, by decide, rfl⟩
      · exact ⟨1, by decide, by decide, rfl⟩
