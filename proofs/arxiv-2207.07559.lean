import OMAStatements.S_arxiv_2207_07559
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_07559.main := by
  intro V N _ _ _ _ s hs x y z w
  simp only [OMA.S_arxiv_2207_07559.symmetrization, OMA.S_arxiv_2207_07559.gaussCurvature,
    OMA.S_arxiv_2207_07559.extrinsic]
  rw [hs w z, hs z y, hs w y, hs z x, real_inner_comm (s x w) (s y z)]
  ring
