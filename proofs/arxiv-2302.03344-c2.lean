import OMAStatements.S_arxiv_2302_03344_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.LinearMap.Basic

open OMA.S_arxiv_2302_03344_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_03344_c2.main := by
  intro X _ _ D P Q J A B V der pq qp ident comp inv solve prod frame
  refine ⟨fun t s x => P t (V t s (Q s x)), ?_, ?_, ?_⟩
  all_goals dsimp only
  · intro s x
    rw [ident,pq]
  · intro s t u x h k
    rw [qp,comp s t u _ h k]
  · intro s t x h hx
    have hy := inv s t _ h.le hx
    constructor
    · rw [qp]
      exact hy
    · rw [prod s t _ h hx,solve s t _ h hx,frame t _ hy]
