import OMAStatements.S_arxiv_2406_00762
import Mathlib

open OMA.S_arxiv_2406_00762 in
theorem OMA.W248.mild0 (b : ℂ) : MildTrajectory b 0 (fun _ => 0) := by
  refine ⟨fun t _ => ?_, fun t _ => ?_, fun t _ k => ?_⟩
  · simp [AbsolutelySummable]
  · simpa using tendsto_const_nhds
  · simp [quadratic]

open OMA.S_arxiv_2406_00762 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2406_00762.main) := by
  intro h
  have h0 := h 0 (fun k => by simp) (by
    simp [AbsolutelySummable])
  have hg : GlobalSchrodinger 0 := ⟨_, OMA.W248.mild0 _⟩
  have hh : HeatStrongStable 0 := ⟨_, OMA.W248.mild0 _, fun t _ k => by simp, 1, 1, one_pos, one_pos,
    fun t _ x => by simp [reconstruct]; positivity⟩
  exact (h0.1 hg) hh
