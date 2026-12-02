import OMAStatements.S_mo_60164
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_60164.main := by
  intro f hf hm
  have hg : ContinuousOn (fun x => f x - x) (Set.Icc 0 1) := hf.sub continuousOn_id
  have h0 := hm (Set.left_mem_Icc.mpr zero_le_one)
  have h1 := hm (Set.right_mem_Icc.mpr zero_le_one)
  obtain ⟨x, hx, hx'⟩ := intermediate_value_Icc' zero_le_one hg
    (show (0:ℝ) ∈ Set.Icc (f 1 - 1) (f 0 - 0) from ⟨by linarith [h1.2], by linarith [h0.1]⟩)
  exact ⟨x, hx, by simp only at hx'; linarith⟩

