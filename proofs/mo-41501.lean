import OMAStatements.S_mo_41501
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_41501.main := by
  intro X _ s t u
  refine ⟨Metric.hausdorffDist_nonneg, Metric.hausdorffDist_comm, fun h1 _ => ?_⟩
  exact Metric.hausdorffDist_triangle h1

