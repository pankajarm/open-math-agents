import OMAStatements.S_mo_111229
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_111229.main := by
  intro Ω _ μ f g hf
  filter_upwards [hf] with x hx
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto _ hx)
  exact ⟨C, fun n => by
    have := hC (f n x) ⟨n, rfl⟩
    rwa [Real.norm_eq_abs] at this⟩
