import OMAStatements.S_mo_403021
import Mathlib

open Filter MeasureTheory Topology in
theorem OMA.solution : type_of% @OMA.S_mo_403021.main := by
  intro Ω _ μ f g C hf hg
  have hall : ∀ᵐ x ∂μ, ∀ n, |f n x| ≤ C := ae_all_iff.2 hf
  filter_upwards [hall, hg] with x hx hgx
  have h2 : Tendsto (fun n => |f n x|) atTop (𝓝 (|g x|)) := hgx.abs
  exact le_of_tendsto' h2 hx
