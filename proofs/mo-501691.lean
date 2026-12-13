import OMAStatements.S_mo_501691
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_501691.main := by
  intro A _ _ _ x hx
  have hs : Summable (fun n : ℕ => x ^ n) := summable_geometric_of_norm_lt_one hx
  have h1 : (1 - x) * (∑' n : ℕ, x ^ n) = 1 := mul_neg_geom_series x hx
  have h2 : (∑' n : ℕ, x ^ n) * (1 - x) = 1 := geom_series_mul_neg x hx
  exact ⟨hs, ⟨⟨1 - x, ∑' n : ℕ, x ^ n, h1, h2⟩, rfl⟩, h1, h2⟩
