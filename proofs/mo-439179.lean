import OMAStatements.S_mo_439179
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_439179.main := by
  intro X _ _ f hf
  classical
  have key : ∀ x : X, ∃ r : ℝ, 0 < r ∧ Metric.ball x r = {x} := by
    intro x
    have ho : IsOpen ({x} : Set X) := isOpen_discrete _
    obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 ho x rfl
    refine ⟨ε, hε, Set.Subset.antisymm h ?_⟩
    intro y hy
    rw [Set.mem_singleton_iff.1 hy]
    exact Metric.mem_ball_self hε
  choose r hr using key
  refine ⟨r, fun x => ⟨(hr x).1, (hr x).2⟩, ?_⟩
  apply Finset.sum_eq_zero
  intro x _
  rw [(hr x).2, Metric.diam_singleton]
  exact Real.zero_rpow (hf x).ne'

