import OMAStatements.S_mo_254454
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_254454.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X _ x x₀ P hx hP hxP i
    exact (hP i).mem_of_tendsto hx (Filter.eventually_atTop.2 ⟨i, fun j hj => hxP i j hj⟩)
  · intro V G v
    constructor
    · intro h y z hy hz
      simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype] at hy hz
      exact Subtype.ext (h _ _ hy hz)
    · intro h y z hy hz
      have hy' : y ∈ G.ball v 2 := by
        rw [SimpleGraph.ball_two]; exact Or.inr hy
      have hz' : z ∈ G.ball v 2 := by
        rw [SimpleGraph.ball_two]; exact Or.inr hz
      have := h ⟨y, hy'⟩ ⟨z, hz'⟩ (by simpa using hy) (by simpa using hz)
      exact congrArg Subtype.val this
  · refine ⟨SimpleGraph.pathGraph 3, 0, 1, SimpleGraph.pathGraph_connected 2, by norm_num, ?_, 1, ?_⟩
    · intro v hv
      rw [Nat.cast_one, SimpleGraph.ball_one] at hv
      rw [Set.mem_singleton_iff] at hv
      subst hv
      intro y z hy hz
      rw [SimpleGraph.pathGraph_adj] at hy hz
      apply Fin.ext
      omega
    · intro h
      have := h 0 2 (by rw [SimpleGraph.pathGraph_adj]; decide) (by rw [SimpleGraph.pathGraph_adj]; decide)
      exact absurd this (by decide)

